package libp2p

import (
	"bytes"
	"context"
	"errors"
	"math/rand"
	"sync"
	"testing"
	"time"

	"github.com/libp2p/go-libp2p/core/network"
	"github.com/libp2p/go-libp2p/core/peer"

	"github.com/0x3639/go-zenon-v1/internal/p2p"
)

const (
	budgetWaitTimeout = 20 * time.Second
	maxFrame          = int64(p2p.MaxMsgSize)
)

func waitUntil(t *testing.T, what string, cond func() bool) {
	t.Helper()
	deadline := time.Now().Add(budgetWaitTimeout)
	for !cond() {
		if time.Now().After(deadline) {
			t.Fatalf("timed out after %v waiting for %s", budgetWaitTimeout, what)
		}
		time.Sleep(2 * time.Millisecond)
	}
}

// --- readByteBudget unit tests ---

func TestReadByteBudgetAdmissionWaitAndExactRelease(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	b := newReadByteBudget(100)

	if waited, err := b.acquire(ctx, 60); err != nil || waited {
		t.Fatalf("acquire(60) on empty budget: waited=%v err=%v", waited, err)
	}
	if waited, err := b.acquire(ctx, 0); err != nil || waited {
		t.Fatalf("acquire(0): waited=%v err=%v", waited, err)
	}
	if waited, err := b.acquire(ctx, 40); err != nil || waited {
		t.Fatalf("acquire(40) filling budget exactly to its limit: waited=%v err=%v", waited, err)
	}
	if used, waiting := b.snapshot(); used != 100 || waiting {
		t.Fatalf("snapshot = (%d, %v), want (100, false)", used, waiting)
	}

	// Over the limit: acquire parks until enough is released.
	type result struct {
		waited bool
		err    error
	}
	got := make(chan result, 1)
	go func() {
		w, err := b.acquire(ctx, 50)
		got <- result{w, err}
	}()
	waitUntil(t, "acquire(50) to park", func() bool { _, w := b.snapshot(); return w })
	b.release(40) // 60 + 50 > 100: still parked
	time.Sleep(20 * time.Millisecond)
	select {
	case r := <-got:
		t.Fatalf("acquire(50) admitted with 60/100 held: %+v", r)
	default:
	}
	b.release(60)
	select {
	case r := <-got:
		if r.err != nil || !r.waited {
			t.Fatalf("parked acquire(50): waited=%v err=%v, want waited=true err=nil", r.waited, r.err)
		}
	case <-time.After(budgetWaitTimeout):
		t.Fatal("acquire(50) not woken by release")
	}
	if used, waiting := b.snapshot(); used != 50 || waiting {
		t.Fatalf("snapshot = (%d, %v), want (50, false)", used, waiting)
	}

	// An empty budget admits even a reservation larger than the limit, so a
	// frame can never deadlock the peer.
	b.release(50)
	if waited, err := b.acquire(ctx, 150); err != nil || waited {
		t.Fatalf("oversize acquire on empty budget: waited=%v err=%v", waited, err)
	}
	go func() {
		w, err := b.acquire(ctx, 1)
		got <- result{w, err}
	}()
	waitUntil(t, "acquire(1) to park behind oversize hold", func() bool { _, w := b.snapshot(); return w })
	b.release(150)
	if r := <-got; r.err != nil || !r.waited {
		t.Fatalf("acquire(1) after oversize release: %+v", r)
	}
	b.release(1)
	if used, _ := b.snapshot(); used != 0 {
		t.Fatalf("used = %d after releasing everything, want 0", used)
	}
}

func TestReadByteBudgetCancelWhileParked(t *testing.T) {
	t.Parallel()
	b := newReadByteBudget(10)
	if _, err := b.acquire(context.Background(), 10); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithCancel(context.Background())
	errCh := make(chan error, 1)
	go func() {
		_, err := b.acquire(ctx, 1)
		errCh <- err
	}()
	waitUntil(t, "acquire to park", func() bool { _, w := b.snapshot(); return w })
	cancel()
	select {
	case err := <-errCh:
		if !errors.Is(err, context.Canceled) {
			t.Fatalf("cancelled acquire returned %v, want context.Canceled", err)
		}
	case <-time.After(budgetWaitTimeout):
		t.Fatal("cancel did not unblock parked acquire")
	}
	// A cancelled acquire reserves nothing.
	if used, waiting := b.snapshot(); used != 10 || waiting {
		t.Fatalf("snapshot = (%d, %v) after cancelled acquire, want (10, false)", used, waiting)
	}
	// A stale wake-up token from releases while nobody waits must not break
	// later accounting.
	b.release(10)
	b.release(0)
	if waited, err := b.acquire(context.Background(), 10); err != nil || waited {
		t.Fatalf("acquire after cancel: waited=%v err=%v", waited, err)
	}
	b.release(10)
	if used, _ := b.snapshot(); used != 0 {
		t.Fatalf("used = %d, want 0", used)
	}
}

// One producer (like readLoop) and several consumers (like ReadMsg callers and
// the teardown drain) race on the budget. The cap must hold at every instant
// and every byte must come back.
func TestReadByteBudgetConcurrentProducerConsumersNeverExceedLimit(t *testing.T) {
	t.Parallel()
	const (
		limit     = 1 << 16
		frames    = 4000
		consumers = 4
	)
	b := newReadByteBudget(limit)
	queue := make(chan int64, libp2pReadQueueSize)
	var (
		mu       sync.Mutex
		released int64
		over     int64
	)
	checkCap := func() {
		if used, _ := b.snapshot(); used > limit {
			mu.Lock()
			over = used
			mu.Unlock()
		}
	}
	var wg sync.WaitGroup
	for i := 0; i < consumers; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for n := range queue {
				checkCap()
				b.release(n)
				mu.Lock()
				released += n
				mu.Unlock()
			}
		}()
	}
	rng := rand.New(rand.NewSource(42))
	var acquired int64
	for i := 0; i < frames; i++ {
		n := rng.Int63n(limit + 1) // includes 0 and exactly limit
		if _, err := b.acquire(context.Background(), n); err != nil {
			t.Fatal(err)
		}
		checkCap()
		acquired += n
		queue <- n
	}
	close(queue)
	wg.Wait()

	if over != 0 {
		t.Fatalf("budget exceeded its limit: observed used=%d > %d", over, limit)
	}
	if released != acquired {
		t.Fatalf("released %d bytes, acquired %d", released, acquired)
	}
	if used, waiting := b.snapshot(); used != 0 || waiting {
		t.Fatalf("final snapshot = (%d, %v), want (0, false)", used, waiting)
	}
}

// --- libp2pPeer read path over a real noise+yamux stream pair ---

type budgetPeerHarness struct {
	lp     *libp2pPeer
	remote network.Stream // the sending side of lp.stream
	cancel context.CancelFunc
	done   chan struct{} // closed when lp.run returns
}

// newBudgetPeerHarness connects two raw hosts, wraps the accepting end of an
// /znn/eth/1 stream in a running libp2pPeer with no subprotocols (the test
// drives ReadMsg itself), and returns the dialing end for the test to write
// frames on.
func newBudgetPeerHarness(t *testing.T) *budgetPeerHarness {
	t.Helper()
	ctx, cancel := context.WithCancel(context.Background())
	senderKey, ownerKey := mustKey(t), mustKey(t)
	sender := newRawSecp256k1Host(t, senderKey)
	owner := newRawSecp256k1Host(t, ownerKey)

	accepted := make(chan network.Stream, 1)
	owner.SetStreamHandler(EthStreamProtocolID, func(s network.Stream) { accepted <- s })
	if err := sender.Connect(ctx, peer.AddrInfo{ID: owner.ID(), Addrs: owner.Addrs()}); err != nil {
		cancel()
		t.Fatalf("Connect: %v", err)
	}
	remote, err := sender.NewStream(ctx, owner.ID(), EthStreamProtocolID)
	if err != nil {
		cancel()
		t.Fatalf("NewStream: %v", err)
	}
	// Protocol negotiation may be lazy; a Pong primer makes the owner accept
	// the stream. readLoop handles it inline and must refund its 1 byte.
	if err := WriteStreamFrame(remote, p2p.Msg{Code: p2p.PongMsgCode, Payload: p2p.EmptyListRLP}, p2p.MaxMsgSize); err != nil {
		cancel()
		t.Fatalf("write primer: %v", err)
	}
	var local network.Stream
	select {
	case local = <-accepted:
	case <-time.After(budgetWaitTimeout):
		cancel()
		t.Fatal("owner never accepted the stream")
	}

	hs := p2p.ProtoHandshake{Version: p2p.BaseProtocolVersion, Name: "budget-sender", ID: senderKey.NodeID()}
	lp := newLibp2pPeer(ctx, local, sender.ID(), hs, "test", true, "test", nil)
	h := &budgetPeerHarness{lp: lp, remote: remote, cancel: cancel, done: make(chan struct{})}
	go func() {
		lp.run()
		close(h.done)
	}()
	t.Cleanup(func() {
		lp.Disconnect(p2p.DiscRequested)
		_ = remote.Reset()
		cancel()
		select {
		case <-h.done:
		case <-time.After(budgetWaitTimeout):
			t.Errorf("libp2pPeer.run did not return on cleanup")
		}
	})
	return h
}

// send writes frames on the remote end from a goroutine, since the writes
// block once the owner applies backpressure. The returned channel yields the
// first write error (or nil) once the goroutine is done.
func (h *budgetPeerHarness) send(frames ...p2p.Msg) <-chan error {
	errCh := make(chan error, 1)
	go func() {
		for _, f := range frames {
			if err := WriteStreamFrame(h.remote, f, p2p.MaxMsgSize); err != nil {
				errCh <- err
				return
			}
		}
		errCh <- nil
	}()
	return errCh
}

func (h *budgetPeerHarness) budget() (used int64, waiting bool, queued int) {
	used, waiting = h.lp.readBudget.snapshot()
	return used, waiting, len(h.lp.readCh)
}

func (h *budgetPeerHarness) waitBudget(t *testing.T, wantUsed int64, wantWaiting bool, wantQueued int) {
	t.Helper()
	waitUntil(t, "budget state", func() bool {
		used, waiting, queued := h.budget()
		return used == wantUsed && waiting == wantWaiting && queued == wantQueued
	})
}

func (h *budgetPeerHarness) assertBudget(t *testing.T, wantUsed int64, wantWaiting bool, wantQueued int) {
	t.Helper()
	if used, waiting, queued := h.budget(); used != wantUsed || waiting != wantWaiting || queued != wantQueued {
		t.Fatalf("budget = (used %d, waiting %v, queued %d), want (%d, %v, %d)",
			used, waiting, queued, wantUsed, wantWaiting, wantQueued)
	}
}

// readExpect calls ReadMsg and checks it returned want, byte for byte.
func (h *budgetPeerHarness) readExpect(t *testing.T, want p2p.Msg) {
	t.Helper()
	got, err := h.lp.ReadMsg()
	if err != nil {
		t.Fatalf("ReadMsg: %v", err)
	}
	if got.Code != want.Code || int(got.Size) != len(want.Payload) || !bytes.Equal(got.Payload, want.Payload) {
		t.Fatalf("ReadMsg = code 0x%x size %d len %d, want code 0x%x len %d (or payload mismatch)",
			got.Code, got.Size, len(got.Payload), want.Code, len(want.Payload))
	}
}

func dataFrame(code uint64, size int64, seed byte) p2p.Msg {
	payload := make([]byte, size)
	for i := range payload {
		payload[i] = byte(i*31) ^ seed
	}
	if size == 0 {
		payload = nil
	}
	return p2p.Msg{Code: code, Payload: payload}
}

func TestLibp2pPeerReadByteCapAdmitsSingleMaxSizeFrame(t *testing.T) {
	t.Parallel()
	h := newBudgetPeerHarness(t)
	m := dataFrame(0x10, maxFrame, 0x5a)
	sent := h.send(m)

	h.waitBudget(t, maxFrame, false, 1)
	h.readExpect(t, m)
	h.assertBudget(t, 0, false, 0)
	if err := <-sent; err != nil {
		t.Fatalf("send: %v", err)
	}
}

// A frame that would push held bytes over the cap parks readLoop before its
// payload is read. It stays parked, with nothing further read or queued, until
// ReadMsg releases enough.
func TestLibp2pPeerReadByteCapStallsReadLoopUntilReadMsg(t *testing.T) {
	t.Parallel()
	h := newBudgetPeerHarness(t)
	a := dataFrame(0x10, maxFrame, 0xa1)
	b := dataFrame(0x11, maxFrame, 0xb2)
	c := dataFrame(0x12, 1, 0xc3)
	sent := h.send(a, b, c)

	// a admitted; b's header read and parked: 10 MiB + 10 MiB > 16 MiB.
	h.waitBudget(t, maxFrame, true, 1)
	time.Sleep(200 * time.Millisecond)
	h.assertBudget(t, maxFrame, true, 1)

	h.readExpect(t, a)
	// b is admitted, then c fits beside it: 10 MiB + 1 <= 16 MiB.
	h.waitBudget(t, maxFrame+1, false, 2)
	h.readExpect(t, b)
	h.assertBudget(t, 1, false, 1)
	h.readExpect(t, c)
	h.assertBudget(t, 0, false, 0)
	if err := <-sent; err != nil {
		t.Fatalf("send: %v", err)
	}
}

// Fill the budget to exactly the cap with a max-size frame, then check the
// boundary on both sides and that a max-size frame gets in as soon as it fits.
func TestLibp2pPeerReadByteCapExactBoundaryAndMaxFrameReadmission(t *testing.T) {
	t.Parallel()
	h := newBudgetPeerHarness(t)
	rest := int64(libp2pReadQueueByteCap) - maxFrame // 6 MiB
	x := dataFrame(0x10, rest, 0x01)
	m1 := dataFrame(0x11, maxFrame, 0x02)
	y := dataFrame(0x12, 1, 0x03)
	m2 := dataFrame(0x13, maxFrame, 0x04)
	sent := h.send(x, m1, y, m2)

	// x + m1 == cap exactly: admitted. y would make it cap+1: parked.
	h.waitBudget(t, libp2pReadQueueByteCap, true, 2)
	h.readExpect(t, x)
	// y admitted (10 MiB + 1); m2 parked (20 MiB + 1 > cap).
	h.waitBudget(t, maxFrame+1, true, 2)
	h.readExpect(t, m1)
	// 1 + 10 MiB fits: m2 admitted beside y.
	h.waitBudget(t, maxFrame+1, false, 2)
	h.readExpect(t, y)
	h.assertBudget(t, maxFrame, false, 1)
	h.readExpect(t, m2)
	h.assertBudget(t, 0, false, 0)
	if err := <-sent; err != nil {
		t.Fatalf("send: %v", err)
	}
}

// Every ReadMsg refunds exactly its payload size, including empty messages,
// and base-protocol frames (handled inline, never queued) refund everything
// they reserved.
func TestLibp2pPeerReadByteCapExactRefundMixedSizes(t *testing.T) {
	t.Parallel()
	h := newBudgetPeerHarness(t)
	sizes := []int64{0, 1, 7, 4096, 4097, 64 << 10, 64<<10 + 1, 1 << 20, 0, 3<<20 + 5}
	var frames, data []p2p.Msg
	var total int64
	// A large pong and a ping first: reserved, handled inline, refunded.
	frames = append(frames,
		p2p.Msg{Code: p2p.PongMsgCode, Payload: bytes.Repeat([]byte{0xc0}, 1<<20)},
		p2p.Msg{Code: p2p.PingMsgCode, Payload: p2p.EmptyListRLP},
	)
	for i, n := range sizes {
		m := dataFrame(p2p.BaseProtocolLength+uint64(i), n, byte(i))
		data = append(data, m)
		frames = append(frames, m)
		total += n
	}
	sent := h.send(frames...)

	h.waitBudget(t, total, false, len(data))
	for _, m := range data {
		before, _ := h.lp.readBudget.snapshot()
		h.readExpect(t, m)
		after, _ := h.lp.readBudget.snapshot()
		if before-after != int64(len(m.Payload)) {
			t.Fatalf("refund for %d-byte message = %d", len(m.Payload), before-after)
		}
	}
	h.assertBudget(t, 0, false, 0)
	if err := <-sent; err != nil {
		t.Fatalf("send: %v", err)
	}
}

// Every way a peer goes down must unblock a readLoop parked on the byte cap,
// let run return (so every peer goroutine has exited), and refund every byte
// still queued.
func TestLibp2pPeerTeardownUnblocksStalledReadLoopAndRefundsQueue(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name string
		tail []p2p.Msg // frames sent after the one that parks readLoop
		stop func(t *testing.T, h *budgetPeerHarness)
	}{
		{name: "disconnect", stop: func(_ *testing.T, h *budgetPeerHarness) {
			h.lp.Disconnect(p2p.DiscRequested)
		}},
		{name: "parent-cancel", stop: func(_ *testing.T, h *budgetPeerHarness) {
			h.cancel()
		}},
		{
			name: "remote-disc-frame-after-readmsg",
			tail: []p2p.Msg{{Code: p2p.DiscMsgCode, Payload: p2p.EncodeDiscReason(p2p.DiscQuitting)}},
			stop: func(t *testing.T, h *budgetPeerHarness) {
				// Freeing 4 MiB lets the parked 10 MiB frame in (4+10 <= 16),
				// then readLoop reads the Disc frame and ends the peer with
				// 14 MiB still queued for the drain to refund.
				if _, err := h.lp.ReadMsg(); err != nil {
					t.Fatalf("ReadMsg: %v", err)
				}
			},
		},
		{name: "remote-reset-then-readmsg", stop: func(t *testing.T, h *budgetPeerHarness) {
			// A parked readLoop cannot see the reset. Once ReadMsg frees the
			// cap it reads on, hits the reset, and disconnects.
			_ = h.remote.Reset()
			if _, err := h.lp.ReadMsg(); err != nil {
				t.Fatalf("ReadMsg: %v", err)
			}
		}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			h := newBudgetPeerHarness(t)
			// Two 4 MiB frames queue, then a max-size frame parks readLoop
			// (8 + 10 > 16 MiB).
			frames := append([]p2p.Msg{
				dataFrame(0x10, 4<<20, 0x11),
				dataFrame(0x11, 4<<20, 0x22),
				dataFrame(0x12, maxFrame, 0x33),
			}, tc.tail...)
			sent := h.send(frames...)
			h.waitBudget(t, 8<<20, true, 2)

			tc.stop(t, h)
			select {
			case <-h.done:
			case <-time.After(budgetWaitTimeout):
				t.Fatal("libp2pPeer.run did not return after teardown with a parked readLoop")
			}
			if n := h.lp.tg.Active(); n != 0 {
				t.Fatalf("%d peer goroutines still running after run returned", n)
			}
			h.assertBudget(t, 0, false, 0)
			if _, err := h.lp.ReadMsg(); !errors.Is(err, p2p.ErrServerStopped) {
				t.Fatalf("ReadMsg after teardown = %v, want ErrServerStopped", err)
			}
			_ = h.remote.Reset()
			select {
			case <-sent:
			case <-time.After(budgetWaitTimeout):
				t.Fatal("sender goroutine still blocked after teardown")
			}
		})
	}
}

// A ReadMsg blocked on an empty queue returns ErrServerStopped when the peer is
// torn down.
func TestLibp2pPeerReadMsgUnblocksOnDisconnect(t *testing.T) {
	t.Parallel()
	h := newBudgetPeerHarness(t)
	errCh := make(chan error, 1)
	go func() {
		_, err := h.lp.ReadMsg()
		errCh <- err
	}()
	time.Sleep(20 * time.Millisecond)
	h.lp.Disconnect(p2p.DiscRequested)
	select {
	case err := <-errCh:
		if !errors.Is(err, p2p.ErrServerStopped) {
			t.Fatalf("ReadMsg = %v, want ErrServerStopped", err)
		}
	case <-time.After(budgetWaitTimeout):
		t.Fatal("ReadMsg not unblocked by Disconnect")
	}
	select {
	case <-h.done:
	case <-time.After(budgetWaitTimeout):
		t.Fatal("run did not return")
	}
	h.assertBudget(t, 0, false, 0)
}
