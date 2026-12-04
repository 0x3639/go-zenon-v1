package legacy

import (
	"bytes"
	"context"
	"errors"
	"math/rand/v2"
	"net"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/p2p"
)

// LUP-171: bound the bytes buffered from each legacy peer.

const budgetTestCode = p2p.BaseProtocolLength // first subprotocol message code

func expectAcquireBlocked(t *testing.T, got <-chan error, d time.Duration) {
	t.Helper()
	select {
	case err := <-got:
		t.Fatalf("acquire returned %v, want it to block", err)
	case <-time.After(d):
	}
}

func expectAcquireResult(t *testing.T, got <-chan error, want error) {
	t.Helper()
	select {
	case err := <-got:
		if !errors.Is(err, want) {
			t.Fatalf("acquire returned %v, want %v", err, want)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("acquire did not return")
	}
}

func expectInUse(t *testing.T, b *readByteBudget, want uint64) {
	t.Helper()
	if got := b.inUse(); got != want {
		t.Fatalf("budget inUse = %d, want %d", got, want)
	}
}

func TestReadByteBudgetAcquireReleaseSemantics(t *testing.T) {
	t.Parallel()
	ctx := context.Background()
	b := newReadByteBudget(100)

	asyncAcquire := func(ctx context.Context, n uint64) <-chan error {
		ch := make(chan error, 1)
		go func() { ch <- b.acquire(ctx, n) }()
		return ch
	}

	// Fill exactly to the limit.
	if err := b.acquire(ctx, 60); err != nil {
		t.Fatal(err)
	}
	if err := b.acquire(ctx, 40); err != nil {
		t.Fatal(err)
	}
	expectInUse(t, b, 100)

	// Over the limit blocks until enough bytes are released.
	got := asyncAcquire(ctx, 30)
	expectAcquireBlocked(t, got, 50*time.Millisecond)
	b.release(10)
	expectAcquireBlocked(t, got, 50*time.Millisecond)
	b.release(20)
	expectAcquireResult(t, got, nil)
	expectInUse(t, b, 100)
	b.release(100)
	expectInUse(t, b, 0)

	// A request larger than the limit is admitted only when nothing is held,
	// and blocks everyone else until it is released.
	if err := b.acquire(ctx, 150); err != nil {
		t.Fatal(err)
	}
	got = asyncAcquire(ctx, 1)
	expectAcquireBlocked(t, got, 50*time.Millisecond)
	b.release(150)
	expectAcquireResult(t, got, nil)
	expectInUse(t, b, 1)
	b.release(1)
	if err := b.acquire(ctx, 150); err != nil {
		t.Fatal(err)
	}
	b.release(150)

	// A blocked acquire returns ctx.Err() on cancellation and admits nothing.
	if err := b.acquire(ctx, 100); err != nil {
		t.Fatal(err)
	}
	cctx, ccancel := context.WithCancel(ctx)
	got = asyncAcquire(cctx, 1)
	expectAcquireBlocked(t, got, 50*time.Millisecond)
	ccancel()
	expectAcquireResult(t, got, context.Canceled)
	expectInUse(t, b, 100)

	// An already-cancelled ctx is refused even when the bytes would fit.
	b.release(100)
	if err := b.acquire(cctx, 1); !errors.Is(err, context.Canceled) {
		t.Fatalf("acquire on cancelled ctx = %v, want context.Canceled", err)
	}
	expectInUse(t, b, 0)

	// One release wakes every waiter that now fits.
	if err := b.acquire(ctx, 100); err != nil {
		t.Fatal(err)
	}
	w1 := asyncAcquire(ctx, 40)
	w2 := asyncAcquire(ctx, 40)
	expectAcquireBlocked(t, w1, 50*time.Millisecond)
	expectAcquireBlocked(t, w2, 50*time.Millisecond)
	b.release(100)
	expectAcquireResult(t, w1, nil)
	expectAcquireResult(t, w2, nil)
	expectInUse(t, b, 80)

	// release(0) is a no-op; an over-release clamps to zero instead of wrapping.
	b.release(0)
	expectInUse(t, b, 80)
	b.release(1000)
	expectInUse(t, b, 0)

	if peak := b.peakUse(); peak != 150 {
		t.Fatalf("peakUse = %d, want 150", peak)
	}
}

// budgetTestPeer is a running legacyPeer whose remote end is a raw RLPxConn
// over net.Pipe. net.Pipe is unbuffered, so a remote write completes only once
// readLoop has read the whole frame: a blocked write is socket backpressure.
type budgetTestPeer struct {
	peer   *legacyPeer
	remote *RLPxConn
	cancel context.CancelFunc
	done   chan struct{}
}

func startBudgetTestPeer(t *testing.T, protocols []p2p.Protocol) *budgetTestPeer {
	t.Helper()
	ctx, cancel := context.WithCancel(context.Background())
	clientKey := mustKey(t)
	serverKey := mustKey(t)

	cConn, sConn := net.Pipe()
	var (
		srvRC  *RLPxConn
		srvErr error
	)
	hsDone := make(chan struct{})
	go func() {
		defer close(hsDone)
		srvRC, srvErr = DoEncHandshakeServer(sConn, serverKey)
	}()
	cliRC, cliErr := DoEncHandshakeClient(cConn, clientKey, serverKey.NodeID())
	<-hsDone
	if cliErr != nil || srvErr != nil || srvRC == nil {
		cancel()
		_ = cConn.Close()
		_ = sConn.Close()
		t.Fatalf("handshake failed: cli=%v srv=%v", cliErr, srvErr)
	}
	cliRC.SetHandshakeComplete()
	srvRC.SetHandshakeComplete()

	// Absorb whatever the peer writes (ping, pong, disc) so its writeLoop never stalls.
	drained := make(chan struct{})
	go func() {
		defer close(drained)
		for {
			if _, err := srvRC.ReadMsg(); err != nil {
				return
			}
		}
	}()

	hs := p2p.ProtoHandshake{
		Version: p2p.BaseProtocolVersion,
		Name:    "budget-remote",
		ID:      serverKey.NodeID(),
	}
	peer := newLegacyPeer(ctx, cliRC, hs, "pipe", false, protocols)
	done := make(chan struct{})
	go func() {
		defer close(done)
		peer.run()
	}()

	tp := &budgetTestPeer{peer: peer, remote: srvRC, cancel: cancel, done: done}
	t.Cleanup(func() {
		peer.Disconnect(p2p.DiscQuitting)
		cancel()
		select {
		case <-done:
		case <-time.After(5 * time.Second):
			t.Error("legacyPeer.run did not exit")
		}
		_ = cConn.Close()
		_ = sConn.Close()
		select {
		case <-drained:
		case <-time.After(5 * time.Second):
			t.Error("remote drain goroutine did not exit")
		}
	})
	return tp
}

// waitRunDone waits for peer.run to return and checks that nothing leaked:
// every peer goroutine has exited, the queue is empty and every byte is refunded.
func (tp *budgetTestPeer) waitRunDone(t *testing.T) {
	t.Helper()
	select {
	case <-tp.done:
	case <-time.After(2 * time.Second):
		t.Fatal("legacyPeer.run did not exit within 2s")
	}
	if n := tp.peer.tg.Active(); n != 0 {
		t.Fatalf("%d peer goroutines still running after run returned", n)
	}
	if n := len(tp.peer.readCh); n != 0 {
		t.Fatalf("readCh holds %d messages after run returned, want 0", n)
	}
	expectInUse(t, tp.peer.readBudget, 0)
	if _, err := tp.peer.ReadMsg(); !errors.Is(err, p2p.ErrServerStopped) {
		t.Fatalf("ReadMsg after close = %v, want ErrServerStopped", err)
	}
}

func budgetPayload(i, size int) []byte {
	b := make([]byte, size)
	seed := []byte{byte(i), byte(i >> 8), 0xa5, byte(size), byte(size >> 8), byte(size >> 16), 0x5a}
	n := copy(b, seed)
	for n < len(b) {
		n += copy(b[n:], b[:n])
	}
	return b
}

func budgetMsgs(sizes []int) []p2p.Msg {
	msgs := make([]p2p.Msg, len(sizes))
	for i, size := range sizes {
		msgs[i] = p2p.Msg{Code: budgetTestCode + uint64(i%4), Payload: budgetPayload(i, size)}
	}
	return msgs
}

// sendFrames writes msgs from the remote end in order. sent receives i once
// message i has been fully read by the peer; result receives the final error.
func sendFrames(remote *RLPxConn, msgs []p2p.Msg) (sent <-chan int, result <-chan error) {
	sentCh := make(chan int, len(msgs))
	resCh := make(chan error, 1)
	go func() {
		for i, msg := range msgs {
			if err := remote.WriteMsg(msg); err != nil {
				resCh <- err
				return
			}
			sentCh <- i
		}
		resCh <- nil
	}()
	return sentCh, resCh
}

func expectSent(t *testing.T, sent <-chan int, want int) {
	t.Helper()
	select {
	case got := <-sent:
		if got != want {
			t.Fatalf("remote finished writing frame %d, want %d", got, want)
		}
	case <-time.After(5 * time.Second):
		t.Fatalf("remote write of frame %d did not complete", want)
	}
}

func expectWriteBlocked(t *testing.T, sent <-chan int, d time.Duration) {
	t.Helper()
	select {
	case got := <-sent:
		t.Fatalf("remote write of frame %d completed, want it blocked by backpressure", got)
	case <-time.After(d):
	}
}

func expectSendResult(t *testing.T, result <-chan error, wantErr bool) {
	t.Helper()
	select {
	case err := <-result:
		if (err != nil) != wantErr {
			t.Fatalf("remote sender returned %v, wantErr=%v", err, wantErr)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("remote sender did not finish")
	}
}

func waitForCond(t *testing.T, what string, cond func() bool) {
	t.Helper()
	deadline := time.Now().Add(5 * time.Second)
	for !cond() {
		if time.Now().After(deadline) {
			t.Fatalf("timed out waiting for %s", what)
		}
		time.Sleep(2 * time.Millisecond)
	}
}

func checkBudgetMsg(t *testing.T, msg p2p.Msg, want p2p.Msg) {
	t.Helper()
	if msg.Code != want.Code || int(msg.Size) != len(want.Payload) || !bytes.Equal(msg.Payload, want.Payload) {
		t.Fatalf("got msg code=%#x size=%d len=%d, want code=%#x len=%d (payload match=%v)",
			msg.Code, msg.Size, len(msg.Payload), want.Code, len(want.Payload), bytes.Equal(msg.Payload, want.Payload))
	}
}

func readBudgetMsg(t *testing.T, p *legacyPeer, want p2p.Msg) {
	t.Helper()
	msg, err := p.ReadMsg()
	if err != nil {
		t.Fatalf("ReadMsg: %v", err)
	}
	checkBudgetMsg(t, msg, want)
}

// queuedBeforeStall returns how many size-byte messages readLoop queues before
// the next worst-case frame reservation no longer fits in the budget.
func queuedBeforeStall(size int) int {
	n := 0
	for used := uint64(0); used+legacyReadReservation <= peerReadQueueBytes; used += uint64(size) {
		n++
	}
	return n
}

func TestLegacyPeerReadBudgetConstants(t *testing.T) {
	t.Parallel()
	if legacyReadReservation < uint64(p2p.MaxMsgSize) {
		t.Fatalf("legacyReadReservation %d < MaxMsgSize %d", legacyReadReservation, p2p.MaxMsgSize)
	}
	// A single max-size message must always fit in an empty budget.
	if peerReadQueueBytes < legacyReadReservation {
		t.Fatalf("peerReadQueueBytes %d < legacyReadReservation %d", peerReadQueueBytes, legacyReadReservation)
	}
	// Far below the old count-only bound of 64 x 10 MiB = 640 MiB.
	if peerReadQueueBytes > 32<<20 {
		t.Fatalf("peerReadQueueBytes %d exceeds 32 MiB", peerReadQueueBytes)
	}
}

func TestLegacyPeerReadBudgetBackpressureStallsReadLoop(t *testing.T) {
	t.Parallel()
	tp := startBudgetTestPeer(t, nil)
	p := tp.peer

	const size = 4 << 20
	queued := queuedBeforeStall(size)
	if queued < 1 || queued >= peerReadQueueSize {
		t.Fatalf("test needs the byte cap to bind before the count cap: queued=%d", queued)
	}
	sizes := make([]int, queued+2)
	for i := range sizes {
		sizes[i] = size
	}
	msgs := budgetMsgs(sizes)
	sent, result := sendFrames(tp.remote, msgs)

	// readLoop reads and queues frames until the next reservation would exceed the cap...
	for i := 0; i < queued; i++ {
		expectSent(t, sent, i)
	}
	waitForCond(t, "queue to fill to the byte cap", func() bool {
		return len(p.readCh) == queued && p.readBudget.inUse() == uint64(queued*size)
	})
	// ...then stops reading the socket, so the remote's next write stays blocked.
	expectWriteBlocked(t, sent, 300*time.Millisecond)
	if n := len(p.readCh); n != queued {
		t.Fatalf("readCh holds %d messages while stalled, want %d", n, queued)
	}
	expectInUse(t, p.readBudget, uint64(queued*size))

	// Consuming one message refunds its bytes, so readLoop reads exactly one more frame.
	readBudgetMsg(t, p, msgs[0])
	expectSent(t, sent, queued)
	waitForCond(t, "readLoop to queue one more frame", func() bool {
		return len(p.readCh) == queued && p.readBudget.inUse() == uint64(queued*size)
	})
	expectWriteBlocked(t, sent, 100*time.Millisecond)

	for i := 1; i < len(msgs); i++ {
		readBudgetMsg(t, p, msgs[i])
	}
	expectSendResult(t, result, false)

	// Idle: readLoop is parked in a socket read holding one worst-case reservation.
	waitForCond(t, "idle readLoop reservation", func() bool {
		return len(p.readCh) == 0 && p.readBudget.inUse() == legacyReadReservation
	})
	if peak := p.readBudget.peakUse(); peak > peerReadQueueBytes {
		t.Fatalf("peak buffered bytes %d exceed cap %d", peak, peerReadQueueBytes)
	}
}

func TestLegacyPeerReadBudgetExactRefundOnReadMsg(t *testing.T) {
	t.Parallel()
	tp := startBudgetTestPeer(t, nil)
	p := tp.peer

	// Mixed sizes, including an empty message and one past the 64 KiB read buffer.
	sizes := []int{1<<20 + 7, 123, 0, InitialPayloadBuffer + 1, 1, 0}
	var total uint64
	for _, s := range sizes {
		total += uint64(s)
	}
	if total+legacyReadReservation > peerReadQueueBytes {
		t.Fatalf("test messages must fit without stalling: %d", total)
	}
	msgs := budgetMsgs(sizes)
	_, result := sendFrames(tp.remote, msgs)
	expectSendResult(t, result, false)

	// All queued, and readLoop parked in the next socket read with its reservation.
	waitForCond(t, "all messages queued", func() bool {
		return len(p.readCh) == len(msgs) && p.readBudget.inUse() == total+legacyReadReservation
	})
	for i, want := range msgs {
		before := p.readBudget.inUse()
		readBudgetMsg(t, p, want)
		after := p.readBudget.inUse()
		if before-after != uint64(len(want.Payload)) {
			t.Fatalf("ReadMsg #%d refunded %d bytes, want exactly %d", i, before-after, len(want.Payload))
		}
	}
	expectInUse(t, p.readBudget, legacyReadReservation)

	// Closing the peer refunds the idle read reservation too.
	p.Disconnect(p2p.DiscQuitting)
	tp.waitRunDone(t)
	if peak := p.readBudget.peakUse(); peak != total+legacyReadReservation {
		t.Fatalf("peak buffered bytes = %d, want %d", peak, total+legacyReadReservation)
	}
}

func TestLegacyPeerReadBudgetAdmitsMaxSizeMessages(t *testing.T) {
	t.Parallel()
	tp := startBudgetTestPeer(t, nil)
	p := tp.peer

	maxSize := int(p2p.MaxMsgSize)
	if uint64(2*maxSize) != peerReadQueueBytes {
		t.Fatalf("test assumes the cap holds exactly two max-size messages")
	}
	msgs := budgetMsgs([]int{maxSize, maxSize, 1})
	sent, result := sendFrames(tp.remote, msgs)

	// A max-size message is admitted into the empty queue, and a second one
	// still fits while the first waits: the budget is then exactly full.
	expectSent(t, sent, 0)
	expectSent(t, sent, 1)
	waitForCond(t, "two max-size messages queued", func() bool {
		return len(p.readCh) == 2 && p.readBudget.inUse() == peerReadQueueBytes
	})
	// Even a 1-byte frame waits for room for a worst-case frame.
	expectWriteBlocked(t, sent, 300*time.Millisecond)

	readBudgetMsg(t, p, msgs[0])
	expectSent(t, sent, 2)
	readBudgetMsg(t, p, msgs[1])
	readBudgetMsg(t, p, msgs[2])
	expectSendResult(t, result, false)

	waitForCond(t, "idle readLoop reservation", func() bool {
		return len(p.readCh) == 0 && p.readBudget.inUse() == legacyReadReservation
	})
	if peak := p.readBudget.peakUse(); peak != peerReadQueueBytes {
		t.Fatalf("peak buffered bytes = %d, want exactly the cap %d", peak, peerReadQueueBytes)
	}
}

func TestLegacyPeerReadBudgetCloseUnblocksStalledReadLoop(t *testing.T) {
	t.Parallel()
	cases := []struct {
		name string
		stop func(tp *budgetTestPeer)
	}{
		{"Disconnect", func(tp *budgetTestPeer) { tp.peer.Disconnect(p2p.DiscQuitting) }},
		{"ParentContextCancel", func(tp *budgetTestPeer) { tp.cancel() }},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			tp := startBudgetTestPeer(t, nil)
			p := tp.peer

			const size = 4 << 20
			queued := queuedBeforeStall(size)
			sizes := make([]int, queued+1)
			for i := range sizes {
				sizes[i] = size
			}
			sent, result := sendFrames(tp.remote, budgetMsgs(sizes))
			for i := 0; i < queued; i++ {
				expectSent(t, sent, i)
			}
			waitForCond(t, "readLoop stalled on the byte cap", func() bool {
				return len(p.readCh) == queued && p.readBudget.inUse() == uint64(queued*size)
			})
			expectWriteBlocked(t, sent, 100*time.Millisecond)

			start := time.Now()
			tc.stop(tp)
			tp.waitRunDone(t)
			if elapsed := time.Since(start); elapsed > time.Second {
				t.Fatalf("closing a stalled peer took %v, want < 1s", elapsed)
			}
			// The remote's write that was blocked by backpressure fails once the pipe closes.
			expectSendResult(t, result, true)
		})
	}
}

func TestLegacyPeerReadMsgUnblocksOnDisconnect(t *testing.T) {
	t.Parallel()
	tp := startBudgetTestPeer(t, nil)
	p := tp.peer

	got := make(chan error, 1)
	go func() {
		_, err := p.ReadMsg()
		got <- err
	}()
	// readLoop holds its reservation while it waits on the idle socket.
	waitForCond(t, "idle readLoop reservation", func() bool {
		return p.readBudget.inUse() == legacyReadReservation
	})
	select {
	case err := <-got:
		t.Fatalf("ReadMsg on an empty queue returned %v", err)
	case <-time.After(50 * time.Millisecond):
	}

	p.Disconnect(p2p.DiscQuitting)
	select {
	case err := <-got:
		if !errors.Is(err, p2p.ErrServerStopped) {
			t.Fatalf("blocked ReadMsg returned %v, want ErrServerStopped", err)
		}
	case <-time.After(2 * time.Second):
		t.Fatal("blocked ReadMsg did not return after Disconnect")
	}
	tp.waitRunDone(t)
}

func TestLegacyPeerReadBudgetSlowProtocolConsumer(t *testing.T) {
	t.Parallel()
	rng := rand.New(rand.NewPCG(171, 36))
	sizes := make([]int, 48)
	for i := range sizes {
		switch {
		case i%12 == 5:
			sizes[i] = 3 << 20
		case i%9 == 0:
			sizes[i] = 0
		default:
			sizes[i] = rng.IntN(512 << 10)
		}
	}
	msgs := budgetMsgs(sizes)

	release := make(chan struct{})
	consumed := make(chan error, 1)
	proto := p2p.Protocol{
		Name:    "budget",
		Version: 1,
		Length:  4,
		Run: func(peer p2p.Peer, rw p2p.MsgReadWriter) error {
			budget := peer.(*legacyPeer).readBudget
			<-release // stall until the queue has filled to the byte cap
			for i, want := range msgs {
				msg, err := rw.ReadMsg()
				if err != nil {
					consumed <- err
					return err
				}
				if msg.Code != want.Code || !bytes.Equal(msg.Payload, want.Payload) {
					err := errors.New("message mismatch")
					consumed <- err
					return err
				}
				if used := budget.inUse(); used > peerReadQueueBytes {
					err := errors.New("buffered bytes exceed cap")
					consumed <- err
					return err
				}
				if i%8 == 0 {
					time.Sleep(time.Millisecond)
				}
			}
			consumed <- nil
			return nil // clean return disconnects the peer
		},
	}
	tp := startBudgetTestPeer(t, []p2p.Protocol{proto})
	p := tp.peer

	sent, result := sendFrames(tp.remote, msgs)
	var queuedBytes uint64
	n := 0
	for ; n < len(msgs); n++ {
		next := uint64(len(msgs[n].Payload))
		if queuedBytes+legacyReadReservation > peerReadQueueBytes {
			break
		}
		queuedBytes += next
	}
	if n == len(msgs) {
		t.Fatal("test needs the byte cap to bind while the consumer stalls")
	}
	for i := 0; i < n; i++ {
		expectSent(t, sent, i)
	}
	waitForCond(t, "queue to fill while the protocol stalls", func() bool {
		return len(p.readCh) == n && p.readBudget.inUse() == queuedBytes
	})
	expectWriteBlocked(t, sent, 100*time.Millisecond)
	close(release)

	select {
	case err := <-consumed:
		if err != nil {
			t.Fatalf("protocol consumer: %v", err)
		}
	case <-time.After(10 * time.Second):
		t.Fatal("protocol consumer did not finish")
	}
	expectSendResult(t, result, false)
	// The protocol returned nil, which disconnects the peer.
	tp.waitRunDone(t)
	if peak := p.readBudget.peakUse(); peak > peerReadQueueBytes {
		t.Fatalf("peak buffered bytes %d exceed cap %d", peak, peerReadQueueBytes)
	}
}
