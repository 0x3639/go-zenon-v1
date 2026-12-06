package protocol_test

import (
	"context"
	"encoding/binary"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

type gatedPeerRW struct {
	mu      sync.Mutex
	paused  bool
	unpause chan struct{}
	closed  chan struct{}
	frames  chan p2p.Msg
}

func newGatedPeerRW(buf int, startPaused bool) *gatedPeerRW {
	g := &gatedPeerRW{
		paused:  startPaused,
		unpause: make(chan struct{}),
		closed:  make(chan struct{}),
		frames:  make(chan p2p.Msg, buf),
	}
	if !startPaused {
		close(g.unpause)
	}
	return g
}

func (g *gatedPeerRW) resume() {
	g.mu.Lock()
	if g.paused {
		g.paused = false
		close(g.unpause)
	}
	g.mu.Unlock()
}

func (g *gatedPeerRW) close() {
	g.mu.Lock()
	select {
	case <-g.closed:
	default:
		close(g.closed)
	}
	g.mu.Unlock()
}

func (g *gatedPeerRW) ReadMsg() (p2p.Msg, error) {
	<-g.closed
	return p2p.Msg{}, p2p.DiscQuitting
}

func (g *gatedPeerRW) WriteMsg(m p2p.Msg) error {
	if m.Code == protocol.StatusMsg {
		select {
		case g.frames <- m:
			return nil
		case <-g.closed:
			return p2p.DiscQuitting
		}
	}
	g.mu.Lock()
	ch := g.unpause
	g.mu.Unlock()
	select {
	case <-ch:
	case <-g.closed:
		return p2p.DiscQuitting
	}
	select {
	case g.frames <- m:
		return nil
	case <-g.closed:
		return p2p.DiscQuitting
	}
}

type mockBurstPeer struct {
	id         p2p.NodeID
	discReason atomic.Int32
	discCalled atomic.Bool
	onClose    func()
}

func (p *mockBurstPeer) ID() p2p.NodeID     { return p.id }
func (p *mockBurstPeer) Name() string       { return "burst-peer" }
func (p *mockBurstPeer) RemoteAddr() string { return "127.0.0.1:35995" }
func (p *mockBurstPeer) Inbound() bool      { return false }
func (p *mockBurstPeer) Disconnect(r p2p.DiscReason) {
	if p.discCalled.CompareAndSwap(false, true) {
		p.discReason.Store(int32(r))
		if p.onClose != nil {
			p.onClose()
		}
	}
}

type statusThenBlockRW struct {
	statusSent bool
	statusMsg  p2p.Msg
	gated      *gatedPeerRW
}

func (rw *statusThenBlockRW) ReadMsg() (p2p.Msg, error) {
	if !rw.statusSent {
		rw.statusSent = true
		return rw.statusMsg, nil
	}
	return rw.gated.ReadMsg()
}

func (rw *statusThenBlockRW) WriteMsg(m p2p.Msg) error {
	return rw.gated.WriteMsg(m)
}

func makeDummyTxBlock(i int) *nom.AccountBlock {
	var addr, to types.Address
	addr[0] = 0x11
	binary.BigEndian.PutUint32(addr[16:20], uint32(i+1))
	to[0] = 0x22
	blk := &nom.AccountBlock{
		Version:         1,
		ChainIdentifier: 1,
		BlockType:       nom.BlockTypeUserSend,
		Height:          1,
		Address:         addr,
		ToAddress:       to,
		Amount:          common.FromUint64(1),
		TokenStandard:   types.ZnnTokenStandard,
		FusedPlasma:     21_000,
	}
	blk.Hash = blk.ComputeHash()
	return blk
}

// TestTxBroadcastCoalescingPreventsQueueOverflowOn2000TxBurst verifies that:
//  1. Without coalescing (TxBroadcastFlushWindow < 0), 1,500 individual
//     BroadcastTxs calls against a paused peer overflow BroadcastQueueMaxMsgs
//     (1,024) and disconnect the peer with DiscUselessPeer.
//  2. With default outbound TxMsg coalescing enabled (25ms window / 64-block
//     batching), 2,000 individual BroadcastTxs calls against a paused peer
//     coalesce into ~32 frames (well under 1,024), never disconnect the peer,
//     and deliver all 2,000 blocks cleanly once the peer resumes.
func TestTxBroadcastCoalescingPreventsQueueOverflowOn2000TxBurst(t *testing.T) {
	runCase := func(t *testing.T, flushWindow time.Duration, burstCount int, expectDisconnect bool) (frames int, blocks int) {
		t.Helper()
		env := newProtoTestEnv(t, nil)
		defer env.close()

		pm, err := protocol.NewProtocolManager(protocol.ManagerConfig{
			MomentumPool:                           env.mp,
			NomStore:                               env.nomStore,
			AccountPool:                            env.ap,
			Supervisor:                             env.sup,
			MomentumVM:                             env.mvm,
			Params:                                 env.params,
			Clock:                                  env.clock,
			TxBroadcastFlushWindow:                 flushWindow,
			InsecureSkipSealVerificationForTesting: true,
		})
		if err != nil {
			t.Fatalf("NewProtocolManager: %v", err)
		}
		if err := pm.Start(context.Background()); err != nil {
			t.Fatalf("pm.Start: %v", err)
		}
		defer pm.Stop()

		gated := newGatedPeerRW(4096, true)
		var pid p2p.NodeID
		pid[0] = 0xbb
		peer := &mockBurstPeer{id: pid, onClose: gated.close}
		statusPayload := protocol.EncodeStatusMsg(protocol.StatusData{
			ProtocolVersion: uint32(protocol.ProtocolVersion),
			NetworkID:       uint32(env.params.ChainIdentifier()),
			TD:              1,
			CurrentBlock:    env.genesis.Hash,
			GenesisBlock:    env.genesis.Hash,
		})
		rw := &statusThenBlockRW{
			statusMsg: p2p.Msg{Code: protocol.StatusMsg, Size: uint32(len(statusPayload)), Payload: statusPayload},
			gated:     gated,
		}

		doneCh := make(chan error, 1)
		go func() {
			doneCh <- pm.HandlePeer(peer, rw)
		}()

		deadline := time.Now().Add(3 * time.Second)
		for pm.PeerCount() == 0 && time.Now().Before(deadline) {
			time.Sleep(5 * time.Millisecond)
		}
		if pm.PeerCount() != 1 {
			t.Fatalf("peer did not register")
		}
		// Drain initial StatusMsg written by local node.
		select {
		case msg := <-gated.frames:
			if msg.Code != protocol.StatusMsg {
				t.Fatalf("first outbound msg code = %#x, want StatusMsg", msg.Code)
			}
		case <-time.After(2 * time.Second):
			t.Fatal("timed out waiting for outbound StatusMsg")
		}

		// Fire burstCount individual 1-block BroadcastTxs calls (simulating 1-by-1 RPC admissions).
		sentHashes := make(map[types.Hash]struct{}, burstCount)
		for i := 0; i < burstCount; i++ {
			blk := makeDummyTxBlock(i)
			sentHashes[blk.Hash] = struct{}{}
			pm.BroadcastTxs([]*nom.AccountBlock{blk})
		}

		// Wait past the coalescing flush window so all batches are enqueued into peer.queue while peer is still paused.
		time.Sleep(80 * time.Millisecond)

		if expectDisconnect {
			if !peer.discCalled.Load() {
				t.Fatalf("expected unbatched %d-tx burst to overflow BroadcastQueueMaxMsgs (%d) and disconnect peer", burstCount, protocol.BroadcastQueueMaxMsgs)
			}
			if got := p2p.DiscReason(peer.discReason.Load()); got != p2p.DiscUselessPeer {
				t.Fatalf("disconnect reason = %v, want DiscUselessPeer", got)
			}
			gated.close()
			<-doneCh
			return 0, 0
		}

		if peer.discCalled.Load() {
			t.Fatalf("coalesced %d-tx burst unexpectedly disconnected peer: reason=%v", burstCount, p2p.DiscReason(peer.discReason.Load()))
		}

		// Resume peer reads and verify every single block arrives in far fewer frames than burstCount.
		gated.resume()
		recvHashes := make(map[types.Hash]struct{}, burstCount)
		readDeadline := time.After(5 * time.Second)
		for len(recvHashes) < burstCount {
			select {
			case msg := <-gated.frames:
				if msg.Code != protocol.TxMsg {
					continue
				}
				frames++
				dec, err := protocol.DecodeTxMsg(msg.Payload)
				if err != nil {
					t.Fatalf("DecodeTxMsg: %v", err)
				}
				for _, b := range dec {
					recvHashes[b.Hash] = struct{}{}
				}
			case <-readDeadline:
				t.Fatalf("timed out receiving coalesced blocks: got %d/%d in %d frames", len(recvHashes), burstCount, frames)
			}
		}

		if len(recvHashes) != len(sentHashes) {
			t.Fatalf("received %d unique hashes, want %d", len(recvHashes), len(sentHashes))
		}
		if frames >= protocol.BroadcastQueueMaxMsgs/4 {
			t.Fatalf("expected strong coalescing (< %d frames), got %d frames for %d blocks",
				protocol.BroadcastQueueMaxMsgs/4, frames, burstCount)
		}

		gated.close()
		<-doneCh
		return frames, len(recvHashes)
	}

	t.Run("unbatched_1500_tx_burst_overflows", func(t *testing.T) {
		runCase(t, -1, 1500, true)
	})
	t.Run("coalesced_2000_tx_burst_succeeds", func(t *testing.T) {
		frames, blocks := runCase(t, protocol.DefaultTxBroadcastFlushWindow, 2000, false)
		t.Logf("Coalesced 2,000 individual BroadcastTxs calls into %d TxMsg frames (avg %.1f blocks/frame, 0 disconnects)",
			frames, float64(blocks)/float64(frames))
	})
}

func TestTxBroadcastCoalescingSingleTxPromptFlushAndDedup(t *testing.T) {
	env := newProtoTestEnv(t, nil)
	defer env.close()

	pm, err := protocol.NewProtocolManager(protocol.ManagerConfig{
		MomentumPool:                           env.mp,
		NomStore:                               env.nomStore,
		AccountPool:                            env.ap,
		Supervisor:                             env.sup,
		MomentumVM:                             env.mvm,
		Params:                                 env.params,
		Clock:                                  env.clock,
		TxBroadcastFlushWindow:                 20 * time.Millisecond,
		InsecureSkipSealVerificationForTesting: true,
	})
	if err != nil {
		t.Fatalf("NewProtocolManager: %v", err)
	}
	if err := pm.Start(context.Background()); err != nil {
		t.Fatalf("pm.Start: %v", err)
	}
	defer pm.Stop()

	gated := newGatedPeerRW(64, false)
	var pid p2p.NodeID
	pid[0] = 0xbc
	peer := &mockBurstPeer{id: pid, onClose: gated.close}
	statusPayload := protocol.EncodeStatusMsg(protocol.StatusData{
		ProtocolVersion: uint32(protocol.ProtocolVersion),
		NetworkID:       uint32(env.params.ChainIdentifier()),
		TD:              1,
		CurrentBlock:    env.genesis.Hash,
		GenesisBlock:    env.genesis.Hash,
	})
	rw := &statusThenBlockRW{
		statusMsg: p2p.Msg{Code: protocol.StatusMsg, Size: uint32(len(statusPayload)), Payload: statusPayload},
		gated:     gated,
	}

	doneCh := make(chan error, 1)
	go func() { doneCh <- pm.HandlePeer(peer, rw) }()
	deadline := time.Now().Add(3 * time.Second)
	for pm.PeerCount() == 0 && time.Now().Before(deadline) {
		time.Sleep(5 * time.Millisecond)
	}
	<-gated.frames // drain StatusMsg

	// Broadcast the same block twice inside the flush window; peer should receive exactly 1 copy promptly.
	blk := makeDummyTxBlock(42)
	t0 := time.Now()
	pm.BroadcastTxs([]*nom.AccountBlock{blk})
	pm.BroadcastTxs([]*nom.AccountBlock{blk})

	select {
	case msg := <-gated.frames:
		elapsed := time.Since(t0)
		if msg.Code != protocol.TxMsg {
			t.Fatalf("got msg code %#x, want TxMsg", msg.Code)
		}
		dec, err := protocol.DecodeTxMsg(msg.Payload)
		if err != nil {
			t.Fatalf("DecodeTxMsg: %v", err)
		}
		if len(dec) != 1 || dec[0].Hash != blk.Hash {
			t.Fatalf("got %d blocks, want 1 deduplicated block", len(dec))
		}
		if elapsed > 250*time.Millisecond {
			t.Fatalf("single-tx coalesced flush took %s, expected prompt flush (~20ms)", elapsed)
		}
	case <-time.After(1 * time.Second):
		t.Fatal("timed out waiting for single-tx coalesced flush")
	}

	gated.close()
	<-doneCh
}
