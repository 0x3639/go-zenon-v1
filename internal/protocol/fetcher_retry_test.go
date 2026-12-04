package protocol_test

import (
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// LUP-186 (#49): several peers announcing one hash are all remembered (within
// bounds), and a request that times out or whose peer disconnects is retried
// against the next announcer instead of dropping the hash.

type fetchCall struct {
	peer   p2p.NodeID
	hashes []types.Hash
}

// peerLabel and hashLabel name the IDs built by makeNodeID and makeHash, whose
// ShortHex prefixes are all identical.
func peerLabel(id p2p.NodeID) string {
	return fmt.Sprintf("node#%d", binary.BigEndian.Uint64(id[56:64]))
}

func peerLabels(ids []p2p.NodeID) string {
	out := make([]string, len(ids))
	for i, id := range ids {
		out[i] = peerLabel(id)
	}
	return "[" + strings.Join(out, " ") + "]"
}

func hashLabel(h types.Hash) string {
	return fmt.Sprintf("hash#%d", binary.BigEndian.Uint64(h[24:32]))
}

func (c fetchCall) String() string {
	hs := make([]string, len(c.hashes))
	for i, h := range c.hashes {
		hs[i] = hashLabel(h)
	}
	return peerLabel(c.peer) + "<-[" + strings.Join(hs, " ") + "]"
}

// fetchRecorder stands in for FetcherConfig.RequestBlocks.
type fetchRecorder struct {
	mu    sync.Mutex
	calls []fetchCall
	fail  map[p2p.NodeID]bool
}

func (r *fetchRecorder) request(peer p2p.NodeID, hashes []types.Hash) error {
	r.mu.Lock()
	defer r.mu.Unlock()
	r.calls = append(r.calls, fetchCall{peer: peer, hashes: slices.Clone(hashes)})
	if r.fail[peer] {
		return errors.New("protocol: peer not found")
	}
	return nil
}

func (r *fetchRecorder) failFor(peer p2p.NodeID) {
	r.mu.Lock()
	defer r.mu.Unlock()
	if r.fail == nil {
		r.fail = make(map[p2p.NodeID]bool)
	}
	r.fail[peer] = true
}

// take returns and clears the calls recorded so far.
func (r *fetchRecorder) take() []fetchCall {
	r.mu.Lock()
	defer r.mu.Unlock()
	out := r.calls
	r.calls = nil
	return out
}

func expectFetchCalls(t *testing.T, rec *fetchRecorder, want ...fetchCall) {
	t.Helper()
	got := rec.take()
	if len(got) != len(want) {
		t.Fatalf("RequestBlocks calls = %d (%v), want %d (%v)", len(got), got, len(want), want)
	}
	for i := range want {
		if got[i].peer != want[i].peer || !slices.Equal(got[i].hashes, want[i].hashes) {
			t.Fatalf("RequestBlocks call %d = %v, want %v", i, got[i], want[i])
		}
	}
}

func expectAnnouncers(t *testing.T, f *protocol.Fetcher, h types.Hash, wantCur p2p.NodeID, wantAlts ...p2p.NodeID) {
	t.Helper()
	cur, alts, ok := f.AnnouncersForTest(h)
	if !ok {
		t.Fatalf("%s not tracked, want in flight to %s", hashLabel(h), peerLabel(wantCur))
	}
	if cur != wantCur || !slices.Equal(alts, wantAlts) {
		t.Fatalf("announcers of %s = (%s, alternates %s), want (%s, alternates %s)",
			hashLabel(h), peerLabel(cur), peerLabels(alts), peerLabel(wantCur), peerLabels(wantAlts))
	}
}

func expectAnnounceState(t *testing.T, f *protocol.Fetcher, wantTracked int, wantPerPeer map[p2p.NodeID]int) {
	t.Helper()
	tracked, perPeer := f.AnnounceStateForTest()
	if tracked != wantTracked {
		t.Fatalf("tracked hashes = %d, want %d", tracked, wantTracked)
	}
	if len(perPeer) != len(wantPerPeer) {
		t.Fatalf("per-peer counters = %d entries, want %d", len(perPeer), len(wantPerPeer))
	}
	for id, want := range wantPerPeer {
		if perPeer[id] != want {
			t.Fatalf("per-peer counter for %s = %d, want %d", peerLabel(id), perPeer[id], want)
		}
	}
}

type retryFetcherEnv struct {
	f     *protocol.Fetcher
	rec   *fetchRecorder
	clk   *common.MockClock
	head  types.Hash
	mu    sync.Mutex
	known map[types.Hash]bool
}

func newRetryFetcherEnv() *retryFetcherEnv {
	e := &retryFetcherEnv{
		rec:   &fetchRecorder{},
		clk:   common.NewMockClock(time.Unix(1_700_000_000, 0)),
		head:  makeHash(4900),
		known: make(map[types.Hash]bool),
	}
	e.f = protocol.NewFetcher(protocol.FetcherConfig{
		IsSynced:    func() bool { return true },
		CurrentHead: func() (types.Hash, uint64) { return e.head, 10 },
		HasMomentum: func(h types.Hash) bool {
			e.mu.Lock()
			defer e.mu.Unlock()
			return e.known[h]
		},
		RequestBlocks: e.rec.request,
		Clock:         e.clk,
	})
	return e
}

func (e *retryFetcherEnv) markKnown(h types.Hash) {
	e.mu.Lock()
	e.known[h] = true
	e.mu.Unlock()
}

// tipMomentum returns a direct child of the env head whose hash field is h.
func (e *retryFetcherEnv) tipMomentum(h types.Hash) *nom.DetailedMomentum {
	return &nom.DetailedMomentum{Momentum: &nom.Momentum{Height: 11, PreviousHash: e.head, Hash: h}}
}

// (a) A malicious first announcer that never answers no longer blackholes the
// hash: once its request times out, the honest second announcer is asked and
// its delivery is admitted.
func TestFetcherRetriesAlternateAnnouncerAfterTimeout(t *testing.T) {
	e := newRetryFetcherEnv()
	f, rec := e.f, e.rec
	h := makeHash(4901)
	mal, honest := makeNodeID(4901), makeNodeID(4902)

	if n := f.Notify(mal, []types.Hash{h}); n != 1 {
		t.Fatalf("Notify(first announcer) requested %d, want 1", n)
	}
	if n := f.Notify(honest, []types.Hash{h}); n != 0 {
		t.Fatalf("Notify(second announcer) requested %d, want 0 (already in flight)", n)
	}
	expectFetchCalls(t, rec, fetchCall{mal, []types.Hash{h}})
	expectAnnouncers(t, f, h, mal, honest)
	expectAnnounceState(t, f, 1, map[p2p.NodeID]int{mal: 1, honest: 1})

	// Nothing changes before the request has been outstanding for the full timeout.
	e.clk.Advance(protocol.FetcherAnnounceFetchTimeout - time.Millisecond)
	f.ExpireAnnouncesForTest()
	expectFetchCalls(t, rec)
	expectAnnouncers(t, f, h, mal, honest)

	// Timeout: the hash is re-requested from the honest announcer, not dropped.
	e.clk.Advance(time.Millisecond)
	f.ExpireAnnouncesForTest()
	expectFetchCalls(t, rec, fetchCall{honest, []types.Hash{h}})
	expectAnnouncers(t, f, h, honest)
	expectAnnounceState(t, f, 1, map[p2p.NodeID]int{honest: 1})

	// The silent peer cannot queue itself up again for a hash it already failed.
	if n := f.Notify(mal, []types.Hash{h}); n != 0 {
		t.Fatalf("re-announce by timed-out peer requested %d, want 0", n)
	}
	expectAnnouncers(t, f, h, honest)
	expectAnnounceState(t, f, 1, map[p2p.NodeID]int{honest: 1})

	// The retried request gets a full timeout of its own.
	e.clk.Advance(protocol.FetcherAnnounceFetchTimeout - time.Millisecond)
	f.ExpireAnnouncesForTest()
	expectFetchCalls(t, rec)
	expectAnnouncers(t, f, h, honest)

	// The honest peer delivers: the momentum is admitted and tracking is cleared.
	if ok, err := f.Enqueue(honest, e.tipMomentum(h)); !ok || err != nil {
		t.Fatalf("Enqueue(honest delivery) = (%v, %v), want (true, nil)", ok, err)
	}
	if got := f.QueuedLen(); got != 1 {
		t.Fatalf("QueuedLen = %d, want 1", got)
	}
	expectAnnounceState(t, f, 0, nil)

	e.clk.Advance(2 * protocol.FetcherAnnounceFetchTimeout)
	f.ExpireAnnouncesForTest()
	expectFetchCalls(t, rec)
}

// (b) When the peer a hash is in flight to disconnects, the remaining announcer
// is asked at once, without waiting for the timeout.
func TestFetcherFallsBackToRemainingAnnouncerOnDisconnect(t *testing.T) {
	t.Run("in-flight peer drops", func(t *testing.T) {
		e := newRetryFetcherEnv()
		f, rec := e.f, e.rec
		h := makeHash(4911)
		mal, honest, other := makeNodeID(4911), makeNodeID(4912), makeNodeID(4913)

		f.Notify(mal, []types.Hash{h})
		f.Notify(honest, []types.Hash{h})
		f.Notify(other, []types.Hash{h})
		expectFetchCalls(t, rec, fetchCall{mal, []types.Hash{h}})
		expectAnnouncers(t, f, h, mal, honest, other)

		// Dropping an alternate only forgets it.
		f.UnregisterPeer(other)
		expectFetchCalls(t, rec)
		expectAnnouncers(t, f, h, mal, honest)
		expectAnnounceState(t, f, 1, map[p2p.NodeID]int{mal: 1, honest: 1})

		// Dropping the in-flight peer re-requests from the remaining announcer
		// immediately (the clock has not moved).
		f.UnregisterPeer(mal)
		expectFetchCalls(t, rec, fetchCall{honest, []types.Hash{h}})
		expectAnnouncers(t, f, h, honest)
		expectAnnounceState(t, f, 1, map[p2p.NodeID]int{honest: 1})

		// Unregistering an unknown or already-removed peer is a no-op.
		f.UnregisterPeer(mal)
		f.UnregisterPeer(makeNodeID(4919))
		expectFetchCalls(t, rec)
		expectAnnouncers(t, f, h, honest)

		if ok, err := f.Enqueue(honest, e.tipMomentum(h)); !ok || err != nil {
			t.Fatalf("Enqueue(honest delivery) = (%v, %v), want (true, nil)", ok, err)
		}
		expectAnnounceState(t, f, 0, nil)
	})

	t.Run("unreachable alternate is skipped", func(t *testing.T) {
		e := newRetryFetcherEnv()
		f, rec := e.f, e.rec
		h := makeHash(4921)
		a, gone, c := makeNodeID(4921), makeNodeID(4922), makeNodeID(4923)

		f.Notify(a, []types.Hash{h})
		f.Notify(gone, []types.Hash{h})
		f.Notify(c, []types.Hash{h})
		rec.take()

		// The first alternate can no longer be written to: the fetcher moves on
		// to the next announcer within the same failover.
		rec.failFor(gone)
		f.UnregisterPeer(a)
		expectFetchCalls(t, rec, fetchCall{gone, []types.Hash{h}}, fetchCall{c, []types.Hash{h}})
		expectAnnouncers(t, f, h, c)
		expectAnnounceState(t, f, 1, map[p2p.NodeID]int{c: 1})

		// The last announcer dropping forgets the hash.
		f.UnregisterPeer(c)
		expectFetchCalls(t, rec)
		expectAnnounceState(t, f, 0, nil)
	})

	t.Run("failed first request frees the hash", func(t *testing.T) {
		e := newRetryFetcherEnv()
		f, rec := e.f, e.rec
		h := makeHash(4931)
		gone, honest := makeNodeID(4931), makeNodeID(4932)

		rec.failFor(gone)
		if n := f.Notify(gone, []types.Hash{h}); n != 0 {
			t.Fatalf("Notify with failing RequestBlocks requested %d, want 0", n)
		}
		expectAnnounceState(t, f, 0, nil)
		rec.take()

		if n := f.Notify(honest, []types.Hash{h}); n != 1 {
			t.Fatalf("Notify(later announcer) requested %d, want 1", n)
		}
		expectFetchCalls(t, rec, fetchCall{honest, []types.Hash{h}})
	})
}

// (c) Per-hash announcer tracking is bounded and every path that ends a fetch
// (delivery, expiry, peer drop, import by other means) releases it.
func TestFetcherAnnouncerTrackingIsBounded(t *testing.T) {
	t.Run("per-hash bound and expiry chain", func(t *testing.T) {
		e := newRetryFetcherEnv()
		f, rec := e.f, e.rec
		h := makeHash(4941)
		const limit = protocol.FetcherMaxAnnouncersPerHash

		peers := make([]p2p.NodeID, 3*limit)
		for i := range peers {
			peers[i] = makeNodeID(uint64(49400 + i))
		}
		// Every peer announces twice: duplicates and peers past the bound are ignored.
		for round := 0; round < 2; round++ {
			for _, p := range peers {
				f.Notify(p, []types.Hash{h})
			}
		}
		expectFetchCalls(t, rec, fetchCall{peers[0], []types.Hash{h}})
		expectAnnouncers(t, f, h, peers[0], peers[1:limit]...)
		want := make(map[p2p.NodeID]int, limit)
		for _, p := range peers[:limit] {
			want[p] = 1
		}
		expectAnnounceState(t, f, 1, want)

		// Each timeout asks the next announcer, in announcement order.
		for i := 1; i < limit; i++ {
			e.clk.Advance(protocol.FetcherAnnounceFetchTimeout)
			f.ExpireAnnouncesForTest()
			expectFetchCalls(t, rec, fetchCall{peers[i], []types.Hash{h}})
			delete(want, peers[i-1])
			expectAnnounceState(t, f, 1, want)
		}

		// Late announcers cannot extend the chain past the bound.
		for _, p := range peers[limit:] {
			f.Notify(p, []types.Hash{h})
		}
		expectAnnouncers(t, f, h, peers[limit-1])

		// After the last announcer times out the hash is forgotten.
		e.clk.Advance(protocol.FetcherAnnounceFetchTimeout)
		f.ExpireAnnouncesForTest()
		expectFetchCalls(t, rec)
		expectAnnounceState(t, f, 0, nil)
	})

	t.Run("alternates count against the per-peer allowance", func(t *testing.T) {
		e := newRetryFetcherEnv()
		f, rec := e.f, e.rec
		heavy, other := makeNodeID(4951), makeNodeID(4952)

		owned := make([]types.Hash, protocol.FetcherMaxAnnouncesPerPeer)
		for i := range owned {
			owned[i] = makeHash(uint64(495000 + i))
		}
		if n := f.Notify(heavy, owned); n != protocol.FetcherMaxAnnouncesPerPeer {
			t.Fatalf("Notify(heavy) requested %d, want %d", n, protocol.FetcherMaxAnnouncesPerPeer)
		}
		g := makeHash(4952)
		f.Notify(other, []types.Hash{g})
		rec.take()

		// heavy is at its allowance, so it is not remembered as an alternate.
		f.Notify(heavy, []types.Hash{g})
		expectAnnouncers(t, f, g, other)
		expectAnnounceState(t, f, protocol.FetcherMaxAnnouncesPerPeer+1, map[p2p.NodeID]int{
			heavy: protocol.FetcherMaxAnnouncesPerPeer,
			other: 1,
		})

		// Dropping heavy forgets every hash only it announced.
		f.UnregisterPeer(heavy)
		expectFetchCalls(t, rec)
		expectAnnounceState(t, f, 1, map[p2p.NodeID]int{other: 1})

		// Once released, heavy may be an alternate again.
		f.Notify(heavy, []types.Hash{g})
		expectAnnouncers(t, f, g, other, heavy)
		expectAnnounceState(t, f, 1, map[p2p.NodeID]int{other: 1, heavy: 1})
	})

	t.Run("delivery releases every announcer", func(t *testing.T) {
		e := newRetryFetcherEnv()
		f := e.f
		h := makeHash(4961)
		a, b, c := makeNodeID(4961), makeNodeID(4962), makeNodeID(4963)
		for _, p := range []p2p.NodeID{a, b, c} {
			f.Notify(p, []types.Hash{h})
		}
		expectAnnounceState(t, f, 1, map[p2p.NodeID]int{a: 1, b: 1, c: 1})

		// A delivery from any peer (here an alternate, via NewBlockMsg) ends the fetch.
		if ok, err := f.Enqueue(c, e.tipMomentum(h)); !ok || err != nil {
			t.Fatalf("Enqueue = (%v, %v), want (true, nil)", ok, err)
		}
		expectAnnounceState(t, f, 0, nil)

		// While the momentum is queued, new announcements of it are ignored.
		f.Notify(b, []types.Hash{h})
		expectAnnounceState(t, f, 0, nil)
	})

	t.Run("expiry forgets hashes imported elsewhere", func(t *testing.T) {
		e := newRetryFetcherEnv()
		f, rec := e.f, e.rec
		h := makeHash(4971)
		a, b := makeNodeID(4971), makeNodeID(4972)
		f.Notify(a, []types.Hash{h})
		f.Notify(b, []types.Hash{h})
		rec.take()

		// e.g. the downloader imported h while a's request was outstanding.
		e.markKnown(h)
		e.clk.Advance(protocol.FetcherAnnounceFetchTimeout)
		f.ExpireAnnouncesForTest()
		expectFetchCalls(t, rec)
		expectAnnounceState(t, f, 0, nil)
	})
}

// rawEthPeer is a test-driven "eth"/61 peer attached to a ProtocolManager.
type rawEthPeer struct {
	id        p2p.NodeID
	rw        *memMsgRW
	close     func()
	tg        *common.TaskGroup
	getBlocks chan []types.Hash
}

func connectRawEthPeer(t *testing.T, pm *protocol.ProtocolManager, env *protoTestEnv, id p2p.NodeID) *rawEthPeer {
	t.Helper()
	_, rwServer, remote, rwClient, closePipe := newMemPipe(makeNodeID(4999), id)
	rp := &rawEthPeer{
		id:        id,
		rw:        rwClient,
		close:     closePipe,
		tg:        common.NewTaskGroup(context.Background()),
		getBlocks: make(chan []types.Hash, 16),
	}
	rp.tg.Go(func(context.Context) { _ = pm.HandlePeer(remote, rwServer) })

	rp.send(t, protocol.StatusMsg, protocol.EncodeStatusMsg(protocol.StatusData{
		ProtocolVersion: 61,
		NetworkID:       uint32(env.params.ChainIdentifier()),
		TD:              1,
		CurrentBlock:    env.genesis.Hash,
		GenesisBlock:    env.genesis.Hash,
	}))
	if msg, err := rwClient.ReadMsg(); err != nil || msg.Code != protocol.StatusMsg {
		t.Fatalf("peer %s status handshake: code=%d err=%v", peerLabel(id), msg.Code, err)
	}

	// Record every GetBlocksMsg the manager sends; ignore everything else.
	rp.tg.Go(func(ctx context.Context) {
		for {
			msg, err := rwClient.ReadMsg()
			if err != nil {
				return
			}
			if msg.Code != protocol.GetBlocksMsg {
				continue
			}
			hs, err := protocol.DecodeHashListMsg(msg.Payload, protocol.MaxBlockFetch)
			if err != nil {
				continue
			}
			select {
			case rp.getBlocks <- hs:
			case <-ctx.Done():
				return
			}
		}
	})
	return rp
}

func (rp *rawEthPeer) send(t *testing.T, code uint64, payload []byte) {
	t.Helper()
	if err := rp.rw.WriteMsg(p2p.Msg{Code: code, Size: uint32(len(payload)), Payload: payload}); err != nil {
		t.Fatalf("peer %s write code %d: %v", peerLabel(rp.id), code, err)
	}
}

func (rp *rawEthPeer) announce(t *testing.T, h types.Hash) {
	t.Helper()
	payload, err := protocol.EncodeHashListMsg([]types.Hash{h})
	if err != nil {
		t.Fatalf("EncodeHashListMsg: %v", err)
	}
	rp.send(t, protocol.NewBlockHashesMsg, payload)
}

func (rp *rawEthPeer) deliver(t *testing.T, dm *nom.DetailedMomentum) {
	t.Helper()
	payload, err := protocol.EncodeBlocksMsg([]*nom.DetailedMomentum{dm})
	if err != nil {
		t.Fatalf("EncodeBlocksMsg: %v", err)
	}
	rp.send(t, protocol.BlocksMsg, payload)
}

func (rp *rawEthPeer) expectGetBlocks(t *testing.T, h types.Hash, within time.Duration) {
	t.Helper()
	select {
	case hs := <-rp.getBlocks:
		if !slices.Equal(hs, []types.Hash{h}) {
			t.Fatalf("peer %s GetBlocksMsg = %v, want [%s]", peerLabel(rp.id), hs, h)
		}
	case <-time.After(within):
		t.Fatalf("peer %s received no GetBlocksMsg for %s within %v", peerLabel(rp.id), h, within)
	}
}

func (rp *rawEthPeer) expectNoGetBlocks(t *testing.T) {
	t.Helper()
	select {
	case hs := <-rp.getBlocks:
		t.Fatalf("peer %s received unexpected GetBlocksMsg %v", peerLabel(rp.id), hs)
	default:
	}
}

func (rp *rawEthPeer) disconnect() {
	rp.close()
	rp.tg.Stop()
}

func waitForCondition(t *testing.T, within time.Duration, what string, cond func() bool) {
	t.Helper()
	deadline := time.Now().Add(within)
	for !cond() {
		if time.Now().After(deadline) {
			t.Fatalf("timed out after %v waiting for %s", within, what)
		}
		time.Sleep(10 * time.Millisecond)
	}
}

// End to end through ProtocolManager: a silent first announcer, whether it
// stays connected until the timeout or disconnects, no longer stops the node
// from importing a momentum that an honest peer also announced.
func TestProtocolManagerRetriesAnnouncedHashFromAlternatePeer(t *testing.T) {
	for _, tc := range []struct {
		name      string
		abandonFn func(env *protoTestEnv, mal *rawEthPeer)
	}{
		{"timeout", func(env *protoTestEnv, _ *rawEthPeer) {
			env.clock.Advance(protocol.FetcherAnnounceFetchTimeout)
		}},
		{"disconnect", func(_ *protoTestEnv, mal *rawEthPeer) {
			mal.disconnect()
		}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			env := newProtoTestEnv(t, nil)
			defer env.close()

			pm, err := protocol.NewProtocolManager(protocol.ManagerConfig{
				MomentumPool: env.mp,
				NomStore:     env.nomStore,
				HotCache:     env.hotCache,
				AccountPool:  env.ap,
				Supervisor:   env.sup,
				MomentumVM:   env.mvm,
				Params:       env.params,
				Clock:        env.clock,
			})
			if err != nil {
				t.Fatalf("NewProtocolManager: %v", err)
			}
			if err := pm.Start(context.Background()); err != nil {
				t.Fatalf("pm.Start: %v", err)
			}
			defer pm.Stop()

			dm := buildForkChain(t, env.producer, env.params.ChainIdentifier(), env.genesis, 1, 10)[0]
			h := dm.Momentum.Hash

			mal := connectRawEthPeer(t, pm, env, makeNodeID(4981))
			defer mal.disconnect()
			honest := connectRawEthPeer(t, pm, env, makeNodeID(4982))
			defer honest.disconnect()

			// The malicious peer announces first and is asked; it never answers.
			mal.announce(t, h)
			mal.expectGetBlocks(t, h, 5*time.Second)

			honest.announce(t, h)
			waitForCondition(t, 5*time.Second, "honest peer to be tracked as an alternate", func() bool {
				_, alts, ok := pm.Fetcher().AnnouncersForTest(h)
				return ok && slices.Equal(alts, []p2p.NodeID{honest.id})
			})
			honest.expectNoGetBlocks(t)

			tc.abandonFn(env, mal)

			// The honest announcer is asked and its delivery is imported.
			honest.expectGetBlocks(t, h, 5*time.Second)
			honest.deliver(t, dm)
			waitForCondition(t, 5*time.Second, "momentum import", func() bool {
				return env.mp.Height() == 2 && env.mp.Hash() == h
			})
			waitForCondition(t, 5*time.Second, "announce tracking to clear", func() bool {
				tracked, perPeer := pm.Fetcher().AnnounceStateForTest()
				return tracked == 0 && len(perPeer) == 0
			})
		})
	}
}
