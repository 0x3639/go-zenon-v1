package protocol_test

import (
	"context"
	"errors"
	"fmt"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
	"github.com/0x3639/go-zenon-v1/internal/protocol/pipeline"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// LUP-193 (#56): a Downloader session that hits a local *ImportDeferredError
// must keep the honest origin, credit the committed prefix, retain the
// uncommitted suffix (and anything queued behind it) without re-fetching it,
// and import it once RetryAfter has elapsed.

// deferralHoldWindow is the real-time window during which a frozen mock clock
// keeps a deferral pending; it spans many 50ms SynchroniseWith loop ticks, so
// any tight-loop re-fetch, re-import or session restart would show up.
const deferralHoldWindow = 400 * time.Millisecond

// countingSyncPeer serves a fixed chain to a Downloader and counts every header
// and block request.
type countingSyncPeer struct {
	*trackingSyncPeer
	mu         sync.Mutex
	hdrReqs    int
	blockByReq map[types.Hash]int
}

func newCountingSyncPeer(
	id p2p.NodeID,
	dl func() *protocol.Downloader,
	hashAt func(height uint64) (types.Hash, bool),
	blockOf func(h types.Hash) (*nom.DetailedMomentum, bool),
	tipHash types.Hash,
	tipHeight uint64,
) *countingSyncPeer {
	p := &countingSyncPeer{
		trackingSyncPeer: &trackingSyncPeer{id: id, headHash: tipHash, headHeight: tipHeight},
		blockByReq:       make(map[types.Hash]int),
	}
	p.onReqHashes = func(from, count uint64) error {
		p.mu.Lock()
		p.hdrReqs++
		p.mu.Unlock()
		// Canonical GetBlockHashesFromNumber replies are newest-first.
		out := make([]types.Hash, 0, count)
		for i := count; i > 0; i-- {
			if h, ok := hashAt(from + i - 1); ok {
				out = append(out, h)
			}
		}
		dl().DeliverHashes(id, out)
		return nil
	}
	p.onReqBlocks = func(hs []types.Hash) error {
		out := make([]*nom.DetailedMomentum, 0, len(hs))
		p.mu.Lock()
		for _, h := range hs {
			p.blockByReq[h]++
		}
		p.mu.Unlock()
		for _, h := range hs {
			if dm, ok := blockOf(h); ok {
				out = append(out, dm)
			}
		}
		dl().DeliverBlocks(id, out)
		return nil
	}
	return p
}

func (p *countingSyncPeer) headerRequests() int {
	p.mu.Lock()
	defer p.mu.Unlock()
	return p.hdrReqs
}

// maxBlockRequests returns the highest number of times any single hash was
// requested, and that hash.
func (p *countingSyncPeer) maxBlockRequests() (int, types.Hash) {
	p.mu.Lock()
	defer p.mu.Unlock()
	var (
		worst int
		which types.Hash
	)
	for h, n := range p.blockByReq {
		if n > worst {
			worst, which = n, h
		}
	}
	return worst, which
}

func (p *countingSyncPeer) blockRequests(h types.Hash) int {
	p.mu.Lock()
	defer p.mu.Unlock()
	return p.blockByReq[h]
}

func runSyncAsync(t *testing.T, dl *protocol.Downloader, origin protocol.SyncPeer) (<-chan error, func()) {
	t.Helper()
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	errCh := make(chan error, 1)
	done := make(chan struct{})
	go func() {
		defer close(done)
		errCh <- dl.SynchroniseWith(ctx, origin)
	}()
	return errCh, func() {
		cancel()
		<-done
	}
}

func requireSessionAlive(t *testing.T, errCh <-chan error) {
	t.Helper()
	select {
	case err := <-errCh:
		t.Fatalf("sync session ended while the import deferral was pending: %v", err)
	default:
	}
}

func waitSyncDone(t *testing.T, errCh <-chan error) {
	t.Helper()
	select {
	case err := <-errCh:
		if err != nil {
			t.Fatalf("SynchroniseWith after cooldown expiry: %v", err)
		}
	case <-time.After(15 * time.Second):
		t.Fatalf("sync session did not complete after cooldown expiry")
	}
}

func requireOriginKept(t *testing.T, dl *protocol.Downloader, peer *countingSyncPeer, dropped *atomic.Bool, q *protocol.PeerQuarantine) {
	t.Helper()
	if disc, reason := peer.isDisconnected(); disc {
		t.Fatalf("honest origin disconnected (%v) over a local import deferral", reason)
	}
	if dropped.Load() {
		t.Fatalf("honest origin dropped via OnDropPeer over a local import deferral")
	}
	if dl.IsUnproductive(peer.id) {
		t.Fatalf("honest origin marked unproductive over a local import deferral")
	}
	if q != nil && q.IsQuarantined(peer.id) {
		t.Fatalf("honest origin quarantined over a local import deferral")
	}
}

// End-to-end SynchroniseWith against a real ReorgManager, in both the direct
// ImportBatch shape and the production PreverifyBatch + ImportPreverified
// shape. A cooled-down candidate at ext[cooledIdx]:
//
//	(a) the fast-path prefix ext[:cooledIdx] commits and is credited;
//	(b) the uncommitted suffix is neither re-fetched nor re-imported (and the
//	    session is not restarted) while RetryAfter is pending;
//	(c) the origin stays connected, unquarantined and productive;
//	(d) after RetryAfter the retained suffix imports cleanly, every momentum
//	    executed and requested exactly once.
func TestReorgDeferredDownloaderRetainsSuffixAcrossCooldown(t *testing.T) {
	const extLen = 6
	for _, mode := range []deferredImportMode{modeDirect, modePreverified} {
		for _, cooledIdx := range []int{0, 3} {
			t.Run(fmt.Sprintf("%s/cooled-at-%d", mode, cooledIdx), func(t *testing.T) {
				h := newDeferredHarness(t, mode)
				defer h.close()
				env := h.env
				ext := buildForkChain(t, env.producer, env.params.ChainIdentifier(), env.genesis, extLen, 10)
				tip := ext[extLen-1].Momentum
				cooled := ext[cooledIdx].Momentum.Hash
				byHeight := make(map[uint64]types.Hash, extLen)
				byHash := make(map[types.Hash]*nom.DetailedMomentum, extLen)
				for _, dm := range ext {
					byHeight[dm.Momentum.Height] = dm.Momentum.Hash
					byHash[dm.Momentum.Hash] = dm
				}

				var (
					imports      atomic.Int32
					deferredSeen = make(chan struct{})
					deferredOnce sync.Once
					dropped      atomic.Bool
				)
				observe := func(outcome protocol.ReorgOutcome, err error) (protocol.ReorgOutcome, error) {
					imports.Add(1)
					if protocol.IsImportDeferred(err) {
						deferredOnce.Do(func() { close(deferredSeen) })
					}
					return outcome, err
				}
				cfg := protocol.DownloaderConfig{
					CurrentHead: func() (types.Hash, uint64) { return env.mp.Hash(), env.mp.Height() },
					HasMomentum: func(hh types.Hash) bool {
						ms, rel := env.mp.GetFrontierMomentumStore()
						if ms == nil {
							return false
						}
						defer rel()
						m, err := ms.ByHash(hh)
						return err == nil && m != nil
					},
					Quarantine: h.rm.Quarantine(),
					OnDropPeer: func(p2p.NodeID, p2p.DiscReason) { dropped.Store(true) },
					Clock:      env.clock,
				}
				if mode == modePreverified {
					cfg.PreverifyBatch = h.pipe.Preverify
					cfg.ImportPreverified = func(ctx context.Context, origin p2p.NodeID, pre []*pipeline.PreverifiedDetailed) (protocol.ReorgOutcome, error) {
						return observe(h.rm.ApplyBatchPreverified(ctx, origin, pre))
					}
				} else {
					cfg.ImportBatch = func(ctx context.Context, origin p2p.NodeID, batch []*nom.DetailedMomentum) (protocol.ReorgOutcome, error) {
						return observe(h.rm.ApplyBatch(ctx, origin, batch))
					}
				}
				var dl *protocol.Downloader
				dl = protocol.NewDownloader(cfg)
				peer := newCountingSyncPeer(makeNodeID(5620), func() *protocol.Downloader { return dl },
					func(height uint64) (types.Hash, bool) { hh, ok := byHeight[height]; return hh, ok },
					func(hh types.Hash) (*nom.DetailedMomentum, bool) { dm, ok := byHash[hh]; return dm, ok },
					tip.Hash, tip.Height)
				dl.RegisterPeer(peer)

				h.rm.EmbeddedReceiveCache().MarkDeferred(cooled, errors.New("far embedded receive"))
				errCh, stop := runSyncAsync(t, dl, peer)
				defer stop()

				waitClosed(t, deferredSeen, "the session import to be deferred")
				waitFor(t, "the deferred chunk to be drained and retained", func() bool { return dl.InFlightImportCount() == 0 })

				// (a) Prefix committed and credited.
				wantHeight := uint64(1 + cooledIdx)
				if env.mp.Height() != wantHeight {
					t.Fatalf("frontier after deferral = %d, want prefix height %d", env.mp.Height(), wantHeight)
				}

				// (b) Hold the cooldown (frozen mock clock) across many loop ticks.
				hdrAtDefer := peer.headerRequests()
				time.Sleep(deferralHoldWindow)
				requireSessionAlive(t, errCh)
				if got := imports.Load(); got != 1 {
					t.Fatalf("import attempts during the pending deferral = %d, want 1 (no tight-loop re-import)", got)
				}
				if got := peer.headerRequests(); got != hdrAtDefer {
					t.Fatalf("header requests grew %d -> %d during the deferral (session restarted / re-fetched)", hdrAtDefer, got)
				}
				for i, dm := range ext {
					if n := peer.blockRequests(dm.Momentum.Hash); n != 1 {
						t.Fatalf("ext[%d] requested %d times during the deferral, want exactly 1 (no re-fetch)", i, n)
					}
				}
				if env.mp.Height() != wantHeight {
					t.Fatalf("frontier moved to %d before RetryAfter elapsed", env.mp.Height())
				}
				h.requireSealCounts(t, ext, func(i int) int {
					if i < cooledIdx {
						return 1
					}
					return 0
				})

				// (c) Honest origin kept.
				requireOriginKept(t, dl, peer, &dropped, h.rm.Quarantine())

				// (d) RetryAfter elapses: the retained suffix imports cleanly.
				env.clock.Advance(protocol.ImportDeferredCooldown)
				waitSyncDone(t, errCh)
				if env.mp.Height() != tip.Height || env.mp.Hash() != tip.Hash {
					t.Fatalf("frontier = (%d,%s), want tip (%d,%s)", env.mp.Height(), env.mp.Hash(), tip.Height, tip.Hash)
				}
				if got := imports.Load(); got != 2 {
					t.Fatalf("import attempts overall = %d, want 2 (deferred + one post-expiry retry)", got)
				}
				if worst, which := peer.maxBlockRequests(); worst != 1 {
					t.Fatalf("block %s requested %d times, want every block exactly once", which, worst)
				}
				h.requireSealCounts(t, ext, func(int) int { return 1 })
				requireOriginKept(t, dl, peer, &dropped, h.rm.Quarantine())
			})
		}
	}
}

// Multi-chunk retention: when the deferred chunk has further chunks queued
// behind it in the async importer, the importer stops at the deferral; every
// queued chunk must be retained (not lost to inFlightImportSet, not re-fetched)
// and imported in order after RetryAfter.
func TestReorgDeferredDownloaderRetainsChunksQueuedBehindDeferral(t *testing.T) {
	clk := common.NewMockClock(time.Unix(int64(protoTestGenesisTs+5000), 0).UTC())
	const (
		total  = 2*protocol.MaxBlockProcess + 50 // heights 2..563: the deferred chunk always has a tail
		deferH = uint64(300)
		retry  = 10 * time.Second
	)
	genHash := makeHash(1)
	hashesByNum := make(map[uint64]types.Hash, total)
	blocksByHash := make(map[types.Hash]*nom.DetailedMomentum, total)
	prev := genHash
	for hgt := uint64(2); hgt <= 1+total; hgt++ {
		mh := makeHash(300_000 + hgt)
		blocksByHash[mh] = &nom.DetailedMomentum{Momentum: &nom.Momentum{Height: hgt, PreviousHash: prev, Hash: mh}}
		hashesByNum[hgt] = mh
		prev = mh
	}
	tipHash := hashesByNum[1+total]

	var (
		headMu        sync.Mutex
		curH          uint64 = 1
		curHsh               = genHash
		canon                = map[types.Hash]bool{genHash: true}
		importedTimes        = map[uint64]int{}
		deferredAt    time.Time
		retriedAt     time.Time
		queuedBehind  int
		deferredOnce  atomic.Bool
		calls         atomic.Int32
		deferredSeen  = make(chan struct{})
		dropped       atomic.Bool
	)
	var dl *protocol.Downloader
	dl = protocol.NewDownloader(protocol.DownloaderConfig{
		CurrentHead: func() (types.Hash, uint64) {
			headMu.Lock()
			defer headMu.Unlock()
			return curHsh, curH
		},
		HasMomentum: func(h types.Hash) bool {
			headMu.Lock()
			defer headMu.Unlock()
			return canon[h]
		},
		ImportBatch: func(_ context.Context, _ p2p.NodeID, batch []*nom.DetailedMomentum) (protocol.ReorgOutcome, error) {
			calls.Add(1)
			first, last := batch[0].Momentum.Height, batch[len(batch)-1].Momentum.Height
			holdsDeferred := first <= deferH && deferH <= last
			deferNow := holdsDeferred && deferredOnce.CompareAndSwap(false, true)
			queued := 0
			if deferNow {
				// Keep the deferred chunk in the importer until the session has
				// queued at least one more chunk behind it.
				deadline := time.Now().Add(10 * time.Second)
				for dl.InFlightImportCount() <= len(batch) {
					if time.Now().After(deadline) {
						return protocol.ReorgOutcome{}, errors.New("test: no chunk was queued behind the deferred chunk")
					}
					time.Sleep(time.Millisecond)
				}
				queued = dl.InFlightImportCount() - len(batch)
			}

			headMu.Lock()
			defer headMu.Unlock()
			if holdsDeferred && !deferNow && retriedAt.IsZero() {
				retriedAt = clk.Now()
			}
			imported := 0
			for _, dm := range batch {
				m := dm.Momentum
				if deferNow && m.Height == deferH {
					deferredAt = clk.Now()
					queuedBehind = queued
					close(deferredSeen)
					return protocol.ReorgOutcome{Imported: imported, NewHeight: curH, NewHash: curHsh},
						&protocol.ImportDeferredError{MomentumHash: m.Hash, RetryAfter: retry}
				}
				if m.Height != curH+1 || m.PreviousHash != curHsh {
					return protocol.ReorgOutcome{Imported: imported, NewHeight: curH, NewHash: curHsh}, protocol.ErrBatchNonContiguous
				}
				curH, curHsh = m.Height, m.Hash
				canon[m.Hash] = true
				importedTimes[m.Height]++
				imported++
			}
			return protocol.ReorgOutcome{Imported: imported, NewHeight: curH, NewHash: curHsh}, nil
		},
		OnDropPeer: func(p2p.NodeID, p2p.DiscReason) { dropped.Store(true) },
		Clock:      clk,
	})
	origin := newCountingSyncPeer(makeNodeID(5630), func() *protocol.Downloader { return dl },
		func(height uint64) (types.Hash, bool) { h, ok := hashesByNum[height]; return h, ok },
		func(h types.Hash) (*nom.DetailedMomentum, bool) { dm, ok := blocksByHash[h]; return dm, ok },
		tipHash, 1+total)
	dl.RegisterPeer(origin)

	errCh, stop := runSyncAsync(t, dl, origin)
	defer stop()

	waitClosed(t, deferredSeen, "the session import to be deferred")
	waitFor(t, "the deferred and queued chunks to be drained and retained", func() bool { return dl.InFlightImportCount() == 0 })

	headMu.Lock()
	gotH, behind := curH, queuedBehind
	headMu.Unlock()
	if behind < 1 {
		t.Fatalf("no chunk was queued behind the deferred chunk (queued=%d)", behind)
	}
	if gotH != deferH-1 {
		t.Fatalf("frontier after deferral = %d, want committed prefix up to %d", gotH, deferH-1)
	}

	callsAtDefer := calls.Load()
	time.Sleep(deferralHoldWindow)
	requireSessionAlive(t, errCh)
	if got := calls.Load(); got != callsAtDefer {
		t.Fatalf("ImportBatch calls grew %d -> %d before RetryAfter elapsed", callsAtDefer, got)
	}
	if worst, which := origin.maxBlockRequests(); worst > 1 {
		t.Fatalf("block %s re-fetched (%d requests) during the deferral", which, worst)
	}
	requireOriginKept(t, dl, origin, &dropped, nil)

	clk.Advance(retry)
	waitSyncDone(t, errCh)

	headMu.Lock()
	defer headMu.Unlock()
	if curH != 1+total || curHsh != tipHash {
		t.Fatalf("synced to (%d,%s), want tip (%d,%s)", curH, curHsh, 1+total, tipHash)
	}
	for hgt := uint64(2); hgt <= 1+total; hgt++ {
		if importedTimes[hgt] != 1 {
			t.Fatalf("height %d imported %d times, want exactly 1", hgt, importedTimes[hgt])
		}
	}
	if retriedAt.Before(deferredAt.Add(retry)) {
		t.Fatalf("deferred momentum retried at %s, before RetryAfter expiry %s", retriedAt, deferredAt.Add(retry))
	}
	if worst, which := origin.maxBlockRequests(); worst != 1 {
		t.Fatalf("block %s requested %d times, want every block exactly once", which, worst)
	}
	requireOriginKept(t, dl, origin, &dropped, nil)
}
