package protocol

import (
	"context"
	"errors"
	"sync"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// Fetcher admission & announcement bounds (spec/08 §2.1).
const (
	FetcherQueueCap             = 1024
	FetcherMaxChildrenPerPeer   = 1
	FetcherMaxAnnouncesPerPeer  = 256
	FetcherAnnounceFetchTimeout = 5 * time.Second
)

// Fetcher sentinel errors.
var (
	ErrFetcherQueueFull      = errors.New("protocol: fetcher queue full")
	ErrFetcherNotSynced      = errors.New("protocol: momentum rejected while syncing (not direct child of head)")
	ErrFetcherChildCapPerPr  = errors.New("protocol: peer exceeded 1 child momentum per parent head limit")
	ErrFetcherDuplicateBlock = errors.New("protocol: momentum already queued in fetcher")
)

type fetchedBlock struct {
	origin p2p.NodeID
	dm     *nom.DetailedMomentum
}

type peerHeadKey struct {
	peer   p2p.NodeID
	parent types.Hash
}

type announceEntry struct {
	origin      p2p.NodeID
	hash        types.Hash
	announcedAt time.Time
	// gen identifies the Notify call that recorded the entry, so that call's
	// rollback never removes a newer entry for the same hash.
	gen uint64
}

// FetcherConfig configures a tip momentum Fetcher.
type FetcherConfig struct {
	// IsSynced reports whether the node is currently SyncDone.
	IsSynced func() bool
	// CurrentHead returns the current canonical frontier (Hash, Height).
	CurrentHead func() (types.Hash, uint64)
	// HasMomentum reports whether hash is already canonical locally.
	HasMomentum func(h types.Hash) bool
	// RequestBlocks asks peerID for the announced momentum hashes via GetBlocksMsg.
	RequestBlocks func(peerID p2p.NodeID, hashes []types.Hash) error
	// ImportBlock imports an admitted tip momentum (typically ReorgManager.ApplyBatch).
	ImportBlock func(ctx context.Context, origin p2p.NodeID, dm *nom.DetailedMomentum) error
	// DropPeer disconnects a peer on invalid momentum / protocol violation.
	DropPeer func(peerID p2p.NodeID, reason p2p.DiscReason)
	// OnImported is called outside locks when a tip momentum imports cleanly.
	OnImported func(dm *nom.DetailedMomentum)
	// OnFatalError is invoked when canonical state becomes uncertain or an unknown active spork halts tip import.
	OnFatalError func(error)
	Clock        common.Clock
}

// Fetcher handles gossiped NewBlockMsg (0x17) admission and NewBlockHashesMsg
// (0x11) announcement fetching (spec/08 §2.1):
//   - NewBlockMsg is admitted ONLY when SyncDone OR direct child of current head.
//   - At most 1 child momentum per (peer, parentHash) is queued at a time.
//   - Total queued momentums are strictly capped at 1,024.
//   - All background goroutines are owned by a common.TaskGroup.
type Fetcher struct {
	cfg   FetcherConfig
	clock common.Clock

	mu             sync.Mutex
	queued         []fetchedBlock
	queuedByHash   map[types.Hash]struct{}
	peerHeadCounts map[peerHeadKey]int
	announces      map[types.Hash]announceEntry
	announcesByPr  map[p2p.NodeID]int
	notify         chan struct{}

	// oldestAnnounce is at or before the announcedAt of every entry in
	// announces, and zero when nothing was recorded since the last sweep.
	// Removing an entry leaves it unchanged; an early value at worst causes
	// one extra sweep, which recomputes it.
	oldestAnnounce time.Time
	announceGen    uint64
	// stopped is set by Stop and cleared by Start. Notify records nothing
	// and sends no requests while it is set.
	stopped bool

	tgMu sync.Mutex
	tg   *common.TaskGroup
}

// NewFetcher constructs a Fetcher.
func NewFetcher(cfg FetcherConfig) *Fetcher {
	clk := cfg.Clock
	if clk == nil {
		clk = common.RealClock{}
	}
	return &Fetcher{
		cfg:            cfg,
		clock:          clk,
		queuedByHash:   make(map[types.Hash]struct{}, 64),
		peerHeadCounts: make(map[peerHeadKey]int, 64),
		announces:      make(map[types.Hash]announceEntry, 128),
		announcesByPr:  make(map[p2p.NodeID]int, 32),
		notify:         make(chan struct{}, 1),
	}
}

// Start launches the Fetcher's import & announcement loop under common.TaskGroup.
func (f *Fetcher) Start(ctx context.Context) {
	f.tgMu.Lock()
	defer f.tgMu.Unlock()
	if f.tg != nil {
		return
	}
	f.mu.Lock()
	f.stopped = false
	f.mu.Unlock()
	tg := common.NewTaskGroup(ctx)
	tg.Go(f.loop)
	f.tg = tg
}

// Stop cancels and joins the Fetcher's background goroutine cleanly. Until
// Start is called again, Notify records no announcements. Idempotent.
func (f *Fetcher) Stop() {
	f.tgMu.Lock()
	tg := f.tg
	f.tg = nil
	f.mu.Lock()
	f.stopped = true
	f.mu.Unlock()
	f.tgMu.Unlock()
	if tg != nil {
		tg.Stop()
	}
}

func (f *Fetcher) signal() {
	select {
	case f.notify <- struct{}{}:
	default:
	}
}

// Enqueue admits a gossiped NewBlockMsg (0x17) DetailedMomentum if and only if:
//  1. The node is SyncDone OR dm is a direct child of the current canonical head,
//  2. The peer has not exceeded 1 child per parent head,
//  3. Total queued momentums < FetcherQueueCap (1,024),
//  4. Hash is not already queued or canonical.
func (f *Fetcher) Enqueue(origin p2p.NodeID, dm *nom.DetailedMomentum) (bool, error) {
	if dm == nil || dm.Momentum == nil {
		return false, ErrNilBlock
	}
	m := dm.Momentum
	if f.cfg.HasMomentum != nil && f.cfg.HasMomentum(m.Hash) {
		return false, nil
	}

	synced := f.cfg.IsSynced != nil && f.cfg.IsSynced()
	isDirectChild := false
	if f.cfg.CurrentHead != nil {
		headHash, headHeight := f.cfg.CurrentHead()
		if m.Height == headHeight+1 && m.PreviousHash == headHash {
			isDirectChild = true
		}
	}
	if !synced && !isDirectChild {
		return false, ErrFetcherNotSynced
	}

	f.mu.Lock()
	if _, dup := f.queuedByHash[m.Hash]; dup {
		f.mu.Unlock()
		return false, ErrFetcherDuplicateBlock
	}
	if len(f.queued) >= FetcherQueueCap {
		f.mu.Unlock()
		return false, ErrFetcherQueueFull
	}
	key := peerHeadKey{peer: origin, parent: m.PreviousHash}
	if f.peerHeadCounts[key] >= FetcherMaxChildrenPerPeer {
		f.mu.Unlock()
		return false, ErrFetcherChildCapPerPr
	}

	f.queued = append(f.queued, fetchedBlock{origin: origin, dm: dm})
	f.queuedByHash[m.Hash] = struct{}{}
	f.peerHeadCounts[key]++
	if ent, ok := f.announces[m.Hash]; ok {
		f.forgetAnnounceLocked(m.Hash, ent)
	}
	f.mu.Unlock()

	f.signal()
	return true, nil
}

// Notify handles a NewBlockHashesMsg (0x11) announcement from peerID, fetching
// unknown hashes via RequestBlocks subject to per-peer announcement caps.
//
// Work per call is bounded: only the first MaxHashFetch hashes (the most one
// NewBlockHashesMsg may carry) are inspected, and each at most once.
// Canonical-store lookups (HasMomentum) are the expensive step, so they run
// last and never under f.mu (LUP-187). The hashes are walked in order, in
// rounds:
//  1. Under f.mu, release expired announces if the peer is at
//     FetcherMaxAnnouncesPerPeer and stop if it still is. Otherwise take the
//     next hashes, skipping zero, repeated, queued and already-announced ones,
//     until there is one candidate per free slot.
//  2. Without f.mu, drop the candidates HasMomentum reports as canonical.
//  3. Under f.mu again, re-check duplicates and the cap (both may have changed
//     while unlocked) before recording each remaining announcement.
//
// When a round fills fewer slots than the peer had free (candidates were
// canonical, or another caller claimed them while f.mu was released), the
// next round carries on with the hashes not yet inspected.
func (f *Fetcher) Notify(peerID p2p.NodeID, hashes []types.Hash) int {
	if len(hashes) > MaxHashFetch {
		hashes = hashes[:MaxHashFetch]
	}
	if len(hashes) == 0 {
		return 0
	}

	var (
		toFetch    []types.Hash
		candidates []types.Hash
		seen       map[types.Hash]struct{}
		gen        uint64 // identifies this call's announce entries
		next       int    // index of the first hash not yet inspected
	)
	for next < len(hashes) {
		// Phase 1: cheap in-memory filtering under f.mu.
		now := f.clock.Now()
		f.mu.Lock()
		if f.stopped {
			f.forgetAnnouncesLocked(peerID, toFetch, gen)
			f.mu.Unlock()
			return 0
		}
		if gen == 0 {
			f.announceGen++
			gen = f.announceGen
		}
		f.releaseExpiredLocked(peerID, now)
		room := FetcherMaxAnnouncesPerPeer - f.announcesByPr[peerID]
		candidates = candidates[:0]
		for len(candidates) < room && next < len(hashes) {
			h := hashes[next]
			next++
			if h == types.ZeroHash || f.trackedLocked(h, now) {
				continue
			}
			if len(hashes) > 1 {
				if seen == nil {
					seen = make(map[types.Hash]struct{}, min(len(hashes), room))
				}
				if _, dup := seen[h]; dup {
					continue
				}
				seen[h] = struct{}{}
			}
			candidates = append(candidates, h)
		}
		f.mu.Unlock()
		if len(candidates) == 0 {
			break
		}

		// Phase 2: canonical-store lookups without f.mu.
		unknown := candidates
		if f.cfg.HasMomentum != nil {
			unknown = candidates[:0]
			for _, h := range candidates {
				if !f.cfg.HasMomentum(h) {
					unknown = append(unknown, h)
				}
			}
		}
		if len(unknown) == 0 {
			continue
		}

		// Phase 3: record the announcements, re-checking state changed while unlocked.
		now = f.clock.Now()
		f.mu.Lock()
		if f.stopped {
			f.forgetAnnouncesLocked(peerID, toFetch, gen)
			f.mu.Unlock()
			return 0
		}
		for _, h := range unknown {
			if f.announcesByPr[peerID] >= FetcherMaxAnnouncesPerPeer {
				f.releaseExpiredLocked(peerID, now)
				if f.announcesByPr[peerID] >= FetcherMaxAnnouncesPerPeer {
					break
				}
			}
			if f.trackedLocked(h, now) {
				continue
			}
			f.announces[h] = announceEntry{origin: peerID, hash: h, announcedAt: now, gen: gen}
			f.announcesByPr[peerID]++
			if f.oldestAnnounce.IsZero() || now.Before(f.oldestAnnounce) {
				f.oldestAnnounce = now
			}
			toFetch = append(toFetch, h)
		}
		f.mu.Unlock()
	}

	if len(toFetch) > 0 && f.cfg.RequestBlocks != nil {
		if err := f.cfg.RequestBlocks(peerID, toFetch); err != nil {
			// Clear failed fetch attempts so another peer can announce them.
			f.mu.Lock()
			f.forgetAnnouncesLocked(peerID, toFetch, gen)
			f.mu.Unlock()
			return 0
		}
	}
	return len(toFetch)
}

// TakeRequested returns the items of a BlocksMsg from peerID that answer a
// fetch the Fetcher made from peerID (Notify), one per requested hash, and
// marks those fetches answered. Anything else in the reply was not asked for
// by the Fetcher: a stale sync reply or a block peerID pushed unsolicited,
// which must not reach import attributed to peerID (spec/08 §2.1, LUP-184).
func (f *Fetcher) TakeRequested(peerID p2p.NodeID, items []*nom.DetailedMomentum) []*nom.DetailedMomentum {
	var out []*nom.DetailedMomentum
	f.mu.Lock()
	defer f.mu.Unlock()
	if f.announcesByPr[peerID] == 0 {
		return nil
	}
	for _, dm := range items {
		if dm == nil || dm.Momentum == nil {
			continue
		}
		h := dm.Momentum.Hash
		ent, ok := f.announces[h]
		if !ok || ent.origin != peerID {
			continue
		}
		f.forgetAnnounceLocked(h, ent)
		out = append(out, dm)
	}
	return out
}

// trackedLocked reports whether h is already queued or has a live announce. An
// announce past FetcherAnnounceFetchTimeout that the ticker has not swept yet
// is released here instead, so it cannot suppress a fresh announcement.
// f.mu must be held.
func (f *Fetcher) trackedLocked(h types.Hash, now time.Time) bool {
	if _, ok := f.queuedByHash[h]; ok {
		return true
	}
	ent, ok := f.announces[h]
	if !ok {
		return false
	}
	if now.Sub(ent.announcedAt) < FetcherAnnounceFetchTimeout {
		return true
	}
	f.forgetAnnounceLocked(h, ent)
	return false
}

// releaseExpiredLocked sweeps expired announces when peerID is at
// FetcherMaxAnnouncesPerPeer and the oldest tracked announce has passed
// FetcherAnnounceFetchTimeout, so a capped peer is judged on live entries
// only, as upstream's releaseExpired does. The ticker sweeps once a second, so
// without this a peer whose announces had all just expired would still be
// refused. The sweep runs only when something may actually have expired, so
// refused announcements from a capped peer cannot make every call walk the
// table. f.mu must be held.
func (f *Fetcher) releaseExpiredLocked(peerID p2p.NodeID, now time.Time) {
	if f.announcesByPr[peerID] < FetcherMaxAnnouncesPerPeer ||
		f.oldestAnnounce.IsZero() ||
		now.Sub(f.oldestAnnounce) < FetcherAnnounceFetchTimeout {
		return
	}
	f.sweepExpiredLocked(now)
}

// forgetAnnouncesLocked removes the announces that the Notify call gen recorded
// for peerID. An entry that has since been replaced (it expired and was
// announced again) belongs to a later call and is kept. f.mu must be held.
func (f *Fetcher) forgetAnnouncesLocked(peerID p2p.NodeID, hashes []types.Hash, gen uint64) {
	for _, h := range hashes {
		if ent, ok := f.announces[h]; ok && ent.origin == peerID && ent.gen == gen {
			f.forgetAnnounceLocked(h, ent)
		}
	}
}

// forgetAnnounceLocked removes the announce ent for h and releases its slot
// in the origin peer's allowance. f.mu must be held.
func (f *Fetcher) forgetAnnounceLocked(h types.Hash, ent announceEntry) {
	delete(f.announces, h)
	if f.announcesByPr[ent.origin] <= 1 {
		delete(f.announcesByPr, ent.origin)
	} else {
		f.announcesByPr[ent.origin]--
	}
}

// QueuedLen returns the number of momentums currently queued for import.
func (f *Fetcher) QueuedLen() int {
	f.mu.Lock()
	n := len(f.queued)
	f.mu.Unlock()
	return n
}

func (f *Fetcher) popNext() (fetchedBlock, bool) {
	f.mu.Lock()
	defer f.mu.Unlock()
	if len(f.queued) == 0 {
		return fetchedBlock{}, false
	}
	item := f.queued[0]
	f.queued[0] = fetchedBlock{}
	f.queued = f.queued[1:]
	if len(f.queued) == 0 {
		f.queued = nil
	}
	delete(f.queuedByHash, item.dm.Momentum.Hash)
	key := peerHeadKey{peer: item.origin, parent: item.dm.Momentum.PreviousHash}
	if f.peerHeadCounts[key] <= 1 {
		delete(f.peerHeadCounts, key)
	} else {
		f.peerHeadCounts[key]--
	}
	return item, true
}

func (f *Fetcher) pruneExpiredAnnounces() {
	now := f.clock.Now()
	f.mu.Lock()
	f.sweepExpiredLocked(now)
	f.mu.Unlock()
}

// sweepExpiredLocked removes every announce past FetcherAnnounceFetchTimeout
// and recomputes oldestAnnounce from the survivors. f.mu must be held.
func (f *Fetcher) sweepExpiredLocked(now time.Time) {
	var oldest time.Time
	for h, ent := range f.announces {
		if now.Sub(ent.announcedAt) >= FetcherAnnounceFetchTimeout {
			f.forgetAnnounceLocked(h, ent)
		} else if oldest.IsZero() || ent.announcedAt.Before(oldest) {
			oldest = ent.announcedAt
		}
	}
	f.oldestAnnounce = oldest
}

func (f *Fetcher) loop(ctx context.Context) {
	ticker := time.NewTicker(time.Second)
	defer ticker.Stop()

	for {
		for {
			item, ok := f.popNext()
			if !ok {
				break
			}
			if ctx.Err() != nil {
				return
			}
			if f.cfg.ImportBlock != nil {
				err := f.cfg.ImportBlock(ctx, item.origin, item.dm)
				if err != nil {
					if errors.Is(err, chain.ErrCanonicalStateUncertain) || errors.Is(err, chain.ErrUnknownActiveSpork) {
						if f.cfg.OnFatalError != nil {
							f.cfg.OnFatalError(err)
						}
						continue
					}
					if rej, ok := IsSideChainRejected(err); ok && f.cfg.DropPeer != nil {
						f.cfg.DropPeer(rej.OriginPeer, p2p.DiscUselessPeer)
					}
					continue
				}
			}
			if f.cfg.OnImported != nil {
				f.cfg.OnImported(item.dm)
			}
		}

		select {
		case <-ctx.Done():
			return
		case <-f.notify:
		case <-ticker.C:
			f.pruneExpiredAnnounces()
		}
	}
}
