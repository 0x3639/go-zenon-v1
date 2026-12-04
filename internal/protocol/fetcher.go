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
	// FetcherMaxAnnouncersPerHash caps the distinct peers remembered for one
	// announced hash: the first announcer plus up to 4 alternates. Each peer is
	// asked at most once, in announcement order, so a hash is given up after at
	// most FetcherMaxAnnouncersPerHash × FetcherAnnounceFetchTimeout (LUP-186).
	FetcherMaxAnnouncersPerHash = 5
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

// announceEntry tracks one announced hash while it is fetched (LUP-186).
//
// peers lists every distinct peer that announced the hash, in announcement
// order, capped at FetcherMaxAnnouncersPerHash. peers[:next] have been asked,
// and peers[next-1] is the peer whose GetBlocksMsg is in flight. peers[next:]
// are alternates waiting their turn. The in-flight peer and the alternates each
// hold one unit of their FetcherMaxAnnouncesPerPeer allowance. Peers that were
// already asked hold none, and stay listed only so they cannot re-join.
type announceEntry struct {
	peers       []p2p.NodeID
	next        int
	requestedAt time.Time
}

// current returns the peer whose request for the hash is in flight.
func (e *announceEntry) current() p2p.NodeID { return e.peers[e.next-1] }

// hasAlternate reports whether a peer that has not been asked yet remains.
func (e *announceEntry) hasAlternate() bool { return e.next < len(e.peers) }

func (e *announceEntry) has(peer p2p.NodeID) bool {
	for _, p := range e.peers {
		if p == peer {
			return true
		}
	}
	return false
}

// removeAlternate drops peer from the alternates still waiting to be asked.
func (e *announceEntry) removeAlternate(peer p2p.NodeID) bool {
	for i := e.next; i < len(e.peers); i++ {
		if e.peers[i] == peer {
			e.peers = append(e.peers[:i], e.peers[i+1:]...)
			return true
		}
	}
	return false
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
//   - An announced hash is requested from one announcer at a time. When that
//     request times out or the peer disconnects, the next of up to
//     FetcherMaxAnnouncersPerHash announcers is asked.
//   - All background goroutines are owned by a common.TaskGroup.
type Fetcher struct {
	cfg   FetcherConfig
	clock common.Clock

	mu             sync.Mutex
	queued         []fetchedBlock
	queuedByHash   map[types.Hash]struct{}
	peerHeadCounts map[peerHeadKey]int
	announces      map[types.Hash]*announceEntry
	// announcesByPr counts, per peer, the tracked hashes for which the peer
	// is the in-flight or an alternate announcer.
	announcesByPr map[p2p.NodeID]int
	notify        chan struct{}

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
		announces:      make(map[types.Hash]*announceEntry, 128),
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
	tg := common.NewTaskGroup(ctx)
	tg.Go(f.loop)
	f.tg = tg
}

// Stop cancels and joins the Fetcher's background goroutine cleanly. Idempotent.
func (f *Fetcher) Stop() {
	f.tgMu.Lock()
	tg := f.tg
	f.tg = nil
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
		f.forgetLocked(m.Hash, ent)
	}
	f.mu.Unlock()

	f.signal()
	return true, nil
}

// Notify handles a NewBlockHashesMsg (0x11) announcement from peerID, fetching
// unknown hashes via RequestBlocks subject to per-peer announcement caps.
//
// A hash that is already being fetched from another peer is not requested
// again. peerID is remembered as an alternate instead (at most
// FetcherMaxAnnouncersPerHash peers per hash, each charged against its
// FetcherMaxAnnouncesPerPeer allowance), and is asked if the earlier announcers
// time out or disconnect without delivering (LUP-186). Notify returns the
// number of hashes requested from peerID.
func (f *Fetcher) Notify(peerID p2p.NodeID, hashes []types.Hash) int {
	if len(hashes) == 0 {
		return 0
	}
	now := f.clock.Now()
	var toFetch []types.Hash

	f.mu.Lock()
	for _, h := range hashes {
		if h == types.ZeroHash {
			continue
		}
		if _, dup := f.queuedByHash[h]; dup {
			continue
		}
		if ent, ok := f.announces[h]; ok {
			if ent.has(peerID) || len(ent.peers) >= FetcherMaxAnnouncersPerHash {
				continue
			}
			if f.announcesByPr[peerID] >= FetcherMaxAnnouncesPerPeer {
				break
			}
			ent.peers = append(ent.peers, peerID)
			f.announcesByPr[peerID]++
			continue
		}
		if f.cfg.HasMomentum != nil && f.cfg.HasMomentum(h) {
			continue
		}
		if f.announcesByPr[peerID] >= FetcherMaxAnnouncesPerPeer {
			break
		}
		f.announces[h] = &announceEntry{peers: []p2p.NodeID{peerID}, next: 1, requestedAt: now}
		f.announcesByPr[peerID]++
		toFetch = append(toFetch, h)
	}
	f.mu.Unlock()

	if len(toFetch) > 0 && f.cfg.RequestBlocks != nil {
		if err := f.cfg.RequestBlocks(peerID, toFetch); err != nil {
			// Hand each hash to an alternate that announced it meanwhile, or
			// forget it so a later announcement can claim it.
			f.failover(peerID, toFetch)
			return 0
		}
	}
	return len(toFetch)
}

// UnregisterPeer releases everything peerID holds in the announcement tracker.
// Hashes whose request was in flight to peerID are asked from their next
// alternate announcer at once, without waiting for FetcherAnnounceFetchTimeout
// (LUP-186). Call it when the peer disconnects.
func (f *Fetcher) UnregisterPeer(peerID p2p.NodeID) {
	now := f.clock.Now()
	var reqs map[p2p.NodeID][]types.Hash

	f.mu.Lock()
	if f.announcesByPr[peerID] > 0 {
		for h, ent := range f.announces {
			if ent.current() == peerID {
				if next, ok := f.advanceLocked(h, ent, now); ok {
					reqs = addRequest(reqs, next, h)
				}
				continue
			}
			if ent.removeAlternate(peerID) {
				f.releaseLocked(peerID)
			}
		}
	}
	delete(f.announcesByPr, peerID)
	f.mu.Unlock()

	f.dispatch(reqs)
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

// pruneExpiredAnnounces gives up on requests that went unanswered for
// FetcherAnnounceFetchTimeout. Each such hash is asked from its next alternate
// announcer, and forgotten only when none remains or it became canonical by
// other means (LUP-186).
func (f *Fetcher) pruneExpiredAnnounces() {
	now := f.clock.Now()
	var retry []types.Hash

	f.mu.Lock()
	for h, ent := range f.announces {
		if now.Sub(ent.requestedAt) < FetcherAnnounceFetchTimeout {
			continue
		}
		if !ent.hasAlternate() {
			f.forgetLocked(h, ent)
			continue
		}
		retry = append(retry, h)
	}
	f.mu.Unlock()
	if len(retry) == 0 {
		return
	}

	// Skip hashes imported meanwhile (e.g. by the downloader). The store
	// lookups run outside f.mu so they do not serialise Enqueue or Notify.
	var known map[types.Hash]struct{}
	if f.cfg.HasMomentum != nil {
		for _, h := range retry {
			if f.cfg.HasMomentum(h) {
				if known == nil {
					known = make(map[types.Hash]struct{})
				}
				known[h] = struct{}{}
			}
		}
	}

	var reqs map[p2p.NodeID][]types.Hash
	f.mu.Lock()
	for _, h := range retry {
		ent, ok := f.announces[h]
		if !ok || now.Sub(ent.requestedAt) < FetcherAnnounceFetchTimeout {
			// Delivered, re-announced or already failed over meanwhile.
			continue
		}
		if _, done := known[h]; done {
			f.forgetLocked(h, ent)
			continue
		}
		if next, ok := f.advanceLocked(h, ent, now); ok {
			reqs = addRequest(reqs, next, h)
		}
	}
	f.mu.Unlock()

	f.dispatch(reqs)
}

// releaseLocked returns one unit of peer's announcement allowance.
func (f *Fetcher) releaseLocked(peer p2p.NodeID) {
	if n := f.announcesByPr[peer]; n <= 1 {
		delete(f.announcesByPr, peer)
	} else {
		f.announcesByPr[peer] = n - 1
	}
}

// forgetLocked stops tracking h and releases the in-flight and alternate
// announcers' allowances.
func (f *Fetcher) forgetLocked(h types.Hash, ent *announceEntry) {
	for _, p := range ent.peers[ent.next-1:] {
		f.releaseLocked(p)
	}
	delete(f.announces, h)
}

// advanceLocked gives up on the peer h is in flight to and promotes the next
// alternate, restarting the timeout. It returns the peer to ask now, or false
// after forgetting h when no alternate remains.
func (f *Fetcher) advanceLocked(h types.Hash, ent *announceEntry, now time.Time) (p2p.NodeID, bool) {
	if !ent.hasAlternate() {
		f.forgetLocked(h, ent)
		return p2p.NodeID{}, false
	}
	f.releaseLocked(ent.current())
	ent.next++
	ent.requestedAt = now
	return ent.current(), true
}

func addRequest(reqs map[p2p.NodeID][]types.Hash, peer p2p.NodeID, h types.Hash) map[p2p.NodeID][]types.Hash {
	if reqs == nil {
		reqs = make(map[p2p.NodeID][]types.Hash)
	}
	reqs[peer] = append(reqs[peer], h)
	return reqs
}

// failover abandons the requests for hashes that are still in flight to peer
// and asks each hash's next alternate announcer instead.
func (f *Fetcher) failover(peer p2p.NodeID, hashes []types.Hash) {
	now := f.clock.Now()
	var reqs map[p2p.NodeID][]types.Hash

	f.mu.Lock()
	for _, h := range hashes {
		ent, ok := f.announces[h]
		if !ok || ent.current() != peer {
			continue
		}
		if next, ok := f.advanceLocked(h, ent, now); ok {
			reqs = addRequest(reqs, next, h)
		}
	}
	f.mu.Unlock()

	f.dispatch(reqs)
}

// dispatch sends each peer its batch of re-assigned hashes. While the Fetcher
// runs, every batch is sent from its own TaskGroup goroutine. A peer whose
// write queue is full then cannot stall the import loop or a departing peer's
// cleanup. Before Start and after Stop, batches are sent inline. Once the
// group's context is cancelled it refuses new goroutines and the batches are
// dropped, since the Fetcher is shutting down.
//
// A batch that cannot be sent fails over again. This always ends: every
// failover moves a hash to a peer it has not asked yet, and a hash has at
// most FetcherMaxAnnouncersPerHash peers.
func (f *Fetcher) dispatch(reqs map[p2p.NodeID][]types.Hash) {
	if len(reqs) == 0 || f.cfg.RequestBlocks == nil {
		return
	}
	f.tgMu.Lock()
	tg := f.tg
	f.tgMu.Unlock()

	for peer, hashes := range reqs {
		if tg == nil {
			f.request(peer, hashes)
			continue
		}
		tg.Go(func(context.Context) { f.request(peer, hashes) })
	}
}

func (f *Fetcher) request(peer p2p.NodeID, hashes []types.Hash) {
	if err := f.cfg.RequestBlocks(peer, hashes); err != nil {
		f.failover(peer, hashes)
	}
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
