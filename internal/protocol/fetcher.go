package protocol

import (
	"cmp"
	"context"
	"errors"
	"slices"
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
	FetcherQueueCap            = 1024
	FetcherMaxChildrenPerPeer  = 1
	FetcherMaxAnnouncesPerPeer = 256
	// FetcherAnnounceFetchTimeout bounds both halves of one GetBlocksMsg the
	// Fetcher sends for announced hashes: the transport must accept the request
	// within it of the hashes being assigned to the peer, and the peer must
	// answer within it of the transport accepting the request.
	FetcherAnnounceFetchTimeout = 5 * time.Second
	// FetcherMaxAnnouncersPerHash caps the distinct peers remembered for one
	// announced hash: the first announcer plus up to 4 alternates. They are
	// asked one at a time in announcement order, and a peer that was replaced
	// never re-joins (LUP-186).
	FetcherMaxAnnouncersPerHash = 5
	// FetcherMaxRequestBatch caps the hashes in one GetBlocksMsg the Fetcher
	// sends. It equals MaxBlocksResponse, so the 128-block reply cap of an
	// honest peer never cuts a fetcher request short.
	FetcherMaxRequestBatch = MaxBlocksResponse
	// FetcherMaxPartialResends caps the follow-up requests one announcer is
	// sent for one hash. A follow-up is sent only when the announcer answered
	// part of the request carrying the hash but stopped before reaching it, as
	// a reply hitting the 2 MiB SoftResponseLimit does. Once the cap is used
	// up, the next such reply hands the hash to the next announcer.
	FetcherMaxPartialResends = 8
	// FetcherMaxConcurrentSends caps the sender goroutines that write the
	// Fetcher's GetBlocksMsg requests while it runs. A peer is written to by
	// one sender at a time, so a slow peer holds up at most one of them.
	FetcherMaxConcurrentSends = 4
	// fetcherImportBatch is the number of queued momentums the Fetcher loop
	// imports between two checks for expired fetches.
	fetcherImportBatch = 16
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

// fetchState is where the request for a tracked hash stands.
type fetchState uint8

const (
	// fetchQueued: the request to the current announcer waits for a sender.
	fetchQueued fetchState = iota
	// fetchSending: a sender is writing the request.
	fetchSending
	// fetchInFlight: the transport accepted the request; the reply is due.
	fetchInFlight
)

func (s fetchState) String() string {
	switch s {
	case fetchQueued:
		return "queued"
	case fetchSending:
		return "sending"
	default:
		return "in-flight"
	}
}

// fetchRequest is one GetBlocksMsg the transport accepted, hashes in request
// order. It lets a reply that answers part of it be told apart from one that
// answers none of it.
type fetchRequest struct {
	peer   p2p.NodeID
	hashes []types.Hash
}

// announceEntry tracks one announced hash while it is fetched (LUP-186).
//
// peers lists every distinct peer that announced the hash, in announcement
// order, capped at FetcherMaxAnnouncersPerHash. peers[:next] have been asked,
// and peers[next-1] is the current announcer, whose request is queued, being
// written or in flight. peers[next:] are alternates waiting their turn. The
// current announcer and the alternates each hold one unit of their
// FetcherMaxAnnouncesPerPeer allowance. Peers that were already replaced hold
// none, and stay listed only so they cannot re-join.
//
// id never repeats across entries, and attempt grows every time a request for
// the hash is scheduled. A sender carries both, so the outcome of a write that
// was overtaken by a delivery, an expiry, a failover or a newer request for the
// same hash is recognised as stale and ignored.
type announceEntry struct {
	id      uint64
	attempt uint32
	peers   []p2p.NodeID
	next    int
	state   fetchState
	// since is when the request was scheduled (fetchQueued, fetchSending) or
	// when the transport accepted it (fetchInFlight).
	since time.Time
	// resends counts the follow-up requests sent to the current announcer.
	resends int
	// req and reqIdx locate the hash in its in-flight request.
	req    *fetchRequest
	reqIdx int
}

// current returns the peer whose request for the hash is queued or in flight.
func (e *announceEntry) current() p2p.NodeID { return e.peers[e.next-1] }

// hasAlternate reports whether a peer that has not been asked yet remains.
func (e *announceEntry) hasAlternate() bool { return e.next < len(e.peers) }

func (e *announceEntry) has(peer p2p.NodeID) bool {
	return slices.Contains(e.peers, peer)
}

// removeAlternate drops peer from the alternates still waiting to be asked.
func (e *announceEntry) removeAlternate(peer p2p.NodeID) bool {
	for i := e.next; i < len(e.peers); i++ {
		if e.peers[i] == peer {
			e.peers = slices.Delete(e.peers, i, i+1)
			return true
		}
	}
	return false
}

// sendItem is one hash waiting to be requested, with the generation token of
// the entry it was scheduled for.
type sendItem struct {
	hash    types.Hash
	id      uint64
	attempt uint32
}

func (it sendItem) matches(ent *announceEntry) bool {
	return ent != nil && ent.id == it.id && ent.attempt == it.attempt
}

// peerSends is one peer's queue of hashes waiting to be requested. Its live
// items are at most the hashes the peer is the current announcer of, which
// its FetcherMaxAnnouncesPerPeer allowance bounds. Stale items are skipped
// when taken and compacted away before the queue can grow past twice that.
type peerSends struct {
	items []sendItem
	// claimed is set while a sender writes to the peer.
	claimed bool
	// listed is set while the peer waits in Fetcher.sendOrder.
	listed bool
}

// FetcherConfig configures a tip momentum Fetcher.
type FetcherConfig struct {
	// IsSynced reports whether the node is currently SyncDone.
	IsSynced func() bool
	// CurrentHead returns the current canonical frontier (Hash, Height).
	CurrentHead func() (types.Hash, uint64)
	// HasMomentum reports whether hash is already canonical locally.
	HasMomentum func(h types.Hash) bool
	// RequestBlocks asks peerID for the announced momentum hashes via
	// GetBlocksMsg, at most FetcherMaxRequestBatch at a time. While the
	// Fetcher runs it is called from the Fetcher's sender goroutines; before
	// Start it is called inline. It is never called once Stop has returned.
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
//     announcer cannot be written to, does not answer in time or disconnects,
//     the next of up to FetcherMaxAnnouncersPerHash announcers is asked
//     (LUP-186). Each announcer gets FetcherAnnounceFetchTimeout for the
//     transport to accept the request and FetcherAnnounceFetchTimeout to
//     answer it, plus at most FetcherMaxPartialResends follow-up requests,
//     each sent only after it answered part of the previous one.
//   - Replies are routed through Filter, so every momentum the Fetcher
//     requested reaches it individually, whatever the size of the reply.
//   - All background goroutines are owned by a common.TaskGroup: the import
//     loop and FetcherMaxConcurrentSends request senders.
type Fetcher struct {
	cfg   FetcherConfig
	clock common.Clock

	mu     sync.Mutex
	queued []fetchedBlock
	// queuedByHash maps each queued momentum, and the one being imported, to
	// its height.
	queuedByHash   map[types.Hash]uint64
	peerHeadCounts map[peerHeadKey]int
	announces      map[types.Hash]*announceEntry
	// announcesByPr counts, per peer, the tracked hashes for which the peer
	// is the current or an alternate announcer.
	announcesByPr map[p2p.NodeID]int
	nextEntryID   uint64
	// sends holds the requests waiting to be written, per peer. sendOrder
	// lists, oldest first, the peers with waiting requests that no sender
	// has claimed.
	sends     map[p2p.NodeID]*peerSends
	sendOrder []p2p.NodeID
	// started is set by Start. stopping is set by Stop before the TaskGroup is
	// cancelled, and from then on no request is scheduled or written.
	started  bool
	stopping bool
	// sendWG counts the RequestBlocks calls in progress; Stop waits for it.
	sendWG sync.WaitGroup

	notify   chan struct{}
	sendWake chan struct{}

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
		queuedByHash:   make(map[types.Hash]uint64, 64),
		peerHeadCounts: make(map[peerHeadKey]int, 64),
		announces:      make(map[types.Hash]*announceEntry, 128),
		announcesByPr:  make(map[p2p.NodeID]int, 32),
		sends:          make(map[p2p.NodeID]*peerSends, 16),
		notify:         make(chan struct{}, 1),
		sendWake:       make(chan struct{}, 1),
	}
}

// Start launches the Fetcher's import loop and request senders under a
// common.TaskGroup. It does nothing once Stop has been called.
func (f *Fetcher) Start(ctx context.Context) {
	f.tgMu.Lock()
	defer f.tgMu.Unlock()
	if f.tg != nil {
		return
	}
	f.mu.Lock()
	stopping := f.stopping
	f.mu.Unlock()
	if stopping {
		return
	}
	tg := common.NewTaskGroup(ctx)
	tg.Go(f.loop)
	for range FetcherMaxConcurrentSends {
		tg.Go(f.sender)
	}
	f.tg = tg

	f.mu.Lock()
	f.started = true
	f.mu.Unlock()
	f.wakeSenders()
}

// Stop cancels and joins the Fetcher's goroutines. It first marks the Fetcher
// stopping, so no request is scheduled or written from then on, whether by a
// sender, a departing peer's UnregisterPeer or any other caller. When Stop
// returns no RequestBlocks call is in progress and none will be made.
// Idempotent.
func (f *Fetcher) Stop() {
	f.mu.Lock()
	f.stopping = true
	f.mu.Unlock()

	f.tgMu.Lock()
	tg := f.tg
	f.tgMu.Unlock()
	if tg != nil {
		tg.Stop()
	}
	f.sendWG.Wait()
}

func (f *Fetcher) signal() {
	select {
	case f.notify <- struct{}{}:
	default:
	}
}

func (f *Fetcher) wakeSenders() {
	select {
	case f.sendWake <- struct{}{}:
	default:
	}
}

// Enqueue admits a gossiped NewBlockMsg (0x17) DetailedMomentum if and only if:
//  1. The node is SyncDone OR dm is a direct child of the current canonical head,
//  2. The peer has not exceeded 1 child per parent head,
//  3. Total queued momentums < FetcherQueueCap (1,024),
//  4. Hash is not already queued or canonical.
func (f *Fetcher) Enqueue(origin p2p.NodeID, dm *nom.DetailedMomentum) (bool, error) {
	return f.enqueue(origin, dm, false)
}

// EnqueueRequested admits a momentum that Filter returned as requested by the
// Fetcher. On top of the rules of Enqueue, it is admitted while the node is not
// SyncDone when it is the direct child of a momentum queued in the Fetcher, so
// a reply carrying several consecutive momentums on top of the current head is
// imported whole. Feed requested momentums in the order Filter returns them.
func (f *Fetcher) EnqueueRequested(origin p2p.NodeID, dm *nom.DetailedMomentum) (bool, error) {
	return f.enqueue(origin, dm, true)
}

func (f *Fetcher) enqueue(origin p2p.NodeID, dm *nom.DetailedMomentum, requested bool) (bool, error) {
	if dm == nil || dm.Momentum == nil {
		return false, ErrNilBlock
	}
	m := dm.Momentum
	if f.cfg.HasMomentum != nil && f.cfg.HasMomentum(m.Hash) {
		f.mu.Lock()
		if ent, ok := f.announces[m.Hash]; ok {
			f.forgetLocked(m.Hash, ent)
		}
		f.mu.Unlock()
		return false, nil
	}

	// The queued parent is looked for before the head is read: a parent that
	// leaves the queue has been imported by the time the head is read.
	queuedChild := false
	if requested {
		f.mu.Lock()
		parentHeight, ok := f.queuedByHash[m.PreviousHash]
		queuedChild = ok && m.Height == parentHeight+1
		f.mu.Unlock()
	}
	if !queuedChild {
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
	f.queuedByHash[m.Hash] = m.Height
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
// fail to deliver (LUP-186). Hashes already canonical are skipped before any
// allowance is charged, and stop being tracked.
//
// Notify returns the number of hashes newly scheduled for request from peerID.
// Before Start the requests are written before Notify returns, and hashes whose
// write failed are not counted.
func (f *Fetcher) Notify(peerID p2p.NodeID, hashes []types.Hash) int {
	if len(hashes) == 0 {
		return 0
	}
	// Canonical-store lookups run before f.mu is taken.
	known := make([]bool, len(hashes))
	if f.cfg.HasMomentum != nil {
		for i, h := range hashes {
			known[i] = h != types.ZeroHash && f.cfg.HasMomentum(h)
		}
	}
	now := f.clock.Now()
	var scheduled []sendItem

	f.mu.Lock()
	if f.stopping {
		f.mu.Unlock()
		return 0
	}
	for i, h := range hashes {
		if h == types.ZeroHash {
			continue
		}
		ent, tracked := f.announces[h]
		if known[i] {
			if tracked {
				f.forgetLocked(h, ent)
			}
			continue
		}
		if _, dup := f.queuedByHash[h]; dup {
			continue
		}
		if tracked {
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
		if f.announcesByPr[peerID] >= FetcherMaxAnnouncesPerPeer {
			break
		}
		f.nextEntryID++
		ent = &announceEntry{id: f.nextEntryID, peers: []p2p.NodeID{peerID}, next: 1}
		f.announces[h] = ent
		f.announcesByPr[peerID]++
		f.scheduleLocked(h, ent, now)
		scheduled = append(scheduled, sendItem{hash: h, id: ent.id})
	}
	f.mu.Unlock()
	if len(scheduled) == 0 {
		return 0
	}

	f.kickSends()

	n := 0
	f.mu.Lock()
	for _, it := range scheduled {
		if ent := f.announces[it.hash]; ent != nil && ent.id == it.id && ent.current() == peerID {
			n++
		}
	}
	f.mu.Unlock()
	return n
}

// Filter splits a BlocksMsg reply that arrived from origin, mirroring the
// upstream fetcher's Filter. Momentums whose hash the Fetcher is fetching for
// an announcement are returned in requested, in ascending height order, to be
// handed to EnqueueRequested one by one. All others are returned in rest, in
// reply order, for the Downloader.
//
// A reply that answers part of a fetcher request to origin but stops before
// its last hashes, as one capped by MaxBlocksResponse or the 2 MiB
// SoftResponseLimit does, has the hashes after the last one answered asked
// from origin again (at most FetcherMaxPartialResends times per hash) rather
// than counted against origin. Hashes the reply skipped before that point
// stay in flight until they time out.
func (f *Fetcher) Filter(origin p2p.NodeID, blocks []*nom.DetailedMomentum) (requested, rest []*nom.DetailedMomentum) {
	if len(blocks) == 0 {
		return nil, blocks
	}
	now := f.clock.Now()
	scheduled := false

	f.mu.Lock()
	if len(f.announces) == 0 {
		f.mu.Unlock()
		return nil, blocks
	}
	var (
		got      map[types.Hash]struct{}
		answered []*fetchRequest
		lastIdx  map[*fetchRequest]int
	)
	for _, dm := range blocks {
		if dm == nil || dm.Momentum == nil {
			rest = append(rest, dm)
			continue
		}
		h := dm.Momentum.Hash
		ent, ok := f.announces[h]
		if !ok {
			rest = append(rest, dm)
			continue
		}
		if got == nil {
			got = make(map[types.Hash]struct{}, len(blocks))
			lastIdx = make(map[*fetchRequest]int)
		}
		if _, dup := got[h]; dup {
			continue
		}
		got[h] = struct{}{}
		requested = append(requested, dm)
		if ent.state != fetchInFlight || ent.req == nil || ent.req.peer != origin {
			continue
		}
		if last, seen := lastIdx[ent.req]; !seen {
			answered = append(answered, ent.req)
			lastIdx[ent.req] = ent.reqIdx
		} else if ent.reqIdx > last {
			lastIdx[ent.req] = ent.reqIdx
		}
	}
	for _, req := range answered {
		for _, h := range req.hashes[lastIdx[req]+1:] {
			ent := f.announces[h]
			if ent == nil || ent.req != req || ent.state != fetchInFlight {
				continue
			}
			if _, ok := got[h]; ok {
				continue
			}
			if ent.resends < FetcherMaxPartialResends {
				ent.resends++
				f.scheduleLocked(h, ent, now)
			} else {
				f.advanceLocked(h, ent, now)
			}
			scheduled = true
		}
	}
	f.mu.Unlock()

	if scheduled {
		f.kickSends()
	}
	slices.SortStableFunc(requested, func(a, b *nom.DetailedMomentum) int {
		return cmp.Compare(a.Momentum.Height, b.Momentum.Height)
	})
	return requested, rest
}

// UnregisterPeer releases everything peerID holds in the announcement tracker.
// Hashes whose request was queued or in flight to peerID are asked from their
// next alternate announcer at once, without waiting for
// FetcherAnnounceFetchTimeout (LUP-186). Call it when the peer disconnects.
// Once Stop has been called it only releases state.
func (f *Fetcher) UnregisterPeer(peerID p2p.NodeID) {
	now := f.clock.Now()

	f.mu.Lock()
	if f.announcesByPr[peerID] > 0 {
		var asked []types.Hash
		for h, ent := range f.announces {
			if ent.current() == peerID {
				asked = append(asked, h)
				continue
			}
			if ent.removeAlternate(peerID) {
				f.releaseLocked(peerID)
			}
		}
		f.sortByEntryLocked(asked)
		for _, h := range asked {
			f.advanceLocked(h, f.announces[h], now)
		}
	}
	delete(f.announcesByPr, peerID)
	if ps := f.sends[peerID]; ps != nil {
		ps.items = nil
		f.relistLocked(peerID, ps)
	}
	f.mu.Unlock()

	f.kickSends()
}

// QueuedLen returns the number of momentums currently queued for import.
func (f *Fetcher) QueuedLen() int {
	f.mu.Lock()
	n := len(f.queued)
	f.mu.Unlock()
	return n
}

// popNext takes the oldest queued momentum. It stays in queuedByHash until
// finishImport, so it is neither queued again nor lost as a parent while it
// imports.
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
	key := peerHeadKey{peer: item.origin, parent: item.dm.Momentum.PreviousHash}
	if f.peerHeadCounts[key] <= 1 {
		delete(f.peerHeadCounts, key)
	} else {
		f.peerHeadCounts[key]--
	}
	return item, true
}

func (f *Fetcher) finishImport(h types.Hash) {
	f.mu.Lock()
	delete(f.queuedByHash, h)
	f.mu.Unlock()
}

// pruneExpiredAnnounces gives up on requests whose transport did not accept
// them, or whose peer did not answer, within FetcherAnnounceFetchTimeout. Each
// such hash is asked from its next alternate announcer, and forgotten when
// none remains or it became canonical by other means (LUP-186).
func (f *Fetcher) pruneExpiredAnnounces() {
	now := f.clock.Now()
	var retry []sendItem

	f.mu.Lock()
	for h, ent := range f.announces {
		if now.Sub(ent.since) < FetcherAnnounceFetchTimeout {
			continue
		}
		if !ent.hasAlternate() {
			f.forgetLocked(h, ent)
			continue
		}
		retry = append(retry, sendItem{hash: h, id: ent.id, attempt: ent.attempt})
	}
	f.mu.Unlock()
	if len(retry) == 0 {
		return
	}
	slices.SortFunc(retry, func(a, b sendItem) int { return cmp.Compare(a.id, b.id) })

	// Skip hashes imported meanwhile (e.g. by the downloader). The store
	// lookups run outside f.mu so they do not serialise Enqueue or Notify.
	known := make([]bool, len(retry))
	if f.cfg.HasMomentum != nil {
		for i, it := range retry {
			known[i] = f.cfg.HasMomentum(it.hash)
		}
	}

	f.mu.Lock()
	for i, it := range retry {
		ent := f.announces[it.hash]
		if !it.matches(ent) {
			// Delivered, failed over or re-requested meanwhile.
			continue
		}
		if known[i] {
			f.forgetLocked(it.hash, ent)
			continue
		}
		f.advanceLocked(it.hash, ent, now)
	}
	f.mu.Unlock()

	f.kickSends()
}

// releaseLocked returns one unit of peer's announcement allowance.
func (f *Fetcher) releaseLocked(peer p2p.NodeID) {
	if n := f.announcesByPr[peer]; n <= 1 {
		delete(f.announcesByPr, peer)
	} else {
		f.announcesByPr[peer] = n - 1
	}
}

// forgetLocked stops tracking h and releases the current and alternate
// announcers' allowances. Requests still queued for h become stale.
func (f *Fetcher) forgetLocked(h types.Hash, ent *announceEntry) {
	for _, p := range ent.peers[ent.next-1:] {
		f.releaseLocked(p)
	}
	delete(f.announces, h)
}

// advanceLocked gives up on the current announcer of h and schedules a request
// to the next alternate. It forgets h and returns false when no alternate
// remains.
func (f *Fetcher) advanceLocked(h types.Hash, ent *announceEntry, now time.Time) bool {
	if !ent.hasAlternate() {
		f.forgetLocked(h, ent)
		return false
	}
	f.releaseLocked(ent.current())
	ent.next++
	ent.resends = 0
	f.scheduleLocked(h, ent, now)
	return true
}

// scheduleLocked starts a new attempt at fetching h from its current
// announcer and queues the request for a sender. Any earlier request for h
// becomes stale. Once Stop has been called nothing is queued.
func (f *Fetcher) scheduleLocked(h types.Hash, ent *announceEntry, now time.Time) {
	ent.attempt++
	ent.state = fetchQueued
	ent.since = now
	ent.req = nil
	if f.stopping {
		return
	}
	peer := ent.current()
	ps := f.sends[peer]
	if ps == nil {
		ps = &peerSends{}
		f.sends[peer] = ps
	}
	if len(ps.items) >= 2*FetcherMaxAnnouncesPerPeer {
		ps.items = slices.DeleteFunc(ps.items, func(it sendItem) bool {
			ent := f.announces[it.hash]
			return !it.matches(ent) || ent.state != fetchQueued
		})
	}
	ps.items = append(ps.items, sendItem{hash: h, id: ent.id, attempt: ent.attempt})
	f.relistLocked(peer, ps)
}

// relistLocked puts peer back in sendOrder when it has waiting requests and no
// sender, and drops its queue once it is empty and unused.
func (f *Fetcher) relistLocked(peer p2p.NodeID, ps *peerSends) {
	if ps.claimed || ps.listed {
		return
	}
	if len(ps.items) == 0 {
		delete(f.sends, peer)
		return
	}
	if f.stopping {
		return
	}
	ps.listed = true
	f.sendOrder = append(f.sendOrder, peer)
}

// sortByEntryLocked orders tracked hashes by entry id, which is announcement
// order, so requests are written in a deterministic order.
func (f *Fetcher) sortByEntryLocked(hs []types.Hash) {
	slices.SortFunc(hs, func(a, b types.Hash) int {
		return cmp.Compare(f.announces[a].id, f.announces[b].id)
	})
}

// takeSendLocked claims the oldest listed peer and up to
// FetcherMaxRequestBatch of its waiting hashes that are still current, marking
// them fetchSending. Stale items are dropped on the way. It returns false when
// nothing is left to send or the Fetcher is stopping.
func (f *Fetcher) takeSendLocked() (p2p.NodeID, []sendItem, bool) {
	for !f.stopping && len(f.sendOrder) > 0 {
		peer := f.sendOrder[0]
		f.sendOrder = f.sendOrder[1:]
		if len(f.sendOrder) == 0 {
			f.sendOrder = nil
		}
		ps := f.sends[peer]
		if ps == nil {
			continue
		}
		ps.listed = false
		var batch []sendItem
		i := 0
		for ; i < len(ps.items) && len(batch) < FetcherMaxRequestBatch; i++ {
			it := ps.items[i]
			ent := f.announces[it.hash]
			if !it.matches(ent) || ent.state != fetchQueued || ent.current() != peer {
				continue
			}
			ent.state = fetchSending
			batch = append(batch, it)
		}
		ps.items = ps.items[i:]
		if len(ps.items) == 0 {
			ps.items = nil
		}
		if len(batch) == 0 {
			f.relistLocked(peer, ps)
			continue
		}
		ps.claimed = true
		f.sendWG.Add(1)
		return peer, batch, true
	}
	return p2p.NodeID{}, nil, false
}

// finishSendLocked applies the outcome of writing batch to peer. Items whose
// entry moved on while the request was written are stale and left alone, so a
// late error can never cancel a newer request for the same hash. On success
// the response timer starts now, when the transport accepted the request. On
// failure each hash is asked from its next announcer.
func (f *Fetcher) finishSendLocked(peer p2p.NodeID, batch []sendItem, hashes []types.Hash, err error, now time.Time) {
	var req *fetchRequest
	if err == nil {
		req = &fetchRequest{peer: peer, hashes: hashes}
	}
	for i, it := range batch {
		ent := f.announces[it.hash]
		if !it.matches(ent) || ent.state != fetchSending {
			continue
		}
		if err != nil {
			f.advanceLocked(it.hash, ent, now)
			continue
		}
		ent.state = fetchInFlight
		ent.since = now
		ent.req = req
		ent.reqIdx = i
	}
	if ps := f.sends[peer]; ps != nil {
		ps.claimed = false
		f.relistLocked(peer, ps)
	}
}

// kickSends gets waiting requests written: by the senders while the Fetcher
// runs, inline before Start, and not at all once Stop has been called.
func (f *Fetcher) kickSends() {
	f.mu.Lock()
	started, stopping, pending := f.started, f.stopping, len(f.sendOrder) > 0
	f.mu.Unlock()
	switch {
	case stopping || !pending:
	case started:
		f.wakeSenders()
	default:
		f.drainSends(context.Background())
	}
}

// drainSends writes waiting requests until none is left that it may take, ctx
// is cancelled or the Fetcher is stopping.
func (f *Fetcher) drainSends(ctx context.Context) {
	for ctx.Err() == nil {
		f.mu.Lock()
		peer, batch, ok := f.takeSendLocked()
		more := len(f.sendOrder) > 0
		f.mu.Unlock()
		if !ok {
			return
		}
		if more {
			// Let another sender write to the next peer meanwhile.
			f.wakeSenders()
		}

		hashes := make([]types.Hash, len(batch))
		for i, it := range batch {
			hashes[i] = it.hash
		}
		var err error
		if f.cfg.RequestBlocks != nil {
			err = f.cfg.RequestBlocks(peer, hashes)
		}
		now := f.clock.Now()

		f.mu.Lock()
		f.finishSendLocked(peer, batch, hashes, err, now)
		f.mu.Unlock()
		f.sendWG.Done()
	}
}

// sender is one of the FetcherMaxConcurrentSends goroutines writing requests.
func (f *Fetcher) sender(ctx context.Context) {
	for {
		f.drainSends(ctx)
		select {
		case <-ctx.Done():
			return
		case <-f.sendWake:
		}
	}
}

func (f *Fetcher) importOne(ctx context.Context, item fetchedBlock) {
	defer f.finishImport(item.dm.Momentum.Hash)
	if f.cfg.ImportBlock != nil {
		err := f.cfg.ImportBlock(ctx, item.origin, item.dm)
		if err != nil {
			if errors.Is(err, chain.ErrCanonicalStateUncertain) || errors.Is(err, chain.ErrUnknownActiveSpork) {
				if f.cfg.OnFatalError != nil {
					f.cfg.OnFatalError(err)
				}
				return
			}
			if rej, ok := IsSideChainRejected(err); ok && f.cfg.DropPeer != nil {
				f.cfg.DropPeer(rej.OriginPeer, p2p.DiscUselessPeer)
			}
			return
		}
	}
	if f.cfg.OnImported != nil {
		f.cfg.OnImported(item.dm)
	}
}

// loop imports queued momentums and expires announcement fetches. It imports
// at most fetcherImportBatch momentums between two expiry checks, so a long
// import queue delays a failover by one batch at most.
func (f *Fetcher) loop(ctx context.Context) {
	ticker := time.NewTicker(time.Second)
	defer ticker.Stop()

	for {
		for range fetcherImportBatch {
			item, ok := f.popNext()
			if !ok {
				break
			}
			if ctx.Err() != nil {
				return
			}
			f.importOne(ctx, item)
		}

		if f.QueuedLen() > 0 {
			select {
			case <-ctx.Done():
				return
			case <-ticker.C:
				f.pruneExpiredAnnounces()
			default:
			}
			continue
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
