package protocol

import (
	"context"
	"errors"
	"fmt"
	"slices"
	"sync"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/protocol/pipeline"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
)

// Downloader timing, windowing, and cache constants (spec/08 §2.2, OWNERSHIP.tsv).
const (
	HeaderWindowPipelines   = 4                // 4 x 512 pipelined header requests
	MaxQueuedHashes         = 262_144          // max queued header hashes
	HeaderLookaheadCap      = 8_192            // active header lookahead bound ahead of import cursor (P6-02)
	BlockCacheLimit         = 4_096            // max cached downloaded DetailedMomentums
	BlockCacheMaxBytes      = 64 * 1024 * 1024 // 64 MiB soft byte cap keeping RSS < 400 MB
	BlockThrottleThreshold  = 2_048            // pause non-HoL block dispatches above threshold
	HeadOfLinePrioritySlots = 2 * MaxBlockProcess
	MaxBlockProcess         = 256              // max momentums processed per Stage-4 chunk
	DefaultPeerMaxInflight  = 2                // starting pipelined GetBlocksMsg per healthy peer
	MaxPeerMaxInflight      = 4                // max pipelined GetBlocksMsg for fast low-RTT peers
	ImportPipelineDepth     = 2                // bounded async Stage-2 -> Stage-4 chunk queue
	HashTTL                 = 5 * time.Second  // header fetch request timeout
	BlockSoftTTL            = 3 * time.Second  // allow hedged duplicate dispatch to healthier peer
	BlockHardTTL            = 9 * time.Second  // reclaim timed-out request & reassign
	StallTimeout            = 36 * time.Second // abort stalled sync session
	UnproductivePeerBackoff = time.Minute      // backoff duration for unproductive peer
	ProducerStallWindow     = 60 * time.Second // ReadyToProduce() fallback window
)

// SyncState values matching stats.syncInfo (spec/08 §3.2).
const (
	SyncStateSyncing        = 1
	SyncStateSyncDone       = 2
	SyncStateNotEnoughPeers = 3
)

// SyncInfo matches the JSON-RPC stats.syncInfo response payload.
type SyncInfo struct {
	State         int
	CurrentHeight uint64
	TargetHeight  uint64
}

// Downloader sentinel errors.
var (
	ErrSyncBusy           = errors.New("protocol: sync already in progress")
	ErrSyncNoPeers        = errors.New("protocol: no eligible sync peers")
	ErrSyncStalled        = errors.New("protocol: sync session stalled")
	ErrSyncOriginRejected = errors.New("protocol: sync session origin peer rejected")
	ErrSyncPeerRejected   = errors.New("protocol: sync helper peer rejected")
	ErrSyncCancelled      = errors.New("protocol: sync cancelled")
	// ErrForgedDelivery marks a solicited BlocksMsg item that is not the
	// momentum its requested hash names (LUP-184).
	ErrForgedDelivery = errors.New("protocol: delivered momentum is not what its hash names")
)

// SyncPeer is the minimal peer abstraction consumed by Downloader.
type SyncPeer interface {
	ID() p2p.NodeID
	Head() (types.Hash, uint64)
	RequestHashesFromNumber(from uint64, count uint64) error
	RequestHashes(origin types.Hash, count uint64) error
	RequestBlocks(hashes []types.Hash) error
	Disconnect(reason p2p.DiscReason)
}

// DownloaderConfig configures a multi-peer windowed Downloader.
type DownloaderConfig struct {
	// CurrentHead returns the local canonical frontier (Hash, Height).
	CurrentHead func() (types.Hash, uint64)
	// HasMomentum reports whether hash is already canonical locally.
	HasMomentum func(h types.Hash) bool
	// ImportBatch imports a contiguous batch ordered by attr.Session's hash list
	// whose momentums attr.Deliverers delivered (ReorgManager.ApplyAttributedBatch).
	ImportBatch func(ctx context.Context, attr BatchAttribution, batch []*nom.DetailedMomentum) (ReorgOutcome, error)
	// PreverifyBatch optionally runs Stage-2 stateless pre-verification outside L1
	// concurrently with Stage-1 fetching and Stage-4 commits (P6-08).
	PreverifyBatch func(ctx context.Context, batch []*nom.DetailedMomentum) ([]*pipeline.PreverifiedDetailed, error)
	// ImportPreverified optionally imports a Stage-2 pre-verified batch (ReorgManager.ApplyAttributedBatchPreverified).
	ImportPreverified func(ctx context.Context, attr BatchAttribution, pre []*pipeline.PreverifiedDetailed) (ReorgOutcome, error)
	// Quarantine optionally filters quarantined peers from sync selection and
	// quarantines peers caught delivering forged momentums.
	Quarantine *PeerQuarantine
	// PeerAddr optionally resolves a peer's remote address for subnet-bounded quarantine.
	PeerAddr func(p2p.NodeID) string
	// MinPeers is the minimum peer count before transitioning out of NotEnoughPeers.
	MinPeers int
	// OnDropPeer is called when a peer is dropped: the session origin on a
	// rejection its hash list decides, or the peer that delivered a forged or
	// rejected momentum.
	OnDropPeer func(peerID p2p.NodeID, reason p2p.DiscReason)
	// OnFatalError is invoked when canonical state becomes uncertain or an unknown active spork halts sync.
	OnFatalError func(error)
	// Clock supplies deterministic or wall-clock time.
	Clock common.Clock
	// Logger optionally logs sync rejections and session failures.
	Logger common.Logger
}

type peerRecord struct {
	peer                SyncPeer
	unproductiveUntil   time.Time
	rttEwma             time.Duration
	rateEwma            float64
	batchCap            int
	maxInflight         int
	consecutiveTimeouts int
	lastDeliveredAt     time.Time
}

type queuedHash struct {
	hash   types.Hash
	height uint64
}

type headerSlot struct {
	fromHeight uint64
	count      uint64
	peerID     p2p.NodeID
	sentAt     time.Time
	expired    bool
}

type blockReq struct {
	peerID p2p.NodeID
	hashes []types.Hash
	sentAt time.Time
	softRe bool
}

type cachedBlock struct {
	dm     *nom.DetailedMomentum
	height uint64
	origin p2p.NodeID // the peer that delivered dm, in reply to a request for its hash
	bytes  int64
}

// Downloader coordinates multi-peer pipelined header fetching (4 x 512),
// capacity-reserved block downloads (cached+inFlight <= 4,096, HoL priority),
// adaptive per-peer pipelining, immediate partial-reply recovery, async
// Stage-1 -> Stage-2 -> Stage-3/4 overlap, session origin attribution, and
// ReadyToProduce() 60s stall fallback (spec/08 §2.2, spec/09 §3.7, P6-01..P6-11).
type Downloader struct {
	cfg   DownloaderConfig
	clock common.Clock
	// verifyDelivered checks that a requested BlocksMsg item is the momentum
	// its hash names (verifyDeliveredMomentum; replaceable in tests).
	verifyDelivered func(*nom.DetailedMomentum) error

	mu                    sync.Mutex
	peers                 map[p2p.NodeID]*peerRecord
	peerOrder             []p2p.NodeID
	turn                  int
	syncing               bool
	everSynced            bool
	targetHeight          uint64
	lastCanonicalProgress time.Time
	lastCanonicalHeight   uint64

	// Active sync session state (guarded by mu).
	sessionGen               uint64 // bumped whenever the session's queues are reset
	sessionOrigin            p2p.NodeID
	sessionOriginPeer        SyncPeer
	sessionStarted           time.Time
	sessionProgress          time.Time
	ancestorOverlapRefreshed bool
	originRejected           bool
	originDisconnected       bool
	originVerified           bool
	originEmptyRetryAt       time.Time
	originHeaderTimeouts     int
	nextHeaderH              uint64
	headerQueue              []*headerSlot // strict FIFO per TCP stream (P6-05)
	blockOrder               []queuedHash  // strictly ascending by height; drives all fetches (P6-01..P6-03)
	hashQueueSet             map[types.Hash]struct{}
	inFlightImportSet        map[types.Hash]struct{}
	pendingBlocks            map[types.Hash]*blockReq
	peerBlockReqs            map[p2p.NodeID][]*blockReq // per-peer FIFO GetBlocks tracking (P6-04)
	softRetryExclude         map[types.Hash]p2p.NodeID  // hedged duplicate dispatch excluding slow peer (P6-04)
	retryOnOrigin            map[types.Hash]struct{}
	blockCache               map[types.Hash]cachedBlock
	blockCacheBytes          int64
	deliverNotify            chan struct{}

	tgMu sync.Mutex
	tg   *common.TaskGroup
}

// NewDownloader constructs a Downloader.
func NewDownloader(cfg DownloaderConfig) *Downloader {
	clk := cfg.Clock
	if clk == nil {
		clk = common.RealClock{}
	}
	now := clk.Now()
	var initH uint64
	if cfg.CurrentHead != nil {
		_, initH = cfg.CurrentHead()
	}
	return &Downloader{
		cfg:                   cfg,
		clock:                 clk,
		verifyDelivered:       verifyDeliveredMomentum,
		peers:                 make(map[p2p.NodeID]*peerRecord, 16),
		lastCanonicalProgress: now,
		lastCanonicalHeight:   initH,
		hashQueueSet:          make(map[types.Hash]struct{}),
		inFlightImportSet:     make(map[types.Hash]struct{}),
		pendingBlocks:         make(map[types.Hash]*blockReq),
		peerBlockReqs:         make(map[p2p.NodeID][]*blockReq),
		softRetryExclude:      make(map[types.Hash]p2p.NodeID),
		retryOnOrigin:         make(map[types.Hash]struct{}),
		blockCache:            make(map[types.Hash]cachedBlock),
		deliverNotify:         make(chan struct{}, 1),
	}
}

// Start launches the Downloader's periodic sync scheduler under common.TaskGroup.
func (d *Downloader) Start(ctx context.Context) {
	d.tgMu.Lock()
	defer d.tgMu.Unlock()
	if d.tg != nil {
		return
	}
	tg := common.NewTaskGroup(ctx)
	tg.Go(d.syncLoop)
	d.tg = tg
}

// Stop cancels and awaits the Downloader's background loop cleanly. Idempotent.
func (d *Downloader) Stop() {
	d.tgMu.Lock()
	tg := d.tg
	d.tg = nil
	d.tgMu.Unlock()
	if tg != nil {
		tg.Stop()
	}
}

// RegisterPeer adds or replaces a peer in the Downloader's peer pool.
func (d *Downloader) RegisterPeer(p SyncPeer) {
	if p == nil || p.ID().IsZero() {
		return
	}
	id := p.ID()
	d.mu.Lock()
	if _, exists := d.peers[id]; !exists {
		d.peerOrder = append(d.peerOrder, id)
	}
	d.peers[id] = &peerRecord{
		peer:        p,
		rttEwma:     150 * time.Millisecond,
		rateEwma:    256.0,
		batchCap:    MaxBlocksResponse,
		maxInflight: DefaultPeerMaxInflight,
	}
	d.mu.Unlock()
	d.signalDeliver()
}

// UnregisterPeer removes peerID from the Downloader's peer pool and immediately
// reclaims all in-flight block requests so the sync window never stalls waiting
// for BlockHardTTL.
func (d *Downloader) UnregisterPeer(peerID p2p.NodeID) {
	d.mu.Lock()
	delete(d.peers, peerID)
	d.peerOrder = slices.DeleteFunc(d.peerOrder, func(id p2p.NodeID) bool { return id == peerID })
	if d.turn >= len(d.peerOrder) {
		d.turn = 0
	}
	if d.syncing {
		d.reclaimPeerRequestsLocked(peerID)
		if peerID == d.sessionOrigin {
			d.originDisconnected = true
		}
	}
	d.mu.Unlock()
	d.signalDeliver()
}

// PeerCount returns the number of registered peers.
func (d *Downloader) PeerCount() int {
	d.mu.Lock()
	n := len(d.peers)
	d.mu.Unlock()
	return n
}

// MarkCanonicalProgress records that the canonical frontier advanced (from sync
// or gossip), resetting the 60s ReadyToProduce() stall timer.
func (d *Downloader) MarkCanonicalProgress(newHeight uint64) {
	d.mu.Lock()
	if newHeight > d.lastCanonicalHeight {
		d.lastCanonicalHeight = newHeight
		d.lastCanonicalProgress = d.clock.Now()
	}
	d.mu.Unlock()
}

// SyncInfo returns the current SyncState, CurrentHeight, and TargetHeight
// matching spec/08 §3.2 stats.syncInfo.
func (d *Downloader) SyncInfo() SyncInfo {
	var curH uint64
	if d.cfg.CurrentHead != nil {
		_, curH = d.cfg.CurrentHead()
	}

	d.mu.Lock()
	defer d.mu.Unlock()

	if curH > d.lastCanonicalHeight {
		d.lastCanonicalHeight = curH
		d.lastCanonicalProgress = d.clock.Now()
	}

	bestH := curH
	for id, rec := range d.peers {
		if d.cfg.Quarantine != nil && d.cfg.Quarantine.IsQuarantined(id) {
			continue
		}
		_, h := rec.peer.Head()
		if h > bestH {
			bestH = h
		}
	}
	if d.targetHeight > bestH && d.syncing {
		bestH = d.targetHeight
	}

	if d.cfg.MinPeers > 0 && len(d.peers) < d.cfg.MinPeers {
		return SyncInfo{
			State:         SyncStateNotEnoughPeers,
			CurrentHeight: curH,
			TargetHeight:  bestH,
		}
	}
	if d.syncing || bestH > curH {
		return SyncInfo{
			State:         SyncStateSyncing,
			CurrentHeight: curH,
			TargetHeight:  bestH,
		}
	}
	return SyncInfo{
		State:         SyncStateSyncDone,
		CurrentHeight: curH,
		TargetHeight:  bestH,
	}
}

// ReadyToProduce reports whether the local Pillar producer may build momentums
// (spec/08 §2.2): true when synced OR when zero canonical import progress has
// occurred for >= ProducerStallWindow (60s) even if peers advertise higher TD.
func (d *Downloader) ReadyToProduce() bool {
	info := d.SyncInfo()
	if info.State == SyncStateSyncDone {
		return true
	}
	d.mu.Lock()
	stalled := d.clock.Now().Sub(d.lastCanonicalProgress) >= ProducerStallWindow
	d.mu.Unlock()
	return stalled
}

// IsUnproductive reports whether peerID is currently in its 1-minute
// unproductive backoff window.
func (d *Downloader) IsUnproductive(peerID p2p.NodeID) bool {
	d.mu.Lock()
	rec, ok := d.peers[peerID]
	var backedOff bool
	if ok {
		backedOff = d.clock.Now().Before(rec.unproductiveUntil)
	}
	d.mu.Unlock()
	return backedOff
}

// MarkUnproductive places peerID on UnproductivePeerBackoff (1m) cooldown.
func (d *Downloader) MarkUnproductive(peerID p2p.NodeID) {
	d.mu.Lock()
	if rec, ok := d.peers[peerID]; ok {
		rec.unproductiveUntil = d.clock.Now().Add(UnproductivePeerBackoff)
	}
	d.mu.Unlock()
}

func (d *Downloader) signalDeliver() {
	select {
	case d.deliverNotify <- struct{}{}:
	default:
	}
}

func (d *Downloader) insertOrderedHashLocked(h types.Hash, height uint64) {
	item := queuedHash{hash: h, height: height}
	n := len(d.blockOrder)
	if n == 0 || height > d.blockOrder[n-1].height {
		d.blockOrder = append(d.blockOrder, item)
		return
	}
	idx, found := slices.BinarySearchFunc(d.blockOrder, height, func(a queuedHash, target uint64) int {
		if a.height < target {
			return -1
		}
		if a.height > target {
			return 1
		}
		return 0
	})
	if found {
		// Height already populated in window; do not insert duplicate slot.
		return
	}
	d.blockOrder = slices.Insert(d.blockOrder, idx, item)
}

// DeliverHashes accepts a BlockHashesMsg (0x14) reply from peerID for the
// active sync session using strict FIFO slot matching (P6-05), inserting
// unique hashes in strict ascending height order and tolerating duplicate
// hashes without falsely dropping an honest origin.
func (d *Downloader) DeliverHashes(peerID p2p.NodeID, hashes []types.Hash) int {
	var localHeight uint64
	if d.cfg.CurrentHead != nil {
		_, localHeight = d.cfg.CurrentHead()
	}

	d.mu.Lock()
	if !d.syncing {
		d.mu.Unlock()
		return 0
	}

	// Pop the earliest (FIFO) in-flight header slot owned by peerID (P6-05).
	slotIdx := -1
	for i, slot := range d.headerQueue {
		if slot.peerID == peerID {
			slotIdx = i
			break
		}
	}
	if slotIdx < 0 {
		d.mu.Unlock()
		return 0
	}
	slot := d.headerQueue[slotIdx]
	d.headerQueue = slices.Delete(d.headerQueue, slotIdx, slotIdx+1)
	matchedFrom := slot.fromHeight
	matchedCount := slot.count
	if peerID == d.sessionOrigin {
		d.originHeaderTimeouts = 0
	}

	// Canonical Zenon GetBlockHashesFromNumberMsg (0x18) replies are newest-first
	// (descending heights [matchedFrom+n-1 .. matchedFrom]). When oversized, the
	// requested heights are the tail of the reply.
	if uint64(len(hashes)) > matchedCount {
		hashes = hashes[len(hashes)-int(matchedCount):]
	}

	added := 0
	dupQueued := 0
	skippedKnown := 0
	for ascIdx := 0; ascIdx < len(hashes); ascIdx++ {
		h := hashes[len(hashes)-1-ascIdx]
		if h == types.ZeroHash {
			continue
		}
		if len(d.blockOrder) >= MaxQueuedHashes {
			break
		}
		if _, dup := d.hashQueueSet[h]; dup {
			dupQueued++
			continue
		}
		if _, inImp := d.inFlightImportSet[h]; inImp {
			dupQueued++
			continue
		}
		if d.cfg.HasMomentum != nil && d.cfg.HasMomentum(h) {
			skippedKnown++
			continue
		}
		height := matchedFrom + uint64(ascIdx)
		if height <= 1 {
			// Genesis is trusted local state and never fetched: a BlocksMsg
			// carries it stripped of its content (P6-13), so it could never
			// pass the delivery check and would get an honest deliverer
			// rejected as a forger (LUP-184).
			skippedKnown++
			continue
		}
		d.hashQueueSet[h] = struct{}{}
		d.insertOrderedHashLocked(h, height)
		added++
	}

	var dropOrigin SyncPeer
	if added > 0 {
		// Refresh sessionProgress on real new hashes when origin is verified
		// or this is the initial unverified window (prevents unverified origins
		// from stalling endlessly via header replies alone).
		if d.originVerified || len(d.blockOrder) <= MaxHashFetch {
			d.sessionProgress = d.clock.Now()
		}
	} else if dupQueued > 0 {
		// P6-05: Tolerate duplicate/already-queued hashes (e.g. from late FIFO
		// reply or overlapping window) without falsely banning the honest origin!
	} else if matchedFrom > localHeight {
		// Peer replied with zero new AND zero already-queued hashes (e.g. [genesisHash],
		// empty reply, or only already-canonical hashes) for heights strictly above
		// localHeight: do NOT refresh sessionProgress and drop session origin immediately!
		d.originRejected = true
		dropOrigin = d.sessionOriginPeer
		if dropOrigin == nil {
			if rec, ok := d.peers[d.sessionOrigin]; ok {
				dropOrigin = rec.peer
			}
		}
		if d.cfg.Logger != nil {
			d.cfg.Logger.Warn("sync origin returned no new hashes",
				"peer", peerID.ShortHex(),
				"from", matchedFrom,
				"received", len(hashes),
				"localHeight", localHeight,
			)
		}
	} else if skippedKnown > 0 && !d.ancestorOverlapRefreshed {
		// Allow initial ancestor-overlap header lookback (matchedFrom <= localHeight)
		// to refresh sessionProgress at most once per sync session.
		d.ancestorOverlapRefreshed = true
		d.sessionProgress = d.clock.Now()
	}
	d.mu.Unlock()

	if dropOrigin != nil {
		d.dropSessionOrigin(dropOrigin, p2p.DiscUselessPeer)
	}
	d.signalDeliver()
	return added
}

func estimateDetailedMomentumBytes(dm *nom.DetailedMomentum) int64 {
	if dm == nil {
		return 0
	}
	// Conservative heap footprint estimate for GC/RSS budgeting (< 400 MB target).
	size := int64(512)
	if dm.Momentum != nil {
		size += int64(len(dm.Momentum.Content)*64 + len(dm.Momentum.Data))
	}
	for _, blk := range dm.AccountBlocks {
		if blk == nil {
			continue
		}
		size += 512 + int64(len(blk.Data))
		for _, desc := range blk.DescendantBlocks {
			if desc != nil {
				size += 512 + int64(len(desc.Data))
			}
		}
	}
	return size
}

// evictHighestCachedLocked evicts the single cached block with strictly highest
// height > incomingHeight so head-of-line blocks can NEVER be dropped or starved
// when blockCache is full (P6-01, P6-03). The evicted hash remains in blockOrder
// and will automatically be re-fetched once the frontier advances.
func (d *Downloader) evictHighestCachedLocked(incomingHeight uint64) bool {
	var (
		victimHash   types.Hash
		victimHeight uint64
		victimBytes  int64
		found        bool
	)
	for h, cb := range d.blockCache {
		if cb.height > incomingHeight && (!found || cb.height > victimHeight) {
			victimHash = h
			victimHeight = cb.height
			victimBytes = cb.bytes
			found = true
		}
	}
	if !found {
		return false
	}
	delete(d.blockCache, victimHash)
	d.blockCacheBytes -= victimBytes
	if d.blockCacheBytes < 0 {
		d.blockCacheBytes = 0
	}
	return true
}

// releasePendingLocked forgets that req is fetching h, unless a newer hedged
// request (BlockSoftTTL re-dispatch to another peer) has taken h over: that
// request's pending entry and hedge state are its own, and an older peer
// answering, or failing to answer, never clears them.
func (d *Downloader) releasePendingLocked(h types.Hash, req *blockReq) {
	if d.pendingBlocks[h] == req {
		delete(d.pendingBlocks, h)
		delete(d.softRetryExclude, h)
	}
}

// reclaimPeerRequestsLocked forgets every in-flight GetBlocksMsg of peerID so
// its hashes re-dispatch immediately and any later reply from it is unsolicited.
func (d *Downloader) reclaimPeerRequestsLocked(peerID p2p.NodeID) {
	for _, req := range d.peerBlockReqs[peerID] {
		for _, h := range req.hashes {
			d.releasePendingLocked(h, req)
		}
	}
	delete(d.peerBlockReqs, peerID)
}

// removeBlockReqLocked removes req from peerID's in-flight requests and
// reports whether it was still there.
func (d *Downloader) removeBlockReqLocked(peerID p2p.NodeID, req *blockReq) bool {
	reqs := d.peerBlockReqs[peerID]
	i := slices.Index(reqs, req)
	if i < 0 {
		return false
	}
	reqs = slices.Delete(reqs, i, i+1)
	if len(reqs) == 0 {
		delete(d.peerBlockReqs, peerID)
	} else {
		d.peerBlockReqs[peerID] = reqs
	}
	return true
}

// purgeCachedFromLocked drops every not-yet-imported block peerID delivered;
// the hashes stay in blockOrder and are fetched again from other peers.
func (d *Downloader) purgeCachedFromLocked(peerID p2p.NodeID) {
	for h, cb := range d.blockCache {
		if cb.origin == peerID {
			d.blockCacheBytes -= cb.bytes
			delete(d.blockCache, h)
		}
	}
	if d.blockCacheBytes < 0 {
		d.blockCacheBytes = 0
	}
}

// verifyDeliveredMomentum reports whether dm is the momentum its Hash names:
// the header hashes to Hash and the body is Content, 1:1 and in order. Bytes
// failing either check can never import (the verifier rejects them with
// ErrMHashInvalid or an uncommitted-body error), so a peer that serves them in
// reply to a request for Hash has forged them (LUP-184).
func verifyDeliveredMomentum(dm *nom.DetailedMomentum) error {
	m := dm.Momentum
	if got := m.ComputeHash(); got != m.Hash {
		return fmt.Errorf("%w: height %d carries hash %s but hashes to %s", ErrForgedDelivery, m.Height, m.Hash, got)
	}
	if err := verifier.VerifyDetailedContentMatch(dm); err != nil {
		return fmt.Errorf("%w: height %d hash %s: %v", ErrForgedDelivery, m.Height, m.Hash, err)
	}
	return nil
}

// deliverableItem reports whether a BlocksMsg item can answer a sync request.
// Genesis (height 1) never does: it is trusted local state that is never
// requested, and a BlocksMsg carries it stripped of its content (P6-13), so
// it is ignored rather than mistaken for a forgery.
func deliverableItem(dm *nom.DetailedMomentum) bool {
	return dm != nil && dm.Momentum != nil && dm.Momentum.Height != 1
}

// matchBlockReply matches a non-empty BlocksMsg to the oldest of reqs naming
// any delivered item's hash, and returns that request with the items it
// asked for: the first copy of each requested hash, in reply order. It
// returns a nil request when no item answers any of reqs. Only the hashes
// the items claim are compared, so nothing is hashed or verified here.
func matchBlockReply(reqs []*blockReq, blocks []*nom.DetailedMomentum) (*blockReq, []*nom.DetailedMomentum) {
	oldest := make(map[types.Hash]int, len(reqs)*MaxBlocksResponse)
	for i, req := range reqs {
		for _, h := range req.hashes {
			if _, dup := oldest[h]; !dup {
				oldest[h] = i
			}
		}
	}
	match := -1
	for _, dm := range blocks {
		if !deliverableItem(dm) {
			continue
		}
		if i, ok := oldest[dm.Momentum.Hash]; ok && (match < 0 || i < match) {
			if match = i; match == 0 {
				break
			}
		}
	}
	if match < 0 {
		return nil, nil
	}
	req := reqs[match]
	asked := make(map[types.Hash]struct{}, len(req.hashes))
	for _, h := range req.hashes {
		asked[h] = struct{}{}
	}
	taken := make([]*nom.DetailedMomentum, 0, len(req.hashes))
	for _, dm := range blocks {
		if !deliverableItem(dm) {
			continue
		}
		if _, ok := asked[dm.Momentum.Hash]; ok {
			delete(asked, dm.Momentum.Hash)
			taken = append(taken, dm)
		}
	}
	return req, taken
}

// deliverEmptyLocked handles an empty BlocksMsg from peerID. An empty reply
// names no hash, so it identifies the request it answers only when peerID has
// exactly one in flight: that request is complete and its hashes re-dispatch
// immediately. With several in flight it could answer any of them (replies
// need not arrive in request order), so none is popped: a later non-empty
// reply identifies its own request, and the others resolve on BlockHardTTL.
func (d *Downloader) deliverEmptyLocked(peerID p2p.NodeID, now time.Time) {
	reqs := d.peerBlockReqs[peerID]
	if len(reqs) == 1 {
		req := reqs[0]
		delete(d.peerBlockReqs, peerID)
		for _, h := range req.hashes {
			d.releasePendingLocked(h, req)
			if peerID != d.sessionOrigin {
				if _, cached := d.blockCache[h]; !cached {
					d.retryOnOrigin[h] = struct{}{}
				}
			}
		}
		if peerID == d.sessionOrigin && !d.originVerified {
			// Prevent tight retry spin when an unverified origin synchronously returns empty replies.
			d.originEmptyRetryAt = now.Add(BlockSoftTTL)
		}
	}
	if rec, ok := d.peers[peerID]; ok && peerID != d.sessionOrigin {
		// One request at a time from now on, so its replies stay unambiguous.
		rec.maxInflight = 1
	}
}

// DeliverBlocks accepts a BlocksMsg (0x16) reply from peerID into the bounded
// blockCache (BlockCacheLimit = 4,096 / 64 MiB soft cap). Never orphans hashes
// on cache saturation (P6-01), immediately re-queues missing tails on partial
// SoftResponseLimit replies without 9s stall or 1m peer ban (P6-04), and updates
// per-peer EWMA throughput/RTT metrics (P6-02).
//
// A reply answers one GetBlocksMsg: it is matched, by the hashes its items
// claim and before any of them is hashed or verified, to peerID's oldest
// in-flight request naming any of them, and only the first copy of each hash
// that request named is taken (LUP-184). A reply from a peer with nothing in
// flight, or naming nothing it was asked for, costs no verification and is
// ignored: it is never cached, never clears another peer's pending request
// and never feeds peerID's metrics, so no peer can plant bytes under a hash
// it was not asked for or be credited with a block it did not deliver. The
// taken items are verified outside mu, and the reply counts only if the same
// session and the same request are still live afterwards, so a request made
// meanwhile never authorizes an earlier delivery. A taken item that is not
// the momentum its hash names (verifyDeliveredMomentum) is a forged
// delivery: the reply is discarded, peerID is made ineligible, its requests
// reclaimed and its cached blocks purged in one step, and peerID alone is
// quarantined and dropped.
func (d *Downloader) DeliverBlocks(peerID p2p.NodeID, blocks []*nom.DetailedMomentum) int {
	d.mu.Lock()
	if !d.syncing || len(d.peerBlockReqs[peerID]) == 0 {
		// Nothing was asked of peerID: whatever it sent is unsolicited.
		d.mu.Unlock()
		return 0
	}
	if len(blocks) == 0 {
		d.deliverEmptyLocked(peerID, d.clock.Now())
		d.mu.Unlock()
		d.signalDeliver()
		return 0
	}
	req, taken := matchBlockReply(d.peerBlockReqs[peerID], blocks)
	if req == nil {
		// Unsolicited: nothing in this reply was requested from peerID.
		d.mu.Unlock()
		return 0
	}
	gen := d.sessionGen
	d.mu.Unlock()

	// Integrity depends only on the bytes: verify the taken items outside mu.
	var forgedErr error
	for _, dm := range taken {
		if err := d.verifyDelivered(dm); err != nil {
			forgedErr = err
			break
		}
	}

	d.mu.Lock()
	if !d.syncing || d.sessionGen != gen || !d.removeBlockReqLocked(peerID, req) {
		// The session or the request ended while the reply was verified
		// (reclaimed, timed out, answered): the reply no longer answers anything.
		d.mu.Unlock()
		return 0
	}
	now := d.clock.Now()

	if forgedErr != nil {
		// LUP-184: peerID answered a request for a hash with bytes that are
		// not that momentum. Hold it against peerID alone, in one step under
		// mu so no dispatch can pick it in between: back it off, discard the
		// reply, return every hash it was asked for to the queue, drop the
		// blocks it delivered before, and never touch another peer's requests.
		if rec, ok := d.peers[peerID]; ok {
			rec.unproductiveUntil = now.Add(UnproductivePeerBackoff)
		}
		for _, h := range req.hashes {
			d.releasePendingLocked(h, req)
		}
		d.reclaimPeerRequestsLocked(peerID)
		d.purgeCachedFromLocked(peerID)
		if peerID == d.sessionOrigin {
			d.originRejected = true
		}
		d.mu.Unlock()
		if d.cfg.Logger != nil {
			d.cfg.Logger.Warn("sync peer delivered a forged momentum",
				"peer", peerID.ShortHex(),
				"err", forgedErr.Error(),
			)
		}
		d.rejectPeer(peerID, forgedErr)
		d.signalDeliver()
		return 0
	}

	added := 0
	for _, dm := range taken {
		h := dm.Momentum.Hash
		if _, wanted := d.hashQueueSet[h]; !wanted {
			continue
		}

		if _, exists := d.blockCache[h]; exists {
			// A hedged duplicate: the other requested peer answered first.
			d.releasePendingLocked(h, req)
			delete(d.softRetryExclude, h)
			delete(d.retryOnOrigin, h)
			continue
		}

		dmSize := estimateDetailedMomentumBytes(dm)
		overCount := len(d.blockCache) >= BlockCacheLimit
		overBytes := d.blockCacheBytes+dmSize > BlockCacheMaxBytes && len(d.blockCache) >= HeadOfLinePrioritySlots
		if overCount || overBytes {
			// P6-01: Check cache capacity BEFORE removing pendingBlocks; evict a
			// strictly higher-height cached block if available so lower heights
			// never starve! If all cached blocks are closer to the frontier, leave
			// h uncached and clear pendingBlocks so blockOrder naturally re-fetches h.
			if !d.evictHighestCachedLocked(dm.Momentum.Height) {
				d.releasePendingLocked(h, req)
				continue
			}
		}

		d.blockCache[h] = cachedBlock{
			dm:     dm,
			height: dm.Momentum.Height,
			origin: peerID,
			bytes:  dmSize,
		}
		d.blockCacheBytes += dmSize
		d.releasePendingLocked(h, req)
		delete(d.softRetryExclude, h)
		delete(d.retryOnOrigin, h)
		added++
	}

	// P6-04: The matched request is complete: clear pendingBlocks for any
	// unreturned tail hashes (e.g., SoftResponseLimit 2 MiB truncation) so they
	// re-dispatch immediately without a 9s stall or 1-minute peer penalty!
	for _, h := range req.hashes {
		if _, cached := d.blockCache[h]; !cached {
			d.releasePendingLocked(h, req)
		}
	}
	// Update peer EWMA RTT, throughput, and adaptive pipelining cap (P6-02),
	// counting the distinct hashes peerID was asked for and answered, so
	// repeated copies of one hash earn no extra credit.
	solicited := len(taken)
	if rec, ok := d.peers[peerID]; ok {
		rtt := now.Sub(req.sentAt)
		if rtt < time.Millisecond {
			rtt = time.Millisecond
		}
		rec.rttEwma = (rec.rttEwma*3 + rtt) / 4
		secs := rtt.Seconds()
		if secs < 0.001 {
			secs = 0.001
		}
		instRate := float64(solicited) / secs
		rec.rateEwma = rec.rateEwma*0.7 + instRate*0.3
		rec.consecutiveTimeouts = 0
		rec.lastDeliveredAt = now
		if solicited >= len(req.hashes) && rec.rttEwma <= 300*time.Millisecond {
			if rec.maxInflight < MaxPeerMaxInflight {
				rec.maxInflight++
			}
			if rec.batchCap < MaxBlocksResponse {
				rec.batchCap = min(MaxBlocksResponse, rec.batchCap+16)
			}
		} else if solicited < len(req.hashes)/2 && solicited >= 1 {
			// Peer hit SoftResponseLimit early; gently tune batchCap toward observed sweet spot.
			rec.batchCap = max(1, (rec.batchCap+solicited)/2)
		}
	}

	if added > 0 {
		d.sessionProgress = now
	}
	d.mu.Unlock()

	d.signalDeliver()
	return added
}

// SelectSyncPeer selects the highest-TD eligible peer (skipping quarantined
// peers and peers in 1-minute unproductive backoff), breaking ties using fair
// round-robin turn rotation (spec/08 §2.2).
func (d *Downloader) SelectSyncPeer() (SyncPeer, uint64, bool) {
	var curH uint64
	if d.cfg.CurrentHead != nil {
		_, curH = d.cfg.CurrentHead()
	}

	d.mu.Lock()
	defer d.mu.Unlock()

	now := d.clock.Now()
	n := len(d.peerOrder)
	if n == 0 {
		return nil, 0, false
	}

	var best SyncPeer
	var bestH uint64
	bestIdx := -1
	for off := 0; off < n; off++ {
		idx := (d.turn + off) % n
		id := d.peerOrder[idx]
		rec, ok := d.peers[id]
		if !ok {
			continue
		}
		if d.cfg.Quarantine != nil && d.cfg.Quarantine.IsQuarantined(id) {
			continue
		}
		if now.Before(rec.unproductiveUntil) {
			continue
		}
		_, h := rec.peer.Head()
		if h > curH && (best == nil || h > bestH) {
			best = rec.peer
			bestH = h
			bestIdx = idx
		}
	}
	if best == nil {
		return nil, 0, false
	}
	d.turn = (bestIdx + 1) % n
	return best, bestH, true
}

// nextHealthyPeerLocked selects an eligible non-quarantined, non-backed-off
// peer advertising at least minHeight that has available per-peer in-flight
// capacity (P6-02). Spreads work across least-loaded peers first (using d.turn
// round-robin for fair fanout and exploration of newly connected peers), while
// fast peers naturally drain more chunks per second via higher maxInflight and
// faster completion.
func (d *Downloader) nextHealthyPeerLocked(exclude p2p.NodeID, minHeight uint64) (SyncPeer, int) {
	n := len(d.peerOrder)
	if n == 0 {
		return nil, 0
	}
	now := d.clock.Now()
	var (
		bestPeer   SyncPeer
		bestCap    int
		bestIdx    = -1
		bestInf    int
		bestSlow   bool
		fastestRTT = time.Hour
	)
	for _, id := range d.peerOrder {
		if rec, ok := d.peers[id]; ok && !rec.lastDeliveredAt.IsZero() && rec.rttEwma < fastestRTT {
			fastestRTT = rec.rttEwma
		}
	}
	slowThreshold := fastestRTT * 4
	if slowThreshold < 400*time.Millisecond {
		slowThreshold = 400 * time.Millisecond
	}

	for off := 0; off < n; off++ {
		idx := (d.turn + off) % n
		id := d.peerOrder[idx]
		if !exclude.IsZero() && id == exclude {
			continue
		}
		rec, ok := d.peers[id]
		if !ok {
			continue
		}
		if d.cfg.Quarantine != nil && d.cfg.Quarantine.IsQuarantined(id) {
			continue
		}
		if now.Before(rec.unproductiveUntil) {
			continue
		}
		if minHeight > 0 {
			_, headH := rec.peer.Head()
			if headH < minHeight {
				continue
			}
		}
		inflight := len(d.peerBlockReqs[id])
		maxInf := rec.maxInflight
		if maxInf <= 0 {
			maxInf = DefaultPeerMaxInflight
		}
		if inflight >= maxInf {
			continue
		}
		isSlow := !rec.lastDeliveredAt.IsZero() && rec.rttEwma > slowThreshold
		// Prefer non-slow peers first, then fewest in-flight requests (round-robin tie-break via d.turn).
		if bestPeer == nil || (!isSlow && bestSlow) || (isSlow == bestSlow && inflight < bestInf) {
			bestPeer = rec.peer
			bestCap = rec.batchCap
			if bestCap <= 0 {
				bestCap = MaxBlocksResponse
			}
			bestIdx = idx
			bestInf = inflight
			bestSlow = isSlow
		}
	}
	if bestPeer == nil {
		return nil, 0
	}
	d.turn = (bestIdx + 1) % n
	return bestPeer, bestCap
}

func (d *Downloader) clearSessionQueuesLocked() {
	d.sessionGen++
	d.headerQueue = nil
	d.blockOrder = nil
	clear(d.hashQueueSet)
	clear(d.inFlightImportSet)
	clear(d.pendingBlocks)
	clear(d.peerBlockReqs)
	clear(d.softRetryExclude)
	clear(d.retryOnOrigin)
	clear(d.blockCache)
	d.blockCacheBytes = 0
}

func (d *Downloader) resetSessionLocked() {
	d.syncing = false
	d.sessionOrigin = p2p.NodeID{}
	d.sessionOriginPeer = nil
	d.ancestorOverlapRefreshed = false
	d.originRejected = false
	d.originDisconnected = false
	d.originVerified = false
	d.originEmptyRetryAt = time.Time{}
	d.originHeaderTimeouts = 0
	d.targetHeight = 0
	d.clearSessionQueuesLocked()
}

func (d *Downloader) dropSessionOrigin(origin SyncPeer, reason p2p.DiscReason) {
	if origin == nil {
		return
	}
	d.MarkUnproductive(origin.ID())
	origin.Disconnect(reason)
	if d.cfg.OnDropPeer != nil {
		d.cfg.OnDropPeer(origin.ID(), reason)
	}
}

// dropPeer backs off and disconnects peerID, the peer a sync failure belongs to.
func (d *Downloader) dropPeer(peerID p2p.NodeID, reason p2p.DiscReason) {
	if peerID.IsZero() {
		return
	}
	d.mu.Lock()
	var p SyncPeer
	if rec, ok := d.peers[peerID]; ok {
		p = rec.peer
		rec.unproductiveUntil = d.clock.Now().Add(UnproductivePeerBackoff)
	} else if peerID == d.sessionOrigin {
		p = d.sessionOriginPeer
	}
	d.mu.Unlock()
	if p != nil {
		p.Disconnect(reason)
	}
	if d.cfg.OnDropPeer != nil {
		d.cfg.OnDropPeer(peerID, reason)
	}
}

// rejectPeer quarantines and drops peerID for a forged delivery (LUP-184), as
// ReorgManager would had the bytes reached import.
func (d *Downloader) rejectPeer(peerID p2p.NodeID, cause error) {
	if d.cfg.Quarantine != nil {
		var addr string
		if d.cfg.PeerAddr != nil {
			addr = d.cfg.PeerAddr(peerID)
		}
		d.cfg.Quarantine.QuarantinePeer(peerID, addr, cause.Error())
	}
	d.dropPeer(peerID, p2p.DiscUselessPeer)
}

type asyncReadyChunk struct {
	batch  []*nom.DetailedMomentum
	hashes []types.Hash
	attr   BatchAttribution
}

type asyncPreChunk struct {
	batch  []*nom.DetailedMomentum
	pre    []*pipeline.PreverifiedDetailed
	hashes []types.Hash
	attr   BatchAttribution
}

type asyncImportResult struct {
	outcome ReorgOutcome
	hashes  []types.Hash
	err     error
}

// settleImport treats a chunk the local chain already holds in full (its
// momentums imported meanwhile, e.g. from gossip) as completed progress: it is
// nobody's failure, and the session goes on with the next chunk.
func settleImport(outcome ReorgOutcome, err error) (ReorgOutcome, error) {
	if errors.Is(err, ErrBatchAlreadyCanonical) {
		return outcome, nil
	}
	return outcome, err
}

type sessionImporter struct {
	tg      *common.TaskGroup
	readyCh chan asyncReadyChunk
	resCh   chan asyncImportResult
	closed  bool
}

func (d *Downloader) startSessionImporter(parentCtx context.Context) *sessionImporter {
	imp := &sessionImporter{
		tg:      common.NewTaskGroup(parentCtx),
		readyCh: make(chan asyncReadyChunk, ImportPipelineDepth),
		resCh:   make(chan asyncImportResult, ImportPipelineDepth+1),
	}

	if d.cfg.PreverifyBatch != nil && d.cfg.ImportPreverified != nil {
		preCh := make(chan asyncPreChunk, ImportPipelineDepth)
		// Stage 2: Parallel stateless pre-verification outside L1 AcquireInsert() (P6-08).
		imp.tg.Go(func(sctx context.Context) {
			defer close(preCh)
			for {
				select {
				case <-sctx.Done():
					return
				case item, ok := <-imp.readyCh:
					if !ok {
						return
					}
					pre, err := d.cfg.PreverifyBatch(sctx, item.batch)
					if err != nil {
						select {
						case imp.resCh <- asyncImportResult{hashes: item.hashes, err: err}:
						case <-sctx.Done():
						}
						d.signalDeliver()
						return
					}
					select {
					case preCh <- asyncPreChunk{batch: item.batch, pre: pre, hashes: item.hashes, attr: item.attr}:
					case <-sctx.Done():
						return
					}
				}
			}
		})
		// Stage 3/4: Prefetch + deterministic single-writer coalesced commit (P6-08).
		imp.tg.Go(func(sctx context.Context) {
			for item := range preCh {
				if sctx.Err() != nil {
					return
				}
				outcome, err := settleImport(d.cfg.ImportPreverified(sctx, item.attr, item.pre))
				select {
				case imp.resCh <- asyncImportResult{outcome: outcome, hashes: item.hashes, err: err}:
				case <-sctx.Done():
					return
				}
				d.signalDeliver()
				if err != nil {
					return
				}
			}
		})
	} else {
		// Direct async Stage-4 importer when custom ImportBatch callback is provided.
		imp.tg.Go(func(sctx context.Context) {
			for {
				select {
				case <-sctx.Done():
					return
				case item, ok := <-imp.readyCh:
					if !ok {
						return
					}
					outcome, err := settleImport(d.cfg.ImportBatch(sctx, item.attr, item.batch))
					select {
					case imp.resCh <- asyncImportResult{outcome: outcome, hashes: item.hashes, err: err}:
					case <-sctx.Done():
						return
					}
					d.signalDeliver()
					if err != nil {
						return
					}
				}
			}
		})
	}
	return imp
}

func (si *sessionImporter) stop() {
	if si == nil {
		return
	}
	si.tg.Stop()
}

// SynchroniseWith runs one complete windowed sync session anchored on origin
// with capacity-reserved multi-peer block fetching (cached+inFlight <= 4,096),
// HoL priority, instant partial-reply recovery, FIFO header pipelining, and
// async Stage-1 -> Stage-2 -> Stage-3/4 overlap (P6-01..P6-11).
func (d *Downloader) SynchroniseWith(ctx context.Context, origin SyncPeer) error {
	if origin == nil {
		return ErrSyncNoPeers
	}
	if ctx == nil {
		ctx = context.Background()
	}

	var curH uint64
	if d.cfg.CurrentHead != nil {
		_, curH = d.cfg.CurrentHead()
	}
	_, targetH := origin.Head()
	if targetH <= curH {
		return nil
	}

	d.mu.Lock()
	if d.syncing {
		d.mu.Unlock()
		return ErrSyncBusy
	}
	now := d.clock.Now()
	d.syncing = true
	d.sessionOrigin = origin.ID()
	d.sessionOriginPeer = origin
	d.sessionStarted = now
	d.sessionProgress = now
	d.ancestorOverlapRefreshed = false
	d.originRejected = false
	d.originDisconnected = false
	d.originVerified = false
	d.originEmptyRetryAt = time.Time{}
	d.originHeaderTimeouts = 0
	d.targetHeight = targetH
	d.nextHeaderH = curH + 1
	if d.nextHeaderH == 0 {
		d.nextHeaderH = 1
	}
	d.clearSessionQueuesLocked()
	d.mu.Unlock()

	var imp *sessionImporter
	hasImporter := d.cfg.ImportBatch != nil || (d.cfg.PreverifyBatch != nil && d.cfg.ImportPreverified != nil)
	if hasImporter {
		imp = d.startSessionImporter(ctx)
	}

	defer func() {
		if imp != nil {
			imp.stop()
		}
		d.mu.Lock()
		d.resetSessionLocked()
		d.mu.Unlock()
	}()

	backedUpForReorg := false
	inFlightChunks := 0
	sessionImported := 0
	ticker := time.NewTicker(50 * time.Millisecond)
	defer ticker.Stop()

	drainImportResults := func() (rewound bool, retErr error) {
		if imp == nil {
			return false, nil
		}
		for {
			select {
			case res := <-imp.resCh:
				inFlightChunks--
				d.mu.Lock()
				for _, h := range res.hashes {
					delete(d.inFlightImportSet, h)
				}
				if res.outcome.Imported > 0 {
					sessionImported += res.outcome.Imported
					d.originVerified = true
					d.sessionProgress = d.clock.Now()
				} else if res.err == nil {
					d.sessionProgress = d.clock.Now()
				}
				d.mu.Unlock()
				if res.outcome.Imported > 0 {
					d.MarkCanonicalProgress(res.outcome.NewHeight)
				}
				if res.err != nil {
					if errors.Is(res.err, chain.ErrCanonicalStateUncertain) || errors.Is(res.err, chain.ErrUnknownActiveSpork) {
						if d.cfg.OnFatalError != nil {
							d.cfg.OnFatalError(res.err)
						}
						return false, res.err
					}
					if IsImportDeferred(res.err) || errors.Is(res.err, context.Canceled) || errors.Is(res.err, context.DeadlineExceeded) {
						return false, res.err
					}
					if d.cfg.CurrentHead != nil {
						_, curH = d.cfg.CurrentHead()
					}
					if errors.Is(res.err, ErrBatchMisplaced) && !backedUpForReorg && curH > 1 {
						backedUpForReorg = true
						imp.stop()
						inFlightChunks = 0
						rewind := uint64(2)
						if curH > MaxSideChainRollback {
							rewind = curH - MaxSideChainRollback + 1
						}
						d.mu.Lock()
						d.clearSessionQueuesLocked()
						d.originVerified = false
						d.originHeaderTimeouts = 0
						d.originEmptyRetryAt = time.Time{}
						d.nextHeaderH = rewind
						d.sessionProgress = d.clock.Now()
						d.mu.Unlock()
						imp = d.startSessionImporter(ctx)
						return true, nil
					}
					// Batch rejection drops ONLY the peer it belongs to (spec/09 §3.7,
					// LUP-184): the session origin for a verdict its hash list
					// decides, otherwise the deliverer of the failing momentum. A
					// failure no peer is answerable for drops nobody.
					switch culprit := importFailureCulprit(origin.ID(), res.err); {
					case culprit == origin.ID():
						d.dropSessionOrigin(origin, p2p.DiscUselessPeer)
						return false, errors.Join(ErrSyncOriginRejected, res.err)
					case !culprit.IsZero():
						d.dropPeer(culprit, p2p.DiscUselessPeer)
						return false, errors.Join(ErrSyncPeerRejected, res.err)
					default:
						return false, res.err
					}
				}
			default:
				return false, nil
			}
		}
	}

	for {
		if err := ctx.Err(); err != nil {
			return ErrSyncCancelled
		}

		// 0. Drain any completed async Stage-2/3/4 import results first.
		rewound, impErr := drainImportResults()
		if impErr != nil {
			return impErr
		}
		if rewound {
			continue
		}

		// 1. Check current frontier against session targetHeight.
		if d.cfg.CurrentHead != nil {
			_, curH = d.cfg.CurrentHead()
		}
		if curH >= targetH && inFlightChunks == 0 {
			d.mu.Lock()
			d.everSynced = true
			d.mu.Unlock()
			return nil
		}

		// 2. Check stall timeout (36s), origin disconnect, and request TTLs.
		now = d.clock.Now()
		d.mu.Lock()
		if d.originRejected {
			d.mu.Unlock()
			return ErrSyncOriginRejected
		}
		if d.originDisconnected && inFlightChunks == 0 && len(d.blockOrder) == 0 {
			d.mu.Unlock()
			return ErrSyncStalled
		}
		if inFlightChunks > 0 {
			// Local Stage-2/3/4 import is actively processing downloaded chunks:
			// pause the peer stall clock so local CPU/disk work never triggers
			// ErrSyncStalled or penalizes an honest origin peer.
			d.sessionProgress = now
		}
		if now.Sub(d.sessionProgress) >= StallTimeout {
			// P6-11: Do not apply a 60s backoff when only 1 peer is available
			// or after recoverable partial progress on a lone peer.
			peerCount := len(d.peers)
			d.mu.Unlock()
			if peerCount > 1 || sessionImported == 0 {
				if peerCount > 1 {
					d.MarkUnproductive(origin.ID())
				}
			}
			return ErrSyncStalled
		}

		// P6-05: Detect expired header slots without overwriting live FIFO TCP slots!
		for _, slot := range d.headerQueue {
			if !slot.expired && now.Sub(slot.sentAt) >= HashTTL {
				slot.expired = true
				if slot.peerID == origin.ID() {
					d.originHeaderTimeouts++
				}
			}
		}
		// If origin failed to answer consecutive header slots or left the oldest
		// header request unanswered for >= 2*HashTTL while our window is dry, fail fast!
		oldestHdrStalled := len(d.headerQueue) > 0 && now.Sub(d.headerQueue[0].sentAt) >= 2*HashTTL
		if (d.originHeaderTimeouts >= 2 || oldestHdrStalled) && len(d.blockOrder) == 0 && inFlightChunks == 0 {
			peerCount := len(d.peers)
			d.mu.Unlock()
			if peerCount > 1 {
				d.MarkUnproductive(origin.ID())
			}
			return ErrSyncStalled
		}

		// P6-04: Process BlockSoftTTL (3s) & BlockHardTTL (9s) per unique in-flight request!
		for pid, reqs := range d.peerBlockReqs {
			kept := reqs[:0]
			for _, req := range reqs {
				age := now.Sub(req.sentAt)
				if age >= BlockHardTTL {
					for _, h := range req.hashes {
						d.releasePendingLocked(h, req)
					}
					if rec, ok := d.peers[pid]; ok {
						rec.consecutiveTimeouts++
						rec.maxInflight = 1
						// P6-11: Only apply 1m backoff when multiple peers exist and peer
						// hasn't delivered blocks recently.
						if len(d.peers) > 1 && now.Sub(rec.lastDeliveredAt) >= BlockHardTTL {
							rec.unproductiveUntil = now.Add(UnproductivePeerBackoff)
						}
					}
					continue
				}
				if age >= BlockSoftTTL && !req.softRe {
					req.softRe = true
					// Re-enable ALL still-missing hashes in req for hedged dispatch to another peer!
					for _, h := range req.hashes {
						if _, cached := d.blockCache[h]; !cached {
							d.softRetryExclude[h] = req.peerID
						}
					}
				}
				kept = append(kept, req)
			}
			if len(kept) == 0 {
				delete(d.peerBlockReqs, pid)
			} else {
				d.peerBlockReqs[pid] = kept
			}
		}

		// 3. Pipeline bounded header requests strictly FIFO (P6-02, P6-05):
		//    - While !originVerified: at most 1 slot (512 hashes) so bad origins don't race ahead.
		//    - Once verified: up to HeaderWindowPipelines (4) x 512, capped at HeaderLookaheadCap (8,192).
		type hdrDispatch struct {
			peer  SyncPeer
			fromH uint64
			count uint64
		}
		var hdrJobs []hdrDispatch
		maxHdrSlots := HeaderWindowPipelines
		maxLookahead := HeaderLookaheadCap
		if !d.originVerified {
			maxHdrSlots = 1
			maxLookahead = MaxHashFetch
		}
		inflightHdrHashes := 0
		hasExpiredHdr := false
		for _, slot := range d.headerQueue {
			inflightHdrHashes += int(slot.count)
			if slot.expired {
				hasExpiredHdr = true
			}
		}
		for !d.originDisconnected &&
			!hasExpiredHdr &&
			len(d.headerQueue) < maxHdrSlots &&
			d.nextHeaderH <= targetH &&
			len(d.blockOrder)+inflightHdrHashes < maxLookahead &&
			len(d.blockOrder)+inflightHdrHashes < MaxQueuedHashes {
			fromH := d.nextHeaderH
			count := uint64(MaxHashFetch)
			if remain := targetH - fromH + 1; remain < count {
				count = remain
			}
			d.headerQueue = append(d.headerQueue, &headerSlot{
				fromHeight: fromH,
				count:      count,
				peerID:     origin.ID(),
				sentAt:     now,
			})
			d.nextHeaderH += count
			inflightHdrHashes += int(count)
			hdrJobs = append(hdrJobs, hdrDispatch{peer: origin, fromH: fromH, count: count})
		}

		// 4. Promote originVerified once blockOrder[0] is delivered by origin.
		if !d.originVerified && len(d.blockOrder) > 0 {
			h0 := d.blockOrder[0].hash
			if cb, ok := d.blockCache[h0]; ok && cb.origin == origin.ID() {
				d.originVerified = true
			}
		}

		// 5. Capacity-reserved, height-ordered block dispatch with HoL priority (P6-01..P6-04):
		//    - Leading HeadOfLinePrioritySlots (512) are NEVER throttled by BlockThrottleThreshold (P6-03).
		//    - Non-HoL dispatches strictly respect cached + inFlight <= BlockCacheLimit (4,096) & 64 MiB cap (P6-02).
		//    - Per-peer in-flight requests bounded by peer.maxInflight (1..4) (P6-02).
		type blkDispatch struct {
			peer   SyncPeer
			hashes []types.Hash
		}
		var blkJobs []blkDispatch

		if len(d.blockOrder) > 0 && (!(!d.originVerified && now.Before(d.originEmptyRetryAt))) {
			scanLimit := len(d.blockOrder)
			if !d.originVerified {
				if scanLimit > MaxBlocksResponse {
					scanLimit = MaxBlocksResponse
				}
			} else if scanLimit > BlockCacheLimit {
				scanLimit = BlockCacheLimit
			}

			// Collect eligible hashes in strict ascending height order.
			pos := 0
			for pos < scanLimit {
				inHoL := pos < HeadOfLinePrioritySlots
				if !inHoL {
					if len(d.blockCache) >= BlockThrottleThreshold ||
						len(d.blockCache)+len(d.pendingBlocks) >= BlockCacheLimit ||
						d.blockCacheBytes >= BlockCacheMaxBytes {
						break
					}
				}

				// Find next needed (uncached, non-pending OR soft-retryable) hash at or after pos.
				var (
					chunk       []types.Hash
					maxH        uint64
					forceOrigin = !d.originVerified
					excludePeer p2p.NodeID
				)

				// Reserve capacity for this chunk.
				chunkCap := MaxBlocksResponse
				if !inHoL {
					remCap := BlockCacheLimit - (len(d.blockCache) + len(d.pendingBlocks))
					if remCap <= 0 {
						break
					}
					if remCap < chunkCap {
						chunkCap = remCap
					}
				}

				// First probe which peer will own this chunk so we respect its adaptive batchCap.
				scanStart := pos
				var chunkNextPos []int
				for pos < scanLimit && len(chunk) < chunkCap {
					qh := d.blockOrder[pos]
					pos++
					if _, cached := d.blockCache[qh.hash]; cached {
						continue
					}
					_, isPending := d.pendingBlocks[qh.hash]
					slowPeer, isSoftRetry := d.softRetryExclude[qh.hash]
					if isPending && !isSoftRetry {
						continue
					}
					if _, mustOrig := d.retryOnOrigin[qh.hash]; mustOrig {
						forceOrigin = true
					}
					if isSoftRetry && excludePeer.IsZero() {
						excludePeer = slowPeer
					}
					if qh.height > maxH {
						maxH = qh.height
					}
					chunk = append(chunk, qh.hash)
					chunkNextPos = append(chunkNextPos, pos)
					if !d.originVerified && len(chunk) >= MaxBlocksResponse {
						break
					}
				}
				if len(chunk) == 0 {
					break
				}

				var (
					p       SyncPeer
					peerCap int
				)
				if forceOrigin {
					if len(d.peerBlockReqs[origin.ID()]) < MaxPeerMaxInflight {
						p = origin
						peerCap = MaxBlocksResponse
					}
				} else {
					p, peerCap = d.nextHealthyPeerLocked(excludePeer, maxH)
					if p == nil && !excludePeer.IsZero() {
						// No alternate peer available; do not re-hit slowPeer immediately unless HardTTL expires.
						pos = scanStart
						break
					}
					if p == nil && len(d.peerBlockReqs[origin.ID()]) < MaxPeerMaxInflight {
						p = origin
						peerCap = MaxBlocksResponse
					}
				}
				if p == nil {
					// All eligible peers are currently at their per-peer in-flight cap (P6-02).
					break
				}
				if peerCap > 0 && len(chunk) > peerCap {
					// Respect peer's adaptive batchCap; resume scan strictly after the last included hash.
					chunk = chunk[:peerCap]
					pos = chunkNextPos[peerCap-1]
				}

				req := &blockReq{peerID: p.ID(), hashes: chunk, sentAt: now}
				d.peerBlockReqs[p.ID()] = append(d.peerBlockReqs[p.ID()], req)
				for _, h := range chunk {
					d.pendingBlocks[h] = req
					delete(d.softRetryExclude, h)
					delete(d.retryOnOrigin, h)
				}
				blkJobs = append(blkJobs, blkDispatch{peer: p, hashes: chunk})

				// While !originVerified, dispatch only 1 initial chunk strictly to origin.
				if !d.originVerified {
					break
				}
			}
		}

		// 6. Extract contiguous ready blocks in strict height order (up to MaxBlockProcess = 256)
		//    and hand off to async Stage-2 -> Stage-3/4 importer (P6-08).
		var (
			ready       []*nom.DetailedMomentum
			readyHashes []types.Hash
			readyFrom   []p2p.NodeID
		)
		canSubmit := imp != nil && len(imp.readyCh) < cap(imp.readyCh) && (d.originVerified || inFlightChunks == 0)
		if canSubmit && len(d.blockOrder) > 0 {
			readyCount := 0
			for readyCount < len(d.blockOrder) && len(ready) < MaxBlockProcess {
				h := d.blockOrder[readyCount].hash
				cb, ok := d.blockCache[h]
				if !ok {
					break
				}
				ready = append(ready, cb.dm)
				readyHashes = append(readyHashes, h)
				readyFrom = append(readyFrom, cb.origin)
				readyCount++
			}
			if readyCount > 0 {
				for i := 0; i < readyCount; i++ {
					h := d.blockOrder[i].hash
					if cb, ok := d.blockCache[h]; ok {
						d.blockCacheBytes -= cb.bytes
						delete(d.blockCache, h)
					}
					delete(d.hashQueueSet, h)
					delete(d.pendingBlocks, h)
					delete(d.softRetryExclude, h)
					delete(d.retryOnOrigin, h)
					d.inFlightImportSet[h] = struct{}{}
				}
				if d.blockCacheBytes < 0 {
					d.blockCacheBytes = 0
				}
				d.blockOrder = d.blockOrder[readyCount:]
				// Compact backing array to prevent monotonic slice memory growth.
				if len(d.blockOrder) == 0 {
					d.blockOrder = nil
				} else if cap(d.blockOrder) > 4096 && len(d.blockOrder) < cap(d.blockOrder)/4 {
					compacted := make([]queuedHash, len(d.blockOrder))
					copy(compacted, d.blockOrder)
					d.blockOrder = compacted
				}
			}
		}
		d.mu.Unlock()

		// Issue network requests strictly outside mu (Unlock-Before-Callback Law).
		for _, job := range hdrJobs {
			if err := job.peer.RequestHashesFromNumber(job.fromH, job.count); err != nil {
				d.mu.Lock()
				for i, slot := range d.headerQueue {
					if slot.peerID == job.peer.ID() && slot.fromHeight == job.fromH {
						d.headerQueue = slices.Delete(d.headerQueue, i, i+1)
						break
					}
				}
				if job.fromH < d.nextHeaderH {
					d.nextHeaderH = job.fromH
				}
				peerCount := len(d.peers)
				d.mu.Unlock()
				if peerCount > 1 {
					d.MarkUnproductive(job.peer.ID())
				}
				return err
			}
		}
		d.mu.Lock()
		rejectedAfterHdr := d.originRejected
		d.mu.Unlock()
		if rejectedAfterHdr {
			return ErrSyncOriginRejected
		}
		for _, job := range blkJobs {
			if err := job.peer.RequestBlocks(job.hashes); err != nil {
				d.mu.Lock()
				if reqs := d.peerBlockReqs[job.peer.ID()]; len(reqs) > 0 {
					for i := len(reqs) - 1; i >= 0; i-- {
						if len(reqs[i].hashes) == len(job.hashes) && len(job.hashes) > 0 && reqs[i].hashes[0] == job.hashes[0] {
							req := reqs[i]
							reqs = slices.Delete(reqs, i, i+1)
							if len(reqs) == 0 {
								delete(d.peerBlockReqs, job.peer.ID())
							} else {
								d.peerBlockReqs[job.peer.ID()] = reqs
							}
							for _, h := range req.hashes {
								if d.pendingBlocks[h] == req {
									delete(d.pendingBlocks, h)
								}
							}
							break
						}
					}
				}
				peerCount := len(d.peers)
				d.mu.Unlock()
				if peerCount > 1 {
					d.MarkUnproductive(job.peer.ID())
				}
			}
		}

		// Hand off ready chunk asynchronously to Stage 2 -> Stage 3/4 (P6-08)!
		if len(ready) > 0 && imp != nil {
			select {
			case imp.readyCh <- asyncReadyChunk{
				batch:  ready,
				hashes: readyHashes,
				attr:   BatchAttribution{Session: origin.ID(), Deliverers: readyFrom},
			}:
				inFlightChunks++
				// Immediately loop back so Stage-1 keeps fetching while Stage-2/3/4 run!
				continue
			case <-ctx.Done():
				return ErrSyncCancelled
			}
		}

		select {
		case <-ctx.Done():
			return ErrSyncCancelled
		case <-d.deliverNotify:
		case <-ticker.C:
		}
	}
}

// importFailureCulprit returns the peer a failed sync import belongs to, or
// the zero NodeID when it belongs to nobody (LUP-184):
//   - a *SideChainRejected names it (BatchAttribution.culprit);
//   - ErrBatchMisplaced / ErrBatchInconclusive are decided by the session's
//     hash list over momentums verified at delivery: the session origin;
//   - ErrBatchAlreadyCanonical is nobody's fault (settleImport);
//   - any other error (local store or I/O failure, ErrVerifierInternal,
//     Stage-2 internals) says nothing about any peer: nobody is dropped,
//     whoever delivered the chunk.
func importFailureCulprit(sessionOrigin p2p.NodeID, err error) p2p.NodeID {
	if rej, ok := IsSideChainRejected(err); ok && !rej.OriginPeer.IsZero() {
		return rej.OriginPeer
	}
	if errors.Is(err, ErrBatchAlreadyCanonical) {
		return p2p.NodeID{}
	}
	if errors.Is(err, ErrBatchMisplaced) || errors.Is(err, ErrBatchInconclusive) {
		return sessionOrigin
	}
	return p2p.NodeID{}
}

func (d *Downloader) syncLoop(ctx context.Context) {
	ticker := time.NewTicker(250 * time.Millisecond)
	defer ticker.Stop()

	for {
		select {
		case <-ctx.Done():
			return
		case <-d.deliverNotify:
		case <-ticker.C:
		}

		peer, targetH, ok := d.SelectSyncPeer()
		if !ok {
			continue
		}
		if err := d.SynchroniseWith(ctx, peer); err != nil &&
			!errors.Is(err, ErrSyncCancelled) &&
			!errors.Is(err, context.Canceled) &&
			d.cfg.Logger != nil {
			d.cfg.Logger.Warn("sync session ended with error",
				"peer", peer.ID().ShortHex(),
				"targetHeight", targetH,
				"err", err.Error(),
			)
		}
	}
}
