package protocol

import (
	"context"
	"errors"
	"math"
	"slices"
	"sync"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/protocol/pipeline"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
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
	ErrSyncCancelled      = errors.New("protocol: sync cancelled")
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
	// ImportBatch imports a contiguous batch attributed to originPeer (ReorgManager.ApplyBatch).
	ImportBatch func(ctx context.Context, origin p2p.NodeID, batch []*nom.DetailedMomentum) (ReorgOutcome, error)
	// PreverifyBatch optionally runs Stage-2 stateless pre-verification outside L1
	// concurrently with Stage-1 fetching and Stage-4 commits (P6-08).
	PreverifyBatch func(ctx context.Context, batch []*nom.DetailedMomentum) ([]*pipeline.PreverifiedDetailed, error)
	// ImportPreverified optionally imports a Stage-2 pre-verified batch (ReorgManager.ApplyBatchPreverified).
	ImportPreverified func(ctx context.Context, origin p2p.NodeID, pre []*pipeline.PreverifiedDetailed) (ReorgOutcome, error)
	// Quarantine optionally filters quarantined peers from sync selection.
	Quarantine *PeerQuarantine
	// MinPeers is the minimum peer count before transitioning out of NotEnoughPeers.
	MinPeers int
	// OnDropPeer is called when a session origin peer is dropped on batch rejection.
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
	origin p2p.NodeID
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
		if reqs := d.peerBlockReqs[peerID]; len(reqs) > 0 {
			for _, req := range reqs {
				for _, h := range req.hashes {
					if d.pendingBlocks[h] == req {
						delete(d.pendingBlocks, h)
					}
					delete(d.softRetryExclude, h)
				}
			}
			delete(d.peerBlockReqs, peerID)
		}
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

// insertOrderedHashLocked inserts h at height into the strictly ascending
// blockOrder, reporting false (and leaving blockOrder untouched) when height is
// already occupied.
func (d *Downloader) insertOrderedHashLocked(h types.Hash, height uint64) bool {
	item := queuedHash{hash: h, height: height}
	n := len(d.blockOrder)
	if n == 0 || height > d.blockOrder[n-1].height {
		d.blockOrder = append(d.blockOrder, item)
		return true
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
		return false
	}
	d.blockOrder = slices.Insert(d.blockOrder, idx, item)
	return true
}

// requeueDeferredLocked hands momentums that the session importer accepted but
// did not commit (the suffix of a chunk that returned *ImportDeferredError,
// plus every chunk queued behind it) back to the session window as cached,
// queued blocks. They are therefore neither re-fetched from peers nor lost, and
// import again in height order once the deferral expires (LUP-193).
func (d *Downloader) requeueDeferredLocked(blocks []cachedBlock) {
	for _, cb := range blocks {
		if cb.dm == nil || cb.dm.Momentum == nil {
			continue
		}
		h := cb.dm.Momentum.Hash
		delete(d.inFlightImportSet, h)
		if _, queued := d.hashQueueSet[h]; !queued {
			if !d.insertOrderedHashLocked(h, cb.height) {
				continue
			}
			d.hashQueueSet[h] = struct{}{}
		}
		if _, cached := d.blockCache[h]; !cached {
			d.cacheBlockLocked(h, cb)
		}
		delete(d.pendingBlocks, h)
		delete(d.softRetryExclude, h)
		delete(d.retryOnOrigin, h)
	}
}

// pruneCanonicalHeadLocked drops leading queued momentums that became canonical
// through another import path (e.g. gossip via the Fetcher) while the session
// waited out an import deferral, so the retained window resumes at the first
// momentum still missing locally.
func (d *Downloader) pruneCanonicalHeadLocked() {
	if d.cfg.HasMomentum == nil {
		return
	}
	n := 0
	for n < len(d.blockOrder) && d.cfg.HasMomentum(d.blockOrder[n].hash) {
		h := d.blockOrder[n].hash
		d.uncacheBlockLocked(h)
		delete(d.hashQueueSet, h)
		delete(d.pendingBlocks, h)
		delete(d.softRetryExclude, h)
		delete(d.retryOnOrigin, h)
		n++
	}
	if n == 0 {
		return
	}
	d.blockOrder = d.blockOrder[n:]
	if len(d.blockOrder) == 0 {
		d.blockOrder = nil
	}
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

// Fixed per-object heap costs charged by estimateDetailedMomentumBytes. Each is
// rounded up past the in-memory size of the structs it covers to absorb
// allocator size-class slack; TestLUP189_CacheByteOverheadsCoverStructSizes
// pins that.
const (
	// detailedMomentumOverheadBytes covers the DetailedMomentum and Momentum
	// structs (the fixed Hash, PreviousHash and ChangesHash arrays, the scalar
	// fields, and the Data/Content/PublicKey/Signature/AccountBlocks slice
	// headers) plus the blockCache map entry holding its cachedBlock.
	detailedMomentumOverheadBytes int64 = 512
	// accountBlockOverheadBytes covers one AccountBlock struct (its fixed
	// hashes, addresses, Amount, Nonce, ChangesHash, scalars and the
	// DescendantBlocks/Data/PublicKey/Signature slice headers).
	accountBlockOverheadBytes int64 = 512
	// blockPointerSlotBytes covers one *AccountBlock slot in an AccountBlocks
	// or DescendantBlocks backing array. Every slot up to cap is charged,
	// including nil slots and spare capacity past len.
	blockPointerSlotBytes int64 = 8
	// momentumContentEntryBytes covers one MomentumContent AccountHeader slot,
	// charged up to cap.
	momentumContentEntryBytes int64 = 64
)

// addCacheBytes returns a+b for non-negative byte counts, saturating at
// math.MaxInt64 rather than wrapping negative.
func addCacheBytes(a, b int64) int64 {
	if b <= 0 {
		return a
	}
	if a > math.MaxInt64-b {
		return math.MaxInt64
	}
	return a + b
}

// mulCacheBytes returns n*unit for a non-negative element count, saturating at
// math.MaxInt64 rather than wrapping negative.
func mulCacheBytes(n int, unit int64) int64 {
	if n <= 0 || unit <= 0 {
		return 0
	}
	if int64(n) > math.MaxInt64/unit {
		return math.MaxInt64
	}
	return int64(n) * unit
}

// blockCursor is one level of estimateDetailedMomentumBytes' descendant walk:
// the sibling slice at that level and the index of the next sibling to visit.
type blockCursor struct {
	blocks []*nom.AccountBlock
	next   int
}

// estimateDetailedMomentumBytes is a conservative heap-footprint estimate of dm
// for blockCache byte budgeting (GC/RSS < 400 MB target). It charges every
// variable-length payload decoding allocates at arbitrary length: the
// momentum's Data, Content, PublicKey and Signature, and the Data, PublicKey
// and Signature of every AccountBlock and every DescendantBlock at any depth.
// PublicKey and Signature are not covered by the momentum or account-block
// hash, so even an authentic block can carry multi-MiB values there (LUP-189).
//
// Byte payloads are fresh per-field clones of their wire value, so len is
// charged (allocator size-class rounding aside). Content, AccountBlocks and
// DescendantBlocks may be grown with append by a decoder, so their backing
// arrays are charged at cap; only the live elements below len are visited.
//
// Descendants are walked with an explicit stack of per-level cursors, never
// recursion, because nom accepts nesting up to MaxDescendantDepth. The stack
// holds one cursor per level of the current path, so scratch space is
// O(depth) however wide any level is. dm must be acyclic, as wire decoding
// guarantees: a block that is its own descendant would make the walk unbounded.
// A node reachable through several parents is charged once per path, which
// only overestimates. All arithmetic saturates at math.MaxInt64, and the walk
// stops as soon as the estimate saturates.
func estimateDetailedMomentumBytes(dm *nom.DetailedMomentum) int64 {
	if dm == nil {
		return 0
	}
	size := detailedMomentumOverheadBytes
	if m := dm.Momentum; m != nil {
		size = addCacheBytes(size, mulCacheBytes(cap(m.Content), momentumContentEntryBytes))
		size = addCacheBytes(size, int64(len(m.Data)))
		size = addCacheBytes(size, int64(len(m.PublicKey)))
		size = addCacheBytes(size, int64(len(m.Signature)))
	}
	size = addCacheBytes(size, mulCacheBytes(cap(dm.AccountBlocks), blockPointerSlotBytes))
	if len(dm.AccountBlocks) == 0 {
		return size
	}
	stack := []blockCursor{{blocks: dm.AccountBlocks}}
	for len(stack) > 0 && size < math.MaxInt64 {
		top := &stack[len(stack)-1]
		if top.next >= len(top.blocks) {
			stack[len(stack)-1] = blockCursor{}
			stack = stack[:len(stack)-1]
			continue
		}
		blk := top.blocks[top.next]
		top.next++
		if blk == nil {
			continue
		}
		size = addCacheBytes(size, accountBlockOverheadBytes)
		size = addCacheBytes(size, int64(len(blk.Data)))
		size = addCacheBytes(size, int64(len(blk.PublicKey)))
		size = addCacheBytes(size, int64(len(blk.Signature)))
		size = addCacheBytes(size, mulCacheBytes(cap(blk.DescendantBlocks), blockPointerSlotBytes))
		if len(blk.DescendantBlocks) > 0 {
			// top is not used past this append, which may move the stack.
			stack = append(stack, blockCursor{blocks: blk.DescendantBlocks})
		}
	}
	return size
}

// cacheBlockLocked stores cb in blockCache under h and charges exactly
// cb.bytes to blockCacheBytes (saturating, never wrapping negative). An entry
// already cached under h is released first, so replacing one never
// double-charges.
func (d *Downloader) cacheBlockLocked(h types.Hash, cb cachedBlock) {
	if cb.bytes < 0 {
		cb.bytes = 0
	}
	d.uncacheBlockLocked(h)
	d.blockCache[h] = cb
	d.blockCacheBytes = addCacheBytes(d.blockCacheBytes, cb.bytes)
}

// uncacheBlockLocked removes h from blockCache and releases exactly the bytes
// charged when it was admitted, so insert, evict and pop stay symmetric.
func (d *Downloader) uncacheBlockLocked(h types.Hash) bool {
	cb, ok := d.blockCache[h]
	if !ok {
		return false
	}
	delete(d.blockCache, h)
	if d.blockCacheBytes == math.MaxInt64 {
		// The running total saturated, so subtracting would under-count the
		// remaining entries. Re-derive it; only absurd estimates get here.
		d.blockCacheBytes = d.cachedBytesLocked()
		return true
	}
	d.blockCacheBytes -= cb.bytes
	if d.blockCacheBytes < 0 {
		d.blockCacheBytes = 0
	}
	return true
}

// cachedBytesLocked sums the bytes charged for every blockCache entry,
// saturating at math.MaxInt64.
func (d *Downloader) cachedBytesLocked() int64 {
	var total int64
	for _, cb := range d.blockCache {
		total = addCacheBytes(total, cb.bytes)
	}
	return total
}

// evictHighestCachedLocked evicts the single cached block with strictly highest
// height > incomingHeight so head-of-line blocks can NEVER be dropped or starved
// when blockCache is full (P6-01, P6-03). The evicted hash remains in blockOrder
// and will automatically be re-fetched once the frontier advances.
func (d *Downloader) evictHighestCachedLocked(incomingHeight uint64) bool {
	var (
		victimHash   types.Hash
		victimHeight uint64
		found        bool
	)
	for h, cb := range d.blockCache {
		if cb.height > incomingHeight && (!found || cb.height > victimHeight) {
			victimHash = h
			victimHeight = cb.height
			found = true
		}
	}
	if !found {
		return false
	}
	return d.uncacheBlockLocked(victimHash)
}

// DeliverBlocks accepts a BlocksMsg (0x16) reply from peerID into the bounded
// blockCache (BlockCacheLimit = 4,096 / 64 MiB soft cap). Never orphans hashes
// on cache saturation (P6-01), immediately re-queues missing tails on partial
// SoftResponseLimit replies without 9s stall or 1m peer ban (P6-04), and updates
// per-peer EWMA throughput/RTT metrics (P6-02).
//
// Every momentum in blocks must be acyclic: no AccountBlock may be reachable
// from its own DescendantBlocks. Wire decoding always yields trees, and the
// byte estimate charged against BlockCacheMaxBytes walks every descendant, so
// an in-process caller handing over a cyclic graph would make that walk
// unbounded.
func (d *Downloader) DeliverBlocks(peerID p2p.NodeID, blocks []*nom.DetailedMomentum) int {
	d.mu.Lock()
	if !d.syncing {
		d.mu.Unlock()
		return 0
	}
	now := d.clock.Now()
	added := 0

	// Empty BlocksMsg reply: pop peer's oldest in-flight request immediately.
	if len(blocks) == 0 {
		if reqs := d.peerBlockReqs[peerID]; len(reqs) > 0 {
			req := reqs[0]
			if len(reqs) == 1 {
				delete(d.peerBlockReqs, peerID)
			} else {
				d.peerBlockReqs[peerID] = reqs[1:]
			}
			for _, h := range req.hashes {
				if d.pendingBlocks[h] == req {
					delete(d.pendingBlocks, h)
				}
				delete(d.softRetryExclude, h)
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
			if rec, ok := d.peers[peerID]; ok && peerID != d.sessionOrigin {
				rec.maxInflight = 1
			}
		}
		d.mu.Unlock()
		d.signalDeliver()
		return 0
	}

	// Build fast lookup of hashes returned in this BlocksMsg to match FIFO request & detect partial tail.
	deliveredSet := make(map[types.Hash]struct{}, len(blocks))
	for _, dm := range blocks {
		if dm == nil || dm.Momentum == nil {
			continue
		}
		h := dm.Momentum.Hash
		if _, wanted := d.hashQueueSet[h]; !wanted {
			continue
		}
		deliveredSet[h] = struct{}{}

		if _, exists := d.blockCache[h]; exists {
			delete(d.pendingBlocks, h)
			delete(d.softRetryExclude, h)
			delete(d.retryOnOrigin, h)
			continue
		}

		dmSize := estimateDetailedMomentumBytes(dm)
		overCount := len(d.blockCache) >= BlockCacheLimit
		// Compare as dmSize > cap-cached: blockCacheBytes is never negative, so
		// this cannot wrap even when dmSize saturates at math.MaxInt64.
		overBytes := dmSize > BlockCacheMaxBytes-d.blockCacheBytes && len(d.blockCache) >= HeadOfLinePrioritySlots
		if overCount || overBytes {
			// P6-01: Check cache capacity BEFORE removing pendingBlocks; evict a
			// strictly higher-height cached block if available so lower heights
			// never starve! If all cached blocks are closer to the frontier, leave
			// h uncached and clear pendingBlocks so blockOrder naturally re-fetches h.
			if !d.evictHighestCachedLocked(dm.Momentum.Height) {
				delete(d.pendingBlocks, h)
				delete(d.softRetryExclude, h)
				continue
			}
		}

		d.cacheBlockLocked(h, cachedBlock{
			dm:     dm,
			height: dm.Momentum.Height,
			origin: peerID,
			bytes:  dmSize,
		})
		delete(d.pendingBlocks, h)
		delete(d.softRetryExclude, h)
		delete(d.retryOnOrigin, h)
		added++
	}

	// P6-04: Match this BlocksMsg against peerID's oldest overlapping FIFO
	// in-flight GetBlocksMsg request, immediately clearing pendingBlocks for any
	// unreturned tail hashes (e.g., SoftResponseLimit 2 MiB truncation) so they
	// re-dispatch immediately without a 9s stall or 1-minute peer penalty!
	if reqs := d.peerBlockReqs[peerID]; len(reqs) > 0 {
		matchIdx := -1
		for i, req := range reqs {
			for _, h := range req.hashes {
				if _, hit := deliveredSet[h]; hit {
					matchIdx = i
					break
				}
			}
			if matchIdx >= 0 {
				break
			}
		}
		if matchIdx >= 0 {
			req := reqs[matchIdx]
			reqs = slices.Delete(reqs, matchIdx, matchIdx+1)
			if len(reqs) == 0 {
				delete(d.peerBlockReqs, peerID)
			} else {
				d.peerBlockReqs[peerID] = reqs
			}
			// Reclaim any undelivered tail hashes from this completed response immediately!
			for _, h := range req.hashes {
				if _, cached := d.blockCache[h]; cached {
					continue
				}
				if d.pendingBlocks[h] == req {
					delete(d.pendingBlocks, h)
				}
				delete(d.softRetryExclude, h)
			}
			// Update peer EWMA RTT, throughput, and adaptive pipelining cap (P6-02).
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
				instRate := float64(len(blocks)) / secs
				rec.rateEwma = rec.rateEwma*0.7 + instRate*0.3
				rec.consecutiveTimeouts = 0
				rec.lastDeliveredAt = now
				if len(blocks) >= len(req.hashes) && rec.rttEwma <= 300*time.Millisecond {
					if rec.maxInflight < MaxPeerMaxInflight {
						rec.maxInflight++
					}
					if rec.batchCap < MaxBlocksResponse {
						rec.batchCap = min(MaxBlocksResponse, rec.batchCap+16)
					}
				} else if len(blocks) < len(req.hashes)/2 && len(blocks) >= 1 {
					// Peer hit SoftResponseLimit early; gently tune batchCap toward observed sweet spot.
					rec.batchCap = max(1, (rec.batchCap+len(blocks))/2)
				}
			}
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

type asyncReadyChunk struct {
	batch  []*nom.DetailedMomentum
	hashes []types.Hash
}

type asyncPreChunk struct {
	batch  []*nom.DetailedMomentum
	pre    []*pipeline.PreverifiedDetailed
	hashes []types.Hash
}

type asyncImportResult struct {
	outcome ReorgOutcome
	hashes  []types.Hash
	err     error
}

type sessionImporter struct {
	tg      *common.TaskGroup
	readyCh chan asyncReadyChunk
	resCh   chan asyncImportResult
	closed  bool
}

func (d *Downloader) startSessionImporter(parentCtx context.Context, originID p2p.NodeID) *sessionImporter {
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
					case preCh <- asyncPreChunk{batch: item.batch, pre: pre, hashes: item.hashes}:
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
				outcome, err := d.cfg.ImportPreverified(sctx, originID, item.pre)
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
					outcome, err := d.cfg.ImportBatch(sctx, originID, item.batch)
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
		imp = d.startSessionImporter(ctx, origin.ID())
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

	// submitted tracks, in submission order, every chunk handed to the session
	// importer whose result has not been drained yet, so an import deferral can
	// retain the uncommitted momentums instead of re-fetching them.
	type submittedChunk struct {
		hashes []types.Hash
		blocks []cachedBlock
	}
	var submitted []submittedChunk
	// deferredUntil holds back chunk submission while a candidate is inside its
	// local deferred-import cooldown (*ImportDeferredError.RetryAfter).
	var deferredUntil time.Time

	// handleImportDeferred keeps the session alive across a local, transient
	// *ImportDeferredError (LUP-193): the committed prefix was already credited,
	// the uncommitted suffix and every chunk queued behind it are re-queued as
	// cached blocks (no peer re-fetch), and submission pauses until RetryAfter
	// elapses. The session origin is neither dropped nor marked unproductive.
	handleImportDeferred := func(res asyncImportResult, de *ImportDeferredError) bool {
		idx := -1
		if len(res.hashes) > 0 {
			idx = slices.IndexFunc(submitted, func(c submittedChunk) bool {
				return len(c.hashes) > 0 && c.hashes[0] == res.hashes[0]
			})
		}
		if idx < 0 {
			return false
		}
		// The importer stops at its first error, so nothing queued behind the
		// deferred chunk was imported: retain all of it, in order.
		var retained []cachedBlock
		for i, c := range submitted {
			blocks := c.blocks
			if i == idx {
				blocks = blocks[min(max(res.outcome.Imported, 0), len(blocks)):]
			}
			retained = append(retained, blocks...)
		}
		imp.stop()
		submitted = nil
		inFlightChunks = 0

		now := d.clock.Now()
		d.mu.Lock()
		// The committed prefix already left inFlightImportSet with res.hashes;
		// requeueDeferredLocked releases every retained hash.
		d.requeueDeferredLocked(retained)
		deferredUntil = now.Add(max(de.RetryAfter, 0))
		d.sessionProgress = now
		d.mu.Unlock()

		imp = d.startSessionImporter(ctx, origin.ID())
		if d.cfg.Logger != nil {
			d.cfg.Logger.Info("sync import deferred; retaining uncommitted momentums",
				"peer", origin.ID().ShortHex(),
				"hash", de.MomentumHash.String(),
				"imported", res.outcome.Imported,
				"retained", len(retained),
				"retryAfter", de.RetryAfter.String(),
			)
		}
		return true
	}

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
				var deferred *ImportDeferredError
				if !errors.As(res.err, &deferred) && len(res.hashes) > 0 {
					submitted = slices.DeleteFunc(submitted, func(c submittedChunk) bool {
						return len(c.hashes) > 0 && c.hashes[0] == res.hashes[0]
					})
				}
				if res.err != nil {
					if errors.Is(res.err, chain.ErrCanonicalStateUncertain) || errors.Is(res.err, chain.ErrUnknownActiveSpork) {
						if d.cfg.OnFatalError != nil {
							d.cfg.OnFatalError(res.err)
						}
						return false, res.err
					}
					// Local transient deferral: keep the session and the honest
					// origin, retain the uncommitted suffix, and wait RetryAfter.
					if deferred != nil && handleImportDeferred(res, deferred) {
						return false, nil
					}
					// Local, non-peer failures end the session WITHOUT disconnecting or
					// backing off the origin: the batch was never judged invalid, so
					// a later session simply retries it. This covers deferred far
					// embedded receives, cancellation, and vmerr.ErrVerifierInternal
					// (e.g. this node cannot load the historical MomentumStore a
					// delayed embedded receive is anchored at, or a local DB/VM
					// fault). ReorgManager never quarantines on these either
					// (isValidationRejection); dropping here would evict honest
					// peers one by one (issue #74 / LUP-225).
					if IsImportDeferred(res.err) || errors.Is(res.err, vmerr.ErrVerifierInternal) ||
						errors.Is(res.err, context.Canceled) || errors.Is(res.err, context.DeadlineExceeded) {
						return false, res.err
					}
					// This node could not read the historical spork state an
					// acknowledgement recency check needs (LUP-142). That is a
					// local fault, not a verdict on the batch: end the session
					// without disconnecting, backing off, or quarantining the
					// origin, and without halting the node (not fatal).
					if errors.Is(res.err, chain.ErrHistoricalSporkStateUnavailable) {
						return false, res.err
					}
					if d.cfg.CurrentHead != nil {
						_, curH = d.cfg.CurrentHead()
					}
					if errors.Is(res.err, ErrBatchMisplaced) && !backedUpForReorg && curH > 1 {
						backedUpForReorg = true
						imp.stop()
						inFlightChunks = 0
						submitted = nil
						deferredUntil = time.Time{}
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
						imp = d.startSessionImporter(ctx, origin.ID())
						return true, nil
					}
					// Batch rejection drops session origin peer ONLY (spec/09 §3.7).
					d.dropSessionOrigin(origin, p2p.DiscUselessPeer)
					return false, errors.Join(ErrSyncOriginRejected, res.err)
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
		importDeferred := now.Before(deferredUntil)
		if inFlightChunks > 0 || importDeferred {
			// Local Stage-2/3/4 import is actively processing downloaded chunks,
			// or is waiting out a local deferred-import cooldown: pause the peer
			// stall clock so local work never triggers ErrSyncStalled or
			// penalizes an honest origin peer.
			d.sessionProgress = now
		}
		if !importDeferred && !deferredUntil.IsZero() {
			// Deferral expired: resume at the first retained momentum that is
			// still missing locally.
			deferredUntil = time.Time{}
			d.pruneCanonicalHeadLocked()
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
						if d.pendingBlocks[h] == req {
							delete(d.pendingBlocks, h)
						}
						delete(d.softRetryExclude, h)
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
		//    Held back while an import deferral is pending (retained blocks stay
		//    cached and are never re-fetched).
		var (
			ready       []*nom.DetailedMomentum
			readyHashes []types.Hash
			readyBlocks []cachedBlock
		)
		canSubmit := imp != nil && !importDeferred && len(imp.readyCh) < cap(imp.readyCh) && (d.originVerified || inFlightChunks == 0)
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
				readyBlocks = append(readyBlocks, cb)
				readyCount++
			}
			if readyCount > 0 {
				for i := 0; i < readyCount; i++ {
					h := d.blockOrder[i].hash
					d.uncacheBlockLocked(h)
					delete(d.hashQueueSet, h)
					delete(d.pendingBlocks, h)
					delete(d.softRetryExclude, h)
					delete(d.retryOnOrigin, h)
					d.inFlightImportSet[h] = struct{}{}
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
			case imp.readyCh <- asyncReadyChunk{batch: ready, hashes: readyHashes}:
				inFlightChunks++
				submitted = append(submitted, submittedChunk{hashes: readyHashes, blocks: readyBlocks})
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
