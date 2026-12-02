package protocol

import (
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

// Downloader timing, windowing, and cache constants (spec/08 §2.2, OWNERSHIP.tsv).
const (
	HeaderWindowPipelines   = 4                // 4 x 512 pipelined header requests
	MaxQueuedHashes         = 262_144          // max queued header hashes
	BlockCacheLimit         = 4_096            // max cached downloaded DetailedMomentums
	BlockThrottleThreshold  = 2_048            // pause new block dispatches above threshold
	MaxBlockProcess         = 256              // max momentums processed per Stage-4 chunk
	HashTTL                 = 5 * time.Second  // header fetch request timeout
	BlockSoftTTL            = 3 * time.Second  // allow duplicate dispatch to healthier peer
	BlockHardTTL            = 9 * time.Second  // mark peer unproductive & reassign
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
	peer              SyncPeer
	unproductiveUntil time.Time
}

type headerSlot struct {
	fromHeight uint64
	count      uint64
	peerID     p2p.NodeID
	sentAt     time.Time
}

type blockReq struct {
	peerID p2p.NodeID
	hashes []types.Hash
	sentAt time.Time
	softRe bool
}

// Downloader coordinates multi-peer pipelined header fetching (4 x 512),
// capacity-throttled block downloads (4,096 cap, 2,048 throttle), fair turn
// rotation, 1-minute unproductive peer backoff, session origin attribution
// (dropping origin on batch rejection), and ReadyToProduce() 60s stall fallback
// (spec/08 §2.2, spec/09 §3.7).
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
	nextHeaderH              uint64
	headerSlots              map[uint64]*headerSlot // keyed by fromHeight
	hashQueue                []types.Hash
	hashQueueSet             map[types.Hash]struct{}
	hashHeight               map[types.Hash]uint64
	retryOnOrigin            map[types.Hash]struct{}
	pendingBlocks            map[types.Hash]*blockReq
	blockCache               map[types.Hash]*nom.DetailedMomentum
	blockCacheOrigin         map[types.Hash]p2p.NodeID
	blockOrder               []types.Hash // ordered hashes awaiting import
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
		headerSlots:           make(map[uint64]*headerSlot, HeaderWindowPipelines),
		hashQueueSet:          make(map[types.Hash]struct{}),
		hashHeight:            make(map[types.Hash]uint64),
		retryOnOrigin:         make(map[types.Hash]struct{}),
		pendingBlocks:         make(map[types.Hash]*blockReq),
		blockCache:            make(map[types.Hash]*nom.DetailedMomentum),
		blockCacheOrigin:      make(map[types.Hash]p2p.NodeID),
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
	d.peers[id] = &peerRecord{peer: p}
	d.mu.Unlock()
	d.signalDeliver()
}

// UnregisterPeer removes peerID from the Downloader's peer pool.
func (d *Downloader) UnregisterPeer(peerID p2p.NodeID) {
	d.mu.Lock()
	delete(d.peers, peerID)
	d.peerOrder = slices.DeleteFunc(d.peerOrder, func(id p2p.NodeID) bool { return id == peerID })
	if d.turn >= len(d.peerOrder) {
		d.turn = 0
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

// DeliverHashes accepts a BlockHashesMsg (0x14) reply from peerID for the
// active sync session, enqueueing up to MaxQueuedHashes (262,144) unique hashes.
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

	// Clear the earliest matching in-flight header slot owned by peerID.
	// Ignore unsolicited BlockHashesMsg from peers without an active headerSlot
	// so malicious peers cannot inject garbage hashes into blockOrder.
	var matchedFrom uint64
	var matchedCount uint64
	foundSlot := false
	for fromH, slot := range d.headerSlots {
		if slot.peerID == peerID && (!foundSlot || fromH < matchedFrom) {
			matchedFrom = fromH
			matchedCount = slot.count
			foundSlot = true
		}
	}
	if !foundSlot {
		d.mu.Unlock()
		return 0
	}
	delete(d.headerSlots, matchedFrom)
	// Canonical Zenon GetBlockHashesFromNumberMsg (0x18) replies are newest-first
	// (descending heights [matchedFrom+n-1 .. matchedFrom]). When oversized, the
	// requested heights are the tail of the reply (go-zenon downloader.go:829-836).
	if uint64(len(hashes)) > matchedCount {
		hashes = hashes[len(hashes)-int(matchedCount):]
	}

	added := 0
	skippedKnown := 0
	for ascIdx := 0; ascIdx < len(hashes); ascIdx++ {
		h := hashes[len(hashes)-1-ascIdx]
		if h == types.ZeroHash {
			continue
		}
		if len(d.hashQueue) >= MaxQueuedHashes {
			break
		}
		if _, dup := d.hashQueueSet[h]; dup {
			continue
		}
		if d.cfg.HasMomentum != nil && d.cfg.HasMomentum(h) {
			skippedKnown++
			continue
		}
		d.hashQueueSet[h] = struct{}{}
		d.hashHeight[h] = matchedFrom + uint64(ascIdx)
		d.hashQueue = append(d.hashQueue, h)
		d.blockOrder = append(d.blockOrder, h)
		added++
	}

	var dropOrigin SyncPeer
	if added > 0 {
		d.sessionProgress = d.clock.Now()
	} else if matchedFrom > localHeight {
		// Peer replied with zero new hashes (e.g. [genesisHash], duplicate known
		// hashes, or empty reply) for heights strictly above our canonical head:
		// do NOT refresh sessionProgress and drop the session origin immediately!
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

// DeliverBlocks accepts a BlocksMsg (0x16) reply from peerID into the bounded
// blockCache (BlockCacheLimit = 4,096). Only hashes queued by the active sync
// session are admitted so unsolicited BlocksMsg floods cannot fill blockCache.
func (d *Downloader) DeliverBlocks(peerID p2p.NodeID, blocks []*nom.DetailedMomentum) int {
	d.mu.Lock()
	if !d.syncing {
		d.mu.Unlock()
		return 0
	}
	added := 0
	if len(blocks) == 0 && peerID != d.sessionOrigin {
		// Peer explicitly returned an empty BlocksMsg for in-flight requests;
		// re-queue them immediately for the session origin instead of waiting
		// for BlockHardTTL.
		var requeue []types.Hash
		for h, req := range d.pendingBlocks {
			if req.peerID == peerID {
				delete(d.pendingBlocks, h)
				if _, cached := d.blockCache[h]; !cached {
					d.retryOnOrigin[h] = struct{}{}
					requeue = append(requeue, h)
				}
			}
		}
		if len(requeue) > 0 {
			d.hashQueue = append(requeue, d.hashQueue...)
		}
	}
	for _, dm := range blocks {
		if dm == nil || dm.Momentum == nil {
			continue
		}
		h := dm.Momentum.Hash
		if _, wanted := d.hashQueueSet[h]; !wanted {
			continue
		}
		delete(d.pendingBlocks, h)
		delete(d.retryOnOrigin, h)
		if _, exists := d.blockCache[h]; exists {
			continue
		}
		if len(d.blockCache) >= BlockCacheLimit {
			break
		}
		d.blockCache[h] = dm
		d.blockCacheOrigin[h] = peerID
		added++
	}
	if added > 0 {
		d.sessionProgress = d.clock.Now()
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

// nextHealthyPeerLocked rotates fairly among non-quarantined, non-backed-off
// peers advertising at least minHeight.
func (d *Downloader) nextHealthyPeerLocked(exclude p2p.NodeID, minHeight uint64) SyncPeer {
	n := len(d.peerOrder)
	if n == 0 {
		return nil
	}
	now := d.clock.Now()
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
		d.turn = (idx + 1) % n
		return rec.peer
	}
	return nil
}

func (d *Downloader) resetSessionLocked() {
	d.syncing = false
	d.sessionOrigin = p2p.NodeID{}
	d.sessionOriginPeer = nil
	d.ancestorOverlapRefreshed = false
	d.originRejected = false
	d.targetHeight = 0
	clear(d.headerSlots)
	d.hashQueue = nil
	clear(d.hashQueueSet)
	clear(d.hashHeight)
	clear(d.retryOnOrigin)
	clear(d.pendingBlocks)
	clear(d.blockCache)
	clear(d.blockCacheOrigin)
	d.blockOrder = nil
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

// SynchroniseWith runs one complete windowed sync session anchored on origin
// (with multi-peer block fetching, 4x512 header pipelining, 4,096 blockCache /
// 2,048 throttle, soft/hard TTLs, 36s stall abort, and batch-rejection origin
// peer drop). Safe for direct testing as well as background syncLoop execution.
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
	d.targetHeight = targetH
	// Start fetching from max(1, curH+1); if a short side-chain reorg is needed,
	// callers can deliver ancestor hashes or start from curH-MaxSideChainRollback.
	d.nextHeaderH = curH + 1
	if d.nextHeaderH == 0 {
		d.nextHeaderH = 1
	}
	clear(d.headerSlots)
	d.hashQueue = nil
	clear(d.hashQueueSet)
	clear(d.hashHeight)
	clear(d.retryOnOrigin)
	clear(d.pendingBlocks)
	clear(d.blockCache)
	clear(d.blockCacheOrigin)
	d.blockOrder = nil
	d.mu.Unlock()

	defer func() {
		d.mu.Lock()
		d.resetSessionLocked()
		d.mu.Unlock()
	}()

	backedUpForReorg := false
	originVerified := false
	ticker := time.NewTicker(50 * time.Millisecond)
	defer ticker.Stop()

	for {
		if err := ctx.Err(); err != nil {
			return ErrSyncCancelled
		}

		// 1. Check current frontier against session targetHeight.
		if d.cfg.CurrentHead != nil {
			_, curH = d.cfg.CurrentHead()
		}
		if curH >= targetH {
			d.mu.Lock()
			d.everSynced = true
			d.mu.Unlock()
			return nil
		}

		// 2. Check stall timeout (36s with zero progress) & request TTLs.
		now = d.clock.Now()
		d.mu.Lock()
		if d.originRejected {
			d.mu.Unlock()
			return ErrSyncOriginRejected
		}
		if now.Sub(d.sessionProgress) >= StallTimeout {
			d.mu.Unlock()
			d.MarkUnproductive(origin.ID())
			return ErrSyncStalled
		}

		// Expire stalled header slots (HashTTL = 5s).
		for fromH, slot := range d.headerSlots {
			if now.Sub(slot.sentAt) >= HashTTL {
				if rec, ok := d.peers[slot.peerID]; ok {
					rec.unproductiveUntil = now.Add(UnproductivePeerBackoff)
				}
				delete(d.headerSlots, fromH)
				if fromH < d.nextHeaderH {
					d.nextHeaderH = fromH
				}
			}
		}

		// Re-queue expired block requests (BlockSoftTTL = 3s, BlockHardTTL = 9s).
		var requeueHashes []types.Hash
		for h, req := range d.pendingBlocks {
			age := now.Sub(req.sentAt)
			if age >= BlockHardTTL {
				if rec, ok := d.peers[req.peerID]; ok {
					rec.unproductiveUntil = now.Add(UnproductivePeerBackoff)
				}
				delete(d.pendingBlocks, h)
				requeueHashes = append(requeueHashes, h)
			} else if age >= BlockSoftTTL && !req.softRe {
				req.softRe = true
				requeueHashes = append(requeueHashes, h)
			}
		}
		if len(requeueHashes) > 0 {
			d.hashQueue = append(requeueHashes, d.hashQueue...)
		}

		// 3. Pipeline up to HeaderWindowPipelines (4) x 512 header requests.
		type hdrDispatch struct {
			peer  SyncPeer
			fromH uint64
			count uint64
		}
		var hdrJobs []hdrDispatch
		for len(d.headerSlots) < HeaderWindowPipelines &&
			d.nextHeaderH <= targetH &&
			len(d.hashQueue)+len(d.blockOrder) < MaxQueuedHashes {
			fromH := d.nextHeaderH
			count := uint64(MaxHashFetch)
			if remain := targetH - fromH + 1; remain < count {
				count = remain
			}
			d.headerSlots[fromH] = &headerSlot{
				fromHeight: fromH,
				count:      count,
				peerID:     origin.ID(),
				sentAt:     now,
			}
			d.nextHeaderH += count
			hdrJobs = append(hdrJobs, hdrDispatch{peer: origin, fromH: fromH, count: count})
		}

		// 4. Dispatch block fetches across healthy peers unless blockCache >= throttle (2,048).
		// While !originVerified, dispatch RequestBlocks for the initial chunk
		// (blockOrder[0..]) exclusively to origin so unverified/fake hashes are
		// never fanned out to innocent third-party peers!
		if !originVerified && len(d.blockOrder) > 0 {
			h0 := d.blockOrder[0]
			if _, ok := d.blockCache[h0]; ok && d.blockCacheOrigin[h0] == origin.ID() {
				originVerified = true
			}
		}
		type blkDispatch struct {
			peer   SyncPeer
			hashes []types.Hash
		}
		var blkJobs []blkDispatch
		for len(d.hashQueue) > 0 && len(d.blockCache) < BlockThrottleThreshold {
			if !originVerified {
				if len(d.blockOrder) == 0 {
					break
				}
				h0 := d.blockOrder[0]
				if _, inflight := d.pendingBlocks[h0]; inflight && !slices.Contains(d.hashQueue, h0) {
					break
				}
			}
			take := MaxBlocksResponse
			if len(d.hashQueue) < take {
				take = len(d.hashQueue)
			}
			chunk := make([]types.Hash, 0, take)
			var maxH uint64
			forceOrigin := !originVerified
			for _, h := range d.hashQueue[:take] {
				if _, cached := d.blockCache[h]; cached {
					continue
				}
				chunk = append(chunk, h)
				if hh := d.hashHeight[h]; hh > maxH {
					maxH = hh
				}
				if _, mustOrigin := d.retryOnOrigin[h]; mustOrigin {
					forceOrigin = true
					delete(d.retryOnOrigin, h)
				}
			}
			d.hashQueue = d.hashQueue[take:]
			if len(chunk) == 0 {
				continue
			}
			var p SyncPeer
			if forceOrigin {
				p = origin
			} else {
				p = d.nextHealthyPeerLocked(p2p.NodeID{}, maxH)
				if p == nil {
					p = origin
				}
			}
			req := &blockReq{peerID: p.ID(), hashes: chunk, sentAt: now}
			for _, h := range chunk {
				d.pendingBlocks[h] = req
			}
			blkJobs = append(blkJobs, blkDispatch{peer: p, hashes: chunk})
			if !originVerified || len(blkJobs) >= HeaderWindowPipelines {
				break
			}
		}

		// 5. Extract contiguous ready blocks in order (up to MaxBlockProcess = 256).
		var ready []*nom.DetailedMomentum
		readyCount := 0
		for readyCount < len(d.blockOrder) && len(ready) < MaxBlockProcess {
			h := d.blockOrder[readyCount]
			dm, ok := d.blockCache[h]
			if !ok {
				break
			}
			ready = append(ready, dm)
			readyCount++
		}
		if readyCount > 0 {
			for i := 0; i < readyCount; i++ {
				h := d.blockOrder[i]
				delete(d.blockCache, h)
				delete(d.blockCacheOrigin, h)
				delete(d.hashQueueSet, h)
				delete(d.hashHeight, h)
				delete(d.retryOnOrigin, h)
			}
			d.blockOrder = d.blockOrder[readyCount:]
		}
		d.mu.Unlock()

		// Issue network requests strictly outside mu (Unlock-Before-Callback Law).
		for _, job := range hdrJobs {
			if err := job.peer.RequestHashesFromNumber(job.fromH, job.count); err != nil {
				d.mu.Lock()
				delete(d.headerSlots, job.fromH)
				if job.fromH < d.nextHeaderH {
					d.nextHeaderH = job.fromH
				}
				d.mu.Unlock()
				d.MarkUnproductive(job.peer.ID())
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
				for _, h := range job.hashes {
					delete(d.pendingBlocks, h)
				}
				d.hashQueue = append(job.hashes, d.hashQueue...)
				d.mu.Unlock()
				d.MarkUnproductive(job.peer.ID())
			}
		}

		// 6. Import ready batch through ReorgManager / Stage 1..4 Pipeline.
		if len(ready) > 0 && d.cfg.ImportBatch != nil {
			outcome, err := d.cfg.ImportBatch(ctx, origin.ID(), ready)
			if outcome.Imported > 0 {
				originVerified = true
				d.MarkCanonicalProgress(outcome.NewHeight)
				d.mu.Lock()
				d.sessionProgress = d.clock.Now()
				d.mu.Unlock()
			}
			if err != nil {
				if errors.Is(err, chain.ErrCanonicalStateUncertain) || errors.Is(err, chain.ErrUnknownActiveSpork) {
					if d.cfg.OnFatalError != nil {
						d.cfg.OnFatalError(err)
					}
					return err
				}
				// Transient deferrals / cancellations do NOT drop the session origin peer.
				if IsImportDeferred(err) || errors.Is(err, context.Canceled) || errors.Is(err, context.DeadlineExceeded) {
					return err
				}
				// If a longer fork diverged within the 30-block reorg window, rewind
				// once to discover the common ancestor via HasMomentum filtering.
				if errors.Is(err, ErrBatchMisplaced) && !backedUpForReorg && curH > 1 {
					backedUpForReorg = true
					originVerified = false
					rewind := uint64(2)
					if curH > MaxSideChainRollback {
						rewind = curH - MaxSideChainRollback + 1
					}
					d.mu.Lock()
					clear(d.headerSlots)
					d.hashQueue = nil
					clear(d.hashQueueSet)
					clear(d.hashHeight)
					clear(d.retryOnOrigin)
					clear(d.pendingBlocks)
					clear(d.blockCache)
					clear(d.blockCacheOrigin)
					d.blockOrder = nil
					d.nextHeaderH = rewind
					d.sessionProgress = d.clock.Now()
					d.mu.Unlock()
					continue
				}
				// Batch rejection drops the session origin peer (spec/09 §3.7:
				// batch_rejected_drops_session_origin)!
				d.dropSessionOrigin(origin, p2p.DiscUselessPeer)
				return errors.Join(ErrSyncOriginRejected, err)
			}
			// Continue immediately to drain next ready chunk without waiting for tick.
			continue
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
