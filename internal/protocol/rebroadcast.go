package protocol

import (
	"bytes"
	"context"
	"slices"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// Bounded re-broadcast parameters for stuck price-eligible uncommitted user blocks.
const (
	// RebroadcastMinPendingMomentums is the minimum number of canonical momentums
	// a user block must stay uncommitted under Dynamic Plasma before periodic
	// re-broadcast triggers. On a Dynamic Plasma price decrease, previously
	// underpriced blocks admitted before the current momentum (or transitioning
	// from underpriced to price-eligible during cooldown) are re-broadcast
	// immediately without waiting for this threshold.
	RebroadcastMinPendingMomentums uint64 = 2

	// RebroadcastMinPendingMomentumsPreDP is the higher periodic age threshold
	// used before DynamicPlasmaSpork activates so ordinary pre-DP backlogs do not
	// churn redundant gossip.
	RebroadcastMinPendingMomentumsPreDP uint64 = 6

	// RebroadcastBaseCooldownMomentums is the initial per-block momentum cooldown
	// after its first re-broadcast attempt; subsequent attempts double up to
	// RebroadcastMaxCooldownMomentums.
	RebroadcastBaseCooldownMomentums uint64 = 3

	// RebroadcastMaxCooldownMomentums caps exponential backoff between repeated
	// re-broadcasts of the same uncommitted block.
	RebroadcastMaxCooldownMomentums uint64 = 24

	// MaxRebroadcastAttempts caps how many times a single uncommitted head block
	// is re-broadcast before leaving final cleanup to AccountPool TTL eviction.
	MaxRebroadcastAttempts uint8 = 16

	// MaxRebroadcastBlocksPerAccount bounds the contiguous prefix of price-eligible
	// uncommitted blocks re-broadcast per user account in a single pass.
	MaxRebroadcastBlocksPerAccount = 8

	// MaxRebroadcastBlocksPerPass caps total blocks re-broadcast across all
	// accounts in a single momentum pass.
	MaxRebroadcastBlocksPerPass = 64

	// MaxRebroadcastBytesPerPass caps cumulative RLP wire bytes of blocks
	// re-broadcast in a single momentum pass (well below MaxMessageSize and
	// BroadcastQueueMaxBytes).
	MaxRebroadcastBytesPerPass = 256 * 1024

	// MaxRebroadcastTrackedTxs bounds the per-head backoff history map.
	MaxRebroadcastTrackedTxs = 4096

	// rebroadcastPeerQueueHeadroomDiv limits best-effort re-broadcast enqueues
	// to peers below 1/2 of BroadcastQueueMaxMsgs and BroadcastQueueMaxBytes.
	rebroadcastPeerQueueHeadroomDiv = 2
)

type rebroadcastRecord struct {
	addr             types.Address
	height           uint64
	admittedAtHeight uint64
	lastSentHeight   uint64
	attempts         uint8
}

type txRebroadcaster struct {
	mu         sync.Mutex // leaf lock: NEVER held across AccountPool, MomentumPool, or peerSet calls
	lastHeight uint64
	lastHash   types.Hash
	lastPF     uint64
	lastPW     uint64
	cursorAddr types.Address
	peerOffset uint64
	history    map[types.Hash]rebroadcastRecord
}

func newTxRebroadcaster() *txRebroadcaster {
	return &txRebroadcaster{
		history: make(map[types.Hash]rebroadcastRecord, 64),
	}
}

type rebroadcastMomentumListener struct {
	pm *ProtocolManager
}

func (l *rebroadcastMomentumListener) InsertMomentum(_ *nom.Momentum) {
	if l == nil || l.pm == nil || l.pm.ap == nil {
		return
	}
	// Lock-free O(1) fast path during bulk sync and on Pillar slots holding only
	// embedded AutoReceiver blocks.
	if !l.pm.ap.HasAnyUncommittedUserBlocks() {
		return
	}
	select {
	case l.pm.rebroadcastWake <- struct{}{}:
	default:
	}
}

func (l *rebroadcastMomentumListener) DeleteMomentum(_ *nom.Momentum) {}

type rebroadcastAccountListener struct {
	rb *txRebroadcaster
}

func (l *rebroadcastAccountListener) InsertAccountBlock(_ types.Address, _ *nom.AccountBlock) {}

// DeleteAccountBlock clears backoff history whenever a block leaves AccountPool
// (confirmed, evicted by TTL/LRU, or replaced by a fork) so a later resubmission
// of identical signed bytes always receives a fresh re-broadcast budget.
// Invoked strictly outside AccountPool locks and L1 (Unlock-Before-Callback Law).
func (l *rebroadcastAccountListener) DeleteAccountBlock(_ types.Address, block *nom.AccountBlock) {
	if l == nil || l.rb == nil || block == nil {
		return
	}
	l.rb.mu.Lock()
	delete(l.rb.history, block.Hash)
	l.rb.mu.Unlock()
}

func (pm *ProtocolManager) runTxRebroadcaster(ctx context.Context) {
	for {
		select {
		case <-ctx.Done():
			return
		case <-pm.rebroadcastWake:
			if ctx.Err() != nil {
				return
			}
			pm.RebroadcastEligibleTxs()
		}
	}
}

func rebroadcastCooldown(attempts uint8) uint64 {
	if attempts == 0 {
		return 0
	}
	shift := attempts - 1
	if shift > 10 {
		shift = 10
	}
	cd := RebroadcastBaseCooldownMomentums << shift
	if cd > RebroadcastMaxCooldownMomentums {
		return RebroadcastMaxCooldownMomentums
	}
	return cd
}

func isHeadEligibleForRebroadcast(
	frontierHeight, admittedAt, minPending uint64,
	priceDropped, newlyPriceEligible bool,
	rec rebroadcastRecord,
) bool {
	if rec.attempts >= MaxRebroadcastAttempts {
		return false
	}
	if rec.attempts == 0 {
		if (priceDropped || newlyPriceEligible) && frontierHeight > admittedAt {
			return true
		}
		return frontierHeight > admittedAt && frontierHeight-admittedAt >= minPending
	}
	// If a price decrease just moved this head from underpriced to price-eligible,
	// bypass the cooldown immediately once per transition (without re-firing on
	// consecutive empty step-downs while already eligible).
	if newlyPriceEligible && frontierHeight > rec.lastSentHeight {
		return true
	}
	// If a reorg rolled the chain back below lastSentHeight, allow recovery once
	// the block is older than the frontier (or price dropped).
	if frontierHeight < rec.lastSentHeight {
		if (priceDropped || newlyPriceEligible) && frontierHeight > admittedAt {
			return true
		}
		return frontierHeight > admittedAt && frontierHeight-admittedAt >= minPending
	}
	return frontierHeight-rec.lastSentHeight >= rebroadcastCooldown(rec.attempts)
}

func resolveRebroadcastBasePlasma(ms *chain.MomentumStore, params *common.ProtocolParams, blk *nom.AccountBlock) (uint64, bool) {
	if blk == nil {
		return 0, false
	}
	if blk.BasePlasma > 0 {
		return blk.BasePlasma, true
	}
	mask := ms.SporkMask()
	if blk.MomentumAcknowledged.Height > 1 {
		if histMask, err := ms.SporkMaskAtHeight(blk.MomentumAcknowledged.Height, params); err == nil {
			mask = histMask
		}
	}
	base, err := pow.GetBasePlasmaForAccountBlock(blk, mask)
	if err != nil || base == 0 {
		return 0, false
	}
	return base, true
}

func isNewlyPriceEligible(
	fused, diff, base uint64,
	hasParent bool, parentPF, parentPW uint64,
	hasLast bool, lastPF, lastPW uint64,
) bool {
	if hasParent && !pow.ValidPrice(fused, diff, base, parentPF, parentPW, true) {
		return true
	}
	if hasLast && !pow.ValidPrice(fused, diff, base, lastPF, lastPW, true) {
		return true
	}
	return false
}

// ForgetKnownTx removes h from every connected peer's KnownTxs set. Used when a
// local RPC submission freshly admits a block into AccountPool so identical
// signed bytes resubmitted after an earlier eviction propagate immediately.
func (pm *ProtocolManager) ForgetKnownTx(h types.Hash) {
	if pm == nil || h == types.ZeroHash {
		return
	}
	for _, p := range pm.snapshotPeers() {
		p.queue.KnownTxs().Delete(h)
	}
}

// RebroadcastTxs enqueues blocks as a best-effort TxMsg (0x12) to connected
// peers with sufficient BroadcastQueue headroom, bypassing stale KnownTxs
// entries (and refreshing KnownTxs on enqueue). When more than
// MinFullBroadcastPeers (10) peers are connected, targets a rotating
// MomentumBroadcastFanout(N) subset to bound worst-case fanout bandwidth.
// Peers whose queue exceeds half capacity are skipped without disconnecting.
// Returns the number of peers to which the message was enqueued.
func (pm *ProtocolManager) RebroadcastTxs(blocks []*nom.AccountBlock) int {
	if len(blocks) == 0 {
		return 0
	}
	valid := make([]*nom.AccountBlock, 0, len(blocks))
	hashes := make([]types.Hash, 0, len(blocks))
	for _, blk := range blocks {
		if blk == nil {
			continue
		}
		valid = append(valid, blk)
		hashes = append(hashes, blk.Hash)
	}
	if len(valid) == 0 {
		return 0
	}
	payload, err := EncodeTxMsg(valid)
	if err != nil || len(payload) > MaxMessageSize {
		return 0
	}

	peers := pm.snapshotPeers()
	if len(peers) == 0 {
		return 0
	}

	targetCount := MomentumBroadcastFanout(len(peers))
	startOffset := 0
	if targetCount < len(peers) {
		slices.SortFunc(peers, func(a, b *ProtocolPeer) int {
			aid, bid := a.ID(), b.ID()
			return bytes.Compare(aid[:], bid[:])
		})
		if pm.rebroadcaster != nil {
			pm.rebroadcaster.mu.Lock()
			startOffset = int(pm.rebroadcaster.peerOffset % uint64(len(peers)))
			pm.rebroadcaster.peerOffset += uint64(targetCount)
			pm.rebroadcaster.mu.Unlock()
		}
	}

	softMsgs := BroadcastQueueMaxMsgs / rebroadcastPeerQueueHeadroomDiv
	softBytes := BroadcastQueueMaxBytes / rebroadcastPeerQueueHeadroomDiv
	sentPeers := 0
	for i := 0; i < targetCount; i++ {
		p := peers[(startOffset+i)%len(peers)]
		if p.queue.EnqueueTxBestEffort(hashes, payload, softMsgs, softBytes) {
			sentPeers++
		}
	}
	return sentPeers
}

// RebroadcastEligibleTxs performs one bounded, round-robin pass over uncommitted
// user account heads in AccountPool and re-broadcasts those that satisfy
// ValidPrice and acknowledgement recency at the current frontier and are due
// (either immediately on a Dynamic Plasma price drop or after pending >=
// RebroadcastMinPendingMomentums with exponential backoff). Screens accounts
// with a zero-copy head peek before deep-copying only blocks that will be sent.
// Returns the number of blocks re-broadcast to at least one peer.
func (pm *ProtocolManager) RebroadcastEligibleTxs() int {
	if pm == nil || pm.mp == nil || pm.ap == nil || pm.rebroadcaster == nil {
		return 0
	}
	if !pm.ap.HasAnyUncommittedUserBlocks() {
		pm.rebroadcaster.clearHistory()
		return 0
	}
	if pm.ap.ReorgWindowOpen() {
		return 0
	}
	if pm.PeerCount() == 0 {
		return 0
	}
	if pm.downloader != nil {
		info := pm.downloader.SyncInfo()
		if info.State == SyncStateSyncing && info.TargetHeight > info.CurrentHeight+1 {
			return 0
		}
	}

	ms, release := pm.mp.GetFrontierMomentumStore()
	if ms == nil {
		return 0
	}

	frontier, fErr := ms.Frontier()
	if fErr != nil || frontier == nil {
		release()
		return 0
	}

	isDP := pm.mp.SporkIndex().IsSporkActiveAt(frontier.Height, types.DynamicPlasmaSpork)
	curPF, curPW := pow.ActivePrices(frontier.Version, frontier.NextFusionPrice, frontier.NextWorkPrice)

	var (
		hasParent          bool
		parentPF, parentPW uint64
	)
	if isDP && frontier.Height > 1 {
		if parent, pErr := ms.ByHeight(frontier.Height - 1); pErr == nil && parent != nil && parent.Hash == frontier.PreviousHash {
			parentPF, parentPW = pow.ActivePrices(parent.Version, parent.NextFusionPrice, parent.NextWorkPrice)
			hasParent = parentPF >= pow.MinResourcePrice && parentPW >= pow.MinResourcePrice
		}
	}

	ackReq, ackErr := chain.NewAcknowledgementRequirement(ms)
	if ackErr != nil {
		release()
		return 0
	}

	rb := pm.rebroadcaster
	rb.mu.Lock()
	sameFrontier := rb.lastHeight == frontier.Height && rb.lastHash == frontier.Hash
	prevHeight, prevPF, prevPW := rb.lastHeight, rb.lastPF, rb.lastPW
	hasLast := isDP && !sameFrontier && prevHeight > 0 && prevHeight < frontier.Height &&
		prevPF >= pow.MinResourcePrice && prevPW >= pow.MinResourcePrice
	priceDropped := false
	if isDP && !sameFrontier {
		if hasParent && (curPF < parentPF || curPW < parentPW) {
			priceDropped = true
		} else if hasLast && (curPF < prevPF || curPW < prevPW) {
			priceDropped = true
		}
	}
	rb.lastHeight = frontier.Height
	rb.lastHash = frontier.Hash
	rb.lastPF = curPF
	rb.lastPW = curPW
	cursorAddr := rb.cursorAddr
	rb.mu.Unlock()

	addrs := pm.ap.GetAllUncommittedUserAddresses()
	if len(addrs) == 0 {
		release()
		rb.clearHistory()
		return 0
	}

	startIdx := 0
	if cursorAddr != types.ZeroAddress {
		for i, a := range addrs {
			if a.Cmp(cursorAddr) > 0 {
				startIdx = i
				break
			}
		}
	}

	minPending := RebroadcastMinPendingMomentums
	if !isDP {
		minPending = RebroadcastMinPendingMomentumsPreDP
	}

	type selectedHead struct {
		block            *nom.AccountBlock
		admittedAtHeight uint64
	}
	var (
		selected         []*nom.AccountBlock
		selectedHeads    []selectedHead
		usedBytes        = 5 // outer RLP list header overhead
		lastAdvancedAddr types.Address
		hitPassCap       bool
	)

	for step := 0; step < len(addrs) && len(selected) < MaxRebroadcastBlocksPerPass && !hitPassCap; step++ {
		addr := addrs[(startIdx+step)%len(addrs)]

		// Zero-copy head screening: avoid deep-copying any AccountBlock until we
		// confirm the account's head is actually due and price/recency-eligible.
		peek, ok := pm.ap.PeekUncommittedUserHead(addr)
		if !ok {
			continue
		}

		rb.mu.Lock()
		rec := rb.history[peek.Hash]
		rb.mu.Unlock()
		// Re-admission after an earlier eviction resets stale backoff history
		// even if DeleteAccountBlock callbacks did not run (e.g. unstarted PM).
		if rec.attempts > 0 && (peek.AdmittedAtHeight > rec.lastSentHeight ||
			(rec.admittedAtHeight > 0 && peek.AdmittedAtHeight != rec.admittedAtHeight)) {
			rec = rebroadcastRecord{}
		}
		if rec.attempts >= MaxRebroadcastAttempts {
			continue
		}

		var newlyEligible bool
		if isDP && peek.BasePlasma > 0 {
			if !pow.ValidPrice(peek.FusedPlasma, peek.Difficulty, peek.BasePlasma, curPF, curPW, true) {
				continue
			}
			newlyEligible = !sameFrontier && isNewlyPriceEligible(
				peek.FusedPlasma, peek.Difficulty, peek.BasePlasma,
				hasParent, parentPF, parentPW,
				hasLast, prevPF, prevPW,
			)
			if !isHeadEligibleForRebroadcast(frontier.Height, peek.AdmittedAtHeight, minPending, priceDropped, newlyEligible, rec) {
				continue
			}
		} else if !isDP {
			if !isHeadEligibleForRebroadcast(frontier.Height, peek.AdmittedAtHeight, minPending, false, false, rec) {
				continue
			}
		}

		if ackReq.Active() {
			if err := ackReq.CheckAcknowledgement(peek.Address, peek.MomentumAcknowledged); err != nil {
				continue
			}
		}
		if hdr, err := ms.GetAccountHeaderByHash(peek.Hash); err == nil && hdr != nil {
			continue
		}

		// Head passed zero-copy screening (or needs BasePlasma fallback): deep-copy
		// only the bounded contiguous prefix for this account.
		entries := pm.ap.SnapshotUncommittedUserBlocks(addr, MaxRebroadcastBlocksPerAccount)
		if len(entries) == 0 || entries[0].Block == nil {
			continue
		}
		head := entries[0]
		if head.Block.Hash != peek.Hash {
			// Concurrent confirmation/replacement changed the head; skip for this pass.
			continue
		}
		if isDP && peek.BasePlasma == 0 {
			headBase, baseOK := resolveRebroadcastBasePlasma(ms, pm.params, head.Block)
			if !baseOK || !pow.ValidPrice(head.Block.FusedPlasma, head.Block.Difficulty, headBase, curPF, curPW, true) {
				continue
			}
			newlyEligible = !sameFrontier && isNewlyPriceEligible(
				head.Block.FusedPlasma, head.Block.Difficulty, headBase,
				hasParent, parentPF, parentPW,
				hasLast, prevPF, prevPW,
			)
			if !isHeadEligibleForRebroadcast(frontier.Height, head.AdmittedAtHeight, minPending, priceDropped, newlyEligible, rec) {
				continue
			}
		}

		addedForAddr := 0
		for j, ent := range entries {
			if len(selected) >= MaxRebroadcastBlocksPerPass {
				hitPassCap = true
				break
			}
			blk := ent.Block
			if blk == nil {
				break
			}
			if j > 0 {
				if hdr, err := ms.GetAccountHeaderByHash(blk.Hash); err == nil && hdr != nil {
					break
				}
				if ackReq.Active() {
					if err := ackReq.CheckAcknowledgement(blk.Address, blk.MomentumAcknowledged); err != nil {
						break
					}
				}
				if isDP {
					base, baseOK := resolveRebroadcastBasePlasma(ms, pm.params, blk)
					if !baseOK || !pow.ValidPrice(blk.FusedPlasma, blk.Difficulty, base, curPF, curPW, true) {
						break
					}
				}
			}

			enc, encErr := blk.EncodeRLP()
			if encErr != nil {
				break
			}
			estBytes := len(enc) + 5
			if usedBytes+estBytes > MaxRebroadcastBytesPerPass {
				hitPassCap = true
				break
			}
			selected = append(selected, blk)
			usedBytes += estBytes
			addedForAddr++
		}
		if addedForAddr > 0 {
			selectedHeads = append(selectedHeads, selectedHead{
				block:            head.Block,
				admittedAtHeight: head.AdmittedAtHeight,
			})
			lastAdvancedAddr = addr
		}
	}

	frontierHeight := frontier.Height
	// Always release the MVCC FrontierView before touching peer broadcast queues.
	release()

	sentCount := 0
	if len(selected) > 0 {
		if sentPeers := pm.RebroadcastTxs(selected); sentPeers > 0 {
			sentCount = len(selected)
			rb.mu.Lock()
			if lastAdvancedAddr != types.ZeroAddress {
				rb.cursorAddr = lastAdvancedAddr
			}
			// Record attempt budget on the account HEAD only, so tail blocks
			// piggybacking behind head retain a fresh budget if head confirms.
			for _, sh := range selectedHeads {
				blk := sh.block
				rec := rb.history[blk.Hash]
				if rec.attempts > 0 && (sh.admittedAtHeight > rec.lastSentHeight ||
					(rec.admittedAtHeight > 0 && sh.admittedAtHeight != rec.admittedAtHeight)) {
					rec = rebroadcastRecord{}
				}
				rec.addr = blk.Address
				rec.height = blk.Height
				rec.admittedAtHeight = sh.admittedAtHeight
				rec.lastSentHeight = frontierHeight
				if rec.attempts < MaxRebroadcastAttempts {
					rec.attempts++
				}
				rb.history[blk.Hash] = rec
			}
			rb.mu.Unlock()
		}
	}

	pm.pruneRebroadcastHistory(frontierHeight)
	return sentCount
}

func (rb *txRebroadcaster) clearHistory() {
	rb.mu.Lock()
	if len(rb.history) > 0 {
		clear(rb.history)
	}
	rb.mu.Unlock()
}

func (pm *ProtocolManager) pruneRebroadcastHistory(frontierHeight uint64) {
	rb := pm.rebroadcaster
	rb.mu.Lock()
	n := len(rb.history)
	if n == 0 || (n <= MaxRebroadcastTrackedTxs/2 && frontierHeight%16 != 0) {
		rb.mu.Unlock()
		return
	}
	type tracked struct {
		hash   types.Hash
		addr   types.Address
		height uint64
		sentAt uint64
	}
	snapshot := make([]tracked, 0, n)
	for h, rec := range rb.history {
		snapshot = append(snapshot, tracked{
			hash:   h,
			addr:   rec.addr,
			height: rec.height,
			sentAt: rec.lastSentHeight,
		})
	}
	rb.mu.Unlock()

	var stale []types.Hash
	for _, item := range snapshot {
		if !pm.ap.HasUncommittedBlock(item.addr, types.HashHeight{Hash: item.hash, Height: item.height}) {
			stale = append(stale, item.hash)
		}
	}

	rb.mu.Lock()
	for _, h := range stale {
		delete(rb.history, h)
	}
	for len(rb.history) > MaxRebroadcastTrackedTxs {
		var (
			oldestHash types.Hash
			oldestSent uint64
			first      = true
		)
		for h, rec := range rb.history {
			if first || rec.lastSentHeight < oldestSent {
				oldestHash = h
				oldestSent = rec.lastSentHeight
				first = false
			}
		}
		if first {
			break
		}
		delete(rb.history, oldestHash)
	}
	rb.mu.Unlock()
}
