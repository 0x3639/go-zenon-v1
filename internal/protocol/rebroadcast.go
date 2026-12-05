package protocol

import (
	"context"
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
	// a user block must stay uncommitted before periodic re-broadcast triggers.
	// On a Dynamic Plasma resource price decrease, previously underpriced blocks
	// admitted before the current momentum are re-broadcast immediately without
	// waiting for this age threshold.
	RebroadcastMinPendingMomentums uint64 = 2

	// RebroadcastBaseCooldownMomentums is the initial per-block momentum cooldown
	// after its first re-broadcast attempt; subsequent attempts double up to
	// RebroadcastMaxCooldownMomentums.
	RebroadcastBaseCooldownMomentums uint64 = 3

	// RebroadcastMaxCooldownMomentums caps exponential backoff between repeated
	// re-broadcasts of the same uncommitted block.
	RebroadcastMaxCooldownMomentums uint64 = 24

	// MaxRebroadcastAttempts caps how many times a single uncommitted block is
	// re-broadcast before leaving final cleanup to AccountPool TTL eviction.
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

	// MaxRebroadcastTrackedTxs bounds the per-tx backoff history map.
	MaxRebroadcastTrackedTxs = 4096

	// rebroadcastPeerQueueHeadroomDiv limits best-effort re-broadcast enqueues
	// to peers below 1/2 of BroadcastQueueMaxMsgs and BroadcastQueueMaxBytes.
	rebroadcastPeerQueueHeadroomDiv = 2
)

type rebroadcastRecord struct {
	addr           types.Address
	height         uint64
	lastSentHeight uint64
	attempts       uint8
}

type txRebroadcaster struct {
	mu         sync.Mutex // leaf lock: NEVER held across AccountPool, MomentumPool, or peerSet calls
	lastHeight uint64
	lastHash   types.Hash
	lastPF     uint64
	lastPW     uint64
	cursorAddr types.Address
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
	// Lock-free O(1) fast path during bulk sync when AccountPool is empty.
	if !l.pm.ap.HasAnyUncommitted() {
		return
	}
	select {
	case l.pm.rebroadcastWake <- struct{}{}:
	default:
	}
}

func (l *rebroadcastMomentumListener) DeleteMomentum(_ *nom.Momentum) {}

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

func isHeadEligibleForRebroadcast(frontierHeight, admittedAt uint64, priceDropped bool, rec rebroadcastRecord) bool {
	if rec.attempts >= MaxRebroadcastAttempts {
		return false
	}
	if rec.attempts == 0 {
		if priceDropped && frontierHeight > admittedAt {
			return true
		}
		return frontierHeight > admittedAt && frontierHeight-admittedAt >= RebroadcastMinPendingMomentums
	}
	// If a reorg rolled the chain back below lastSentHeight, allow recovery once
	// the block is older than the frontier (or price dropped).
	if frontierHeight < rec.lastSentHeight {
		if priceDropped && frontierHeight > admittedAt {
			return true
		}
		return frontierHeight > admittedAt && frontierHeight-admittedAt >= RebroadcastMinPendingMomentums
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

// RebroadcastTxs enqueues blocks as a best-effort TxMsg (0x12) to connected
// peers with sufficient BroadcastQueue headroom, bypassing stale KnownTxs
// entries (and refreshing KnownTxs on enqueue). Peers whose queue exceeds half
// capacity are skipped without disconnecting. Returns the number of peers to
// which the message was enqueued.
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

	softMsgs := BroadcastQueueMaxMsgs / rebroadcastPeerQueueHeadroomDiv
	softBytes := BroadcastQueueMaxBytes / rebroadcastPeerQueueHeadroomDiv
	peers := pm.snapshotPeers()
	sentPeers := 0
	for _, p := range peers {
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
// RebroadcastMinPendingMomentums with exponential backoff). Returns the number
// of blocks re-broadcast to at least one peer.
func (pm *ProtocolManager) RebroadcastEligibleTxs() int {
	if pm == nil || pm.mp == nil || pm.ap == nil || pm.rebroadcaster == nil {
		return 0
	}
	if !pm.ap.HasAnyUncommitted() {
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

	var parentPF, parentPW uint64
	if isDP && frontier.Height > 1 {
		if parent, pErr := ms.ByHeight(frontier.Height - 1); pErr == nil && parent != nil && parent.Hash == frontier.PreviousHash {
			parentPF, parentPW = pow.ActivePrices(parent.Version, parent.NextFusionPrice, parent.NextWorkPrice)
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
	priceDropped := false
	if isDP && !sameFrontier {
		if (parentPF > 0 && curPF < parentPF) || (parentPW > 0 && curPW < parentPW) {
			priceDropped = true
		} else if rb.lastHeight > 0 && rb.lastHeight < frontier.Height &&
			((rb.lastPF > 0 && curPF < rb.lastPF) || (rb.lastPW > 0 && curPW < rb.lastPW)) {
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

	var (
		selected         []*nom.AccountBlock
		usedBytes        = 5 // outer RLP list header overhead
		lastAdvancedAddr types.Address
		hitPassCap       bool
	)

	for step := 0; step < len(addrs) && len(selected) < MaxRebroadcastBlocksPerPass && !hitPassCap; step++ {
		addr := addrs[(startIdx+step)%len(addrs)]
		entries := pm.ap.SnapshotUncommittedUserBlocks(addr, MaxRebroadcastBlocksPerAccount)
		if len(entries) == 0 {
			continue
		}

		head := entries[0]
		if head.Block == nil {
			continue
		}
		if hdr, err := ms.GetAccountHeaderByHash(head.Block.Hash); err == nil && hdr != nil {
			continue
		}
		if ackReq.Active() {
			if err := ackReq.Check(head.Block); err != nil {
				continue
			}
		}
		if isDP {
			headBase, ok := resolveRebroadcastBasePlasma(ms, pm.params, head.Block)
			if !ok || !pow.ValidPrice(head.Block.FusedPlasma, head.Block.Difficulty, headBase, curPF, curPW, true) {
				continue
			}
		}

		rb.mu.Lock()
		rec := rb.history[head.Block.Hash]
		rb.mu.Unlock()

		if !isHeadEligibleForRebroadcast(frontier.Height, head.AdmittedAtHeight, priceDropped, rec) {
			continue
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
					if err := ackReq.Check(blk); err != nil {
						break
					}
				}
				if isDP {
					base, ok := resolveRebroadcastBasePlasma(ms, pm.params, blk)
					if !ok || !pow.ValidPrice(blk.FusedPlasma, blk.Difficulty, base, curPF, curPW, true) {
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
			for _, blk := range selected {
				rec := rb.history[blk.Hash]
				rec.addr = blk.Address
				rec.height = blk.Height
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
