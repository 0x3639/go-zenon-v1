package engine

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"sync"
	"sync/atomic"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/election"
	"github.com/0x3639/go-zenon-v1/internal/consensus/points"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

const (
	legacyDposEngineName          = "legacy-dpos-v1"
	legacyDposEngineVersion       = uint64(1)
	ed25519PubKeyLen              = 32
	defaultEpochDelegationsLRUCap = 4 // P3-07: bounded to 4 recent epochs (< 5 MiB)
)

type epochDelegationsCacheKey struct {
	epoch        uint64
	endBlockHash types.Hash
}

type cachedFrontierWeights struct {
	frontier types.HashHeight
	weights  map[string]common.Uint256
}

type cachedFrontierEpochStats struct {
	frontier types.HashHeight
	epoch    uint64
	stats    *EpochStats
}

// LegacyDposV1 implements Alphanet's 30-slot DPoS v1 consensus engine over
// ElectionStore, PointStore, Ticker, and optional DelegationIndex/MomentumPool
// resolvers (spec/04 §2.1-§2.4).
type LegacyDposV1 struct {
	elections             *election.ElectionStore
	points                *points.PointStore
	ticker                election.Ticker
	delegations           points.DelegationResolver
	backers               BackerResolver
	histStores            points.HistoricalStoreResolver
	epochDelegationsCache *election.LruCache[epochDelegationsCacheKey, map[string]*PillarDelegationDetail]

	// Per-frontier lock-free caches with singleflight deduplication so 256+
	// concurrent RPC callers (e.g. embedded.pillar.getAll at Alphanet height 1)
	// share a single computation (P7-05/P7-06).
	weightsCache    atomic.Pointer[cachedFrontierWeights]
	weightsFlightMu sync.Mutex
	statsCache      atomic.Pointer[cachedFrontierEpochStats]
	statsFlightMu   sync.Mutex

	mu                     sync.Mutex
	running                bool
	finalityRollbackWindow uint64
	pool                   *chain.MomentumPool
	params                 *common.ProtocolParams
	listenerRegistered     bool
}

// Compile-time interface checks.
var (
	_ ConsensusEngine          = (*LegacyDposV1)(nil)
	_ FinalityCalculator       = (*LegacyDposV1)(nil)
	_ chain.ChainEventListener = (*LegacyDposV1)(nil)
)

// NewLegacyDposV1 constructs a LegacyDposV1 consensus engine.
// delegations, backers, and histStores may be nil (falling back to full-scan
// queries directly on the caller's MomentumStore). When histStores is a
// *chain.MomentumPool, it is automatically captured for FinalityWatermark
// advancement and ChainEventListener subscription on Start (P3-04).
func NewLegacyDposV1(
	elections *election.ElectionStore,
	pointStore *points.PointStore,
	ticker election.Ticker,
	delegations points.DelegationResolver,
	backers BackerResolver,
	histStores points.HistoricalStoreResolver,
) (*LegacyDposV1, error) {
	if elections == nil || pointStore == nil {
		return nil, ErrConsensusEngineUnavailable
	}
	var pool *chain.MomentumPool
	if mp, ok := histStores.(*chain.MomentumPool); ok {
		pool = mp
	}
	return &LegacyDposV1{
		elections:              elections,
		points:                 pointStore,
		ticker:                 ticker,
		delegations:            delegations,
		backers:                backers,
		histStores:             histStores,
		epochDelegationsCache:  election.NewLruCache[epochDelegationsCacheKey, map[string]*PillarDelegationDetail](defaultEpochDelegationsLRUCap),
		finalityRollbackWindow: DefaultFinalityRollbackWindow,
		pool:                   pool,
	}, nil
}

// EpochDelegationsCacheLen returns the number of finished epoch delegation
// summaries currently cached in RAM.
func (e *LegacyDposV1) EpochDelegationsCacheLen() int {
	if e.epochDelegationsCache == nil {
		return 0
	}
	return e.epochDelegationsCache.Len()
}

// EpochDelegationsCacheCap returns the maximum number of finished epoch
// delegation summaries retained in RAM (default 4).
func (e *LegacyDposV1) EpochDelegationsCacheCap() int {
	if e.epochDelegationsCache == nil {
		return 0
	}
	return e.epochDelegationsCache.Cap()
}

// SetParams configures optional ProtocolParams overrides used when evaluating
// Phase 1A spork masks at InclusionMomentumHeight (defaults to AlphanetParams).
func (e *LegacyDposV1) SetParams(params *common.ProtocolParams) {
	e.mu.Lock()
	e.params = params
	e.mu.Unlock()
}

func (e *LegacyDposV1) effectiveParams() *common.ProtocolParams {
	e.mu.Lock()
	p := e.params
	e.mu.Unlock()
	if p == nil {
		return common.AlphanetParams()
	}
	return p
}

// SetFinalityRollbackWindow overrides the legacy finality rollback window
// (defaults to DefaultFinalityRollbackWindow = 360 when w == 0).
func (e *LegacyDposV1) SetFinalityRollbackWindow(w uint64) {
	if w == 0 {
		w = DefaultFinalityRollbackWindow
	}
	e.mu.Lock()
	e.finalityRollbackWindow = w
	e.mu.Unlock()
}

// FinalizedHeightFor computes the monotonic legacy FinalityWatermark height
// for frontierHeight: max(1, frontierHeight - finalityRollbackWindow) (P3-04).
// While an enabled SunsetAnchorCheckpoint has not yet been reached, classical
// pre-sunset frontiers are unanchored and report 0 (DEEZ-B11).
func (e *LegacyDposV1) FinalizedHeightFor(frontierHeight uint64) uint64 {
	if anchor := e.effectiveParams().SunsetAnchor(); anchor.Enabled && frontierHeight < anchor.Height {
		return 0
	}
	e.mu.Lock()
	w := e.finalityRollbackWindow
	e.mu.Unlock()
	return LegacyFinalizedHeight(frontierHeight, w)
}

// MomentumPool returns the attached *chain.MomentumPool (if any).
func (e *LegacyDposV1) MomentumPool() *chain.MomentumPool {
	e.mu.Lock()
	defer e.mu.Unlock()
	return e.pool
}

// AttachMomentumPool wires mp to e for monotonic FinalityWatermark advancement
// on commit and ChainEventListener subscription (P3-04). If e is already
// started, immediately installs the finality hook and registers the listener
// outside e.mu.
func (e *LegacyDposV1) AttachMomentumPool(mp *chain.MomentumPool) {
	e.mu.Lock()
	oldPool := e.pool
	wasReg := e.listenerRegistered
	running := e.running
	e.pool = mp
	if oldPool != mp && wasReg {
		e.listenerRegistered = false
	}
	registerNew := running && mp != nil && (!wasReg || oldPool != mp)
	if registerNew {
		e.listenerRegistered = true
	}
	e.mu.Unlock()

	if oldPool != nil && oldPool != mp && wasReg {
		oldPool.UnregisterListener(e)
	}
	if registerNew {
		mp.SetFinalityHook(e.FinalizedHeightFor)
		mp.RegisterListener(e)
	}
}

// InsertMomentum implements chain.ChainEventListener and monotonically advances
// the attached MomentumPool's FinalityWatermark for m.Height (P3-04).
func (e *LegacyDposV1) InsertMomentum(m *nom.Momentum) {
	if m == nil || m.Height == 0 {
		return
	}
	e.mu.Lock()
	mp := e.pool
	e.mu.Unlock()
	if mp != nil {
		if fin := e.FinalizedHeightFor(m.Height); fin > 0 {
			mp.SetFinalizedHeight(fin)
		}
	}
}

// DeleteMomentum implements chain.ChainEventListener. Finished point/epoch
// caches are content-addressed by canonical endBlock hash; frontier hot caches
// are invalidated defensively on rollback.
func (e *LegacyDposV1) DeleteMomentum(_ *nom.Momentum) {
	e.weightsCache.Store(nil)
	e.statsCache.Store(nil)
}

// Name returns "legacy-dpos-v1".
func (e *LegacyDposV1) Name() string { return legacyDposEngineName }

// Version returns 1.
func (e *LegacyDposV1) Version() uint64 { return legacyDposEngineVersion }

// Start marks LegacyDposV1 active and wires FinalityWatermark advancement and
// ChainEventListener subscription onto any attached MomentumPool (P3-04).
// Idempotent.
func (e *LegacyDposV1) Start(ctx context.Context) error {
	if ctx != nil {
		if err := ctx.Err(); err != nil {
			return err
		}
	}
	e.mu.Lock()
	e.running = true
	mp := e.pool
	shouldWire := mp != nil && !e.listenerRegistered
	if shouldWire {
		e.listenerRegistered = true
	}
	e.mu.Unlock()

	if shouldWire {
		mp.SetFinalityHook(e.FinalizedHeightFor)
		mp.RegisterListener(e)
	}
	return nil
}

// Stop marks LegacyDposV1 inactive and unregisters its MomentumPool listener
// (preserving NomStore's monotonic FinalityWatermark). Idempotent.
func (e *LegacyDposV1) Stop() error {
	e.mu.Lock()
	e.running = false
	mp := e.pool
	wasReg := e.listenerRegistered
	e.listenerRegistered = false
	e.mu.Unlock()
	e.weightsCache.Store(nil)
	e.statsCache.Store(nil)

	if wasReg && mp != nil {
		mp.UnregisterListener(e)
	}
	return nil
}

// EpochTicker returns the consensus timing schedule configured on e.
func (e *LegacyDposV1) EpochTicker() election.Ticker {
	return e.ticker
}

// MaxReorgDepth returns the FinalityWatermark-clamped reorg depth
// EffectiveMaxReorgDepth(frontierHeight, finalizedHeight).
func (e *LegacyDposV1) MaxReorgDepth(frontierHeight, finalizedHeight uint64) uint64 {
	return EffectiveMaxReorgDepth(frontierHeight, finalizedHeight)
}

// VerifySeal validates that m is produced by the exact elected slot producer
// at a strictly on-grid 10-second slot timestamp extending parent (spec/04 §2.4).
func (e *LegacyDposV1) VerifySeal(parent *chain.MomentumStore, m *nom.Momentum) error {
	return e.VerifyMomentumProducer(parent, m)
}

// ResolveMomentumProducer resolves the canonical elected slot producer address
// for a committed or candidate momentum m (height > 1) against ms.
func (e *LegacyDposV1) ResolveMomentumProducer(ms *chain.MomentumStore, m *nom.Momentum) (types.Address, bool) {
	if ms == nil || m == nil || m.Height <= 1 {
		return types.ZeroAddress, false
	}
	tick, err := e.ticker.ToTick(m.TimestampUnix)
	if err != nil {
		return types.ZeroAddress, false
	}
	ed, proofBlock, err := e.points.ResolveElection(ms, tick)
	if err != nil || ed == nil || proofBlock == nil {
		return types.ZeroAddress, false
	}
	return election.SlotProducerAt(ed, e.ticker, tick, m.TimestampUnix)
}

// VerifyMomentumProducer validates m's producer address and strict on-grid slot
// timestamp against parent's proof-block election schedule, supporting in-place
// AuthRegistry-rotated 0x00 Pillars, native 0x02 PQ producer addresses, and
// InclusionMomentumHeight (m.Height) Spork #14 sunset enforcement (Landmine #2).
func (e *LegacyDposV1) VerifyMomentumProducer(parent *chain.MomentumStore, m *nom.Momentum) error {
	if parent == nil {
		return ErrNilMomentumStore
	}
	if m == nil {
		return ErrInvalidMomentum
	}
	if len(m.PublicKey) == 0 {
		return fmt.Errorf("%w: empty producer public key", ErrMProducerInvalid)
	}
	if m.Version < 3 && len(m.PublicKey) != ed25519PubKeyLen {
		return fmt.Errorf("%w: invalid ed25519 public key length %d", ErrMProducerInvalid, len(m.PublicKey))
	}

	tick, err := e.ticker.ToTick(m.TimestampUnix)
	if err != nil {
		return fmt.Errorf("%w: %v", ErrMProducerInvalid, err)
	}

	ed, proofBlock, err := e.points.ResolveElection(parent, tick)
	if err != nil {
		if errors.Is(err, election.ErrNoActivePillars) {
			return fmt.Errorf("%w: %v", ErrMProducerInvalid, err)
		}
		return err
	}
	if proofBlock == nil || ed == nil {
		return fmt.Errorf("%w: no proof block before %d for tick %d", ErrMProducerInvalid, e.ticker.GenProofTime(tick), tick)
	}

	expectedProducer, ok := election.SlotProducerAt(ed, e.ticker, tick, m.TimestampUnix)
	if !ok {
		return ErrMProducerInvalid
	}

	if m.Version < 3 {
		if types.PubKeyToAddress(m.PublicKey) != expectedProducer {
			return ErrMProducerInvalid
		}
		return nil
	}

	var incMask uint64
	if m.Height > 1 {
		incMask, err = parent.SporkMaskAtHeight(m.Height, e.effectiveParams())
		if err != nil {
			return err
		}
	}
	isPQAtInc := incMask&common.SporkBitPQAccounts != 0
	isSunsetAtInc := incMask&common.SporkBitLegacyCryptoSunset != 0

	if !isPQAtInc {
		edPub, ok := chain.ExtractMomentumProducerEd25519PK(m.PublicKey)
		if !ok || crypto.ValidateEd25519PublicKey(edPub) != nil || types.PubKeyToAddress(edPub) != expectedProducer {
			return ErrMProducerInvalid
		}
		return nil
	}

	if isSunsetAtInc {
		if len(m.PublicKey) == ed25519PubKeyLen || !crypto.IsPurePQAlg(m.PublicKey[0]) {
			return fmt.Errorf("%w: legacy or hybrid producer key disabled at height %d", ErrMProducerInvalid, m.Height)
		}
	}

	effRec, hasAuth, err := parent.EffectiveAuthRecordAt(expectedProducer, m.Height)
	if err != nil {
		return err
	}
	if hasAuth && effRec.HasActiveKey() {
		if !bytes.Equal(m.PublicKey, effRec.ActivePubKeyWire()) {
			return ErrMProducerInvalid
		}
		return nil
	}

	switch expectedProducer[0] {
	case types.PQUserAddrByte:
		algID, vErr := crypto.ValidatePublicKeyWire(m.PublicKey)
		if vErr != nil || algID == crypto.AlgEd25519 {
			return ErrMProducerInvalid
		}
		cachedWire, hasCached, cErr := parent.GetAccountStore(expectedProducer).GetCachedPublicKey()
		if cErr != nil {
			return cErr
		}
		if hasCached {
			if !bytes.Equal(m.PublicKey, cachedWire) {
				return ErrMProducerInvalid
			}
			return nil
		}
		derived, dErr := types.DerivePQAddressFromWire(m.PublicKey)
		if dErr != nil || derived != expectedProducer {
			return ErrMProducerInvalid
		}
		return nil

	case types.UserAddrByte:
		edPub, ok := chain.ExtractMomentumProducerEd25519PK(m.PublicKey)
		if !ok || crypto.ValidateEd25519PublicKey(edPub) != nil || types.PubKeyToAddress(edPub) != expectedProducer {
			return ErrMProducerInvalid
		}
		return nil

	default:
		return ErrMProducerInvalid
	}
}

func cloneWeightMap(src map[string]common.Uint256) map[string]common.Uint256 {
	if src == nil {
		return nil
	}
	out := make(map[string]common.Uint256, len(src))
	for k, v := range src {
		out[k] = v
	}
	return out
}

func cloneEpochStats(src *EpochStats) *EpochStats {
	if src == nil {
		return nil
	}
	pillars := make(map[string]*PillarEpochStat, len(src.Pillars))
	for name, st := range src.Pillars {
		if st == nil {
			pillars[name] = nil
			continue
		}
		cp := *st
		pillars[name] = &cp
	}
	return &EpochStats{
		Epoch:       src.Epoch,
		PrevHash:    src.PrevHash,
		EndHash:     src.EndHash,
		TotalWeight: src.TotalWeight,
		Pillars:     pillars,
	}
}

// GetPillarWeights returns the canonical period-point pillar delegation weight
// map for the last completed election tick max(tick(frontier) - 1, 0) (P3-02).
//
// For read-only stores, results are cached per canonical frontier (Height, Hash)
// with lock-free atomic reads and singleflight deduplication on misses so
// concurrent RPC bursts compute once (P7-05/P7-06).
func (e *LegacyDposV1) GetPillarWeights(ms *chain.MomentumStore) (map[string]common.Uint256, error) {
	if ms == nil {
		return nil, ErrNilMomentumStore
	}
	if ms.ReadOnly() {
		if hh, err := ms.Identifier(); err == nil && hh.Height > 0 && hh.Hash != types.ZeroHash {
			if c := e.weightsCache.Load(); c != nil && c.frontier == hh {
				return cloneWeightMap(c.weights), nil
			}
			e.weightsFlightMu.Lock()
			if c := e.weightsCache.Load(); c != nil && c.frontier == hh {
				e.weightsFlightMu.Unlock()
				return cloneWeightMap(c.weights), nil
			}
			weights, compErr := e.computePillarWeightsUncached(ms)
			if compErr == nil {
				e.weightsCache.Store(&cachedFrontierWeights{
					frontier: hh,
					weights:  cloneWeightMap(weights),
				})
			}
			e.weightsFlightMu.Unlock()
			return weights, compErr
		}
	}
	return e.computePillarWeightsUncached(ms)
}

func (e *LegacyDposV1) computePillarWeightsUncached(ms *chain.MomentumStore) (map[string]common.Uint256, error) {
	frontier, err := ms.Frontier()
	if err != nil || frontier == nil {
		return nil, err
	}
	curTick, err := e.ticker.ToTick(frontier.TimestampUnix)
	if err != nil {
		if errors.Is(err, election.ErrElectionBeforeGenesis) {
			return nil, nil
		}
		return nil, err
	}
	var targetTick uint64
	if curTick > 0 {
		targetTick = curTick - 1
	}
	pt, err := e.points.GetPeriodPoint(ms, targetTick)
	if err != nil || pt == nil {
		return nil, err
	}
	out := make(map[string]common.Uint256, len(pt.Content))
	for name, det := range pt.Content {
		if det == nil {
			continue
		}
		out[name] = det.Weight
	}
	return out, nil
}

// EpochStats returns epoch-wide pillar production counts and epoch-averaged
// weights derived from the compound epoch ConsensusPoint (spec/04 §2.4).
//
// For read-only stores, results are cached per (frontier (Height, Hash), epoch)
// with lock-free atomic reads and singleflight deduplication on misses so
// concurrent RPC bursts compute once (P7-05/P7-06).
func (e *LegacyDposV1) EpochStats(ms *chain.MomentumStore, epoch uint64) (*EpochStats, error) {
	if ms == nil {
		return nil, ErrNilMomentumStore
	}
	if ms.ReadOnly() {
		if hh, err := ms.Identifier(); err == nil && hh.Height > 0 && hh.Hash != types.ZeroHash {
			if c := e.statsCache.Load(); c != nil && c.frontier == hh && c.epoch == epoch {
				return cloneEpochStats(c.stats), nil
			}
			e.statsFlightMu.Lock()
			if c := e.statsCache.Load(); c != nil && c.frontier == hh && c.epoch == epoch {
				e.statsFlightMu.Unlock()
				return cloneEpochStats(c.stats), nil
			}
			stats, compErr := e.computeEpochStatsUncached(ms, epoch)
			if compErr == nil {
				e.statsCache.Store(&cachedFrontierEpochStats{
					frontier: hh,
					epoch:    epoch,
					stats:    cloneEpochStats(stats),
				})
			}
			e.statsFlightMu.Unlock()
			return stats, compErr
		}
	}
	return e.computeEpochStatsUncached(ms, epoch)
}

func (e *LegacyDposV1) computeEpochStatsUncached(ms *chain.MomentumStore, epoch uint64) (*EpochStats, error) {
	cp, err := e.points.GetCompoundPoint(ms, epoch)
	if err != nil || cp == nil {
		return nil, err
	}
	pillars := make(map[string]*PillarEpochStat, len(cp.Content))
	for name, det := range cp.Content {
		if det == nil {
			continue
		}
		pillars[name] = &PillarEpochStat{
			Name:             name,
			ProducedBlockNum: det.FactualNum,
			ExpectedBlockNum: det.ExpectedNum,
			Weight:           det.Weight,
		}
	}
	return &EpochStats{
		Epoch:       epoch,
		PrevHash:    cp.PrevHash,
		EndHash:     cp.EndHash,
		TotalWeight: cp.TotalWeight,
		Pillars:     pillars,
	}, nil
}

func clonePillarDelegationDetails(src map[string]*PillarDelegationDetail) map[string]*PillarDelegationDetail {
	if src == nil {
		return nil
	}
	out := make(map[string]*PillarDelegationDetail, len(src))
	for name, det := range src {
		if det == nil {
			out[name] = nil
			continue
		}
		backers := make(map[types.Address]common.Uint256, len(det.Backers))
		for addr, w := range det.Backers {
			backers[addr] = w
		}
		out[name] = &PillarDelegationDetail{
			Name:    det.Name,
			Weight:  det.Weight,
			Backers: backers,
		}
	}
	return out
}

type epochProofRun struct {
	hh    types.HashHeight
	count uint64
}

// GetPillarDelegationsByEpoch averages each pillar's total weight and every
// delegating backer's ZNN balance across all TicksPerEpoch ticks in epoch using
// truncated division (TruncDiv) by TicksPerEpoch (P3-01, P3-05).
//
// Semantics:
//   - Returns (nil, nil) if epoch has not started (frontier.TimestampUnix < TickStart(startTick)).
//   - Evaluates all TicksPerEpoch ticks in [startTick, endTick); for unfinished
//     epochs, not-yet-started ticks resolve their proof block via
//     GetMomentumBeforeTime(GenProofTime(tick)) (yielding frontier for future ticks)
//     without persisting tentative future elections.
//   - Finished epochs are cached in a bounded 4-entry LRU keyed by (epoch, lastEndBlockHash).
//
// Performance (P3-01):
//   - Uses an incremental run-length epoch backer stepper: initializes once at
//     the newest proof block H_0 (from DelegationIndex RAM when within undoWindow,
//     otherwise a single full scan), then streams only [0x77] rollback patches
//     from H_0 down to H_{R-1} flushing backers only on mutation or pillar-status
//     transition (O(backers + mutations) instead of O(288 * pillars * backers)).
func (e *LegacyDposV1) GetPillarDelegationsByEpoch(
	ms *chain.MomentumStore,
	epoch uint64,
) (map[string]*PillarDelegationDetail, error) {
	if ms == nil {
		return nil, ErrNilMomentumStore
	}
	startTick, endTick := e.ticker.EpochToTicks(epoch)
	if endTick <= startTick {
		return nil, nil
	}
	numTicks := endTick - startTick

	frontier, err := ms.Frontier()
	if err != nil || frontier == nil {
		return nil, err
	}
	if frontier.TimestampUnix < e.ticker.TickStart(startTick) {
		return nil, nil
	}
	msHH := frontier.Identifier()

	lastTickEndTs := e.ticker.TickEnd(endTick - 1)
	finished := frontier.TimestampUnix >= lastTickEndTs
	var cacheKey epochDelegationsCacheKey
	var canCache bool
	if finished && e.epochDelegationsCache != nil {
		lastEndBlock, err := ms.GetMomentumBeforeTime(lastTickEndTs)
		if err != nil {
			return nil, err
		}
		if lastEndBlock == nil {
			return nil, nil
		}
		cacheKey = epochDelegationsCacheKey{
			epoch:        epoch,
			endBlockHash: lastEndBlock.Hash,
		}
		if cached, ok := e.epochDelegationsCache.Get(cacheKey); ok {
			return clonePillarDelegationDetails(cached), nil
		}
		canCache = true
	}

	// 1. Collect all proof blocks across [startTick, endTick) in descending height
	//    order, coalescing consecutive ticks sharing the same proof block.
	runs := make([]epochProofRun, 0, min(numTicks, 32))
	var totalProofTicks uint64
	for offset := numTicks; offset > 0; offset-- {
		tick := startTick + offset - 1
		proofBlock, err := ms.GetMomentumBeforeTime(e.ticker.GenProofTime(tick))
		if err != nil {
			return nil, err
		}
		if proofBlock == nil {
			continue
		}
		proofHH := proofBlock.Identifier()
		if proofHH != msHH && e.histStores == nil && !ms.HasStoreLoader() {
			return nil, fmt.Errorf("%w: proof height %d != frontier height %d",
				points.ErrHistoricalStoreUnavailable, proofHH.Height, msHH.Height)
		}
		totalProofTicks++
		if n := len(runs); n > 0 && runs[n-1].hh == proofHH {
			runs[n-1].count++
		} else {
			runs = append(runs, epochProofRun{hh: proofHH, count: 1})
		}
	}
	if totalProofTicks == 0 {
		return nil, nil
	}

	var fastBackerIdx *chain.DelegationIndex
	customBackers := false
	if e.backers == nil {
		if ms.ReadOnly() {
			fastBackerIdx = ms.DelegationIndex()
		}
	} else if idx, ok := e.backers.(*chain.DelegationIndex); ok {
		fastBackerIdx = idx
	} else {
		customBackers = true
	}

	var (
		sumPillarWeight map[string]common.Uint256
		sumBackerWeight map[string]map[types.Address]common.Uint256
	)

	usedFast := false
	if !customBackers {
		if !ms.HasStoreLoader() {
			var stepper *chain.HistoricalStepper
			if len(runs) > 1 || runs[0].hh != msHH {
				if prov, ok := e.histStores.(points.HistoricalStepperProvider); ok {
					st, stErr := prov.OpenHistoricalStepper(ms)
					if stErr != nil {
						return nil, stErr
					}
					stepper = st
				}
			}
			if stepper != nil {
				defer stepper.Close()
			}
			canStep := len(runs) == 1 || (stepper != nil && !stepper.UseLoader())
			if canStep && stepper != nil && !stepper.UseLoader() {
				canon, cErr := stepper.IsCanonical(runs[0].hh)
				if cErr != nil {
					return nil, cErr
				}
				if !canon {
					canStep = false
				}
			}
			if canStep {
				sumPillarWeight, sumBackerWeight, err = e.computeEpochBackersIncremental(
					ms, msHH, runs, fastBackerIdx, stepper,
				)
				if err != nil {
					return nil, err
				}
				usedFast = true
			}
		} else if prov, ok := e.histStores.(points.HistoricalStepperProvider); ok {
			// P3-09: Even on a storeLoader-carrying staged MomentumStore (e.g.
			// Stage-4 coalesced sync), evaluate all committed canonical proof
			// runs <= committedH via the O(backers + mutations) incremental
			// rollback stepper, invoking storeLoader ONLY for uncommitted
			// staged proof runs > committedH.
			committedStepper, stErr := prov.OpenHistoricalStepper(nil)
			if stErr != nil {
				return nil, stErr
			}
			defer committedStepper.Close()

			if !committedStepper.UseLoader() {
				committedH := committedStepper.ViewIdentifier().Height
				splitIdx := len(runs)
				for i, run := range runs {
					if run.hh.Height <= committedH {
						splitIdx = i
						break
					}
				}
				if splitIdx < len(runs) {
					allCanon := true
					for j := splitIdx; j < len(runs); j++ {
						canon, cErr := committedStepper.IsCanonical(runs[j].hh)
						if cErr != nil {
							return nil, cErr
						}
						if !canon {
							allCanon = false
							break
						}
					}
					if allCanon {
						if splitIdx == 0 {
							sumPillarWeight, sumBackerWeight, err = e.computeEpochBackersIncremental(
								ms, msHH, runs, fastBackerIdx, committedStepper,
							)
							if err != nil {
								return nil, err
							}
						} else {
							stagedPillar, stagedBacker, sErr := e.computeEpochBackersFallback(
								ms, msHH, runs[:splitIdx], fastBackerIdx, false,
							)
							if sErr != nil {
								return nil, sErr
							}
							commPillar, commBacker, cErr := e.computeEpochBackersIncremental(
								ms, msHH, runs[splitIdx:], fastBackerIdx, committedStepper,
							)
							if cErr != nil {
								return nil, cErr
							}
							sumPillarWeight, sumBackerWeight, err = mergeEpochBackerSums(
								commPillar, commBacker, stagedPillar, stagedBacker,
							)
							if err != nil {
								return nil, err
							}
						}
						usedFast = true
					}
				}
			}
		}
	}

	if !usedFast {
		sumPillarWeight, sumBackerWeight, err = e.computeEpochBackersFallback(
			ms, msHH, runs, fastBackerIdx, customBackers,
		)
		if err != nil {
			return nil, err
		}
	}

	divisor := common.FromUint64(numTicks)
	out := make(map[string]*PillarDelegationDetail, len(sumPillarWeight))
	for name, totalW := range sumPillarWeight {
		avgW, _, err := totalW.DivMod(divisor)
		if err != nil {
			return nil, err
		}
		bMap := sumBackerWeight[name]
		avgBackers := make(map[types.Address]common.Uint256, len(bMap))
		for addr, bw := range bMap {
			avgB, _, err := bw.DivMod(divisor)
			if err != nil {
				return nil, err
			}
			avgBackers[addr] = avgB
		}
		out[name] = &PillarDelegationDetail{
			Name:    name,
			Weight:  avgW,
			Backers: avgBackers,
		}
	}

	if canCache {
		e.epochDelegationsCache.Put(cacheKey, clonePillarDelegationDetails(out))
	}
	return out, nil
}

func mergeEpochBackerSums(
	dstPillar map[string]common.Uint256,
	dstBacker map[string]map[types.Address]common.Uint256,
	srcPillar map[string]common.Uint256,
	srcBacker map[string]map[types.Address]common.Uint256,
) (map[string]common.Uint256, map[string]map[types.Address]common.Uint256, error) {
	if dstPillar == nil {
		dstPillar = make(map[string]common.Uint256, len(srcPillar))
	}
	if dstBacker == nil {
		dstBacker = make(map[string]map[types.Address]common.Uint256, len(srcBacker))
	}
	for pName, w := range srcPillar {
		cur, exists := dstPillar[pName]
		if !exists {
			dstPillar[pName] = w
			continue
		}
		sum, ov := cur.Add(w)
		if ov {
			return nil, nil, fmt.Errorf("%w: pillar %q", ErrWeightOverflow, pName)
		}
		dstPillar[pName] = sum
	}
	for pName, bMap := range srcBacker {
		dst := dstBacker[pName]
		if dst == nil {
			dst = make(map[types.Address]common.Uint256, len(bMap))
			dstBacker[pName] = dst
		}
		for addr, bw := range bMap {
			cur, exists := dst[addr]
			if !exists {
				dst[addr] = bw
				continue
			}
			sum, ov := cur.Add(bw)
			if ov {
				return nil, nil, fmt.Errorf("%w: pillar %q backer %s", ErrWeightOverflow, pName, addr)
			}
			dst[addr] = sum
		}
	}
	return dstPillar, dstBacker, nil
}

// computeEpochBackersIncremental computes exact per-pillar and per-backer tick
// weight sums across runs (ordered strictly descending by height) using at most
// 1 snapshot initialization at runs[0].hh followed by streaming [0x77] rollback
// patch deltas with run-length tick accumulation (P3-01).
func (e *LegacyDposV1) computeEpochBackersIncremental(
	ms *chain.MomentumStore,
	msHH types.HashHeight,
	runs []epochProofRun,
	fastBackerIdx *chain.DelegationIndex,
	stepper *chain.HistoricalStepper,
) (map[string]common.Uint256, map[string]map[types.Address]common.Uint256, error) {
	h0 := runs[0].hh

	var msH0 *chain.MomentumStore
	var msH0Rel func()
	defer func() {
		if msH0Rel != nil {
			msH0Rel()
		}
	}()

	ensureMSH0 := func() (*chain.MomentumStore, error) {
		if msH0 != nil {
			return msH0, nil
		}
		if h0 == msHH {
			msH0 = ms
			return msH0, nil
		}
		if stepper != nil {
			stMS, err := stepper.StepTo(h0)
			if err != nil {
				return nil, err
			}
			msH0 = stMS
			return msH0, nil
		}
		if e.histStores == nil {
			return nil, fmt.Errorf("%w: proof height %d != frontier height %d",
				points.ErrHistoricalStoreUnavailable, h0.Height, msHH.Height)
		}
		histMS, rel, err := e.histStores.GetMomentumStoreAt(h0)
		if err != nil {
			return nil, err
		}
		msH0 = histMS
		msH0Rel = rel
		return msH0, nil
	}

	// Initialize complete pillar/backer/balance state once at H_0.
	var snap *chain.AllBackersSnapshot
	if fastBackerIdx != nil {
		if s, ok := fastBackerIdx.SnapshotAllBackersForFrontier(h0); ok {
			snap = s
		}
	}
	if snap == nil {
		st, err := ensureMSH0()
		if err != nil {
			return nil, nil, err
		}
		snap, err = chain.ComputeAllPillarBackersFullScan(st)
		if err != nil {
			return nil, nil, err
		}
	}

	pillarsByHash := snap.PillarsByHash
	activePillars := snap.ActivePillars
	backerPillar := snap.BackerPillar
	knownBal := snap.BackerBalance

	pillarBackers := make(map[string]map[types.Address]struct{}, len(activePillars)+4)
	backerSince := make(map[types.Address]uint64, len(backerPillar))
	for addr, pName := range backerPillar {
		set := pillarBackers[pName]
		if set == nil {
			set = make(map[types.Address]struct{})
			pillarBackers[pName] = set
		}
		set[addr] = struct{}{}
		backerSince[addr] = 0
	}

	sumPillarWeight := make(map[string]common.Uint256, len(activePillars))
	sumBackerWeight := make(map[string]map[types.Address]common.Uint256, len(activePillars))

	flushBacker := func(addr types.Address, pName string, curElapsed uint64) error {
		since := backerSince[addr]
		backerSince[addr] = curElapsed
		if !activePillars[pName] {
			return nil
		}
		dt := curElapsed - since
		if dt == 0 {
			return nil
		}
		dst := sumBackerWeight[pName]
		if dst == nil {
			dst = make(map[types.Address]common.Uint256, len(pillarBackers[pName]))
			sumBackerWeight[pName] = dst
		}
		bal := knownBal[addr]
		if bal.IsZero() {
			if _, exists := dst[addr]; !exists {
				dst[addr] = common.ZeroUint256()
			}
			return nil
		}
		contrib, ov := bal.Mul(common.FromUint64(dt))
		if ov {
			return fmt.Errorf("%w: pillar %q backer %s", ErrWeightOverflow, pName, addr)
		}
		nextB, ov := dst[addr].Add(contrib)
		if ov {
			return fmt.Errorf("%w: pillar %q backer %s", ErrWeightOverflow, pName, addr)
		}
		dst[addr] = nextB

		nextP, ov := sumPillarWeight[pName].Add(contrib)
		if ov {
			return fmt.Errorf("%w: pillar %q", ErrWeightOverflow, pName)
		}
		sumPillarWeight[pName] = nextP
		return nil
	}

	var elapsedTicks uint64
	for rIdx, run := range runs {
		// Record every active pillar at this run so 0-backer active pillars appear in output.
		for pName, active := range activePillars {
			if active {
				if _, exists := sumPillarWeight[pName]; !exists {
					sumPillarWeight[pName] = common.ZeroUint256()
				}
			}
		}
		elapsedTicks += run.count

		if rIdx+1 >= len(runs) {
			break
		}
		nextH := runs[rIdx+1].hh.Height
		for h := run.hh.Height; h > nextH; h-- {
			rb, err := stepper.GetRollbackPatch(h)
			if err != nil {
				return nil, nil, fmt.Errorf("consensus: rollback patch at height %d: %w", h, err)
			}
			if rb == nil || rb.Len() == 0 {
				continue
			}
			err = chain.ForEachBackerMutation(rb, func(mut chain.BackerMutation) error {
				switch mut.Kind {
				case chain.BackerMutPillarInfo:
					if mut.Deleted {
						prev, existed := pillarsByHash[mut.NameHash]
						delete(pillarsByHash, mut.NameHash)
						if existed && activePillars[prev.Name] {
							for addr := range pillarBackers[prev.Name] {
								if err := flushBacker(addr, prev.Name, elapsedTicks); err != nil {
									return err
								}
							}
							delete(activePillars, prev.Name)
						}
						return nil
					}
					rec := mut.Pillar
					if prev, existed := pillarsByHash[mut.NameHash]; existed && prev.Name != rec.Name && activePillars[prev.Name] {
						for addr := range pillarBackers[prev.Name] {
							if err := flushBacker(addr, prev.Name, elapsedTicks); err != nil {
								return err
							}
						}
						delete(activePillars, prev.Name)
					}
					pillarsByHash[mut.NameHash] = rec
					wasActive := activePillars[rec.Name]
					nowActive := rec.IsActive()
					if wasActive && !nowActive {
						for addr := range pillarBackers[rec.Name] {
							if err := flushBacker(addr, rec.Name, elapsedTicks); err != nil {
								return err
							}
						}
						delete(activePillars, rec.Name)
					} else if !wasActive && nowActive {
						activePillars[rec.Name] = true
						for addr := range pillarBackers[rec.Name] {
							backerSince[addr] = elapsedTicks
						}
					}

				case chain.BackerMutDelegationInfo:
					if oldPillar, wasDel := backerPillar[mut.Addr]; wasDel {
						if err := flushBacker(mut.Addr, oldPillar, elapsedTicks); err != nil {
							return err
						}
						if set := pillarBackers[oldPillar]; set != nil {
							delete(set, mut.Addr)
							if len(set) == 0 {
								delete(pillarBackers, oldPillar)
							}
						}
						delete(backerPillar, mut.Addr)
					}
					if !mut.Deleted {
						backerPillar[mut.Addr] = mut.PillarName
						set := pillarBackers[mut.PillarName]
						if set == nil {
							set = make(map[types.Address]struct{})
							pillarBackers[mut.PillarName] = set
						}
						set[mut.Addr] = struct{}{}
						backerSince[mut.Addr] = elapsedTicks
						if _, hasBal := knownBal[mut.Addr]; !hasBal {
							st, err := ensureMSH0()
							if err != nil {
								return err
							}
							bal, err := st.GetZnnBalance(mut.Addr)
							if err != nil {
								return err
							}
							knownBal[mut.Addr] = bal
						}
					}

				case chain.BackerMutZnnBalance:
					if pName, isDel := backerPillar[mut.Addr]; isDel {
						if err := flushBacker(mut.Addr, pName, elapsedTicks); err != nil {
							return err
						}
					}
					if mut.Deleted {
						knownBal[mut.Addr] = common.ZeroUint256()
					} else {
						knownBal[mut.Addr] = mut.ZnnBalance
					}
				}
				return nil
			})
			if err != nil {
				return nil, nil, err
			}
		}
	}

	// Final flush for all remaining active-pillar backers across their final run.
	for addr, pName := range backerPillar {
		if err := flushBacker(addr, pName, elapsedTicks); err != nil {
			return nil, nil, err
		}
	}

	return sumPillarWeight, sumBackerWeight, nil
}

// computeEpochBackersFallback handles custom injected BackerResolvers, custom
// storeLoaders, or non-stepper HistoricalStoreResolvers using one scan per
// distinct proof block weighted by run.count.
func (e *LegacyDposV1) computeEpochBackersFallback(
	ms *chain.MomentumStore,
	msHH types.HashHeight,
	runs []epochProofRun,
	fastBackerIdx *chain.DelegationIndex,
	customBackers bool,
) (map[string]common.Uint256, map[string]map[types.Address]common.Uint256, error) {
	var stepper *chain.HistoricalStepper
	defer func() {
		if stepper != nil {
			stepper.Close()
		}
	}()

	sumPillarWeight := make(map[string]common.Uint256)
	sumBackerWeight := make(map[string]map[types.Address]common.Uint256)

	for _, run := range runs {
		proofHH := run.hh
		mult := common.FromUint64(run.count)

		loadTarget := func() (*chain.MomentumStore, func(), error) {
			if proofHH == msHH {
				return ms, nil, nil
			}
			if histMS, rel, ok, err := ms.LoadStoreAt(proofHH); ok {
				if err != nil {
					if rel != nil {
						rel()
					}
					return nil, nil, err
				}
				return histMS, rel, nil
			}
			if e.histStores == nil {
				return nil, nil, fmt.Errorf("%w: proof height %d != frontier height %d",
					points.ErrHistoricalStoreUnavailable, proofHH.Height, msHH.Height)
			}
			if prov, ok := e.histStores.(points.HistoricalStepperProvider); ok {
				if stepper == nil {
					st, err := prov.OpenHistoricalStepper(ms)
					if err != nil {
						return nil, nil, err
					}
					stepper = st
				}
				histMS, err := stepper.StepTo(proofHH)
				if err != nil {
					return nil, nil, err
				}
				return histMS, nil, nil
			}
			return e.histStores.GetMomentumStoreAt(proofHH)
		}

		if !customBackers {
			var snap *chain.AllBackersSnapshot
			if fastBackerIdx != nil {
				if s, ok := fastBackerIdx.SnapshotAllBackersForFrontier(proofHH); ok {
					snap = s
				}
			}
			if snap == nil {
				ts, rel, err := loadTarget()
				if err != nil {
					return nil, nil, err
				}
				snap, err = chain.ComputeAllPillarBackersFullScan(ts)
				if rel != nil {
					rel()
				}
				if err != nil {
					return nil, nil, err
				}
			}
			for pName, active := range snap.ActivePillars {
				if active {
					if _, exists := sumPillarWeight[pName]; !exists {
						sumPillarWeight[pName] = common.ZeroUint256()
					}
				}
			}
			for addr, pName := range snap.BackerPillar {
				if !snap.ActivePillars[pName] {
					continue
				}
				dst := sumBackerWeight[pName]
				if dst == nil {
					dst = make(map[types.Address]common.Uint256)
					sumBackerWeight[pName] = dst
				}
				bal := snap.BackerBalance[addr]
				contrib, ov := bal.Mul(mult)
				if ov {
					return nil, nil, fmt.Errorf("%w: pillar %q backer %s", ErrWeightOverflow, pName, addr)
				}
				nextB, ov := dst[addr].Add(contrib)
				if ov {
					return nil, nil, fmt.Errorf("%w: pillar %q backer %s", ErrWeightOverflow, pName, addr)
				}
				dst[addr] = nextB

				nextP, ov := sumPillarWeight[pName].Add(contrib)
				if ov {
					return nil, nil, fmt.Errorf("%w: pillar %q", ErrWeightOverflow, pName)
				}
				sumPillarWeight[pName] = nextP
			}
			continue
		}

		ts, rel, err := loadTarget()
		if err != nil {
			return nil, nil, err
		}
		var dels []types.PillarDelegation
		if e.delegations != nil {
			dels, err = e.delegations.ComputePillarDelegations(ts)
		} else {
			dels, err = ts.ComputePillarDelegations()
		}
		if err != nil {
			if rel != nil {
				rel()
			}
			return nil, nil, err
		}
		for _, d := range dels {
			contribP, ov := d.Weight.Mul(mult)
			if ov {
				if rel != nil {
					rel()
				}
				return nil, nil, fmt.Errorf("%w: pillar %q", ErrWeightOverflow, d.Name)
			}
			nextP, ov := sumPillarWeight[d.Name].Add(contribP)
			if ov {
				if rel != nil {
					rel()
				}
				return nil, nil, fmt.Errorf("%w: pillar %q", ErrWeightOverflow, d.Name)
			}
			sumPillarWeight[d.Name] = nextP

			backers, bErr := e.backers.ComputePillarBackers(ts, d.Name)
			if bErr != nil {
				if rel != nil {
					rel()
				}
				return nil, nil, bErr
			}
			dst := sumBackerWeight[d.Name]
			if dst == nil {
				dst = make(map[types.Address]common.Uint256, len(backers))
				sumBackerWeight[d.Name] = dst
			}
			for addr, bal := range backers {
				contribB, ov := bal.Mul(mult)
				if ov {
					if rel != nil {
						rel()
					}
					return nil, nil, fmt.Errorf("%w: pillar %q backer %s", ErrWeightOverflow, d.Name, addr)
				}
				nextB, ov := dst[addr].Add(contribB)
				if ov {
					if rel != nil {
						rel()
					}
					return nil, nil, fmt.Errorf("%w: pillar %q backer %s", ErrWeightOverflow, d.Name, addr)
				}
				dst[addr] = nextB
			}
		}
		if rel != nil {
			rel()
		}
	}

	return sumPillarWeight, sumBackerWeight, nil
}
