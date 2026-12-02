package engine

import (
	"context"
	"errors"
	"fmt"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/election"
	"github.com/0x3639/go-zenon-v1/internal/consensus/points"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

const (
	legacyDposEngineName          = "legacy-dpos-v1"
	legacyDposEngineVersion       = uint64(1)
	ed25519PubKeyLen              = 32
	defaultEpochDelegationsLRUCap = 64
)

type epochDelegationsCacheKey struct {
	epoch        uint64
	endBlockHash types.Hash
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

	mu      sync.Mutex
	running bool
}

// Compile-time interface check.
var _ ConsensusEngine = (*LegacyDposV1)(nil)

// NewLegacyDposV1 constructs a LegacyDposV1 consensus engine.
// delegations, backers, and histStores may be nil (falling back to full-scan
// queries directly on the caller's MomentumStore).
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
	return &LegacyDposV1{
		elections:             elections,
		points:                pointStore,
		ticker:                ticker,
		delegations:           delegations,
		backers:               backers,
		histStores:            histStores,
		epochDelegationsCache: election.NewLruCache[epochDelegationsCacheKey, map[string]*PillarDelegationDetail](defaultEpochDelegationsLRUCap),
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

// Name returns "legacy-dpos-v1".
func (e *LegacyDposV1) Name() string { return legacyDposEngineName }

// Version returns 1.
func (e *LegacyDposV1) Version() uint64 { return legacyDposEngineVersion }

// Start marks the LegacyDposV1 engine active. Idempotent.
func (e *LegacyDposV1) Start(ctx context.Context) error {
	if ctx != nil {
		if err := ctx.Err(); err != nil {
			return err
		}
	}
	e.mu.Lock()
	e.running = true
	e.mu.Unlock()
	return nil
}

// Stop marks the LegacyDposV1 engine inactive. Idempotent.
func (e *LegacyDposV1) Stop() error {
	e.mu.Lock()
	e.running = false
	e.mu.Unlock()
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

// VerifyMomentumProducer validates m's producer address and strict on-grid slot
// timestamp against parent's proof-block election schedule.
func (e *LegacyDposV1) VerifyMomentumProducer(parent *chain.MomentumStore, m *nom.Momentum) error {
	if parent == nil {
		return ErrNilMomentumStore
	}
	if m == nil {
		return ErrInvalidMomentum
	}
	if len(m.PublicKey) != ed25519PubKeyLen {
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

	producerAddr := types.PubKeyToAddress(m.PublicKey)
	if !election.VerifySlotProducer(ed, e.ticker, tick, m.TimestampUnix, producerAddr) {
		return ErrMProducerInvalid
	}
	return nil
}

// GetPillarWeights returns the current active pillar delegation weight map at ms.
func (e *LegacyDposV1) GetPillarWeights(ms *chain.MomentumStore) (map[string]common.Uint256, error) {
	if ms == nil {
		return nil, ErrNilMomentumStore
	}
	var (
		dels []types.PillarDelegation
		err  error
	)
	if e.delegations != nil {
		dels, err = e.delegations.ComputePillarDelegations(ms)
	} else {
		dels, err = ms.ComputePillarDelegations()
	}
	if err != nil {
		return nil, err
	}
	out := make(map[string]common.Uint256, len(dels))
	for _, d := range dels {
		out[d.Name] = d.Weight
	}
	return out, nil
}

// EpochStats returns epoch-wide pillar production counts and epoch-averaged
// weights derived from the compound epoch ConsensusPoint (spec/04 §2.4).
func (e *LegacyDposV1) EpochStats(ms *chain.MomentumStore, epoch uint64) (*EpochStats, error) {
	if ms == nil {
		return nil, ErrNilMomentumStore
	}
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

// GetPillarDelegationsByEpoch averages each pillar's total weight and every
// delegating backer's ZNN balance across all present period ticks in epoch
// using truncated division (TruncDiv) by numPresent (NEVER hardcoded 288).
//
// Performance & caching:
//   - Finished epochs (frontier.TimestampUnix >= TickEnd(endTick-1)) are cached
//     in an unboxed LRU keyed by (epoch, lastEndBlockHash) with deep-cloned maps.
//   - Within DelegationIndex's undoWindow, backer maps are reconstructed in RAM
//     with zero Pebble reads; for older epochs, a single HistoricalStepper steps
//     one FlatOverlay monotonically down endTick-1 .. startTick in O(Delta H).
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

	var fastBackerIdx *chain.DelegationIndex
	if e.backers == nil {
		if ms.ReadOnly() {
			fastBackerIdx = ms.DelegationIndex()
		}
	} else if idx, ok := e.backers.(*chain.DelegationIndex); ok {
		fastBackerIdx = idx
	}

	var stepper *chain.HistoricalStepper
	defer func() {
		if stepper != nil {
			stepper.Close()
		}
	}()

	sumPillarWeight := make(map[string]common.Uint256)
	sumBackerWeight := make(map[string]map[types.Address]common.Uint256)
	var numPresent uint64
	var lastProofHH types.HashHeight
	var lastProofBackers map[string]map[types.Address]common.Uint256

	for offset := endTick - startTick; offset > 0; offset-- {
		tick := startTick + offset - 1
		if frontier.TimestampUnix < e.ticker.TickStart(tick) {
			if numPresent == 0 {
				continue
			}
			break
		}
		endBlock, err := ms.GetMomentumBeforeTime(e.ticker.TickEnd(tick))
		if err != nil {
			return nil, err
		}
		if endBlock == nil {
			if numPresent == 0 {
				continue
			}
			break
		}
		ed, proofBlock, err := e.points.ResolveElection(ms, tick)
		if err != nil {
			return nil, err
		}
		if proofBlock == nil || ed == nil {
			if numPresent == 0 {
				continue
			}
			break
		}

		numPresent++
		proofHH := proofBlock.Identifier()
		if proofHH != msHH && e.histStores == nil && !ms.HasStoreLoader() {
			return nil, fmt.Errorf("%w: proof height %d != frontier height %d",
				points.ErrHistoricalStoreUnavailable, proofHH.Height, msHH.Height)
		}

		tickBackers, err := e.resolveTickBackers(
			ms,
			msHH,
			proofHH,
			ed,
			fastBackerIdx,
			&stepper,
			lastProofHH,
			lastProofBackers,
		)
		if err != nil {
			return nil, err
		}
		lastProofHH = proofHH
		lastProofBackers = tickBackers

		for _, d := range ed.Delegations {
			nextW, ov := sumPillarWeight[d.Name].Add(d.Weight)
			if ov {
				return nil, fmt.Errorf("%w: pillar %q", ErrWeightOverflow, d.Name)
			}
			sumPillarWeight[d.Name] = nextW

			backers := tickBackers[d.Name]
			dst := sumBackerWeight[d.Name]
			if dst == nil {
				dst = make(map[types.Address]common.Uint256, len(backers))
				sumBackerWeight[d.Name] = dst
			}
			for addr, bal := range backers {
				nextB, ov := dst[addr].Add(bal)
				if ov {
					return nil, fmt.Errorf("%w: pillar %q backer %s", ErrWeightOverflow, d.Name, addr)
				}
				dst[addr] = nextB
			}
		}
	}

	if numPresent == 0 {
		return nil, nil
	}

	divisor := common.FromUint64(numPresent)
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

func (e *LegacyDposV1) resolveTickBackers(
	ms *chain.MomentumStore,
	msHH types.HashHeight,
	proofHH types.HashHeight,
	ed *election.ElectionData,
	fastBackerIdx *chain.DelegationIndex,
	stepper **chain.HistoricalStepper,
	lastProofHH types.HashHeight,
	lastProofBackers map[string]map[types.Address]common.Uint256,
) (map[string]map[types.Address]common.Uint256, error) {
	if lastProofBackers != nil && proofHH == lastProofHH {
		// Check that every pillar in ed.Delegations was already resolved for lastProofHH.
		allCached := true
		for _, d := range ed.Delegations {
			if _, ok := lastProofBackers[d.Name]; !ok {
				allCached = false
				break
			}
		}
		if allCached {
			return lastProofBackers, nil
		}
	}

	res := make(map[string]map[types.Address]common.Uint256, len(ed.Delegations))
	var target *chain.MomentumStore
	var release func()
	defer func() {
		if release != nil {
			release()
		}
	}()

	ensureTarget := func() (*chain.MomentumStore, error) {
		if target != nil {
			return target, nil
		}
		if proofHH == msHH {
			target = ms
			return target, nil
		}
		if histMS, rel, ok, err := ms.LoadStoreAt(proofHH); ok {
			if err != nil {
				if rel != nil {
					rel()
				}
				return nil, err
			}
			target = histMS
			release = rel
			return target, nil
		}
		if e.histStores == nil {
			return nil, fmt.Errorf("%w: proof height %d != frontier height %d",
				points.ErrHistoricalStoreUnavailable, proofHH.Height, msHH.Height)
		}
		if prov, ok := e.histStores.(points.HistoricalStepperProvider); ok {
			if *stepper == nil {
				st, err := prov.OpenHistoricalStepper(ms)
				if err != nil {
					return nil, err
				}
				*stepper = st
			}
			histMS, err := (*stepper).StepTo(proofHH)
			if err != nil {
				return nil, err
			}
			target = histMS
			return target, nil
		}
		histMS, rel, err := e.histStores.GetMomentumStoreAt(proofHH)
		if err != nil {
			return nil, err
		}
		target = histMS
		release = rel
		return target, nil
	}

	for _, d := range ed.Delegations {
		if fastBackerIdx != nil {
			if backers, matched := fastBackerIdx.GetPillarBackersForFrontier(proofHH, d.Name); matched {
				res[d.Name] = backers
				continue
			}
		}
		ts, err := ensureTarget()
		if err != nil {
			return nil, err
		}
		var (
			backers map[types.Address]common.Uint256
			bErr    error
		)
		if e.backers != nil {
			backers, bErr = e.backers.ComputePillarBackers(ts, d.Name)
		} else {
			backers, bErr = ts.ComputePillarBackers(d.Name)
		}
		if bErr != nil {
			return nil, bErr
		}
		res[d.Name] = backers
	}
	return res, nil
}
