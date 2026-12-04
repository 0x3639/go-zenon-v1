package engine

import (
	"context"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/election"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

const (
	switcherEngineName     = "consensus-switcher"
	sporkInfoStoragePrefix = byte(0x01)
)

// SporkHeightChecker reports whether a spork is active and enforced at a
// specific momentum height. Implemented natively by *chain.SporkIndex.
type SporkHeightChecker interface {
	IsSporkActiveAt(height uint64, id types.Hash) bool
}

// ConsensusSwitcher mirrors p2p/switcher (spec/02 §5.3 Seam 1 & Seam 4):
// it runs LegacyDposV1 pre-cutover and dynamically dispatches by momentum height
// to an optional v2 ConsensusEngine once ConsensusV2Spork enforces.
//
// Historical replay across the cutover height H_cut routes heights < H_cut to
// v1 and heights >= H_cut to v2 cleanly. If ConsensusV2Spork activates without
// a registered v2 engine, ConsensusSwitcher fails closed with
// ErrConsensusV2NotConfigured and reports MaxReorgDepth == 0.
//
// v2 publication invariant (LUP-152): while the switcher is running, the v2
// slot read by EngineAt/VerifySeal/MaxReorgDepth/Version is either nil or an
// engine whose Start this switcher has completed successfully. A v2 engine is
// started BEFORE it is published, and an engine whose Start fails, or whose
// Start is overtaken by a concurrent Stop, is never published, so post-cutover
// dispatch fails closed instead of reaching an unstarted engine. While the
// switcher is stopped, a registered v2 is routable exactly like the (equally
// stopped) v1 anchor.
//
// Lock rank: L5 (consensusMu). lifeMu is acquired before mu and serializes
// Start and RegisterV2EngineErr; it is held across engine Start/Stop calls, so
// engines must not call back into Start/RegisterV2Engine(Err) from their own
// Start/Stop. Stop never takes lifeMu, so shutdown is never blocked behind a
// slow engine Start; runGen lets an in-flight start detect a concurrent Stop,
// and Start waits for an in-flight Stop's engine teardown (stopping) so an
// engine is never restarted while it is still being stopped. Never holds mu
// while invoking engine methods.
type ConsensusSwitcher struct {
	lifeMu    sync.Mutex
	mu        sync.RWMutex
	v1        ConsensusEngine
	v2        ConsensusEngine
	sporkID   types.Hash
	sporks    SporkHeightChecker
	pool      *chain.MomentumPool
	running   bool
	v2Started bool
	runCtx    context.Context
	runGen    uint64        // bumped whenever running is set or cleared
	stopping  chan struct{} // non-nil while Stop is stopping engines; closed when done
}

// Compile-time interface checks.
var (
	_ ConsensusEngine    = (*ConsensusSwitcher)(nil)
	_ FinalityCalculator = (*ConsensusSwitcher)(nil)
)

// NewConsensusSwitcher constructs a ConsensusSwitcher anchored on v1 (typically
// *LegacyDposV1). consensusV2Spork may be ZeroHash if no v2 cutover spork is
// configured; sporks may be nil (falling back to reading SporkContract directly
// from the MomentumStore snapshot, failing closed at height > 1 when neither
// sporks nor MomentumStore is supplied).
func NewConsensusSwitcher(
	v1 ConsensusEngine,
	consensusV2Spork types.Hash,
	sporks SporkHeightChecker,
) (*ConsensusSwitcher, error) {
	if v1 == nil {
		return nil, ErrConsensusEngineUnavailable
	}
	var pool *chain.MomentumPool
	if lv1, ok := v1.(*LegacyDposV1); ok {
		pool = lv1.MomentumPool()
	}
	return &ConsensusSwitcher{
		v1:      v1,
		sporkID: consensusV2Spork,
		sporks:  sporks,
		pool:    pool,
	}, nil
}

// AttachMomentumPool wires mp to the switcher (and v1 if *LegacyDposV1) for
// monotonic spork-aware FinalityWatermark advancement (P3-04).
func (s *ConsensusSwitcher) AttachMomentumPool(mp *chain.MomentumPool) {
	s.mu.Lock()
	s.pool = mp
	v1 := s.v1
	running := s.running
	s.mu.Unlock()

	if lv1, ok := v1.(*LegacyDposV1); ok {
		lv1.AttachMomentumPool(mp)
	}
	if running && mp != nil {
		mp.SetFinalityHook(s.FinalizedHeightFor)
	}
}

// FinalizedHeightFor returns frontierHeight (instant BFT finality) once
// ConsensusV2Spork is enforced at frontierHeight, otherwise delegates to v1's
// FinalityCalculator (LegacyFinalizedHeight with rollback window 360) (P3-04).
func (s *ConsensusSwitcher) FinalizedHeightFor(frontierHeight uint64) uint64 {
	if frontierHeight == 0 {
		return 0
	}
	s.mu.RLock()
	v1 := s.v1
	s.mu.RUnlock()

	if s.sporkID != types.ZeroHash && frontierHeight > 1 && s.sporks != nil &&
		s.sporks.IsSporkActiveAt(frontierHeight, s.sporkID) {
		return frontierHeight
	}
	if fc, ok := v1.(FinalityCalculator); ok {
		return fc.FinalizedHeightFor(frontierHeight)
	}
	return LegacyFinalizedHeight(frontierHeight, DefaultFinalityRollbackWindow)
}

// RegisterV2Engine installs or replaces the post-ConsensusV2Spork engine
// (e.g., a future Narwhal & Tusk DAG-BFT engine). If the switcher is already
// started, stops any previously started v2 engine and starts the new v2 engine
// cleanly (P3-08). Passing nil clears v2 so post-cutover operations fail closed.
// Lifecycle errors are discarded; use RegisterV2EngineErr to observe them.
func (s *ConsensusSwitcher) RegisterV2Engine(v2 ConsensusEngine) {
	_ = s.RegisterV2EngineErr(v2)
}

// RegisterV2EngineErr installs or replaces the post-ConsensusV2Spork engine and
// returns any lifecycle error from starting a late-registered v2 engine while
// the switcher is already running (P3-08).
//
// While the switcher is running, the previously published v2 (if any) is
// unpublished and stopped first, then the new engine is started and published
// only once its Start has succeeded (LUP-152). Until then post-cutover dispatch
// fails closed with ErrConsensusV2NotConfigured. If v2.Start fails, the error
// is returned and no v2 remains registered. If the switcher is stopped while
// v2.Start is in flight, v2 is stopped, left unregistered, and
// ErrConsensusV2StartAborted is returned. Registrations are serialized with
// each other and with Start.
func (s *ConsensusSwitcher) RegisterV2EngineErr(v2 ConsensusEngine) error {
	s.lifeMu.Lock()
	defer s.lifeMu.Unlock()

	s.mu.Lock()
	// lifeMu excludes Start, so s.v2 is either a registered engine on a stopped
	// switcher or a started engine on a running one: re-registering it is a no-op.
	if s.v2 == v2 {
		s.mu.Unlock()
		return nil
	}
	oldV2, oldStarted := s.v2, s.v2Started
	wasRunning := s.running
	runCtx := s.runCtx
	gen := s.runGen
	// Unpublish the old engine before stopping it. The new engine is published
	// immediately only when no Start is needed (switcher stopped, or clearing).
	if wasRunning && v2 != nil {
		s.v2 = nil
	} else {
		s.v2 = v2
	}
	s.v2Started = false
	s.mu.Unlock()

	if oldV2 != nil && oldStarted {
		_ = oldV2.Stop()
	}
	if !wasRunning || v2 == nil {
		return nil
	}

	// Do not start v2 at all if Stop already ran while oldV2 was stopping.
	if !s.isCurrentRun(gen) {
		return ErrConsensusV2StartAborted
	}
	if runCtx == nil {
		runCtx = context.Background()
	}
	if err := v2.Start(runCtx); err != nil {
		// v2 was never published: post-cutover dispatch keeps failing closed.
		return err
	}
	if !s.publishStartedV2(gen, v2) {
		// Stop ran while v2.Start was in flight and could not see v2: stop it
		// here and keep it unpublished.
		_ = v2.Stop()
		return ErrConsensusV2StartAborted
	}
	return nil
}

// isCurrentRun reports whether the run identified by gen is still active, i.e.
// no Stop (or failed Start) has ended it.
func (s *ConsensusSwitcher) isCurrentRun(gen uint64) bool {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.running && s.runGen == gen
}

// publishStartedV2 publishes v2, whose Start has just succeeded, as the
// dispatchable v2 engine if the run identified by gen is still active. It
// returns false (publishing nothing) if a concurrent Stop ended that run.
func (s *ConsensusSwitcher) publishStartedV2(gen uint64, v2 ConsensusEngine) bool {
	s.mu.Lock()
	defer s.mu.Unlock()
	if !s.running || s.runGen != gen {
		return false
	}
	s.v2 = v2
	s.v2Started = true
	return true
}

// endRunLocked marks the run identified by gen stopped and reports whether it
// did so; false means a concurrent Stop already ended that run (and stopped
// v1). Callers hold s.mu.
func (s *ConsensusSwitcher) endRunLocked(gen uint64) bool {
	if s.runGen != gen {
		return false
	}
	s.running = false
	s.runCtx = nil
	s.runGen++
	return true
}

// Name returns "consensus-switcher".
func (s *ConsensusSwitcher) Name() string { return switcherEngineName }

func (s *ConsensusSwitcher) currentHeight() uint64 {
	s.mu.RLock()
	mp := s.pool
	v1 := s.v1
	s.mu.RUnlock()

	if mp != nil {
		if h := mp.Height(); h > 0 {
			return h
		}
	}
	if hc, ok := s.sporks.(interface{ Height() uint64 }); ok && hc != nil {
		if h := hc.Height(); h > 0 {
			return h
		}
	}
	if lv1, ok := v1.(*LegacyDposV1); ok {
		if lmp := lv1.MomentumPool(); lmp != nil {
			return lmp.Height()
		}
	}
	return 0
}

// Version returns the currently active engine's version (v2.Version() when
// ConsensusV2Spork is active at the current frontier height and v2 is
// registered, otherwise v1.Version()) (P3-08).
func (s *ConsensusSwitcher) Version() uint64 {
	s.mu.RLock()
	v1, v2 := s.v1, s.v2
	s.mu.RUnlock()

	if v2 != nil && s.sporkID != types.ZeroHash && s.sporks != nil {
		if h := s.currentHeight(); h > 1 && s.sporks.IsSporkActiveAt(h, s.sporkID) {
			return v2.Version()
		}
	}
	return v1.Version()
}

// Start starts v1 (and v2 if registered) and installs the switcher's
// spork-aware FinalityWatermark hook on any attached MomentumPool.
//
// A registered v2 is withheld from dispatch until its Start succeeds, so
// post-cutover dispatch fails closed while v2 is starting (LUP-152). If v2.Start
// fails, v1 is stopped cleanly and the failed v2 is unregistered so it can never
// be dispatched; callers must register a working v2 before starting again. If a
// concurrent Stop overtakes Start, any engine started here is stopped and the
// switcher stays stopped with v2 still registered (as after Start then Stop).
// Start first waits (bounded by ctx) for an in-flight Stop to finish stopping
// the engines, and is serialized with RegisterV2EngineErr.
func (s *ConsensusSwitcher) Start(ctx context.Context) error {
	if ctx == nil {
		ctx = context.Background()
	}
	s.lifeMu.Lock()
	defer s.lifeMu.Unlock()

	s.mu.Lock()
	for s.stopping != nil {
		// Let an in-flight Stop finish stopping v1/v2 before restarting them.
		stopping := s.stopping
		s.mu.Unlock()
		select {
		case <-stopping:
		case <-ctx.Done():
			return ctx.Err()
		}
		s.mu.Lock()
	}
	if s.running {
		s.mu.Unlock()
		return nil
	}
	v1, v2 := s.v1, s.v2
	mp := s.pool
	s.running = true
	s.runCtx = ctx
	s.runGen++
	gen := s.runGen
	// Withhold the registered v2 from dispatch until v2.Start succeeds.
	s.v2 = nil
	s.v2Started = false
	s.mu.Unlock()

	if err := v1.Start(ctx); err != nil {
		s.mu.Lock()
		s.endRunLocked(gen)
		s.v2 = v2 // v2 was never started: keep its registration.
		s.mu.Unlock()
		return err
	}
	if !s.isCurrentRun(gen) {
		// A concurrent Stop overtook v1.Start and may have stopped v1 before it
		// finished starting: stop it again (LegacyDposV1.Stop is idempotent)
		// and keep v2, which was never started, registered.
		_ = v1.Stop()
		s.mu.Lock()
		s.v2 = v2
		s.mu.Unlock()
		return nil
	}
	if v2 != nil {
		if err := v2.Start(ctx); err != nil {
			s.mu.Lock()
			ended := s.endRunLocked(gen)
			s.mu.Unlock()
			if ended {
				_ = v1.Stop()
			}
			// The failed v2 stays unregistered (s.v2 == nil): fail closed.
			return err
		}
		if !s.publishStartedV2(gen, v2) {
			// A concurrent Stop ran while v2.Start was in flight and could not
			// see v2: stop it here, then keep it registered as Stop would.
			_ = v2.Stop()
			s.mu.Lock()
			s.v2 = v2
			s.mu.Unlock()
			return nil
		}
	}

	if mp == nil {
		if lv1, ok := v1.(*LegacyDposV1); ok {
			mp = lv1.MomentumPool()
		}
	}
	if mp != nil {
		mp.SetFinalityHook(s.FinalizedHeightFor)
	}
	return nil
}

// Stop stops v2 (if started) and v1. Idempotent. Stop never waits for an
// in-flight Start or RegisterV2EngineErr: an engine whose Start is still in
// flight is not visible to Stop and is stopped by that call once its Start
// returns (LUP-152).
func (s *ConsensusSwitcher) Stop() error {
	s.mu.Lock()
	if !s.running {
		s.mu.Unlock()
		return nil
	}
	v1, v2 := s.v1, s.v2
	v2Started := s.v2Started
	s.running = false
	s.v2Started = false
	s.runCtx = nil
	s.runGen++
	stopping := make(chan struct{})
	s.stopping = stopping
	s.mu.Unlock()

	defer func() {
		s.mu.Lock()
		if s.stopping == stopping {
			s.stopping = nil
		}
		s.mu.Unlock()
		close(stopping)
	}()

	var firstErr error
	if v2 != nil && v2Started {
		if err := v2.Stop(); err != nil && firstErr == nil {
			firstErr = err
		}
	}
	if err := v1.Stop(); err != nil && firstErr == nil {
		firstErr = err
	}
	return firstErr
}

// IsV2ActiveAt reports whether ConsensusV2Spork is active and enforced at height.
// Per spec/05 §1.2, sporks are never active at height <= 1.
func (s *ConsensusSwitcher) IsV2ActiveAt(ms *chain.MomentumStore, height uint64) bool {
	if s.sporkID == types.ZeroHash || height <= 1 {
		return false
	}
	if s.sporks != nil {
		return s.sporks.IsSporkActiveAt(height, s.sporkID)
	}
	if ms == nil {
		return false
	}
	return isSporkActiveAtStore(ms, height, s.sporkID)
}

func isSporkActiveAtStore(ms *chain.MomentumStore, height uint64, id types.Hash) bool {
	if ms == nil || height <= 1 {
		return false
	}
	var key [1 + types.HashSize]byte
	key[0] = sporkInfoStoragePrefix
	copy(key[1:], id[:])
	raw, ok, err := ms.GetAccountStore(types.SporkContract).GetStorage(key[:])
	if err != nil || !ok {
		return false
	}
	rec, err := chain.DecodeSporkRecord(raw)
	if err != nil {
		return false
	}
	// P2-02: canonical spork predicate at height > 1 omits EnforcementHeight > 0.
	return rec.Activated && rec.EnforcementHeight <= height
}

// EngineAt resolves the ConsensusEngine governing momentum height against ms.
// Returns ErrConsensusV2NotConfigured (fail-closed) if ConsensusV2Spork is
// active at height without a registered v2 engine, or if height > 1 with a
// configured ConsensusV2Spork and neither sporks nor ms is available (P3-08).
func (s *ConsensusSwitcher) EngineAt(ms *chain.MomentumStore, height uint64) (ConsensusEngine, error) {
	s.mu.RLock()
	v1, v2 := s.v1, s.v2
	s.mu.RUnlock()

	if s.sporkID == types.ZeroHash || height <= 1 {
		return v1, nil
	}
	if s.sporks == nil && ms == nil {
		return nil, ErrConsensusV2NotConfigured
	}
	if !s.IsV2ActiveAt(ms, height) {
		return v1, nil
	}
	if v2 == nil {
		return nil, ErrConsensusV2NotConfigured
	}
	return v2, nil
}

// VerifySeal dispatches seal validation by m.Height:
//   - m.Height < H_cutover  -> v1.VerifySeal (LegacyDposV1)
//   - m.Height >= H_cutover -> v2.VerifySeal (or ErrConsensusV2NotConfigured if unset)
func (s *ConsensusSwitcher) VerifySeal(parent *chain.MomentumStore, m *nom.Momentum) error {
	if m == nil {
		return ErrInvalidMomentum
	}
	eng, err := s.EngineAt(parent, m.Height)
	if err != nil {
		return err
	}
	return eng.VerifySeal(parent, m)
}

// MaxReorgDepth returns v1's FinalityWatermark-clamped depth before ConsensusV2Spork
// activates (including at height <= 1 where sporks are never active) and 0 once
// ConsensusV2Spork is active (delegating to v2 when configured, or returning 0
// fail-closed at height > 1 if v2 or SporkHeightChecker is unconfigured) (P3-08).
func (s *ConsensusSwitcher) MaxReorgDepth(frontierHeight, finalizedHeight uint64) uint64 {
	s.mu.RLock()
	v1, v2 := s.v1, s.v2
	s.mu.RUnlock()

	if s.sporkID == types.ZeroHash || frontierHeight <= 1 {
		return v1.MaxReorgDepth(frontierHeight, finalizedHeight)
	}
	if s.sporks == nil {
		return 0
	}
	if s.sporks.IsSporkActiveAt(frontierHeight, s.sporkID) {
		if v2 == nil {
			return 0
		}
		return v2.MaxReorgDepth(frontierHeight, finalizedHeight)
	}
	return v1.MaxReorgDepth(frontierHeight, finalizedHeight)
}

// EpochTicker returns the canonical epoch schedule ticker.
func (s *ConsensusSwitcher) EpochTicker() election.Ticker {
	s.mu.RLock()
	v1 := s.v1
	s.mu.RUnlock()
	return v1.EpochTicker()
}

// GetPillarWeights dispatches to the engine active at ms's frontier height.
func (s *ConsensusSwitcher) GetPillarWeights(ms *chain.MomentumStore) (map[string]common.Uint256, error) {
	if ms == nil {
		return nil, ErrNilMomentumStore
	}
	hh, err := ms.Identifier()
	if err != nil {
		return nil, err
	}
	eng, err := s.EngineAt(ms, hh.Height)
	if err != nil {
		return nil, err
	}
	return eng.GetPillarWeights(ms)
}

// engineForEpoch resolves the ConsensusEngine governing epoch by inspecting the
// epoch's canonical endBlock height (GetMomentumBeforeTime(TickStart(endTick)))
// rather than ms's current frontier height, so post-cutover queries for
// historical pre-cutover epochs route cleanly to v1 (spec/02 §5.3).
func (s *ConsensusSwitcher) engineForEpoch(ms *chain.MomentumStore, epoch uint64) (ConsensusEngine, bool, error) {
	if ms == nil {
		return nil, false, ErrNilMomentumStore
	}
	tk := s.EpochTicker()
	startTick, endTick := tk.EpochToTicks(epoch)
	if endTick <= startTick {
		return nil, false, nil
	}
	frontier, err := ms.Frontier()
	if err != nil || frontier == nil {
		return nil, false, err
	}
	if frontier.TimestampUnix < tk.TickStart(startTick) {
		return nil, false, nil
	}
	epochEndTs := tk.TickStart(endTick)
	endBlock, err := ms.GetMomentumBeforeTime(epochEndTs)
	if err != nil || endBlock == nil {
		return nil, false, err
	}
	eng, err := s.EngineAt(ms, endBlock.Height)
	if err != nil {
		return nil, false, err
	}
	return eng, true, nil
}

// EpochStats dispatches to the engine active at epoch's canonical endBlock height.
// Returns (nil, nil) if epoch has not started or has no momentum before epoch end.
func (s *ConsensusSwitcher) EpochStats(ms *chain.MomentumStore, epoch uint64) (*EpochStats, error) {
	eng, ok, err := s.engineForEpoch(ms, epoch)
	if err != nil || !ok {
		return nil, err
	}
	return eng.EpochStats(ms, epoch)
}

// GetPillarDelegationsByEpoch dispatches to the engine active at epoch's canonical
// endBlock height. Returns (nil, nil) if epoch has not started or has no momentum
// before epoch end.
func (s *ConsensusSwitcher) GetPillarDelegationsByEpoch(
	ms *chain.MomentumStore,
	epoch uint64,
) (map[string]*PillarDelegationDetail, error) {
	eng, ok, err := s.engineForEpoch(ms, epoch)
	if err != nil || !ok {
		return nil, err
	}
	return eng.GetPillarDelegationsByEpoch(ms, epoch)
}
