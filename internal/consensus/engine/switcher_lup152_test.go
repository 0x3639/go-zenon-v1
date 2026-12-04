package engine

import (
	"context"
	"errors"
	"fmt"
	"math/rand"
	"runtime"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/election"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// LUP-152 (#79): a v2 engine whose Start failed, is still in flight, or was
// overtaken by a concurrent Stop must never be reachable through
// EngineAt/VerifySeal (or MaxReorgDepth/Version) on a running switcher.

const (
	lup152CutoverHeight uint64 = 5
	lup152PreHeight     uint64 = 3
	lup152PostHeight    uint64 = 10
	lup152Wait                 = 10 * time.Second
)

var errLUP152Start = errors.New("lup152: injected v2 Start failure")

// lup152Engine is a lifecycle-instrumented ConsensusEngine. Start optionally
// blocks on gate and/or fails with startErr; Stop optionally blocks on
// stopGate. Every consensus method other than Name/Start/Stop counts as a
// dispatch and records whether the engine was started when it was invoked.
type lup152Engine struct {
	version       uint64
	startErr      error
	gate          chan struct{} // non-nil: Start blocks until closed
	entered       chan struct{} // closed once Start is first entered
	enterOnce     sync.Once
	stopGate      chan struct{} // non-nil: Stop blocks until closed
	stopEntered   chan struct{} // closed once Stop is first entered
	stopEnterOnce sync.Once

	started        atomic.Bool
	inStart        atomic.Int32
	startCalls     atomic.Int64
	stopCalls      atomic.Int64
	dispatchCalls  atomic.Int64
	unstartedCalls atomic.Int64 // dispatches observed while not started
	overlapStarts  atomic.Int64 // Start entered while another Start was in flight
	doubleStarts   atomic.Int64 // Start succeeded while already started
	stopUnstarted  atomic.Int64 // Stop called while not started
	inStop         atomic.Int32
	startInStop    atomic.Int64 // Start entered while a Stop was in flight
}

var _ ConsensusEngine = (*lup152Engine)(nil)

func newLUP152Engine(version uint64) *lup152Engine {
	return &lup152Engine{version: version, entered: make(chan struct{}), stopEntered: make(chan struct{})}
}

func newGatedLUP152Engine(version uint64, startErr error) *lup152Engine {
	e := newLUP152Engine(version)
	e.gate = make(chan struct{})
	e.startErr = startErr
	return e
}

// lup152Name formats an engine by name and identity without reading its
// (concurrently mutated) counters, keeping failure messages race-free.
func lup152Name(e ConsensusEngine) string {
	if e == nil {
		return "<nil>"
	}
	return fmt.Sprintf("%s@%p", e.Name(), e)
}

func newFailingLUP152Engine() *lup152Engine {
	e := newLUP152Engine(MomentumVersionV3)
	e.startErr = errLUP152Start
	return e
}

func (e *lup152Engine) Name() string { return fmt.Sprintf("lup152-v%d", e.version) }

func (e *lup152Engine) Start(context.Context) error {
	e.startCalls.Add(1)
	if e.inStart.Add(1) > 1 {
		e.overlapStarts.Add(1)
	}
	defer e.inStart.Add(-1)
	if e.inStop.Load() > 0 {
		e.startInStop.Add(1)
	}
	e.enterOnce.Do(func() { close(e.entered) })
	if e.gate != nil {
		<-e.gate
	}
	if e.startErr != nil {
		return e.startErr
	}
	if !e.started.CompareAndSwap(false, true) {
		e.doubleStarts.Add(1)
	}
	return nil
}

func (e *lup152Engine) Stop() error {
	e.stopCalls.Add(1)
	e.inStop.Add(1)
	defer e.inStop.Add(-1)
	e.stopEnterOnce.Do(func() { close(e.stopEntered) })
	if e.stopGate != nil {
		<-e.stopGate
	}
	if !e.started.CompareAndSwap(true, false) {
		e.stopUnstarted.Add(1)
	}
	return nil
}

func (e *lup152Engine) observe() {
	e.dispatchCalls.Add(1)
	if !e.started.Load() {
		e.unstartedCalls.Add(1)
	}
}

func (e *lup152Engine) Version() uint64 { e.observe(); return e.version }
func (e *lup152Engine) EpochTicker() election.Ticker {
	e.observe()
	return election.NewTicker(1_700_000_000)
}
func (e *lup152Engine) VerifySeal(_ *chain.MomentumStore, _ *nom.Momentum) error {
	e.observe()
	return nil
}
func (e *lup152Engine) MaxReorgDepth(frontier, finalized uint64) uint64 {
	e.observe()
	if e.version == MomentumVersionV3 {
		return 0
	}
	return EffectiveMaxReorgDepth(frontier, finalized)
}
func (e *lup152Engine) GetPillarWeights(*chain.MomentumStore) (map[string]common.Uint256, error) {
	e.observe()
	return nil, nil
}
func (e *lup152Engine) EpochStats(*chain.MomentumStore, uint64) (*EpochStats, error) {
	e.observe()
	return nil, nil
}
func (e *lup152Engine) GetPillarDelegationsByEpoch(*chain.MomentumStore, uint64) (map[string]*PillarDelegationDetail, error) {
	e.observe()
	return nil, nil
}

// newLUP152Switcher builds a stopped switcher whose ConsensusV2Spork is
// enforced from lup152CutoverHeight, anchored on v1.
func newLUP152Switcher(t *testing.T, v1 ConsensusEngine) *ConsensusSwitcher {
	t.Helper()
	sporkID := types.Hash{0x15, 0x2a}
	sporks := chain.NewSporkIndex(nil)
	raw, err := chain.SporkRecord{
		ID:                sporkID,
		Name:              "cons-v2",
		Activated:         true,
		EnforcementHeight: lup152CutoverHeight,
	}.EncodeABI()
	if err != nil {
		t.Fatalf("EncodeABI: %v", err)
	}
	p := storage.NewPatch()
	sk := chain.NomSporkKey(sporkID)
	p.Put(sk[:], raw)
	if err := sporks.ApplyPatch(lup152CutoverHeight, p); err != nil {
		t.Fatalf("sporks.ApplyPatch: %v", err)
	}
	sw, err := NewConsensusSwitcher(v1, sporkID, sporks)
	if err != nil {
		t.Fatalf("NewConsensusSwitcher: %v", err)
	}
	if !sw.IsV2ActiveAt(nil, lup152PostHeight) || sw.IsV2ActiveAt(nil, lup152PreHeight) {
		t.Fatal("fixture: ConsensusV2Spork must be active at post-cutover height only")
	}
	return sw
}

func lup152PostMomentum() *nom.Momentum {
	return &nom.Momentum{Version: MomentumVersionV3, Height: lup152PostHeight}
}

func lup152PreMomentum() *nom.Momentum {
	return &nom.Momentum{Version: 1, Height: lup152PreHeight}
}

// lup152CheckFailClosed returns an error unless every post-cutover dispatch
// path fails closed (no v2 reachable) while pre-cutover still reaches v1. Safe
// to call from any goroutine.
func lup152CheckFailClosed(sw *ConsensusSwitcher, v1 ConsensusEngine) error {
	if eng, err := sw.EngineAt(nil, lup152PostHeight); eng != nil || !errors.Is(err, ErrConsensusV2NotConfigured) {
		return fmt.Errorf("post-cutover EngineAt = (%s, %v), want (nil, ErrConsensusV2NotConfigured)", lup152Name(eng), err)
	}
	if err := sw.VerifySeal(nil, lup152PostMomentum()); !errors.Is(err, ErrConsensusV2NotConfigured) {
		return fmt.Errorf("post-cutover VerifySeal err = %v, want ErrConsensusV2NotConfigured", err)
	}
	if got := sw.MaxReorgDepth(lup152PostHeight, 0); got != 0 {
		return fmt.Errorf("post-cutover MaxReorgDepth = %d, want 0 (fail closed)", got)
	}
	if got := sw.Version(); got != 1 {
		return fmt.Errorf("Version() = %d, want v1's 1 while no v2 is published", got)
	}
	if eng, err := sw.EngineAt(nil, lup152PreHeight); err != nil || eng != v1 {
		return fmt.Errorf("pre-cutover EngineAt = (%s, %v), want (v1, nil)", lup152Name(eng), err)
	}
	if err := sw.VerifySeal(nil, lup152PreMomentum()); err != nil {
		return fmt.Errorf("pre-cutover VerifySeal err = %v, want nil", err)
	}
	return nil
}

func assertLUP152FailClosed(t *testing.T, sw *ConsensusSwitcher, v1 ConsensusEngine) {
	t.Helper()
	if err := lup152CheckFailClosed(sw, v1); err != nil {
		t.Fatal(err)
	}
}

func assertLUP152RoutesTo(t *testing.T, sw *ConsensusSwitcher, v2 ConsensusEngine) {
	t.Helper()
	if eng, err := sw.EngineAt(nil, lup152PostHeight); err != nil || eng != v2 {
		t.Fatalf("post-cutover EngineAt = (%s, %v), want (%s, nil)", lup152Name(eng), err, lup152Name(v2))
	}
	if err := sw.VerifySeal(nil, lup152PostMomentum()); err != nil {
		t.Fatalf("post-cutover VerifySeal err = %v, want nil", err)
	}
}

func assertLUP152State(t *testing.T, sw *ConsensusSwitcher, wantV2 ConsensusEngine, wantV2Started, wantRunning bool) {
	t.Helper()
	sw.mu.RLock()
	v2, v2Started, running := sw.v2, sw.v2Started, sw.running
	sw.mu.RUnlock()
	if v2 != wantV2 || v2Started != wantV2Started || running != wantRunning {
		t.Fatalf("switcher state = (v2=%s, v2Started=%v, running=%v), want (v2=%s, v2Started=%v, running=%v)",
			lup152Name(v2), v2Started, running, lup152Name(wantV2), wantV2Started, wantRunning)
	}
}

func assertLUP152Lifecycle(t *testing.T, label string, e *lup152Engine, starts, stops int64, started bool) {
	t.Helper()
	if got := e.startCalls.Load(); got != starts {
		t.Fatalf("%s: Start calls = %d, want %d", label, got, starts)
	}
	if got := e.stopCalls.Load(); got != stops {
		t.Fatalf("%s: Stop calls = %d, want %d", label, got, stops)
	}
	if got := e.started.Load(); got != started {
		t.Fatalf("%s: started = %v, want %v", label, got, started)
	}
	if n := e.overlapStarts.Load() + e.doubleStarts.Load() + e.startInStop.Load(); n != 0 {
		t.Fatalf("%s: %d overlapping/double Start calls", label, n)
	}
}

func lup152WaitClosed(t *testing.T, ch <-chan struct{}, what string) {
	t.Helper()
	select {
	case <-ch:
	case <-time.After(lup152Wait):
		t.Fatalf("timed out waiting for %s", what)
	}
}

func lup152WaitErr(t *testing.T, ch <-chan error, what string) error {
	t.Helper()
	select {
	case err := <-ch:
		return err
	case <-time.After(lup152Wait):
		t.Fatalf("timed out waiting for %s", what)
		return nil
	}
}

func lup152Go(fn func() error) <-chan error {
	ch := make(chan error, 1)
	go func() { ch <- fn() }()
	return ch
}

// hammerLUP152FailClosed checks fail-closed dispatch from several goroutines
// concurrently and fails the test on the first violation.
func hammerLUP152FailClosed(t *testing.T, sw *ConsensusSwitcher, v1 ConsensusEngine) {
	t.Helper()
	var (
		wg       sync.WaitGroup
		firstErr atomic.Pointer[error]
	)
	for g := 0; g < 8; g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < 200; i++ {
				if err := lup152CheckFailClosed(sw, v1); err != nil {
					firstErr.CompareAndSwap(nil, &err)
					return
				}
			}
		}()
	}
	wg.Wait()
	if p := firstErr.Load(); p != nil {
		t.Fatalf("concurrent dispatch while v2.Start in flight: %v", *p)
	}
}

// TestLUP152_FailedLateV2StartFailsClosed: a late-registered v2 whose Start
// fails on a running switcher past cutover is never published; EngineAt and
// VerifySeal fail closed and the failed engine is never invoked or stopped.
func TestLUP152_FailedLateV2StartFailsClosed(t *testing.T) {
	v1 := newLUP152Engine(1)
	sw := newLUP152Switcher(t, v1)
	if err := sw.Start(context.Background()); err != nil {
		t.Fatalf("sw.Start: %v", err)
	}
	defer func() { _ = sw.Stop() }()

	bad := newFailingLUP152Engine()
	if err := sw.RegisterV2EngineErr(bad); !errors.Is(err, errLUP152Start) {
		t.Fatalf("RegisterV2EngineErr(bad) err = %v, want %v", err, errLUP152Start)
	}
	assertLUP152FailClosed(t, sw, v1)
	assertLUP152State(t, sw, nil, false, true)
	assertLUP152Lifecycle(t, "bad", bad, 1, 0, false)
	if n := bad.dispatchCalls.Load(); n != 0 {
		t.Fatalf("failed v2 was dispatched %d times", n)
	}

	// The error-discarding variant must leave the same fail-closed state.
	bad2 := newFailingLUP152Engine()
	sw.RegisterV2Engine(bad2)
	assertLUP152FailClosed(t, sw, v1)
	assertLUP152State(t, sw, nil, false, true)
	assertLUP152Lifecycle(t, "bad2", bad2, 1, 0, false)
	if n := bad2.dispatchCalls.Load(); n != 0 {
		t.Fatalf("failed v2 (RegisterV2Engine) was dispatched %d times", n)
	}

	// Re-registering the same failed engine retries its Start (it is not
	// considered already registered) and fails closed again.
	if err := sw.RegisterV2EngineErr(bad); !errors.Is(err, errLUP152Start) {
		t.Fatalf("re-RegisterV2EngineErr(bad) err = %v, want %v", err, errLUP152Start)
	}
	assertLUP152Lifecycle(t, "bad retry", bad, 2, 0, false)
	assertLUP152FailClosed(t, sw, v1)

	// A working engine can still be registered afterwards and is dispatched.
	good := newLUP152Engine(MomentumVersionV3)
	if err := sw.RegisterV2EngineErr(good); err != nil {
		t.Fatalf("RegisterV2EngineErr(good): %v", err)
	}
	assertLUP152State(t, sw, good, true, true)
	assertLUP152RoutesTo(t, sw, good)
	if got := sw.Version(); got != MomentumVersionV3 {
		t.Fatalf("Version() with started v2 = %d, want %d", got, MomentumVersionV3)
	}

	if err := sw.Stop(); err != nil {
		t.Fatalf("sw.Stop: %v", err)
	}
	assertLUP152Lifecycle(t, "good", good, 1, 1, false)
	assertLUP152Lifecycle(t, "bad after Stop", bad, 2, 0, false)
	assertLUP152Lifecycle(t, "bad2 after Stop", bad2, 1, 0, false)
	if bad.dispatchCalls.Load()+bad2.dispatchCalls.Load() != 0 {
		t.Fatal("a failed v2 engine was dispatched")
	}
	if good.unstartedCalls.Load() != 0 {
		t.Fatalf("good v2 dispatched %d times while not started", good.unstartedCalls.Load())
	}
}

// TestLUP152_FailedReplacementStopsOldAndFailsClosed: replacing a started v2
// with one whose Start fails stops the old engine first and leaves no v2
// published; the stopped old engine is never restored or dispatched again.
func TestLUP152_FailedReplacementStopsOldAndFailsClosed(t *testing.T) {
	v1 := newLUP152Engine(1)
	sw := newLUP152Switcher(t, v1)
	if err := sw.Start(context.Background()); err != nil {
		t.Fatalf("sw.Start: %v", err)
	}
	defer func() { _ = sw.Stop() }()

	old := newLUP152Engine(MomentumVersionV3)
	if err := sw.RegisterV2EngineErr(old); err != nil {
		t.Fatalf("RegisterV2EngineErr(old): %v", err)
	}
	assertLUP152RoutesTo(t, sw, old)
	oldDispatch := old.dispatchCalls.Load()

	bad := newFailingLUP152Engine()
	if err := sw.RegisterV2EngineErr(bad); !errors.Is(err, errLUP152Start) {
		t.Fatalf("RegisterV2EngineErr(bad) err = %v, want %v", err, errLUP152Start)
	}
	assertLUP152FailClosed(t, sw, v1)
	assertLUP152State(t, sw, nil, false, true)
	assertLUP152Lifecycle(t, "old", old, 1, 1, false)
	assertLUP152Lifecycle(t, "bad", bad, 1, 0, false)
	if got := old.dispatchCalls.Load(); got != oldDispatch {
		t.Fatalf("stopped old v2 dispatched %d more times after replacement", got-oldDispatch)
	}
	if n := bad.dispatchCalls.Load(); n != 0 {
		t.Fatalf("failed replacement v2 dispatched %d times", n)
	}

	if err := sw.Stop(); err != nil {
		t.Fatalf("sw.Stop: %v", err)
	}
	// Neither engine is stopped (again) by the switcher's Stop.
	assertLUP152Lifecycle(t, "old after Stop", old, 1, 1, false)
	assertLUP152Lifecycle(t, "bad after Stop", bad, 1, 0, false)
	if old.stopUnstarted.Load()+bad.stopUnstarted.Load() != 0 {
		t.Fatal("switcher stopped a v2 engine it had not started")
	}
}

// TestLUP152_ConcurrentDispatchNeverReachesStartingV2: while a late-registered
// v2's Start is blocked, concurrent EngineAt/VerifySeal/MaxReorgDepth/Version
// fail closed and never invoke it; once Start succeeds it is dispatched, and
// no dispatch ever observes it unstarted.
func TestLUP152_ConcurrentDispatchNeverReachesStartingV2(t *testing.T) {
	v1 := newLUP152Engine(1)
	sw := newLUP152Switcher(t, v1)
	if err := sw.Start(context.Background()); err != nil {
		t.Fatalf("sw.Start: %v", err)
	}
	defer func() { _ = sw.Stop() }()

	v2 := newGatedLUP152Engine(MomentumVersionV3, nil)
	regDone := lup152Go(func() error { return sw.RegisterV2EngineErr(v2) })
	lup152WaitClosed(t, v2.entered, "v2.Start to be entered")

	hammerLUP152FailClosed(t, sw, v1)
	assertLUP152State(t, sw, nil, false, true)
	if n := v2.dispatchCalls.Load(); n != 0 {
		t.Fatalf("v2 dispatched %d times while its Start was still in flight", n)
	}
	select {
	case err := <-regDone:
		t.Fatalf("RegisterV2EngineErr returned (%v) before v2.Start completed", err)
	default:
	}

	// Keep dispatching across the release: every dispatch that reaches v2 must
	// observe it already started.
	stopHammer := make(chan struct{})
	var (
		wg       sync.WaitGroup
		badErr   atomic.Pointer[error]
		reachedB atomic.Int64
	)
	for g := 0; g < 4; g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for {
				select {
				case <-stopHammer:
					return
				default:
				}
				err := sw.VerifySeal(nil, lup152PostMomentum())
				switch {
				case err == nil:
					reachedB.Add(1)
				case !errors.Is(err, ErrConsensusV2NotConfigured):
					badErr.CompareAndSwap(nil, &err)
				}
				_ = sw.MaxReorgDepth(lup152PostHeight, 0)
				_ = sw.Version()
			}
		}()
	}
	close(v2.gate)
	if err := lup152WaitErr(t, regDone, "RegisterV2EngineErr"); err != nil {
		close(stopHammer)
		wg.Wait()
		t.Fatalf("RegisterV2EngineErr(v2): %v", err)
	}
	assertLUP152RoutesTo(t, sw, v2)
	close(stopHammer)
	wg.Wait()
	if p := badErr.Load(); p != nil {
		t.Fatalf("unexpected VerifySeal error across v2 publication: %v", *p)
	}
	if n := v2.unstartedCalls.Load(); n != 0 {
		t.Fatalf("v2 was dispatched %d times before its Start completed", n)
	}
	if v2.dispatchCalls.Load() == 0 {
		t.Fatal("v2 was never dispatched after its Start completed")
	}
	assertLUP152State(t, sw, v2, true, true)
	assertLUP152Lifecycle(t, "v2", v2, 1, 0, true)
}

// TestLUP152_StopDuringBlockedLateV2Start: Stop is not blocked by an in-flight
// late v2.Start; when that Start later succeeds the engine is stopped, left
// unpublished, and RegisterV2EngineErr reports ErrConsensusV2StartAborted.
func TestLUP152_StopDuringBlockedLateV2Start(t *testing.T) {
	v1 := newLUP152Engine(1)
	sw := newLUP152Switcher(t, v1)
	if err := sw.Start(context.Background()); err != nil {
		t.Fatalf("sw.Start: %v", err)
	}

	v2 := newGatedLUP152Engine(MomentumVersionV3, nil)
	regDone := lup152Go(func() error { return sw.RegisterV2EngineErr(v2) })
	lup152WaitClosed(t, v2.entered, "v2.Start to be entered")

	if err := lup152WaitErr(t, lup152Go(sw.Stop), "Stop while v2.Start is blocked"); err != nil {
		t.Fatalf("sw.Stop: %v", err)
	}
	assertLUP152Lifecycle(t, "v1 after Stop", v1, 1, 1, false)
	assertLUP152State(t, sw, nil, false, false)
	if n := v2.stopCalls.Load(); n != 0 {
		t.Fatalf("Stop stopped v2 (%d calls) before its Start returned", n)
	}

	close(v2.gate)
	if err := lup152WaitErr(t, regDone, "RegisterV2EngineErr"); !errors.Is(err, ErrConsensusV2StartAborted) {
		t.Fatalf("RegisterV2EngineErr err = %v, want ErrConsensusV2StartAborted", err)
	}
	assertLUP152Lifecycle(t, "v2", v2, 1, 1, false)
	if n := v2.stopUnstarted.Load(); n != 0 {
		t.Fatalf("v2 stopped %d times while not started", n)
	}
	assertLUP152State(t, sw, nil, false, false)
	if eng, err := sw.EngineAt(nil, lup152PostHeight); eng != nil || !errors.Is(err, ErrConsensusV2NotConfigured) {
		t.Fatalf("post-cutover EngineAt after aborted registration = (%s, %v), want fail closed", lup152Name(eng), err)
	}
	if err := sw.VerifySeal(nil, lup152PostMomentum()); !errors.Is(err, ErrConsensusV2NotConfigured) {
		t.Fatalf("post-cutover VerifySeal after aborted registration err = %v, want ErrConsensusV2NotConfigured", err)
	}
	if n := v2.dispatchCalls.Load(); n != 0 {
		t.Fatalf("aborted v2 dispatched %d times", n)
	}

	// Stop stays idempotent and does not stop v2 again.
	if err := sw.Stop(); err != nil {
		t.Fatalf("second sw.Stop: %v", err)
	}
	assertLUP152Lifecycle(t, "v2 after second Stop", v2, 1, 1, false)

	// Restarting must not resurrect the aborted registration.
	if err := sw.Start(context.Background()); err != nil {
		t.Fatalf("sw.Start (restart): %v", err)
	}
	assertLUP152FailClosed(t, sw, v1)
	if err := sw.Stop(); err != nil {
		t.Fatalf("sw.Stop (restart): %v", err)
	}
	assertLUP152Lifecycle(t, "v2 after restart", v2, 1, 1, false)
}

// TestLUP152_StopDuringBlockedFailingLateV2Start: same race, but the in-flight
// v2.Start fails; its error is returned, v2 is never stopped or published.
func TestLUP152_StopDuringBlockedFailingLateV2Start(t *testing.T) {
	v1 := newLUP152Engine(1)
	sw := newLUP152Switcher(t, v1)
	if err := sw.Start(context.Background()); err != nil {
		t.Fatalf("sw.Start: %v", err)
	}

	v2 := newGatedLUP152Engine(MomentumVersionV3, errLUP152Start)
	regDone := lup152Go(func() error { return sw.RegisterV2EngineErr(v2) })
	lup152WaitClosed(t, v2.entered, "v2.Start to be entered")
	if err := lup152WaitErr(t, lup152Go(sw.Stop), "Stop while v2.Start is blocked"); err != nil {
		t.Fatalf("sw.Stop: %v", err)
	}
	close(v2.gate)
	if err := lup152WaitErr(t, regDone, "RegisterV2EngineErr"); !errors.Is(err, errLUP152Start) {
		t.Fatalf("RegisterV2EngineErr err = %v, want %v", err, errLUP152Start)
	}
	if eng, err := sw.EngineAt(nil, lup152PostHeight); eng != nil || !errors.Is(err, ErrConsensusV2NotConfigured) {
		t.Fatalf("post-cutover EngineAt = (%s, %v), want fail closed", lup152Name(eng), err)
	}
	assertLUP152Lifecycle(t, "v2", v2, 1, 0, false)
	assertLUP152Lifecycle(t, "v1", v1, 1, 1, false)
	assertLUP152State(t, sw, nil, false, false)
	if n := v2.dispatchCalls.Load(); n != 0 {
		t.Fatalf("failed v2 dispatched %d times", n)
	}
}

// TestLUP152_SwitcherStartV2FailureUnregistersFailedV2 covers the analogous
// Start() bug: a registered v2 whose Start fails inside switcher.Start must
// not remain routable afterwards.
func TestLUP152_SwitcherStartV2FailureUnregistersFailedV2(t *testing.T) {
	v1 := newLUP152Engine(1)
	sw := newLUP152Switcher(t, v1)
	bad := newFailingLUP152Engine()
	if err := sw.RegisterV2EngineErr(bad); err != nil {
		t.Fatalf("RegisterV2EngineErr on stopped switcher: %v", err)
	}
	assertLUP152Lifecycle(t, "bad before Start", bad, 0, 0, false)

	if err := sw.Start(context.Background()); !errors.Is(err, errLUP152Start) {
		t.Fatalf("sw.Start err = %v, want %v", err, errLUP152Start)
	}
	if eng, err := sw.EngineAt(nil, lup152PostHeight); eng != nil || !errors.Is(err, ErrConsensusV2NotConfigured) {
		t.Fatalf("post-cutover EngineAt after failed Start = (%s, %v), want fail closed", lup152Name(eng), err)
	}
	if err := sw.VerifySeal(nil, lup152PostMomentum()); !errors.Is(err, ErrConsensusV2NotConfigured) {
		t.Fatalf("post-cutover VerifySeal after failed Start err = %v, want ErrConsensusV2NotConfigured", err)
	}
	assertLUP152Lifecycle(t, "v1", v1, 1, 1, false)
	assertLUP152Lifecycle(t, "bad", bad, 1, 0, false)
	assertLUP152State(t, sw, nil, false, false)
	if n := bad.dispatchCalls.Load(); n != 0 {
		t.Fatalf("failed v2 dispatched %d times", n)
	}

	// Retrying Start does not retry the dropped engine and keeps failing closed.
	if err := sw.Start(context.Background()); err != nil {
		t.Fatalf("sw.Start retry: %v", err)
	}
	assertLUP152FailClosed(t, sw, v1)
	if err := sw.Stop(); err != nil {
		t.Fatalf("sw.Stop: %v", err)
	}
	assertLUP152Lifecycle(t, "bad after retry", bad, 1, 0, false)
	if n := bad.dispatchCalls.Load(); n != 0 {
		t.Fatalf("failed v2 dispatched %d times after retry", n)
	}
}

// TestLUP152_SwitcherStartWithholdsV2UntilStarted: while switcher.Start is
// blocked in v2.Start, post-cutover dispatch fails closed instead of reaching
// the unstarted registered v2.
func TestLUP152_SwitcherStartWithholdsV2UntilStarted(t *testing.T) {
	v1 := newLUP152Engine(1)
	sw := newLUP152Switcher(t, v1)
	v2 := newGatedLUP152Engine(MomentumVersionV3, nil)
	if err := sw.RegisterV2EngineErr(v2); err != nil {
		t.Fatalf("RegisterV2EngineErr: %v", err)
	}

	startDone := lup152Go(func() error { return sw.Start(context.Background()) })
	lup152WaitClosed(t, v2.entered, "v2.Start to be entered")
	hammerLUP152FailClosed(t, sw, v1)
	assertLUP152State(t, sw, nil, false, true)
	if n := v2.dispatchCalls.Load(); n != 0 {
		t.Fatalf("registered v2 dispatched %d times while switcher.Start was starting it", n)
	}

	close(v2.gate)
	if err := lup152WaitErr(t, startDone, "switcher Start"); err != nil {
		t.Fatalf("sw.Start: %v", err)
	}
	assertLUP152State(t, sw, v2, true, true)
	assertLUP152RoutesTo(t, sw, v2)
	if n := v2.unstartedCalls.Load(); n != 0 {
		t.Fatalf("v2 dispatched %d times while not started", n)
	}
	if err := sw.Stop(); err != nil {
		t.Fatalf("sw.Stop: %v", err)
	}
	assertLUP152Lifecycle(t, "v2", v2, 1, 1, false)
}

// TestLUP152_StopDuringSwitcherStartV2: a Stop that overtakes switcher.Start
// while v2.Start is blocked must not leave v2 running; v2 stays registered
// (as after Start then Stop) and the next Start starts and publishes it.
func TestLUP152_StopDuringSwitcherStartV2(t *testing.T) {
	v1 := newLUP152Engine(1)
	sw := newLUP152Switcher(t, v1)
	v2 := newGatedLUP152Engine(MomentumVersionV3, nil)
	if err := sw.RegisterV2EngineErr(v2); err != nil {
		t.Fatalf("RegisterV2EngineErr: %v", err)
	}

	startDone := lup152Go(func() error { return sw.Start(context.Background()) })
	lup152WaitClosed(t, v2.entered, "v2.Start to be entered")
	if err := lup152WaitErr(t, lup152Go(sw.Stop), "Stop while switcher Start is blocked"); err != nil {
		t.Fatalf("sw.Stop: %v", err)
	}
	assertLUP152Lifecycle(t, "v1 after Stop", v1, 1, 1, false)
	assertLUP152State(t, sw, nil, false, false)

	close(v2.gate)
	if err := lup152WaitErr(t, startDone, "switcher Start"); err != nil {
		t.Fatalf("sw.Start: %v", err)
	}
	assertLUP152Lifecycle(t, "v2", v2, 1, 1, false)
	if n := v2.stopUnstarted.Load(); n != 0 {
		t.Fatalf("v2 stopped %d times while not started", n)
	}
	assertLUP152State(t, sw, v2, false, false)

	if err := sw.Start(context.Background()); err != nil {
		t.Fatalf("sw.Start (restart): %v", err)
	}
	assertLUP152State(t, sw, v2, true, true)
	assertLUP152RoutesTo(t, sw, v2)
	if err := sw.Stop(); err != nil {
		t.Fatalf("sw.Stop (restart): %v", err)
	}
	assertLUP152Lifecycle(t, "v2 after restart", v2, 2, 2, false)
	if n := v2.unstartedCalls.Load(); n != 0 {
		t.Fatalf("v2 dispatched %d times while not started", n)
	}
}

// TestLUP152_StopDuringSwitcherStartFailingV2: a Stop that overtakes
// switcher.Start while v2.Start is blocked, followed by v2.Start failing,
// returns the start error, leaves v2 unregistered, and stops v1 exactly once.
func TestLUP152_StopDuringSwitcherStartFailingV2(t *testing.T) {
	v1 := newLUP152Engine(1)
	sw := newLUP152Switcher(t, v1)
	v2 := newGatedLUP152Engine(MomentumVersionV3, errLUP152Start)
	if err := sw.RegisterV2EngineErr(v2); err != nil {
		t.Fatalf("RegisterV2EngineErr: %v", err)
	}

	startDone := lup152Go(func() error { return sw.Start(context.Background()) })
	lup152WaitClosed(t, v2.entered, "v2.Start to be entered")
	if err := lup152WaitErr(t, lup152Go(sw.Stop), "Stop while switcher Start is blocked"); err != nil {
		t.Fatalf("sw.Stop: %v", err)
	}
	close(v2.gate)
	if err := lup152WaitErr(t, startDone, "switcher Start"); !errors.Is(err, errLUP152Start) {
		t.Fatalf("sw.Start err = %v, want %v", err, errLUP152Start)
	}
	if eng, err := sw.EngineAt(nil, lup152PostHeight); eng != nil || !errors.Is(err, ErrConsensusV2NotConfigured) {
		t.Fatalf("post-cutover EngineAt = (%s, %v), want fail closed", lup152Name(eng), err)
	}
	assertLUP152Lifecycle(t, "v1", v1, 1, 1, false)
	assertLUP152Lifecycle(t, "v2", v2, 1, 0, false)
	if n := v1.stopUnstarted.Load(); n != 0 {
		t.Fatalf("v1 stopped %d extra times after the concurrent Stop", n)
	}
	assertLUP152State(t, sw, nil, false, false)
}

// TestLUP152_RestartWaitsForInFlightStopTeardown: a Start racing a Stop that
// is still stopping v2 must wait for that teardown instead of restarting v2
// mid-Stop (which would publish an engine that is about to be stopped).
func TestLUP152_RestartWaitsForInFlightStopTeardown(t *testing.T) {
	v1 := newLUP152Engine(1)
	sw := newLUP152Switcher(t, v1)
	if err := sw.Start(context.Background()); err != nil {
		t.Fatalf("sw.Start: %v", err)
	}
	v2 := newLUP152Engine(MomentumVersionV3)
	v2.stopGate = make(chan struct{})
	if err := sw.RegisterV2EngineErr(v2); err != nil {
		t.Fatalf("RegisterV2EngineErr: %v", err)
	}

	stopDone := lup152Go(sw.Stop)
	lup152WaitClosed(t, v2.stopEntered, "v2.Stop to be entered")
	startDone := lup152Go(func() error { return sw.Start(context.Background()) })
	select {
	case err := <-startDone:
		t.Fatalf("sw.Start returned (%v) while Stop was still stopping v2", err)
	case <-time.After(50 * time.Millisecond):
	}
	if n := v2.startCalls.Load(); n != 1 {
		t.Fatalf("v2 Start calls = %d while its Stop was in flight, want 1", n)
	}

	close(v2.stopGate)
	if err := lup152WaitErr(t, stopDone, "sw.Stop"); err != nil {
		t.Fatalf("sw.Stop: %v", err)
	}
	if err := lup152WaitErr(t, startDone, "sw.Start (restart)"); err != nil {
		t.Fatalf("sw.Start (restart): %v", err)
	}
	assertLUP152Lifecycle(t, "v2", v2, 2, 1, true)
	assertLUP152Lifecycle(t, "v1", v1, 2, 1, true)
	assertLUP152State(t, sw, v2, true, true)
	assertLUP152RoutesTo(t, sw, v2)
	if err := sw.Stop(); err != nil {
		t.Fatalf("sw.Stop: %v", err)
	}
	assertLUP152Lifecycle(t, "v2 after Stop", v2, 2, 2, false)
}

// TestLUP152_RestartWaitForTeardownHonorsContext: a Start blocked behind an
// in-flight Stop teardown returns its context error once ctx is cancelled and
// starts nothing.
func TestLUP152_RestartWaitForTeardownHonorsContext(t *testing.T) {
	v1 := newLUP152Engine(1)
	sw := newLUP152Switcher(t, v1)
	if err := sw.Start(context.Background()); err != nil {
		t.Fatalf("sw.Start: %v", err)
	}
	v2 := newLUP152Engine(MomentumVersionV3)
	v2.stopGate = make(chan struct{})
	if err := sw.RegisterV2EngineErr(v2); err != nil {
		t.Fatalf("RegisterV2EngineErr: %v", err)
	}
	stopDone := lup152Go(sw.Stop)
	lup152WaitClosed(t, v2.stopEntered, "v2.Stop to be entered")

	ctx, cancel := context.WithCancel(context.Background())
	startDone := lup152Go(func() error { return sw.Start(ctx) })
	cancel()
	if err := lup152WaitErr(t, startDone, "cancelled sw.Start"); !errors.Is(err, context.Canceled) {
		t.Fatalf("sw.Start err = %v, want context.Canceled", err)
	}
	close(v2.stopGate)
	if err := lup152WaitErr(t, stopDone, "sw.Stop"); err != nil {
		t.Fatalf("sw.Stop: %v", err)
	}
	assertLUP152Lifecycle(t, "v2", v2, 1, 1, false)
	assertLUP152Lifecycle(t, "v1", v1, 1, 1, false)
	assertLUP152State(t, sw, v2, false, false)
}

// TestLUP152_StopWhileReplacingSkipsNewV2Start: if Stop runs while a
// replacement is still stopping the old v2, the new engine is never started
// and the registration reports ErrConsensusV2StartAborted.
func TestLUP152_StopWhileReplacingSkipsNewV2Start(t *testing.T) {
	v1 := newLUP152Engine(1)
	sw := newLUP152Switcher(t, v1)
	if err := sw.Start(context.Background()); err != nil {
		t.Fatalf("sw.Start: %v", err)
	}
	old := newLUP152Engine(MomentumVersionV3)
	old.stopGate = make(chan struct{})
	if err := sw.RegisterV2EngineErr(old); err != nil {
		t.Fatalf("RegisterV2EngineErr(old): %v", err)
	}

	nu := newLUP152Engine(MomentumVersionV3)
	regDone := lup152Go(func() error { return sw.RegisterV2EngineErr(nu) })
	lup152WaitClosed(t, old.stopEntered, "old.Stop to be entered")
	if eng, err := sw.EngineAt(nil, lup152PostHeight); eng != nil || !errors.Is(err, ErrConsensusV2NotConfigured) {
		t.Fatalf("post-cutover EngineAt while old v2 stops = (%s, %v), want fail closed", lup152Name(eng), err)
	}
	if err := lup152WaitErr(t, lup152Go(sw.Stop), "Stop while old v2 is stopping"); err != nil {
		t.Fatalf("sw.Stop: %v", err)
	}
	close(old.stopGate)
	if err := lup152WaitErr(t, regDone, "RegisterV2EngineErr(nu)"); !errors.Is(err, ErrConsensusV2StartAborted) {
		t.Fatalf("RegisterV2EngineErr(nu) err = %v, want ErrConsensusV2StartAborted", err)
	}
	assertLUP152Lifecycle(t, "nu", nu, 0, 0, false)
	assertLUP152Lifecycle(t, "old", old, 1, 1, false)
	assertLUP152Lifecycle(t, "v1", v1, 1, 1, false)
	assertLUP152State(t, sw, nil, false, false)
}

// TestLUP152_StopDuringSwitcherStartV1: a Stop that overtakes v1.Start must
// not leave v1 running once v1.Start completes.
func TestLUP152_StopDuringSwitcherStartV1(t *testing.T) {
	v1 := newGatedLUP152Engine(1, nil)
	sw := newLUP152Switcher(t, v1)

	startDone := lup152Go(func() error { return sw.Start(context.Background()) })
	lup152WaitClosed(t, v1.entered, "v1.Start to be entered")
	if err := lup152WaitErr(t, lup152Go(sw.Stop), "Stop while v1.Start is blocked"); err != nil {
		t.Fatalf("sw.Stop: %v", err)
	}
	close(v1.gate)
	if err := lup152WaitErr(t, startDone, "switcher Start"); err != nil {
		t.Fatalf("sw.Start: %v", err)
	}
	if v1.started.Load() {
		t.Fatal("v1 left running after Stop overtook switcher.Start")
	}
	assertLUP152State(t, sw, nil, false, false)
}

// TestLUP152_RegisterDuringSwitcherStartIsSerialized: a registration racing a
// blocked switcher.Start waits for it, then replaces (and stops) the engine
// Start brought up; no engine is left running unpublished.
func TestLUP152_RegisterDuringSwitcherStartIsSerialized(t *testing.T) {
	v1 := newLUP152Engine(1)
	sw := newLUP152Switcher(t, v1)
	a := newGatedLUP152Engine(MomentumVersionV3, nil)
	if err := sw.RegisterV2EngineErr(a); err != nil {
		t.Fatalf("RegisterV2EngineErr(a): %v", err)
	}
	startDone := lup152Go(func() error { return sw.Start(context.Background()) })
	lup152WaitClosed(t, a.entered, "a.Start to be entered")

	b := newLUP152Engine(MomentumVersionV3)
	regDone := lup152Go(func() error { return sw.RegisterV2EngineErr(b) })
	select {
	case err := <-regDone:
		t.Fatalf("RegisterV2EngineErr(b) returned (%v) while switcher.Start was in flight", err)
	case <-time.After(50 * time.Millisecond):
	}
	assertLUP152Lifecycle(t, "b while Start in flight", b, 0, 0, false)

	close(a.gate)
	if err := lup152WaitErr(t, startDone, "switcher Start"); err != nil {
		t.Fatalf("sw.Start: %v", err)
	}
	if err := lup152WaitErr(t, regDone, "RegisterV2EngineErr(b)"); err != nil {
		t.Fatalf("RegisterV2EngineErr(b): %v", err)
	}
	assertLUP152Lifecycle(t, "a", a, 1, 1, false)
	assertLUP152Lifecycle(t, "b", b, 1, 0, true)
	assertLUP152State(t, sw, b, true, true)
	assertLUP152RoutesTo(t, sw, b)
	if err := sw.Stop(); err != nil {
		t.Fatalf("sw.Stop: %v", err)
	}
	assertLUP152Lifecycle(t, "b after Stop", b, 1, 1, false)
}

// TestLUP152_ConcurrentSameEngineRegistrationStartsOnce: concurrent
// registrations of the same engine never start it twice.
func TestLUP152_ConcurrentSameEngineRegistrationStartsOnce(t *testing.T) {
	v1 := newLUP152Engine(1)
	sw := newLUP152Switcher(t, v1)
	if err := sw.Start(context.Background()); err != nil {
		t.Fatalf("sw.Start: %v", err)
	}
	defer func() { _ = sw.Stop() }()

	v2 := newGatedLUP152Engine(MomentumVersionV3, nil)
	first := lup152Go(func() error { return sw.RegisterV2EngineErr(v2) })
	lup152WaitClosed(t, v2.entered, "v2.Start to be entered")
	second := lup152Go(func() error { return sw.RegisterV2EngineErr(v2) })
	time.Sleep(20 * time.Millisecond)
	close(v2.gate)
	if err := lup152WaitErr(t, first, "first registration"); err != nil {
		t.Fatalf("first RegisterV2EngineErr: %v", err)
	}
	if err := lup152WaitErr(t, second, "second registration"); err != nil {
		t.Fatalf("second RegisterV2EngineErr: %v", err)
	}
	assertLUP152Lifecycle(t, "v2", v2, 1, 0, true)
	assertLUP152State(t, sw, v2, true, true)
}

// TestLUP152_LifecycleStress races Start/Stop, registrations of good, failing
// and nil engines, and dispatch. Every v2 engine must see strictly alternating
// Start/Stop (no overlapping or double Start, no Stop of an engine the switcher
// did not start), every started engine is stopped exactly once, no engine may
// be left running after the final Stop, and a failing engine is never stopped.
func TestLUP152_LifecycleStress(t *testing.T) {
	v1 := newLUP152Engine(1)
	sw := newLUP152Switcher(t, v1)

	goods := make([]*lup152Engine, 4)
	for i := range goods {
		goods[i] = newLUP152Engine(MomentumVersionV3)
	}
	bads := make([]*lup152Engine, 2)
	for i := range bads {
		bads[i] = newFailingLUP152Engine()
	}

	const iters = 300
	regsDone := make(chan struct{})
	var lwg sync.WaitGroup
	lwg.Add(1)
	go func() { // lifecycle: keeps toggling until every registrar has finished
		defer lwg.Done()
		for i := 0; ; i++ {
			select {
			case <-regsDone:
				return
			default:
			}
			_ = sw.Start(context.Background())
			runtime.Gosched()
			if i%3 != 0 {
				_ = sw.Stop()
			}
			runtime.Gosched()
		}
	}()
	var rwg sync.WaitGroup
	for r := 0; r < 2; r++ {
		rwg.Add(1)
		go func(seed int64) { // registrars
			defer rwg.Done()
			rng := rand.New(rand.NewSource(seed))
			for i := 0; i < iters; i++ {
				switch k := rng.Intn(len(goods) + len(bads) + 1); {
				case k < len(goods):
					_ = sw.RegisterV2EngineErr(goods[k])
				case k < len(goods)+len(bads):
					_ = sw.RegisterV2EngineErr(bads[k-len(goods)])
				default:
					_ = sw.RegisterV2EngineErr(nil)
				}
				runtime.Gosched()
			}
		}(int64(r + 1))
	}
	stopDispatch := make(chan struct{})
	var dwg sync.WaitGroup
	for d := 0; d < 4; d++ {
		dwg.Add(1)
		go func() { // dispatchers
			defer dwg.Done()
			for {
				select {
				case <-stopDispatch:
					return
				default:
				}
				_ = sw.VerifySeal(nil, lup152PostMomentum())
				_ = sw.VerifySeal(nil, lup152PreMomentum())
				_, _ = sw.EngineAt(nil, lup152PostHeight)
				_ = sw.MaxReorgDepth(lup152PostHeight, 0)
				_ = sw.Version()
				runtime.Gosched()
			}
		}()
	}
	rwg.Wait()
	close(regsDone)
	lwg.Wait()
	close(stopDispatch)
	dwg.Wait()
	if err := sw.Stop(); err != nil {
		t.Fatalf("final sw.Stop: %v", err)
	}

	sw.mu.RLock()
	running, v2Started, stopping := sw.running, sw.v2Started, sw.stopping
	sw.mu.RUnlock()
	if running || v2Started || stopping != nil {
		t.Fatalf("after final Stop: running=%v v2Started=%v stopping=%v", running, v2Started, stopping != nil)
	}
	if v1.started.Load() {
		t.Fatal("v1 left running after final Stop")
	}
	for i, e := range goods {
		label := fmt.Sprintf("goods[%d]", i)
		if e.started.Load() {
			t.Fatalf("%s left running after final Stop", label)
		}
		if n := e.overlapStarts.Load() + e.doubleStarts.Load() + e.startInStop.Load(); n != 0 {
			t.Fatalf("%s: %d overlapping/double Start calls", label, n)
		}
		if n := e.stopUnstarted.Load(); n != 0 {
			t.Fatalf("%s: switcher stopped it %d times while not started", label, n)
		}
		if starts, stops := e.startCalls.Load(), e.stopCalls.Load(); starts != stops {
			t.Fatalf("%s: %d Start vs %d Stop calls (unbalanced lifecycle)", label, starts, stops)
		}
	}
	for i, e := range bads {
		label := fmt.Sprintf("bads[%d]", i)
		if n := e.stopCalls.Load(); n != 0 {
			t.Fatalf("%s: never-started engine stopped %d times", label, n)
		}
		if n := e.overlapStarts.Load(); n != 0 {
			t.Fatalf("%s: %d overlapping Start calls", label, n)
		}
	}
	// Coverage sanity: the race exercised late registration on a running switcher.
	var started int64
	for _, e := range goods {
		started += e.startCalls.Load()
	}
	if started == 0 {
		t.Fatal("stress never started a v2 engine")
	}
}
