package protocol_test

import (
	"context"
	"errors"
	"sync"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
	"github.com/0x3639/go-zenon-v1/internal/protocol/pipeline"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// LUP-193 (#56): ReorgManager must honour the EmbeddedReceiveCache deferred
// cooldown for EVERY candidate of a batch, not only batch[0].

// sealCallCounter is a permissive SealVerifier that records how many times each
// momentum hash reaches VerifySeal. MomentumVM.ApplyMomentum calls VerifySeal
// after executing a momentum, so a zero count proves the momentum was never
// (re-)executed; side-chain pre-validation also seals sideHead exactly once.
type sealCallCounter struct {
	mu    sync.Mutex
	calls map[types.Hash]int
}

func newSealCallCounter() *sealCallCounter {
	return &sealCallCounter{calls: make(map[types.Hash]int)}
}

func (s *sealCallCounter) VerifySeal(_ *chain.MomentumStore, m *nom.Momentum) error {
	if m != nil {
		s.mu.Lock()
		s.calls[m.Hash]++
		s.mu.Unlock()
	}
	return nil
}

func (*sealCallCounter) MaxReorgDepth(frontier, finalized uint64) uint64 {
	return engine.EffectiveMaxReorgDepth(frontier, finalized)
}

func (s *sealCallCounter) count(h types.Hash) int {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.calls[h]
}

type deferredImportMode int

const (
	modeDirect      deferredImportMode = iota // no Pipeline: importContiguousLocked
	modePipeline                              // Pipeline, ApplyBatch runs Stage-2 internally
	modePreverified                           // Pipeline, Downloader-style ApplyBatchPreverified
)

func (m deferredImportMode) String() string {
	switch m {
	case modeDirect:
		return "direct"
	case modePipeline:
		return "pipeline"
	default:
		return "preverified"
	}
}

type deferredHarness struct {
	env      *protoTestEnv
	rm       *protocol.ReorgManager
	pipe     *pipeline.Pipeline
	seal     *sealCallCounter
	listener *reorgLockProbeListener
	mode     deferredImportMode
}

func newDeferredHarness(t *testing.T, mode deferredImportMode) *deferredHarness {
	t.Helper()
	env := newProtoTestEnv(t, nil)
	h := &deferredHarness{
		env:      env,
		seal:     newSealCallCounter(),
		listener: &reorgLockProbeListener{mp: env.mp},
		mode:     mode,
	}
	env.mp.RegisterListener(h.listener)
	if mode != modeDirect {
		pipe, err := pipeline.New(pipeline.Config{
			MomentumPool: env.mp,
			NomStore:     env.nomStore,
			HotCache:     env.hotCache,
			MomentumVM:   env.mvm,
			SealVerifier: h.seal,
			Params:       env.params,
			Clock:        env.clock,
			MaxBatchSize: 2, // multi-chunk execution for the longer batches below
		})
		if err != nil {
			env.close()
			t.Fatalf("pipeline.New: %v", err)
		}
		h.pipe = pipe
	}
	rm, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: env.mp,
		NomStore:     env.nomStore,
		AccountPool:  env.ap,
		MomentumVM:   env.mvm,
		SealVerifier: h.seal,
		Pipeline:     h.pipe,
		Params:       env.params,
		Clock:        env.clock,
	})
	if err != nil {
		env.close()
		t.Fatalf("NewReorgManager: %v", err)
	}
	h.rm = rm
	return h
}

func (h *deferredHarness) close() { h.env.close() }

func (h *deferredHarness) apply(t *testing.T, peer uint64, batch []*nom.DetailedMomentum) (protocol.ReorgOutcome, error) {
	t.Helper()
	if h.mode != modePreverified {
		return h.rm.ApplyBatch(context.Background(), makeNodeID(peer), batch)
	}
	// Downloader shape: Stage-2 runs over the WHOLE delivered chunk before
	// ReorgManager sees it, so the cooled-down candidate is pre-verified too.
	pre, err := h.pipe.Preverify(context.Background(), batch)
	if err != nil {
		t.Fatalf("Preverify: %v", err)
	}
	return h.rm.ApplyBatchPreverified(context.Background(), makeNodeID(peer), pre)
}

func (h *deferredHarness) resetListener() {
	h.listener.mu.Lock()
	h.listener.inserted = nil
	h.listener.deleted = nil
	h.listener.mu.Unlock()
}

func (h *deferredHarness) listenerEvents() (ins, del []uint64) {
	h.listener.mu.Lock()
	defer h.listener.mu.Unlock()
	return append([]uint64(nil), h.listener.inserted...), append([]uint64(nil), h.listener.deleted...)
}

// nomMutationProbe pins the nom VersionedStore commit epoch. Every Add, PopTo
// and coalesced BatchCommitter commit advances it, so an unchanged epoch proves
// ApplyBatch performed zero rollback, zero import and zero restore.
func nomMutationProbe(t *testing.T, store *storage.VersionedStore) (unchanged func() bool, release func()) {
	t.Helper()
	view := store.AcquireView()
	if view == nil {
		t.Fatalf("AcquireView returned nil")
	}
	if !store.HotEpochValid(view) {
		view.Release()
		t.Fatalf("nom store epoch probe not coherent before ApplyBatch")
	}
	return func() bool { return store.HotEpochValid(view) }, view.Release
}

func requireDeferred(t *testing.T, err error, wantHash types.Hash, wantRetry time.Duration) {
	t.Helper()
	var de *protocol.ImportDeferredError
	if !errors.As(err, &de) {
		t.Fatalf("expected *ImportDeferredError, got %v", err)
	}
	if de.MomentumHash != wantHash {
		t.Fatalf("ImportDeferredError.MomentumHash = %s, want %s", de.MomentumHash, wantHash)
	}
	if de.RetryAfter != wantRetry {
		t.Fatalf("ImportDeferredError.RetryAfter = %s, want %s (cooldown must not be refreshed)", de.RetryAfter, wantRetry)
	}
	if _, ok := protocol.IsSideChainRejected(err); ok {
		t.Fatalf("deferral must not be reported as *SideChainRejected: %v", err)
	}
}

func detailedOf(moms ...*nom.Momentum) []*nom.DetailedMomentum {
	out := make([]*nom.DetailedMomentum, len(moms))
	for i, m := range moms {
		out[i] = &nom.DetailedMomentum{Momentum: m.Copy()}
	}
	return out
}

func allModes() []deferredImportMode {
	return []deferredImportMode{modeDirect, modePipeline, modePreverified}
}

// (b) + (c) Fast path: a cooled-down candidate at index k > 0 of a direct
// frontier extension commits batch[:k], returns *ImportDeferredError for
// batch[k] without executing it, and the remainder imports after expiry.
func TestReorgDeferredCooldownFastPathCommitsPrefixThenDefers(t *testing.T) {
	const (
		baseHeight = 4
		extLen     = 5
		cooledIdx  = 2
	)
	for _, mode := range allModes() {
		t.Run(mode.String(), func(t *testing.T) {
			h := newDeferredHarness(t, mode)
			defer h.close()
			env := h.env
			for i := 1; i < baseHeight; i++ {
				env.appendEmptyMomentum(t, 10)
			}
			frontier, err := env.mp.Frontier()
			if err != nil || frontier.Height != baseHeight {
				t.Fatalf("frontier = %v (err %v), want height %d", frontier, err, baseHeight)
			}
			ext := buildForkChain(t, env.producer, env.params.ChainIdentifier(), frontier, extLen, 10)
			cooled := ext[cooledIdx].Momentum.Hash
			peer := uint64(5601)

			h.rm.EmbeddedReceiveCache().MarkDeferred(cooled, errors.New("far embedded receive"))
			env.clock.Advance(10 * time.Second)
			h.resetListener()

			outcome, err := h.apply(t, peer, ext)
			requireDeferred(t, err, cooled, 20*time.Second)

			// Valid prefix ext[:cooledIdx] committed; nothing at or after cooledIdx.
			wantHeight := uint64(baseHeight + cooledIdx)
			wantHash := ext[cooledIdx-1].Momentum.Hash
			if outcome.Imported != cooledIdx || outcome.Reorged || outcome.NewHeight != wantHeight || outcome.NewHash != wantHash {
				t.Fatalf("outcome = %+v, want Imported=%d NewHeight=%d NewHash=%s", outcome, cooledIdx, wantHeight, wantHash)
			}
			if env.mp.Height() != wantHeight || env.mp.Hash() != wantHash {
				t.Fatalf("frontier = (%d,%s), want (%d,%s)", env.mp.Height(), env.mp.Hash(), wantHeight, wantHash)
			}
			for i, dm := range ext {
				want := 0
				if i < cooledIdx {
					want = 1
				}
				if got := h.seal.count(dm.Momentum.Hash); got != want {
					t.Fatalf("ext[%d] executed %d times, want %d (cooled-down candidate must not run)", i, got, want)
				}
			}
			ins, del := h.listenerEvents()
			if len(del) != 0 || len(ins) != cooledIdx || ins[0] != baseHeight+1 || ins[cooledIdx-1] != wantHeight {
				t.Fatalf("listener ins=%v del=%v, want prefix inserts %d..%d fired after L1", ins, del, baseHeight+1, wantHeight)
			}
			if h.rm.Quarantine().IsQuarantined(makeNodeID(peer)) || h.rm.Rejected().Contains(cooled) {
				t.Fatalf("deferral must neither quarantine the peer nor blacklist the hash")
			}
			if inCD, rem := h.rm.EmbeddedReceiveCache().InCooldown(cooled); !inCD || rem != 20*time.Second {
				t.Fatalf("cooldown = (%v, %s), want untouched (true, 20s)", inCD, rem)
			}

			// Redelivery of the remainder inside the cooldown: deferred at index 0,
			// zero store mutation.
			unchanged, release := nomMutationProbe(t, env.nomStore)
			outcome, err = h.apply(t, peer, ext[cooledIdx:])
			requireDeferred(t, err, cooled, 20*time.Second)
			if outcome.Imported != 0 || !unchanged() || env.mp.Height() != wantHeight {
				release()
				t.Fatalf("index-0 deferral mutated state: outcome=%+v height=%d", outcome, env.mp.Height())
			}
			release()

			// (c) Expiry: the remainder imports cleanly, executing the formerly
			// cooled-down candidate exactly once.
			env.clock.Advance(20 * time.Second)
			if inCD, _ := h.rm.EmbeddedReceiveCache().InCooldown(cooled); inCD {
				t.Fatalf("cooldown must expire after 30s")
			}
			h.resetListener()
			outcome, err = h.apply(t, peer, ext[cooledIdx:])
			if err != nil {
				t.Fatalf("post-expiry import: %v", err)
			}
			tail := ext[extLen-1].Momentum
			if outcome.Imported != extLen-cooledIdx || env.mp.Height() != tail.Height || env.mp.Hash() != tail.Hash {
				t.Fatalf("post-expiry outcome=%+v frontier=(%d,%s), want tail (%d,%s)",
					outcome, env.mp.Height(), env.mp.Hash(), tail.Height, tail.Hash)
			}
			for i, dm := range ext {
				if got := h.seal.count(dm.Momentum.Hash); got != 1 {
					t.Fatalf("ext[%d] executed %d times overall, want exactly 1", i, got)
				}
			}
			if ins, _ := h.listenerEvents(); len(ins) != extLen-cooledIdx {
				t.Fatalf("post-expiry inserts = %v, want %d", ins, extLen-cooledIdx)
			}
		})
	}
}

// Regression guard: a cooled-down batch[0] on the fast path still defers the
// whole batch before Stage-2/3 and before any import.
func TestReorgDeferredCooldownFastPathIndexZeroDefersWholeBatch(t *testing.T) {
	for _, mode := range allModes() {
		t.Run(mode.String(), func(t *testing.T) {
			h := newDeferredHarness(t, mode)
			defer h.close()
			env := h.env
			ext := buildForkChain(t, env.producer, env.params.ChainIdentifier(), env.genesis, 3, 10)
			h.rm.EmbeddedReceiveCache().MarkDeferred(ext[0].Momentum.Hash, errors.New("far embedded receive"))

			unchanged, release := nomMutationProbe(t, env.nomStore)
			defer release()
			outcome, err := h.apply(t, 5602, ext)
			requireDeferred(t, err, ext[0].Momentum.Hash, protocol.ImportDeferredCooldown)
			if outcome.Imported != 0 || !unchanged() || env.mp.Height() != 1 {
				t.Fatalf("index-0 deferral mutated state: outcome=%+v height=%d", outcome, env.mp.Height())
			}
			for i, dm := range ext {
				if got := h.seal.count(dm.Momentum.Hash); got != 0 {
					t.Fatalf("ext[%d] executed %d times, want 0", i, got)
				}
			}
		})
	}
}

// (a) + (c) Side-chain path: a cooled-down candidate at ANY sideChain index is
// refused with *ImportDeferredError BEFORE the canonical chain is snapshotted
// or rolled back (zero rollback/restore churn), and the same batch reorgs
// cleanly once the cooldown expires.
func TestReorgDeferredCooldownSideChainRejectedBeforeRollback(t *testing.T) {
	const (
		canonHeight = 6
		forkHeight  = 3
		sideLen     = 5 // side heights 4'..8' strictly surpass 6
	)
	type tc struct {
		name          string
		canonicalLead bool // prepend canonical heights 2,3 so divIdx = 2 > 0
		cooledSideIdx int  // index into the side-chain (sideChain[cooledSideIdx])
	}
	cases := []tc{
		{name: "mid-side-chain", cooledSideIdx: 2},
		{name: "side-chain-tail", cooledSideIdx: sideLen - 1},
		{name: "canonical-lead/side-head", canonicalLead: true, cooledSideIdx: 0},
		{name: "canonical-lead/mid-side-chain", canonicalLead: true, cooledSideIdx: 3},
	}
	for _, mode := range []deferredImportMode{modeDirect, modePipeline} {
		for _, c := range cases {
			t.Run(mode.String()+"/"+c.name, func(t *testing.T) {
				h := newDeferredHarness(t, mode)
				defer h.close()
				env := h.env
				moms := []*nom.Momentum{env.genesis}
				for i := 1; i < canonHeight; i++ {
					moms = append(moms, env.appendEmptyMomentum(t, 10).Momentum)
				}
				preHash := env.mp.Hash()
				side := buildForkChain(t, env.producer, env.params.ChainIdentifier(), moms[forkHeight-1], sideLen, 13)
				batch := side
				if c.canonicalLead {
					batch = append(detailedOf(moms[1], moms[2]), side...)
				}
				cooled := side[c.cooledSideIdx].Momentum.Hash
				peer := uint64(5603)

				h.rm.EmbeddedReceiveCache().MarkDeferred(cooled, errors.New("far embedded receive"))
				env.clock.Advance(5 * time.Second)
				h.resetListener()

				unchanged, release := nomMutationProbe(t, env.nomStore)
				outcome, err := h.apply(t, peer, batch)
				requireDeferred(t, err, cooled, 25*time.Second)
				if !unchanged() {
					release()
					t.Fatalf("side-chain deferral rolled back / restored canonical state (nom store mutated)")
				}
				release()
				if outcome != (protocol.ReorgOutcome{}) {
					t.Fatalf("outcome = %+v, want zero", outcome)
				}
				if env.mp.Height() != canonHeight || env.mp.Hash() != preHash {
					t.Fatalf("canonical frontier moved: (%d,%s)", env.mp.Height(), env.mp.Hash())
				}
				if ins, del := h.listenerEvents(); len(ins) != 0 || len(del) != 0 {
					t.Fatalf("deferred side-chain fired callbacks ins=%v del=%v", ins, del)
				}
				// Nothing past sideHead was executed; sideHead may be sealed at most
				// once by header pre-validation, never by execution.
				if got := h.seal.count(side[0].Momentum.Hash); got > 1 {
					t.Fatalf("sideHead VerifySeal calls = %d, want <= 1 (pre-validation only)", got)
				}
				for i := 1; i < sideLen; i++ {
					if got := h.seal.count(side[i].Momentum.Hash); got != 0 {
						t.Fatalf("side[%d] executed %d times, want 0", i, got)
					}
				}
				if h.rm.Quarantine().IsQuarantined(makeNodeID(peer)) || h.rm.Rejected().Contains(cooled) {
					t.Fatalf("deferral must neither quarantine the peer nor blacklist the hash")
				}
				if inCD, rem := h.rm.EmbeddedReceiveCache().InCooldown(cooled); !inCD || rem != 25*time.Second {
					t.Fatalf("cooldown = (%v, %s), want untouched (true, 25s)", inCD, rem)
				}

				// (c) Expiry: the identical redelivered batch now reorgs cleanly.
				env.clock.Advance(25 * time.Second)
				h.resetListener()
				outcome, err = h.apply(t, peer, batch)
				if err != nil {
					t.Fatalf("post-expiry reorg: %v", err)
				}
				tail := side[sideLen-1].Momentum
				if !outcome.Reorged || outcome.RolledBack != canonHeight-forkHeight ||
					outcome.NewHeight != tail.Height || outcome.NewHash != tail.Hash {
					t.Fatalf("post-expiry outcome = %+v, want reorg to (%d,%s) rolling back %d",
						outcome, tail.Height, tail.Hash, canonHeight-forkHeight)
				}
				ins, del := h.listenerEvents()
				if len(del) != canonHeight-forkHeight || len(ins) != sideLen {
					t.Fatalf("post-expiry listener ins=%v del=%v", ins, del)
				}
				for i := 1; i < sideLen; i++ {
					if got := h.seal.count(side[i].Momentum.Hash); got != 1 {
						t.Fatalf("side[%d] executed %d times after expiry, want 1", i, got)
					}
				}
			})
		}
	}
}

// A cooled-down hash that sits only in the already-canonical lead of a
// side-chain batch is never re-executed (trimmed before divIdx), so it must not
// block an otherwise valid reorg.
func TestReorgDeferredCooldownOnCanonicalLeadDoesNotBlockReorg(t *testing.T) {
	h := newDeferredHarness(t, modeDirect)
	defer h.close()
	env := h.env
	moms := []*nom.Momentum{env.genesis}
	for i := 1; i < 6; i++ {
		moms = append(moms, env.appendEmptyMomentum(t, 10).Momentum)
	}
	side := buildForkChain(t, env.producer, env.params.ChainIdentifier(), moms[2], 5, 13)
	batch := append(detailedOf(moms[1], moms[2]), side...)
	h.rm.EmbeddedReceiveCache().MarkDeferred(moms[2].Hash, errors.New("far embedded receive"))

	outcome, err := h.apply(t, 5604, batch)
	if err != nil {
		t.Fatalf("reorg with cooled canonical-lead momentum: %v", err)
	}
	tail := side[len(side)-1].Momentum
	if !outcome.Reorged || outcome.RolledBack != 3 || outcome.NewHash != tail.Hash || env.mp.Hash() != tail.Hash {
		t.Fatalf("outcome = %+v, want reorg to %s", outcome, tail.Hash)
	}
}
