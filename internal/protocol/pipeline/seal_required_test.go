package pipeline_test

import (
	"context"
	"errors"
	"sync/atomic"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/protocol/pipeline"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

// LUP-188 / #51: pipeline.New must not construct a Stage-4 importer that
// silently skips momentum producer authentication.

// ptrSealVerifier has pointer receivers that dereference the receiver, so a
// typed-nil *ptrSealVerifier stored in an engine.SealVerifier panics if any
// of its methods is ever invoked.
type ptrSealVerifier struct{ depth uint64 }

func (v *ptrSealVerifier) VerifySeal(*chain.MomentumStore, *nom.Momentum) error {
	_ = v.depth
	return nil
}

func (v *ptrSealVerifier) MaxReorgDepth(uint64, uint64) uint64 { return v.depth }

// rejectAllSealVerifier rejects every momentum as produced by a non-elected
// producer and counts how often Stage 4 consulted it.
type rejectAllSealVerifier struct{ calls *atomic.Int32 }

func (v rejectAllSealVerifier) VerifySeal(*chain.MomentumStore, *nom.Momentum) error {
	v.calls.Add(1)
	return engine.ErrMProducerInvalid
}

func (rejectAllSealVerifier) MaxReorgDepth(frontier, finalized uint64) uint64 {
	return engine.EffectiveMaxReorgDepth(frontier, finalized)
}

func TestNewRequiresSealVerifier(t *testing.T) {
	node := newTestNode(t, nil)
	defer node.close()

	var typedNil *ptrSealVerifier
	cases := []struct {
		name        string
		seal        engine.SealVerifier
		insecure    bool
		wantErr     error
		wantEnabled bool
	}{
		{name: "nil verifier, no opt-out", seal: nil, wantErr: engine.ErrSealVerifierRequired},
		{name: "typed-nil verifier, no opt-out", seal: typedNil, wantErr: engine.ErrSealVerifierRequired},
		{name: "nil verifier, opt-out", seal: nil, insecure: true},
		{name: "typed-nil verifier, opt-out", seal: typedNil, insecure: true},
		{name: "value verifier", seal: nopSealVerifier{}, wantEnabled: true},
		{name: "pointer verifier", seal: &ptrSealVerifier{depth: 7}, wantEnabled: true},
		{name: "verifier plus opt-out", seal: nopSealVerifier{}, insecure: true, wantErr: engine.ErrSealVerifierConflict},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			p, err := pipeline.New(pipeline.Config{
				MomentumPool: node.mp,
				NomStore:     node.nomStore,
				MomentumVM:   node.mvm,
				Params:       node.params,
				Clock:        node.clock,
				SealVerifier: tc.seal,

				InsecureSkipSealVerificationForTesting: tc.insecure,
			})
			if tc.wantErr != nil {
				if !errors.Is(err, tc.wantErr) {
					t.Fatalf("pipeline.New err = %v, want %v", err, tc.wantErr)
				}
				if p != nil {
					t.Fatalf("pipeline.New returned a non-nil Pipeline alongside error %v", err)
				}
				return
			}
			if err != nil {
				t.Fatalf("pipeline.New: %v", err)
			}
			if got := p.SealVerificationEnabled(); got != tc.wantEnabled {
				t.Fatalf("SealVerificationEnabled = %v, want %v", got, tc.wantEnabled)
			}
			// SealVerifier exposes exactly the configured verifier, and an
			// UNTYPED nil (never a typed-nil) for opt-out pipelines.
			got := p.SealVerifier()
			if tc.wantEnabled {
				if got != tc.seal {
					t.Fatalf("SealVerifier = %#v, want %#v", got, tc.seal)
				}
			} else if got != nil {
				t.Fatalf("SealVerifier = %#v, want untyped nil", got)
			}
		})
	}

	// The pre-existing MomentumPool/MomentumVM check still takes precedence.
	if _, err := pipeline.New(pipeline.Config{SealVerifier: nopSealVerifier{}}); !errors.Is(err, pipeline.ErrNilPipelineConfig) {
		t.Fatalf("pipeline.New with empty config err = %v, want ErrNilPipelineConfig", err)
	}
}

// TestPipelineStage4EnforcesSealVerifier proves the SealVerifier a Pipeline is
// constructed with is consulted by every Stage-4 writer: the serial path, the
// pipelined coalesced BatchCommitter (NomStore set) and the pipelined direct
// single-writer (NomStore == nil). It also proves the test-only opt-out really
// does disable the check (which is why production must never set it).
func TestPipelineStage4EnforcesSealVerifier(t *testing.T) {
	alice := makeKey(70)
	bob := makeKey(71)
	funded := []testKey{alice, bob}
	base := buildSyntheticChain(t, 3, funded)

	// coalesced: nil = do not check; otherwise whether the accepted control
	// import must have gone through the coalesced BatchCommitter.
	run := func(t *testing.T, name string, withNomStore bool, coalesced *bool, importFn func(*pipeline.Pipeline, []*nom.DetailedMomentum, uint64) (pipeline.ImportResult, error)) {
		t.Run(name, func(t *testing.T) {
			newPipe := func(t *testing.T, node *testNode, seal engine.SealVerifier, insecure bool) *pipeline.Pipeline {
				t.Helper()
				cfg := pipeline.Config{
					MomentumPool: node.mp,
					HotCache:     node.hotCache,
					MomentumVM:   node.mvm,
					SealVerifier: seal,
					Params:       node.params,
					Clock:        node.clock,

					InsecureSkipSealVerificationForTesting: insecure,
				}
				if withNomStore {
					cfg.NomStore = node.nomStore
				}
				p, err := pipeline.New(cfg)
				if err != nil {
					t.Fatalf("pipeline.New: %v", err)
				}
				return p
			}

			// Rejecting verifier: nothing may be imported.
			node := newTestNode(t, funded)
			defer node.close()
			var calls atomic.Int32
			p := newPipe(t, node, rejectAllSealVerifier{calls: &calls}, false)
			res, err := importFn(p, copyDetailedBatch(base), uint64(node.clock.Now().Unix()))
			if !errors.Is(err, vmerr.ErrMProducerInvalid) {
				t.Fatalf("import err = %v, want ErrMProducerInvalid", err)
			}
			if res.Imported != 0 || res.FirstFailedIndex != 0 {
				t.Fatalf("Imported=%d FirstFailedIndex=%d, want 0/0", res.Imported, res.FirstFailedIndex)
			}
			if calls.Load() == 0 {
				t.Fatalf("SealVerifier was never consulted by Stage 4")
			}
			if h := node.mp.Height(); h != 1 {
				t.Fatalf("frontier height = %d after rejected import, want 1", h)
			}

			// Control: the same batch imports in full when seal checks are
			// explicitly disabled for testing.
			ctrl := newTestNode(t, funded)
			defer ctrl.close()
			cp := newPipe(t, ctrl, nil, true)
			cres, err := importFn(cp, copyDetailedBatch(base), uint64(ctrl.clock.Now().Unix()))
			if err != nil {
				t.Fatalf("opt-out import: %v", err)
			}
			if cres.Imported != len(base) {
				t.Fatalf("opt-out Imported = %d, want %d", cres.Imported, len(base))
			}
			if h, want := ctrl.mp.Height(), uint64(1+len(base)); h != want {
				t.Fatalf("opt-out frontier height = %d, want %d", h, want)
			}
			// Prove which Stage-4 writer ran, so a rejection above cannot
			// come from a different path than the one this subtest targets.
			if coalesced != nil {
				if got := cres.CoalescedCommits > 0; got != *coalesced {
					t.Fatalf("CoalescedCommits = %d, want coalesced writer = %v", cres.CoalescedCommits, *coalesced)
				}
			}
		})
	}

	serial := func(p *pipeline.Pipeline, b []*nom.DetailedMomentum, now uint64) (pipeline.ImportResult, error) {
		return p.ImportSerial(context.Background(), b, pipeline.ImportOptions{NowUnix: now})
	}
	pipelined := func(p *pipeline.Pipeline, b []*nom.DetailedMomentum, now uint64) (pipeline.ImportResult, error) {
		return p.ImportBatch(context.Background(), b, pipeline.ImportOptions{NowUnix: now})
	}
	yes, no := true, false
	run(t, "serial", true, nil, serial)
	// Stage 4 = executeCoalescedChunk (coalesced BatchCommitter).
	run(t, "pipelined", true, &yes, pipelined)
	// Stage 4 = executeSingleWriterDirect (NomStore == nil).
	run(t, "pipelined without NomStore", false, &no, pipelined)
}

func copyDetailedBatch(src []*nom.DetailedMomentum) []*nom.DetailedMomentum {
	cp := make([]*nom.DetailedMomentum, len(src))
	for i, dm := range src {
		blks := make([]*nom.AccountBlock, len(dm.AccountBlocks))
		for j, b := range dm.AccountBlocks {
			blks[j] = b.Copy()
		}
		cp[i] = &nom.DetailedMomentum{Momentum: dm.Momentum.Copy(), AccountBlocks: blks}
	}
	return cp
}
