package protocol_test

import (
	"context"
	"errors"
	"sync/atomic"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
	"github.com/0x3639/go-zenon-v1/internal/protocol/pipeline"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

// LUP-188 / #51: NewReorgManager and NewProtocolManager must not construct a
// momentum importer that silently skips producer authentication.

// depthSealVerifier reports a distinctive MaxReorgDepth so tests can prove the
// configured verifier (not the engine default of 30) is wired in. Its methods
// dereference the receiver, so a typed-nil *depthSealVerifier panics if any
// method is ever invoked on it.
type depthSealVerifier struct{ depth uint64 }

func (v *depthSealVerifier) VerifySeal(*chain.MomentumStore, *nom.Momentum) error {
	_ = v.depth
	return nil
}

func (v *depthSealVerifier) MaxReorgDepth(uint64, uint64) uint64 { return v.depth }

// countingRejectSealVerifier rejects every momentum's producer and counts how
// often it was consulted.
type countingRejectSealVerifier struct{ calls *atomic.Int32 }

func (v countingRejectSealVerifier) VerifySeal(*chain.MomentumStore, *nom.Momentum) error {
	v.calls.Add(1)
	return engine.ErrMProducerInvalid
}

func (countingRejectSealVerifier) MaxReorgDepth(frontier, finalized uint64) uint64 {
	return engine.EffectiveMaxReorgDepth(frontier, finalized)
}

const (
	sealTestDepth    uint64 = 7
	sealTestFrontier uint64 = 1_000
)

type sealCase struct {
	name      string
	seal      engine.SealVerifier
	insecure  bool
	wantErr   error
	wantDepth uint64 // EffectiveMaxReorgDepth(sealTestFrontier, 0) on success
}

func sealConstructorCases() []sealCase {
	var typedNil *depthSealVerifier
	defaultDepth := engine.EffectiveMaxReorgDepth(sealTestFrontier, 0)
	return []sealCase{
		{name: "nil verifier, no opt-out", seal: nil, wantErr: engine.ErrSealVerifierRequired},
		{name: "typed-nil verifier, no opt-out", seal: typedNil, wantErr: engine.ErrSealVerifierRequired},
		// typed-nil + opt-out must be normalized to an untyped nil: the
		// EffectiveMaxReorgDepth probe below would panic otherwise.
		{name: "nil verifier, opt-out", seal: nil, insecure: true, wantDepth: defaultDepth},
		{name: "typed-nil verifier, opt-out", seal: typedNil, insecure: true, wantDepth: defaultDepth},
		{name: "verifier", seal: &depthSealVerifier{depth: sealTestDepth}, wantDepth: sealTestDepth},
		{name: "verifier plus opt-out", seal: &depthSealVerifier{depth: sealTestDepth}, insecure: true, wantErr: engine.ErrSealVerifierConflict},
	}
}

func TestNewReorgManagerRequiresSealVerifier(t *testing.T) {
	env := newProtoTestEnv(t, nil)
	defer env.close()

	for _, tc := range sealConstructorCases() {
		t.Run(tc.name, func(t *testing.T) {
			rm, err := protocol.NewReorgManager(protocol.ReorgConfig{
				MomentumPool: env.mp,
				NomStore:     env.nomStore,
				MomentumVM:   env.mvm,
				SealVerifier: tc.seal,
				Params:       env.params,
				Clock:        env.clock,

				InsecureSkipSealVerificationForTesting: tc.insecure,
			})
			if tc.wantErr != nil {
				if !errors.Is(err, tc.wantErr) {
					t.Fatalf("NewReorgManager err = %v, want %v", err, tc.wantErr)
				}
				if rm != nil {
					t.Fatalf("NewReorgManager returned a non-nil ReorgManager alongside error %v", err)
				}
				return
			}
			if err != nil {
				t.Fatalf("NewReorgManager: %v", err)
			}
			if got := rm.EffectiveMaxReorgDepth(sealTestFrontier, 0); got != tc.wantDepth {
				t.Fatalf("EffectiveMaxReorgDepth = %d, want %d", got, tc.wantDepth)
			}
		})
	}
}

// TestNewReorgManagerRejectsUnauthenticatedPipeline closes the bypass where a
// seal-verifying ReorgManager routes its batch imports through a Pipeline
// built with InsecureSkipSealVerificationForTesting.
func TestNewReorgManagerRejectsUnauthenticatedPipeline(t *testing.T) {
	env := newProtoTestEnv(t, nil)
	defer env.close()

	newPipe := func(t *testing.T, seal engine.SealVerifier, insecure bool) *pipeline.Pipeline {
		t.Helper()
		p, err := pipeline.New(pipeline.Config{
			MomentumPool: env.mp,
			NomStore:     env.nomStore,
			MomentumVM:   env.mvm,
			SealVerifier: seal,
			Params:       env.params,
			Clock:        env.clock,

			InsecureSkipSealVerificationForTesting: insecure,
		})
		if err != nil {
			t.Fatalf("pipeline.New: %v", err)
		}
		return p
	}
	verifier := &depthSealVerifier{depth: sealTestDepth}
	securePipe := newPipe(t, verifier, false)
	insecurePipe := newPipe(t, nil, true)

	cases := []struct {
		name     string
		seal     engine.SealVerifier
		insecure bool
		pipe     *pipeline.Pipeline
		wantErr  error
	}{
		{name: "verifying reorg, unauthenticated pipeline", seal: verifier, pipe: insecurePipe, wantErr: protocol.ErrPipelineSealVerificationDisabled},
		{name: "verifying reorg, verifying pipeline", seal: verifier, pipe: securePipe},
		{name: "opt-out reorg, verifying pipeline", insecure: true, pipe: securePipe},
		{name: "opt-out reorg, unauthenticated pipeline", insecure: true, pipe: insecurePipe},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			rm, err := protocol.NewReorgManager(protocol.ReorgConfig{
				MomentumPool: env.mp,
				NomStore:     env.nomStore,
				MomentumVM:   env.mvm,
				SealVerifier: tc.seal,
				Pipeline:     tc.pipe,
				Params:       env.params,
				Clock:        env.clock,

				InsecureSkipSealVerificationForTesting: tc.insecure,
			})
			if tc.wantErr != nil {
				if !errors.Is(err, tc.wantErr) || rm != nil {
					t.Fatalf("NewReorgManager = (%v, %v), want (nil, %v)", rm, err, tc.wantErr)
				}
				return
			}
			if err != nil {
				t.Fatalf("NewReorgManager: %v", err)
			}
		})
	}
}

func TestNewProtocolManagerRequiresSealVerifier(t *testing.T) {
	env := newProtoTestEnv(t, nil)
	defer env.close()

	for _, tc := range sealConstructorCases() {
		t.Run(tc.name, func(t *testing.T) {
			pm, err := protocol.NewProtocolManager(protocol.ManagerConfig{
				MomentumPool: env.mp,
				NomStore:     env.nomStore,
				AccountPool:  env.ap,
				Supervisor:   env.sup,
				MomentumVM:   env.mvm,
				SealVerifier: tc.seal,
				Params:       env.params,
				Clock:        env.clock,

				InsecureSkipSealVerificationForTesting: tc.insecure,
			})
			if tc.wantErr != nil {
				if !errors.Is(err, tc.wantErr) {
					t.Fatalf("NewProtocolManager err = %v, want %v", err, tc.wantErr)
				}
				if pm != nil {
					t.Fatalf("NewProtocolManager returned a non-nil ProtocolManager alongside error %v", err)
				}
				return
			}
			if err != nil {
				t.Fatalf("NewProtocolManager: %v", err)
			}
			wantEnabled := !tc.insecure
			if got := pm.Pipeline().SealVerificationEnabled(); got != wantEnabled {
				t.Fatalf("Pipeline().SealVerificationEnabled = %v, want %v", got, wantEnabled)
			}
			if got := pm.ReorgManager().EffectiveMaxReorgDepth(sealTestFrontier, 0); got != tc.wantDepth {
				t.Fatalf("ReorgManager().EffectiveMaxReorgDepth = %d, want %d", got, tc.wantDepth)
			}
		})
	}

	if _, err := protocol.NewProtocolManager(protocol.ManagerConfig{SealVerifier: &depthSealVerifier{}}); !errors.Is(err, protocol.ErrManagerNotConfigured) {
		t.Fatalf("NewProtocolManager with empty config err = %v, want ErrManagerNotConfigured", err)
	}
}

// TestProtocolManagerImportEnforcesSealVerifier proves the SealVerifier given
// to NewProtocolManager is consulted when a peer's batch is imported, and that
// the test-only opt-out really disables the check.
func TestProtocolManagerImportEnforcesSealVerifier(t *testing.T) {
	newPM := func(t *testing.T, env *protoTestEnv, seal engine.SealVerifier, insecure bool) *protocol.ProtocolManager {
		t.Helper()
		pm, err := protocol.NewProtocolManager(protocol.ManagerConfig{
			MomentumPool: env.mp,
			NomStore:     env.nomStore,
			HotCache:     env.hotCache,
			AccountPool:  env.ap,
			Supervisor:   env.sup,
			MomentumVM:   env.mvm,
			SealVerifier: seal,
			Params:       env.params,
			Clock:        env.clock,

			InsecureSkipSealVerificationForTesting: insecure,
		})
		if err != nil {
			t.Fatalf("NewProtocolManager: %v", err)
		}
		return pm
	}

	t.Run("rejecting verifier", func(t *testing.T) {
		env := newProtoTestEnv(t, nil)
		defer env.close()
		var calls atomic.Int32
		pm := newPM(t, env, countingRejectSealVerifier{calls: &calls}, false)

		batch := buildForkChain(t, env.producer, env.params.ChainIdentifier(), env.genesis, 2, 10)
		peer := makeNodeID(5101)
		_, err := pm.ReorgManager().ApplyBatch(context.Background(), peer, batch)
		if !errors.Is(err, vmerr.ErrMProducerInvalid) {
			t.Fatalf("ApplyBatch err = %v, want ErrMProducerInvalid", err)
		}
		if calls.Load() == 0 {
			t.Fatalf("SealVerifier was never consulted during import")
		}
		if h := env.mp.Height(); h != 1 {
			t.Fatalf("frontier height = %d after rejected import, want 1", h)
		}
		if !pm.ReorgManager().Quarantine().IsQuarantined(peer) {
			t.Fatalf("peer delivering unauthenticated momentums was not quarantined")
		}
	})

	t.Run("opt-out control", func(t *testing.T) {
		env := newProtoTestEnv(t, nil)
		defer env.close()
		pm := newPM(t, env, nil, true)

		batch := buildForkChain(t, env.producer, env.params.ChainIdentifier(), env.genesis, 2, 10)
		out, err := pm.ReorgManager().ApplyBatch(context.Background(), makeNodeID(5102), batch)
		if err != nil {
			t.Fatalf("ApplyBatch with opt-out: %v", err)
		}
		if out.Imported != len(batch) || env.mp.Height() != 3 {
			t.Fatalf("opt-out import: Imported=%d height=%d, want %d/3", out.Imported, env.mp.Height(), len(batch))
		}
	})
}
