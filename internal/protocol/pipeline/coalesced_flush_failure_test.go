package pipeline_test

import (
	"context"
	"crypto/ed25519"
	"errors"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/protocol/pipeline"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// sporkBoundaryChain seeds an implemented spork at height 2 that is enforced
// at height 3 (so a coalesced chunk flushes mid-loop right after m3), and
// returns valid empty momentums m3 and m4 on top of it.
func sporkBoundaryChain(t *testing.T, node *testNode) (m2, m3, m4 *nom.Momentum) {
	t.Helper()
	var sporkKey [1 + types.AddressSize + 2 + types.HashSize]byte
	sporkKey[0] = chain.PrefixMomentumAccountStore
	copy(sporkKey[1:], types.SporkContract[:])
	sporkKey[1+types.AddressSize] = chain.PrefixAccountContractStorage
	sporkKey[1+types.AddressSize+1] = 0x01
	copy(sporkKey[1+types.AddressSize+2:], types.HtlcSpork[:])
	sporkVal, err := chain.SporkRecord{
		ID:                types.HtlcSpork,
		Name:              "Htlc",
		Description:       "coalesced-flush-failure-test",
		Activated:         true,
		EnforcementHeight: 3,
	}.EncodeABI()
	if err != nil {
		t.Fatalf("spork EncodeABI: %v", err)
	}
	p2 := storage.NewPatch()
	p2.Put(sporkKey[:], sporkVal)

	sign := func(m *nom.Momentum) *nom.Momentum {
		m.Version = 1
		m.ChainIdentifier = node.params.ChainIdentifier()
		m.PublicKey = append([]byte(nil), node.producer.pub...)
		m.Hash = m.ComputeHash()
		m.Signature = ed25519.Sign(node.producer.priv, m.Hash[:])
		return m
	}
	m2 = sign(&nom.Momentum{
		Height:        2,
		PreviousHash:  node.genesis.Hash,
		TimestampUnix: node.genesis.TimestampUnix + 10,
		ChangesHash:   p2.PatchHash(),
	})
	if err := node.mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m2},
		Changes:  p2,
	}); err != nil {
		t.Fatalf("seed height 2 spork: %v", err)
	}
	empty := storage.NewPatch().PatchHash()
	m3 = sign(&nom.Momentum{
		Height:        3,
		PreviousHash:  m2.Hash,
		TimestampUnix: m2.TimestampUnix + 10,
		ChangesHash:   empty,
	})
	m4 = sign(&nom.Momentum{
		Height:        4,
		PreviousHash:  m3.Hash,
		TimestampUnix: m3.TimestampUnix + 10,
		ChangesHash:   empty,
	})
	return m2, m3, m4
}

func newFlushFailurePipeline(t *testing.T, node *testNode) *pipeline.Pipeline {
	t.Helper()
	pipe, err := pipeline.New(pipeline.Config{
		MomentumPool:     node.mp,
		NomStore:         node.nomStore,
		MomentumVM:       node.mvm,
		Params:           node.params,
		Clock:            node.clock,
		MaxBatchSize:     8,
		PreverifyWorkers: 2,
		PrefetchWorkers:  4,
	})
	if err != nil {
		t.Fatalf("pipeline.New: %v", err)
	}
	return pipe
}

// TestPipelineCoalescedFlushIndexFailureIsNotMasked covers #76 (LUP-140) at
// the pipeline layer. A non-atomic chunk flushes at a spork boundary and
// CommitCoalescedBatch fails after bc.Commit(). The chunk must return that
// failure, not a spurious "coalesced batch length" ErrHeightMismatch from
// resubmitting the spent BatchCommitter. A rollback that succeeds must leave
// the pool importable. A rollback that fails must keep
// ErrCanonicalStateUncertain so callers fail-stop.
func TestPipelineCoalescedFlushIndexFailureIsNotMasked(t *testing.T) {
	t.Run("rollback-succeeds", func(t *testing.T) {
		node := newTestNode(t, nil)
		defer node.close()
		m2, m3, m4 := sporkBoundaryChain(t, node)

		// Desynchronize the TimestampIndex with a stray height-3 entry so the
		// post-commit timeIdx append at height 3 fails inside CommitCoalescedBatch.
		// The batch rollback truncates the index back to height 2, which also heals it.
		if err := node.mp.TimestampIndex().AppendWithHash(3, m2.TimestampUnix+5, types.Hash{0x7e}); err != nil {
			t.Fatalf("inject stray TimestampIndex entry: %v", err)
		}

		listener := &lockProbingChainListener{mp: node.mp}
		node.mp.RegisterListener(listener)
		pipe := newFlushFailurePipeline(t, node)
		chunk := []*nom.DetailedMomentum{{Momentum: m3}, {Momentum: m4}}
		nowUnix := uint64(node.clock.Now().Unix())

		res, err := pipe.ImportBatch(context.Background(), chunk, pipeline.ImportOptions{NowUnix: nowUnix})
		if err == nil {
			t.Fatalf("ImportBatch succeeded despite injected TimestampIndex fault")
		}
		if !errors.Is(err, chain.ErrInvalidHeight) {
			t.Fatalf("err = %v, want the TimestampIndex ErrInvalidHeight cause", err)
		}
		if errors.Is(err, storage.ErrHeightMismatch) {
			t.Fatalf("err = %v: original failure masked by resubmitting the spent BatchCommitter", err)
		}
		if errors.Is(err, chain.ErrCanonicalStateUncertain) {
			t.Fatalf("err = %v: reported ErrCanonicalStateUncertain although rollback succeeded", err)
		}
		if res.Imported != 0 {
			t.Fatalf("Imported = %d, want 0", res.Imported)
		}
		if node.mp.Height() != 2 || node.mp.Hash() != m2.Hash {
			t.Fatalf("frontier = (%d,%s), want rolled back to (2,%s)", node.mp.Height(), node.mp.Hash(), m2.Hash)
		}
		if got := node.mp.TimestampIndex().Identifier(); got != m2.Identifier() {
			t.Fatalf("TimestampIndex identifier = %+v, want %+v", got, m2.Identifier())
		}
		if got := node.mp.DelegationIndex().Identifier(); got != m2.Identifier() {
			t.Fatalf("DelegationIndex identifier = %+v, want %+v", got, m2.Identifier())
		}
		if got := node.mp.SporkIndex().Identifier(); got != m2.Identifier() {
			t.Fatalf("SporkIndex identifier = %+v, want %+v", got, m2.Identifier())
		}
		if node.cc.Height() != 2 || node.cc.Hash() != m2.Hash {
			t.Fatalf("ChainCache frontier = (%d,%s), want (2,%s)", node.cc.Height(), node.cc.Hash(), m2.Hash)
		}
		listener.mu.Lock()
		leaked := append([]uint64(nil), listener.inserted...)
		listener.mu.Unlock()
		if len(leaked) != 0 {
			t.Fatalf("InsertMomentum fired for the rejected flush: %v", leaked)
		}

		// The rolled-back pool imports the same chunk cleanly.
		res, err = pipe.ImportBatch(context.Background(), chunk, pipeline.ImportOptions{NowUnix: nowUnix})
		if err != nil {
			t.Fatalf("re-import after rollback: %v", err)
		}
		if res.Imported != 2 || node.mp.Height() != 4 || node.mp.Hash() != m4.Hash {
			t.Fatalf("re-import: Imported=%d frontier=(%d,%s), want 2 and (4,%s)", res.Imported, node.mp.Height(), node.mp.Hash(), m4.Hash)
		}
		if got := node.mp.TimestampIndex().Identifier(); got != m4.Identifier() {
			t.Fatalf("TimestampIndex identifier after re-import = %+v, want %+v", got, m4.Identifier())
		}
	})

	t.Run("rollback-fails", func(t *testing.T) {
		node := newTestNode(t, nil)
		defer node.close()
		_, m3, m4 := sporkBoundaryChain(t, node)

		// A closed ChainCache fails AddCoalescedBatch after bc.Commit() and then
		// fails the ChainCache resync inside the batch rollback.
		if err := node.cc.Close(); err != nil {
			t.Fatalf("ChainCache.Close: %v", err)
		}

		pipe := newFlushFailurePipeline(t, node)
		chunk := []*nom.DetailedMomentum{{Momentum: m3}, {Momentum: m4}}
		res, err := pipe.ImportBatch(context.Background(), chunk, pipeline.ImportOptions{
			NowUnix: uint64(node.clock.Now().Unix()),
		})
		if err == nil {
			t.Fatalf("ImportBatch succeeded with a closed ChainCache")
		}
		if !errors.Is(err, chain.ErrCanonicalStateUncertain) {
			t.Fatalf("err = %v: ErrCanonicalStateUncertain from the failed rollback was lost", err)
		}
		if !errors.Is(err, storage.ErrClosed) {
			t.Fatalf("err = %v, want storage.ErrClosed cause", err)
		}
		if res.Imported != 0 {
			t.Fatalf("Imported = %d, want 0", res.Imported)
		}
	})
}
