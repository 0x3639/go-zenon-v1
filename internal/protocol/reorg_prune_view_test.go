package protocol_test

import (
	"context"
	"crypto/ed25519"
	"errors"
	"fmt"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
	"github.com/0x3639/go-zenon-v1/internal/protocol/pipeline"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/supervisor"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
)

// LUP-200 (#63): ReorgManager.ApplyBatch builds the post-reorg
// AcknowledgementRequirement under L1 but runs AccountPool pruning after L1 is
// released. The requirement reads its pinned frontier view on every Check, so
// that view must stay retained until pruning has finished. Before the fix the
// view was released before pruning started: an import committing in that
// window retired and closed it, every Check returned storage.ErrClosed, and
// FilterUncommittedChain evicted valid pending blocks and all their
// descendants.

// withGenesisDynamicPlasma records DynamicPlasmaSpork in the genesis patch
// with EnforcementHeight 0, so it is active at every frontier height >= 2 and
// account-pool recency enforcement (Issue #227) is on after the reorg.
func withGenesisDynamicPlasma(t *testing.T) func(*storage.Patch) {
	t.Helper()
	raw, err := chain.SporkRecord{
		ID:                types.DynamicPlasmaSpork,
		Name:              "DynamicPlasma",
		Description:       "LUP-200 regression",
		Activated:         true,
		EnforcementHeight: 0,
	}.EncodeABI()
	if err != nil {
		t.Fatalf("encode DynamicPlasmaSpork record: %v", err)
	}
	key := chain.NomSporkKey(types.DynamicPlasmaSpork)
	return func(p *storage.Patch) { p.Put(key[:], raw) }
}

// emptyDPMomentumHeader returns an unsigned empty momentum extending parent.
// With DynamicPlasmaSpork enforced from height 0 it is active at any parent
// above genesis, so children of such parents are V2 momentums carrying the
// next resource prices for zero used plasma.
func emptyDPMomentumHeader(env *protoTestEnv, parent *nom.Momentum, tsStep uint64) *nom.Momentum {
	m := &nom.Momentum{
		Version:         env.params.Config().MomentumVersionV1,
		ChainIdentifier: env.params.ChainIdentifier(),
		PreviousHash:    parent.Hash,
		Height:          parent.Height + 1,
		TimestampUnix:   parent.TimestampUnix + tsStep,
		PublicKey:       append([]byte(nil), env.producer.pub...),
	}
	if parent.Height > 1 {
		vars := pow.DefaultPlasmaVariables()
		pF, pW := pow.ActivePrices(parent.Version, parent.NextFusionPrice, parent.NextWorkPrice)
		m.Version = env.params.Config().MomentumVersionV2
		m.NextFusionPrice = pow.NextResourcePrice(pF, 0, vars.FusedPlasmaTarget, vars)
		m.NextWorkPrice = pow.NextResourcePrice(pW, 0, vars.PowPlasmaTarget, vars)
	}
	return m
}

// buildDPMomentumOnFrontier executes and signs the next empty momentum on top
// of env's current frontier. The caller must hold L1 when it will commit the
// result.
func buildDPMomentumOnFrontier(env *protoTestEnv, tsStep uint64) (*chain.MomentumTransaction, error) {
	ms, rel := env.mp.GetFrontierMomentumStore()
	if ms == nil {
		return nil, chain.ErrMomentumPoolClosed
	}
	defer rel()
	prev, err := ms.Frontier()
	if err != nil {
		return nil, err
	}
	cand := emptyDPMomentumHeader(env, prev, tsStep)
	tx, err := env.mvm.ApplyMomentum(ms, &nom.DetailedMomentum{Momentum: cand}, supervisor.ApplyMomentumOptions{
		NowUnix:          uint64(env.clock.Now().Unix()),
		BuildChangesHash: true,
		StoreLoader:      env.mp.GetMomentumStoreAt,
	})
	if err != nil {
		return nil, fmt.Errorf("apply momentum %d: %w", cand.Height, err)
	}
	m := tx.Detailed.Momentum
	m.Hash = m.ComputeHash()
	m.Signature = ed25519.Sign(env.producer.priv, m.Hash[:])
	return tx, nil
}

// importNextDPMomentum mirrors a fetcher/downloader import: build and commit
// the next momentum under L1, then fire listeners after releasing it.
func importNextDPMomentum(env *protoTestEnv, tsStep uint64) (*nom.Momentum, error) {
	env.mp.AcquireInsert()
	tx, err := buildDPMomentumOnFrontier(env, tsStep)
	if err != nil {
		env.mp.ReleaseInsert()
		return nil, err
	}
	ev, err := env.mp.AddMomentumTransactionDeferred(tx)
	env.mp.ReleaseInsert()
	if err != nil {
		return nil, fmt.Errorf("commit momentum %d: %w", tx.Detailed.Momentum.Height, err)
	}
	ev.Notify()
	return tx.Detailed.Momentum.Copy(), nil
}

// buildDPForkChain builds count valid empty momentums on top of forkParent.
func buildDPForkChain(env *protoTestEnv, forkParent *nom.Momentum, count int, tsStep uint64) []*nom.DetailedMomentum {
	emptyChangesHash := storage.NewPatch().PatchHash()
	out := make([]*nom.DetailedMomentum, 0, count)
	parent := forkParent
	for i := 0; i < count; i++ {
		m := emptyDPMomentumHeader(env, parent, tsStep)
		m.ChangesHash = emptyChangesHash
		m.Hash = m.ComputeHash()
		m.Signature = ed25519.Sign(env.producer.priv, m.Hash[:])
		out = append(out, &nom.DetailedMomentum{Momentum: m})
		parent = m
	}
	return out
}

// poolDPUserSend verifies a user send from k acknowledging ma against the
// current frontier and admits it to the AccountPool through the regular
// (non-forced) Dynamic Plasma admission path.
func poolDPUserSend(t *testing.T, env *protoTestEnv, k pKey, to types.Address, ma types.HashHeight) *nom.AccountBlock {
	t.Helper()
	as, releaseAS := env.ap.GetFrontierAccountStore(k.addr)
	prevHH, err := as.Identifier()
	releaseAS()
	if err != nil {
		t.Fatalf("account frontier %s: %v", k.addr, err)
	}

	ms, rel := env.mp.GetFrontierMomentumStore()
	defer rel()
	frontier, err := ms.Frontier()
	if err != nil {
		t.Fatalf("frontier: %v", err)
	}
	isDP := frontier.Height > 1 && ms.IsSporkActive(types.DynamicPlasmaSpork)
	if !isDP {
		t.Fatalf("DynamicPlasmaSpork must be active at frontier %d", frontier.Height)
	}
	pF, pW := pow.ActivePrices(frontier.Version, frontier.NextFusionPrice, frontier.NextWorkPrice)

	blk := signPUserBlock(t, k, &nom.AccountBlock{
		Version:              env.params.Config().AccountBlockVersion,
		ChainIdentifier:      env.params.ChainIdentifier(),
		BlockType:            nom.BlockTypeUserSend,
		PreviousHash:         prevHH.Hash,
		Height:               prevHH.Height + 1,
		MomentumAcknowledged: ma,
		Address:              k.addr,
		ToAddress:            to,
		Amount:               common.FromUint64(1),
		TokenStandard:        types.ZnnTokenStandard,
		FusedPlasma:          pow.AccountBlockBasePlasma,
	})
	vctx := verifier.NewStoreContext(ms, env.mp, env.ap, env.params)
	tx, err := env.sup.ApplyBlock(vctx, blk, supervisor.ApplyOptions{
		StrictPoW:     true,
		External:      true,
		MomentumStore: ms,
		StoreLoader:   env.mp.GetMomentumStoreAt,
	})
	if err != nil {
		t.Fatalf("ApplyBlock %s@%d: %v", k.addr, blk.Height, err)
	}
	if err := env.ap.AddAccountBlockTransaction(tx, isDP, pF, pW); err != nil {
		t.Fatalf("AddAccountBlockTransaction %s@%d: %v", k.addr, blk.Height, err)
	}
	return tx.Block
}

// commitOnSideTipListener commits one more momentum, as a concurrent importer
// would, as soon as the reorg announces the side-chain tip. ApplyBatch fires
// InsertMomentum after releasing L1 and before pruning the AccountPool, so the
// commit lands exactly in the window where the post-reorg frontier view is
// retired while the prune requirement still has to read it.
type commitOnSideTipListener struct {
	env     *protoTestEnv
	tipHash types.Hash

	once      sync.Once
	committed *nom.Momentum
	err       error
}

func (l *commitOnSideTipListener) InsertMomentum(m *nom.Momentum) {
	if m == nil || m.Hash != l.tipHash {
		return
	}
	l.once.Do(func() {
		// A separate goroutine models the concurrent importer. Waiting for it
		// guarantees the commit finishes before ApplyBatch starts pruning.
		type result struct {
			m   *nom.Momentum
			err error
		}
		done := make(chan result, 1)
		go func() {
			m, err := importNextDPMomentum(l.env, 7)
			done <- result{m: m, err: err}
		}()
		select {
		case r := <-done:
			l.committed, l.err = r.m, r.err
		case <-time.After(30 * time.Second):
			l.err = errors.New("concurrent import did not finish: L1 still held during reorg notification?")
		}
	})
}

func (*commitOnSideTipListener) DeleteMomentum(*nom.Momentum) {}

// deletionRecorder records AccountPool deletion events per address.
type deletionRecorder struct {
	mu      sync.Mutex
	deleted map[types.Address][]types.Hash
}

func (r *deletionRecorder) InsertAccountBlock(types.Address, *nom.AccountBlock) {}

func (r *deletionRecorder) DeleteAccountBlock(addr types.Address, b *nom.AccountBlock) {
	r.mu.Lock()
	defer r.mu.Unlock()
	if r.deleted == nil {
		r.deleted = make(map[types.Address][]types.Hash)
	}
	r.deleted[addr] = append(r.deleted[addr], b.Hash)
}

func (r *deletionRecorder) count(addr types.Address) int {
	r.mu.Lock()
	defer r.mu.Unlock()
	return len(r.deleted[addr])
}

// reorgPruneFixture is a DP-active chain 1..6 with pending AccountPool blocks
// and a winning side chain 5', 6', 7' forking at height 4.
type reorgPruneFixture struct {
	env        *protoTestEnv
	rm         *protocol.ReorgManager
	forkParent *nom.Momentum // height 4: canonical before and after the reorg
	orphaned   *nom.Momentum // height 5: rolled back by the reorg
	side       []*nom.DetailedMomentum
	sideTip    *nom.Momentum

	alice, bob, carol pKey
	// aliceChain is a valid 3-block pending chain acknowledging forkParent,
	// which is canonical on the side chain but is not its frontier, so every
	// Check must read the pinned view (IsCanonical + historical spork state).
	aliceChain []*nom.AccountBlock
}

func newReorgPruneFixture(t *testing.T, usePipeline bool, nomEngine storage.KVEngine) *reorgPruneFixture {
	t.Helper()
	f := &reorgPruneFixture{
		alice: makePKey(70), // valid pending chain that must survive the prune
		bob:   makePKey(71), // recipient
		carol: makePKey(72), // acknowledges an orphaned momentum: genuinely stale
	}
	env := newProtoTestEnvWith(t, []pKey{f.alice, f.bob, f.carol}, protoTestEnvOptions{
		nomEngine:    nomEngine,
		extraGenesis: withGenesisDynamicPlasma(t),
	})
	t.Cleanup(env.close)
	f.env = env

	// Canonical chain 1..6 (moms[i] is height i+1).
	moms := []*nom.Momentum{env.genesis}
	for i := 0; i < 5; i++ {
		tx, err := buildDPMomentumOnFrontier(env, 10)
		if err != nil {
			t.Fatalf("build canonical momentum: %v", err)
		}
		if err := env.mp.AddMomentumTransaction(tx); err != nil {
			t.Fatalf("commit canonical momentum %d: %v", tx.Detailed.Momentum.Height, err)
		}
		moms = append(moms, tx.Detailed.Momentum.Copy())
	}
	if env.mp.Height() != 6 {
		t.Fatalf("canonical height = %d, want 6", env.mp.Height())
	}
	f.forkParent = moms[3]
	f.orphaned = moms[4]

	for i := 0; i < 3; i++ {
		f.aliceChain = append(f.aliceChain, poolDPUserSend(t, env, f.alice, f.bob.addr, f.forkParent.Identifier()))
	}
	// Control: stale once the reorg orphans its acknowledged momentum.
	poolDPUserSend(t, env, f.carol, f.bob.addr, f.orphaned.Identifier())

	var pipe *pipeline.Pipeline
	if usePipeline {
		var err error
		pipe, err = pipeline.New(pipeline.Config{
			MomentumPool: env.mp,
			NomStore:     env.nomStore,
			HotCache:     env.hotCache,
			MomentumVM:   env.mvm,
			Params:       env.params,
			Clock:        env.clock,
		})
		if err != nil {
			t.Fatalf("pipeline.New: %v", err)
		}
	}
	rm, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: env.mp,
		NomStore:     env.nomStore,
		AccountPool:  env.ap,
		MomentumVM:   env.mvm,
		Pipeline:     pipe,
		Params:       env.params,
		Clock:        env.clock,
	})
	if err != nil {
		t.Fatalf("NewReorgManager: %v", err)
	}
	f.rm = rm

	// Rollback depth 2, tail height 7 > 6.
	f.side = buildDPForkChain(env, f.forkParent, 3, 13)
	f.sideTip = f.side[len(f.side)-1].Momentum
	return f
}

func TestReorgPruneRetainsFrontierViewAcrossConcurrentCommit(t *testing.T) {
	for _, tc := range []struct {
		name        string
		usePipeline bool
	}{
		{name: "direct", usePipeline: false},
		{name: "pipeline", usePipeline: true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			f := newReorgPruneFixture(t, tc.usePipeline, nil)
			env := f.env

			advance := &commitOnSideTipListener{env: env, tipHash: f.sideTip.Hash}
			env.mp.RegisterListener(advance)
			deletions := &deletionRecorder{}
			env.ap.RegisterListener(deletions)

			outcome, err := f.rm.ApplyBatch(context.Background(), makeNodeID(200), f.side)
			if err != nil {
				t.Fatalf("ApplyBatch side chain: %v", err)
			}
			if !outcome.Reorged || outcome.RolledBack != 2 || outcome.NewHash != f.sideTip.Hash {
				t.Fatalf("unexpected reorg outcome: %+v", outcome)
			}

			// The concurrent import must have advanced the frontier past the
			// side-chain tip, retiring the view the prune requirement was built from.
			if advance.err != nil {
				t.Fatalf("concurrent import: %v", advance.err)
			}
			if advance.committed == nil || advance.committed.PreviousHash != f.sideTip.Hash {
				t.Fatalf("concurrent import did not extend the side-chain tip")
			}
			if env.mp.Height() != f.sideTip.Height+1 || env.mp.Hash() != advance.committed.Hash {
				t.Fatalf("frontier = (%d, %s), want concurrent import (%d, %s)",
					env.mp.Height(), env.mp.Hash(), f.sideTip.Height+1, advance.committed.Hash)
			}

			// Alice's valid chain and every descendant must survive the reorg prune.
			got := env.ap.GetUncommittedAccountBlocksByAddress(f.alice.addr)
			if len(got) != len(f.aliceChain) {
				t.Fatalf("alice pending blocks = %d, want %d (deletion events: %d): valid blocks were evicted by the reorg prune",
					len(got), len(f.aliceChain), deletions.count(f.alice.addr))
			}
			for i := range f.aliceChain {
				if got[i].Hash != f.aliceChain[i].Hash {
					t.Fatalf("alice pending block %d = %s, want %s", i, got[i].Hash, f.aliceChain[i].Hash)
				}
			}
			if n := deletions.count(f.alice.addr); n != 0 {
				t.Fatalf("alice received %d deletion events, want 0", n)
			}

			// Those blocks are valid at the new frontier, and recency enforcement
			// is active there, so the prune was not a no-op.
			ms, rel := env.mp.GetFrontierMomentumStore()
			defer rel()
			req, err := chain.NewAcknowledgementRequirement(ms)
			if err != nil {
				t.Fatalf("NewAcknowledgementRequirement: %v", err)
			}
			if !req.Active() {
				t.Fatalf("acknowledgement recency must be active at the post-reorg frontier")
			}
			for _, b := range got {
				if err := req.Check(b); err != nil {
					t.Fatalf("alice block %d fails recency at the new frontier: %v", b.Height, err)
				}
			}

			// Control: the block acknowledging an orphaned momentum is still evicted.
			if env.ap.HasUncommittedBlocks(f.carol.addr) {
				t.Fatalf("carol's block acknowledging orphaned momentum %d must be evicted", f.orphaned.Height)
			}
			if n := deletions.count(f.carol.addr); n != 1 {
				t.Fatalf("carol deletion events = %d, want 1", n)
			}
		})
	}
}

// snapshotCountingEngine counts open nom-store snapshots, so a FrontierView
// that is never released shows up as a snapshot that stays open after the view
// is retired.
type snapshotCountingEngine struct {
	*storage.MemEngine
	open atomic.Int64
}

func (e *snapshotCountingEngine) NewSnapshot() storage.KVSnapshot {
	e.open.Add(1)
	return &countedSnapshot{KVSnapshot: e.MemEngine.NewSnapshot(), engine: e}
}

type countedSnapshot struct {
	storage.KVSnapshot
	engine *snapshotCountingEngine
	closed atomic.Bool
}

func (s *countedSnapshot) Close() error {
	if s.closed.CompareAndSwap(false, true) {
		s.engine.open.Add(-1)
	}
	return s.KVSnapshot.Close()
}

// waitForOpenSnapshots polls until e has exactly want open snapshots or the
// timeout expires, and returns the last count. Superseded views are closed
// asynchronously (two-phase reclamation, then the store's idle closer), so
// counts only settle once the store has been quiet briefly.
func waitForOpenSnapshots(e *snapshotCountingEngine, want int64, timeout time.Duration) int64 {
	deadline := time.Now().Add(timeout)
	for {
		got := e.open.Load()
		if got == want || time.Now().After(deadline) {
			return got
		}
		time.Sleep(10 * time.Millisecond)
	}
}

type panicOnInsertListener struct {
	hash  types.Hash
	value any
}

func (l *panicOnInsertListener) InsertMomentum(m *nom.Momentum) {
	if m != nil && m.Hash == l.hash {
		panic(l.value)
	}
}

func (*panicOnInsertListener) DeleteMomentum(*nom.Momentum) {}

// TestReorgPruneReleasesFrontierViewWhenListenerPanics pins the other half of
// LUP-200: the post-reorg frontier view handed from L1 to the deferred prune
// must be released even when a listener callback panics before the prune runs.
func TestReorgPruneReleasesFrontierViewWhenListenerPanics(t *testing.T) {
	eng := &snapshotCountingEngine{MemEngine: storage.NewMemEngine()}
	f := newReorgPruneFixture(t, false, eng)
	env := f.env

	// At rest only the current frontier view holds a snapshot.
	if got := waitForOpenSnapshots(eng, 1, 5*time.Second); got != 1 {
		t.Fatalf("setup: open nom snapshots = %d, want 1", got)
	}

	sentinel := errors.New("listener panic (LUP-200 regression)")
	bad := &panicOnInsertListener{hash: f.sideTip.Hash, value: sentinel}
	env.mp.RegisterListener(bad)

	var recovered any
	func() {
		defer func() { recovered = recover() }()
		_, _ = f.rm.ApplyBatch(context.Background(), makeNodeID(201), f.side)
	}()
	if recovered != sentinel {
		t.Fatalf("ApplyBatch recovered %v, want listener panic %v", recovered, sentinel)
	}
	env.mp.UnregisterListener(bad)
	if env.mp.Hash() != f.sideTip.Hash {
		t.Fatalf("frontier = %s, want side-chain tip %s", env.mp.Hash(), f.sideTip.Hash)
	}

	// Supersede the post-reorg view and let the store reclaim it. If ApplyBatch
	// still held a reference to it, its snapshot would stay open.
	for i := 0; i < 2; i++ {
		if _, err := importNextDPMomentum(env, 7); err != nil {
			t.Fatalf("import %d after panic: %v", i, err)
		}
	}
	if got := waitForOpenSnapshots(eng, 1, 5*time.Second); got != 1 {
		t.Fatalf("open nom snapshots = %d, want 1 (the current frontier view): the reorg prune view leaked on the panic path", got)
	}
}
