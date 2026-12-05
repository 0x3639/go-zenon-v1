package chain

import (
	"bytes"
	"errors"
	"io"
	"sync/atomic"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// heightByHashFaultEngine wraps a KVEngine so that every snapshot it hands out
// fails reads of one momentum's PrefixHeightByHash entry while armed. Unlike
// heightByHashFaultReader it sits underneath the VersionedStore, so the fault
// reaches the frontier store MomentumPool pins for its own per-commit prune.
type heightByHashFaultEngine struct {
	storage.KVEngine
	hash    types.Hash
	failErr error
	armed   atomic.Bool
	fired   atomic.Int32
}

func (e *heightByHashFaultEngine) NewSnapshot() storage.KVSnapshot {
	return &heightByHashFaultSnapshot{KVSnapshot: e.KVEngine.NewSnapshot(), eng: e}
}

type heightByHashFaultSnapshot struct {
	storage.KVSnapshot
	eng *heightByHashFaultEngine
}

func (s *heightByHashFaultSnapshot) Get(key []byte) ([]byte, io.Closer, error) {
	if s.eng.armed.Load() && len(key) == 2+types.HashSize &&
		key[0] == storage.PrefixFrontier && key[1] == PrefixHeightByHash &&
		bytes.Equal(key[2:], s.eng.hash[:]) {
		s.eng.fired.Add(1)
		return nil, nil, s.eng.failErr
	}
	return s.KVSnapshot.Get(key)
}

// pruneRearmFixture is a MomentumPool with an attached AccountPool over a
// fault-injecting engine. DynamicPlasmaSpork lands at h=2 (EnforcementHeight
// 5) and EmbeddedRefundSpork lands at h=10 with EnforcementHeight 12, so the
// commit of momentum 12 raises MinAcknowledgedHeight from 5 to 12 and is the
// only commit whose enforced spork set changes after h=5.
type pruneRearmFixture struct {
	t        *testing.T
	eng      *heightByHashFaultEngine
	mp       *MomentumPool
	ap       *AccountPool
	rec      *deletionCountingListener
	moms     []*nom.Momentum
	alice    types.Address
	bob      types.Address
	carol    types.Address
	prevHash types.Hash
}

const (
	pruneRearmStartH       = 11 // frontier the fixture is built to
	pruneRearmEnforcementH = 12 // EmbeddedRefundSpork enforcement height
	pruneRearmFaultedH     = 9  // momentum whose height-by-hash read is faulted
)

func newPruneRearmFixture(t *testing.T) *pruneRearmFixture {
	t.Helper()
	eng := &heightByHashFaultEngine{
		KVEngine: storage.NewMemEngine(),
		failErr:  errors.New("injected pebble I/O error"),
	}
	t.Cleanup(func() { _ = eng.Close() })
	vs, err := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	t.Cleanup(func() { _ = vs.Close() })

	ap := NewAccountPool(vs)
	rec := &deletionCountingListener{}
	ap.RegisterListener(rec)
	mp, err := NewMomentumPool(MomentumPoolConfig{NomStore: vs, AccountPool: ap})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	t.Cleanup(func() { _ = mp.Close() })

	f := &pruneRearmFixture{
		t:     t,
		eng:   eng,
		mp:    mp,
		ap:    ap,
		rec:   rec,
		alice: testUserAddr(0x41),
		bob:   testUserAddr(0x42),
		carol: testUserAddr(0x43),
	}
	for h := uint64(1); h <= pruneRearmStartH; h++ {
		f.commit(h)
	}
	eng.hash = f.moms[pruneRearmFaultedH-1].Hash
	return f
}

// commit appends momentum h (an empty momentum apart from the fixture's two
// spork records) through MomentumPool, running its per-commit prune.
func (f *pruneRearmFixture) commit(h uint64) {
	f.t.Helper()
	p := storage.NewPatch()
	switch h {
	case 2:
		raw, _ := SporkRecord{ID: types.DynamicPlasmaSpork, Name: "dp", Activated: true, EnforcementHeight: 5}.EncodeABI()
		k := NomSporkKey(types.DynamicPlasmaSpork)
		p.Put(k[:], raw)
	case 10:
		raw, _ := SporkRecord{ID: types.EmbeddedRefundSpork, Name: "refund", Activated: true, EnforcementHeight: pruneRearmEnforcementH}.EncodeABI()
		k := NomSporkKey(types.EmbeddedRefundSpork)
		p.Put(k[:], raw)
	}
	m := makeMomentum(h, 1000+h*10, f.prevHash, p.PatchHash())
	if err := f.mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m},
		Changes:  p,
	}); err != nil {
		f.t.Fatalf("AddMomentumTransaction(%d): %v", h, err)
	}
	f.moms = append(f.moms, m)
	f.prevHash = m.Hash
}

// send is a user send from addr at account height h acknowledging momentum mh.
func (f *pruneRearmFixture) send(addr types.Address, h uint64, prev types.Hash, mh uint64, salt uint64) *nom.AccountBlock {
	return makePricedSendBlock(addr, f.bob, h, prev, f.moms[mh-1].Identifier(), 21_000, 0, 21_000, 21_000, salt)
}

func (f *pruneRearmFixture) admit(b *nom.AccountBlock) {
	f.t.Helper()
	if err := f.ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: b}, true, 1000, 1000); err != nil {
		f.t.Fatalf("admit %s@%d: %v", b.Address, b.Height, err)
	}
}

func (f *pruneRearmFixture) forceAdd(b *nom.AccountBlock) {
	f.t.Helper()
	if err := f.ap.ForceAddAccountBlockTransaction(&AccountBlockTransaction{Block: b}); err != nil {
		f.t.Fatalf("force-add %s@%d: %v", b.Address, b.Height, err)
	}
}

// frontierRequirement builds a requirement over MomentumPool's own frontier
// store, so its reads go through the fault-injecting engine.
func (f *pruneRearmFixture) frontierRequirement(wantMinAck uint64) *AcknowledgementRequirement {
	f.t.Helper()
	ms, release := f.mp.GetFrontierMomentumStore()
	if ms == nil {
		f.t.Fatalf("GetFrontierMomentumStore returned nil")
	}
	f.t.Cleanup(release)
	req, err := NewAcknowledgementRequirement(ms)
	if err != nil {
		f.t.Fatalf("NewAcknowledgementRequirement: %v", err)
	}
	if !req.Active() || req.MinAcknowledgedHeight() != wantMinAck {
		f.t.Fatalf("requirement active=%v minAck=%d, want (true, %d)", req.Active(), req.MinAcknowledgedHeight(), wantMinAck)
	}
	return req
}

// TestMomentumPoolReprunesAfterIndeterminateRecencyKeep pins the LUP-200
// follow-up: when the per-commit recency prune keeps a block only because its
// check hit a transient read error, the next momentum commit must prune again.
// MomentumPool consumes accountPoolNeedsPrune and forceAddDirty before the
// pass, so without a re-arm a block that became stale at that very commit
// would stay pooled until an unrelated rollback or spork change.
func TestMomentumPoolReprunesAfterIndeterminateRecencyKeep(t *testing.T) {
	f := newPruneRearmFixture(t)

	// a1 acknowledges momentum 9: valid at frontier 11 (MinAcknowledgedHeight
	// 5), definitively stale from frontier 12 on (MinAcknowledgedHeight 12).
	// The regular admission path leaves both prune triggers clear.
	a1 := f.send(f.alice, 1, types.ZeroHash, pruneRearmFaultedH, 1)
	f.admit(a1)
	if f.ap.forceAddDirty.Load() || f.mp.accountPoolNeedsPrune.Load() {
		t.Fatalf("prune triggers before the spork boundary: forceAddDirty=%v accountPoolNeedsPrune=%v, want both false",
			f.ap.forceAddDirty.Load(), f.mp.accountPoolNeedsPrune.Load())
	}

	// Momentum 12 changes the enforced spork set, so its commit prunes. The
	// read that would prove a1's acknowledgement canonical fails: a1 is kept.
	f.eng.armed.Store(true)
	f.commit(pruneRearmEnforcementH)
	if f.eng.fired.Load() == 0 {
		t.Fatalf("commit 12 never read the faulted key: its prune did not evaluate a1")
	}
	assertPending(t, f.ap, f.alice, a1)
	if got := f.rec.get(f.alice); len(got) != 0 {
		t.Fatalf("alice deletion events after the faulted prune = %d, want 0", len(got))
	}
	if !f.ap.forceAddDirty.Load() {
		t.Fatalf("forceAddDirty = false after a block was kept on an indeterminate error, want re-armed")
	}

	// Momentum 13 changes nothing about sporks: only the re-arm makes it
	// prune. The fault persists, so a1 is kept again and the pool stays armed.
	firedBefore := f.eng.fired.Load()
	f.commit(13)
	if f.eng.fired.Load() == firedBefore {
		t.Fatalf("commit 13 did not re-evaluate a1: the prune was not re-armed")
	}
	assertPending(t, f.ap, f.alice, a1)
	if !f.ap.forceAddDirty.Load() {
		t.Fatalf("forceAddDirty = false while a1 is still unjudged, want re-armed")
	}

	// c1 acknowledges the frontier, so the re-armed pass must keep it.
	c1 := f.send(f.carol, 1, types.ZeroHash, 13, 2)
	f.admit(c1)

	// Reads recover. Momentum 14 again carries no spork change, yet its prune
	// now judges a1 (ErrABMAStale) and evicts it, leaving c1 alone.
	f.eng.armed.Store(false)
	req := f.frontierRequirement(pruneRearmEnforcementH)
	if err := req.Check(a1); !errors.Is(err, ErrABMAStale) {
		t.Fatalf("Check(a1) at frontier 13 with readable storage = %v, want ErrABMAStale", err)
	}
	f.commit(14)
	assertPending(t, f.ap, f.alice)
	assertPending(t, f.ap, f.carol, c1)
	if got := f.rec.get(f.alice); len(got) != 1 || got[0] != a1.Hash {
		t.Fatalf("alice deletion events = %v, want [a1]", got)
	}
	if got := f.rec.get(f.carol); len(got) != 0 {
		t.Fatalf("carol deletion events = %d, want 0", len(got))
	}
	// Every remaining block has a verdict: the pool must stop re-arming.
	if f.ap.forceAddDirty.Load() || f.mp.accountPoolNeedsPrune.Load() {
		t.Fatalf("prune triggers after every block was judged: forceAddDirty=%v accountPoolNeedsPrune=%v, want both false",
			f.ap.forceAddDirty.Load(), f.mp.accountPoolNeedsPrune.Load())
	}
	f.commit(15)
	assertPending(t, f.ap, f.carol, c1)
	if f.ap.forceAddDirty.Load() {
		t.Fatalf("forceAddDirty = true after a commit with nothing left to judge")
	}
}

// TestAccountPoolPruneRearmsOnlyOnIndeterminateKeep covers the re-arm at the
// AccountPool boundary, through PruneStaleUncommittedDeferred as ReorgManager
// calls it: forceAddDirty is set exactly when a block survives the pass
// without a verdict. Definite outcomes, kept or evicted, must leave it clear,
// or every commit would rescan the pool.
func TestAccountPoolPruneRearmsOnlyOnIndeterminateKeep(t *testing.T) {
	for _, tc := range []struct {
		name string
		// build populates the pool at frontier 13 and returns the blocks
		// expected to survive per account.
		build       func(f *pruneRearmFixture) (wantAlice, wantCarol []*nom.AccountBlock)
		fault       bool
		wantEvicted int
		wantRearm   bool
		// wantFaultHit is whether the pass must have attempted the faulted
		// read, i.e. whether it evaluated the block that depends on it.
		wantFaultHit bool
	}{
		{
			// Alice's only block needs the faulted read: kept, verdict owed.
			name: "indeterminate-keep-rearms",
			build: func(f *pruneRearmFixture) ([]*nom.AccountBlock, []*nom.AccountBlock) {
				a1 := f.send(f.alice, 1, types.ZeroHash, pruneRearmFaultedH, 1)
				f.forceAdd(a1)
				return []*nom.AccountBlock{a1}, nil
			},
			fault:        true,
			wantRearm:    true,
			wantFaultHit: true,
		},
		{
			// The same pool with readable storage: a1 is definitively stale
			// and c1 definitively valid, so nothing is owed.
			name: "definite-verdicts-do-not-rearm",
			build: func(f *pruneRearmFixture) ([]*nom.AccountBlock, []*nom.AccountBlock) {
				a1 := f.send(f.alice, 1, types.ZeroHash, pruneRearmFaultedH, 1)
				c1 := f.send(f.carol, 1, types.ZeroHash, 13, 2)
				f.forceAdd(a1)
				f.forceAdd(c1)
				return nil, []*nom.AccountBlock{c1}
			},
			wantEvicted: 1,
			wantRearm:   false,
		},
		{
			// A pool the rule fully accepts never re-arms either.
			name: "all-valid-does-not-rearm",
			build: func(f *pruneRearmFixture) ([]*nom.AccountBlock, []*nom.AccountBlock) {
				a1 := f.send(f.alice, 1, types.ZeroHash, 12, 1)
				a2 := f.send(f.alice, 2, a1.Hash, 13, 2)
				f.forceAdd(a1)
				f.forceAdd(a2)
				return []*nom.AccountBlock{a1, a2}, nil
			},
			wantRearm: false,
		},
		{
			// An unjudged block below a definite rejection is kept while the
			// rejection and its descendant go: still one verdict owed.
			name: "indeterminate-below-rejection-rearms",
			build: func(f *pruneRearmFixture) ([]*nom.AccountBlock, []*nom.AccountBlock) {
				a1 := f.send(f.alice, 1, types.ZeroHash, pruneRearmFaultedH, 1)
				a2 := f.send(f.alice, 2, a1.Hash, 10, 2) // 10 < 12: ErrABMAStale
				a3 := f.send(f.alice, 3, a2.Hash, 13, 3)
				f.forceAdd(a1)
				f.forceAdd(a2)
				f.forceAdd(a3)
				return []*nom.AccountBlock{a1}, nil
			},
			fault:        true,
			wantEvicted:  2,
			wantRearm:    true,
			wantFaultHit: true,
		},
		{
			// A block that would hit the fault but sits above a definite
			// rejection is evicted as a descendant without being checked:
			// nothing unjudged remains in the pool.
			name: "indeterminate-above-rejection-does-not-rearm",
			build: func(f *pruneRearmFixture) ([]*nom.AccountBlock, []*nom.AccountBlock) {
				a1 := f.send(f.alice, 1, types.ZeroHash, 10, 1) // ErrABMAStale
				a2 := f.send(f.alice, 2, a1.Hash, pruneRearmFaultedH, 2)
				c1 := f.send(f.carol, 1, types.ZeroHash, 13, 3)
				f.forceAdd(a1)
				f.forceAdd(a2)
				f.forceAdd(c1)
				return nil, []*nom.AccountBlock{c1}
			},
			fault:       true,
			wantEvicted: 2,
			wantRearm:   false,
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			f := newPruneRearmFixture(t)
			f.commit(12)
			f.commit(13)
			wantAlice, wantCarol := tc.build(f)
			// Force-adds arm the flag themselves; start from a clean slate so
			// only the prune under test can set it.
			f.ap.consumeForceAddDirty()

			req := f.frontierRequirement(pruneRearmEnforcementH)
			f.eng.armed.Store(tc.fault)
			evicted, notify := f.ap.PruneStaleUncommittedDeferred(req)
			notify()
			if evicted != tc.wantEvicted {
				t.Fatalf("PruneStaleUncommittedDeferred evicted %d, want %d", evicted, tc.wantEvicted)
			}
			assertPending(t, f.ap, f.alice, wantAlice...)
			assertPending(t, f.ap, f.carol, wantCarol...)
			if got := f.ap.forceAddDirty.Load(); got != tc.wantRearm {
				t.Fatalf("forceAddDirty after prune = %v, want %v", got, tc.wantRearm)
			}
			if got := f.eng.fired.Load() > 0; got != tc.wantFaultHit {
				t.Fatalf("faulted read attempted = %v (%d times), want %v", got, f.eng.fired.Load(), tc.wantFaultHit)
			}
		})
	}
}
