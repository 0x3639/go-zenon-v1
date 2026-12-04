package chain

import (
	"errors"
	"fmt"
	"io"
	"sync"
	"sync/atomic"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// Regression tests for #76 (LUP-140): when a DelegationIndex, TimestampIndex,
// or ChainCache update fails after CommitCoalescedBatch has published the batch
// via bc.Commit(), the batch must be rolled back to the pre-batch frontier like
// the single-momentum path, and ErrCanonicalStateUncertain must be reported
// only when that rollback itself fails.

var errInjectedRollbackRead = errors.New("test: injected rollback patch read failure")

// rollbackReadFaultEngine fails every engine Get of a VersionedStore rollback
// patch key ([PrefixRollback] || be_u64(height)) while armed. Only
// VersionedStore.Pop/PopTo (and historical rollback-patch readers, which the
// commit path never uses) read those keys, so arming it during
// CommitCoalescedBatch makes exactly the post-commit rollback fail.
type rollbackReadFaultEngine struct {
	storage.KVEngine
	armed atomic.Bool
	hits  atomic.Int64
}

func (e *rollbackReadFaultEngine) Get(key []byte) ([]byte, io.Closer, error) {
	if e.armed.Load() && len(key) == 9 && key[0] == storage.PrefixRollback {
		e.hits.Add(1)
		return nil, nil, errInjectedRollbackRead
	}
	return e.KVEngine.Get(key)
}

type coalescedFault int

const (
	coalescedFaultNone coalescedFault = iota
	coalescedFaultDelegIndex
	coalescedFaultTimeIndex
	coalescedFaultChainCache
)

func (f coalescedFault) String() string {
	switch f {
	case coalescedFaultNone:
		return "none"
	case coalescedFaultDelegIndex:
		return "delegation-index"
	case coalescedFaultTimeIndex:
		return "timestamp-index"
	case coalescedFaultChainCache:
		return "chain-cache"
	}
	return fmt.Sprintf("fault(%d)", int(f))
}

// wantCause is the sentinel each injected index fault must surface.
func (f coalescedFault) wantCause() error {
	switch f {
	case coalescedFaultDelegIndex:
		return ErrInvalidPillarRecord
	case coalescedFaultTimeIndex:
		return ErrTimestampNotMonotonic
	case coalescedFaultChainCache:
		return cache.ErrInvalidNomValue
	}
	return nil
}

const (
	coalescedBatchLen   = 4
	coalescedFaultIndex = 2 // items 0..1 are fully applied to every index before the fault
)

var (
	crAlice   = testUserAddr(0x41)
	crBob     = testUserAddr(0x42)
	crBacker1 = testDelAddr(0x0b, 1)
	crBacker2 = testDelAddr(0x0b, 2)
	crBacker3 = testDelAddr(0x0b, 3)
	crPillars = []string{"Alpha", "Beta"}
)

type coalescedRollbackFixture struct {
	eng      *rollbackReadFaultEngine
	nomStore *storage.VersionedStore
	cc       *cache.ChainCache
	ap       *AccountPool
	mp       *MomentumPool
	listener *detailedEventProbeListener

	base            *nom.Momentum
	pending         *nom.AccountBlock
	baseDelegations []types.PillarDelegation
	baseChainPlasma common.Uint256
	baseFinalized   uint64
	baseInserted    int
}

func crPutChainPlasma(p *storage.Patch, addr types.Address, val []byte) {
	acctPref := AccountStorePrefix(addr)
	var key [1 + types.AddressSize + 1]byte
	copy(key[:21], acctPref[:])
	key[21] = KeyAccountChainPlasma
	p.Put(key[:], val)
}

func crChainPlasma32(v uint64) []byte {
	b32 := common.FromUint64(v).ToBytes32()
	return b32[:]
}

func crPillar(name string, prod types.Address) PillarInfoRecord {
	return PillarInfoRecord{
		Name:                  name,
		BlockProducingAddress: prod,
		StakeAddress:          testDelAddr(0x0c, uint32(len(name))),
		Amount:                common.FromUint64(15_000 * 100_000_000),
		RegistrationTime:      100,
		PillarType:            2,
	}
}

// newCoalescedRollbackFixture commits heights 1..2 (pillars, delegations, ZNN
// balances, ChainPlasma) through AddMomentumTransaction and seeds one
// uncommitted AccountPool block that batch item 0 confirms.
func newCoalescedRollbackFixture(t *testing.T) *coalescedRollbackFixture {
	t.Helper()
	mem := storage.NewMemEngine()
	t.Cleanup(func() { _ = mem.Close() })
	eng := &rollbackReadFaultEngine{KVEngine: mem}

	nomStore, err := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	cacheEng := storage.NewMemEngine()
	t.Cleanup(func() { _ = cacheEng.Close() })
	cc, err := cache.NewChainCache(cacheEng)
	if err != nil {
		t.Fatalf("NewChainCache: %v", err)
	}
	ap := NewAccountPool(nomStore)
	mp, err := NewMomentumPool(MomentumPoolConfig{
		NomStore:    nomStore,
		ChainCache:  cc,
		AccountPool: ap,
	})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	t.Cleanup(func() { _ = mp.Close() })

	listener := &detailedEventProbeListener{}
	mp.RegisterListener(listener)

	p1 := storage.NewPatch()
	testPutPillar(t, p1, crPillar("Alpha", testDelAddr(0x0a, 1)))
	testPutPillar(t, p1, crPillar("Beta", testDelAddr(0x0a, 2)))
	testPutZnn(p1, types.PillarContract, common.FromUint64(30_000*100_000_000))
	testPutZnn(p1, crBacker1, common.FromUint64(1_000))
	testPutZnn(p1, crBacker2, common.FromUint64(2_000))
	testPutDelegation(t, p1, crBacker1, "Alpha")
	crPutChainPlasma(p1, crAlice, crChainPlasma32(10_000))
	m1 := makeMomentum(1, 1000, types.ZeroHash, types.ZeroHash)
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m1},
		Changes:  p1,
	}); err != nil {
		t.Fatalf("AddMomentumTransaction(1): %v", err)
	}

	p2 := storage.NewPatch()
	testPutDelegation(t, p2, crBacker2, "Beta")
	testPutZnn(p2, crBacker1, common.FromUint64(1_500))
	crPutChainPlasma(p2, crAlice, crChainPlasma32(20_000))
	m2 := makeMomentum(2, 1010, m1.Hash, types.ZeroHash)
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m2},
		Changes:  p2,
	}); err != nil {
		t.Fatalf("AddMomentumTransaction(2): %v", err)
	}

	pending := makePricedSendBlock(crAlice, crBob, 1, types.ZeroHash, m1.Identifier(), 21_000, 0, 21_000, 21_000, 7)
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: pending}, true, 1000, 1000); err != nil {
		t.Fatalf("AddAccountBlockTransaction: %v", err)
	}
	if !ap.HasUncommittedBlocks(crAlice) {
		t.Fatalf("seeded AccountPool block is not uncommitted")
	}

	fx := &coalescedRollbackFixture{
		eng:      eng,
		nomStore: nomStore,
		cc:       cc,
		ap:       ap,
		mp:       mp,
		listener: listener,
		base:     m2,
		pending:  pending,
	}
	dels, ok := mp.DelegationIndex().DelegationsForFrontier(m2.Identifier())
	if !ok || len(dels) != len(crPillars) {
		t.Fatalf("base DelegationsForFrontier = (%+v, %v)", dels, ok)
	}
	fx.baseDelegations = dels
	fx.baseChainPlasma, err = cc.GetChainPlasma(crAlice, m2.Height)
	if err != nil || fx.baseChainPlasma != common.FromUint64(20_000) {
		t.Fatalf("base ChainPlasma = (%s, %v), want 20000", fx.baseChainPlasma.String(), err)
	}
	fx.baseFinalized = mp.FinalizedHeight()
	listener.mu.Lock()
	fx.baseInserted = len(listener.inserted)
	listener.mu.Unlock()
	verifyIndexMatchesFullScan(t, "fixture-base", nomStore, mp.DelegationIndex(), crPillars)
	return fx
}

// buildBatch stages heights base+1..base+coalescedBatchLen with delegation, ZNN,
// pillar, and ChainPlasma mutations, injecting fault at coalescedFaultIndex.
func (fx *coalescedRollbackFixture) buildBatch(t *testing.T, fault coalescedFault) (*storage.BatchCommitter, []CoalescedMomentumItem) {
	t.Helper()
	bc, err := fx.nomStore.NewBatchCommitter()
	if err != nil {
		t.Fatalf("NewBatchCommitter: %v", err)
	}
	items := make([]CoalescedMomentumItem, 0, coalescedBatchLen)
	prev := fx.base
	for i := 0; i < coalescedBatchLen; i++ {
		h := fx.base.Height + uint64(i) + 1
		ts := prev.TimestampUnix + 10
		p := storage.NewPatch()
		switch i {
		case 0:
			testPutDelegation(t, p, crBacker1, "Beta") // re-delegate Alpha -> Beta
			testPutZnn(p, crBacker1, common.FromUint64(1_700))
		case 1:
			testPutDelegation(t, p, crBacker3, "Alpha") // new backer, funded in the same momentum
			testPutZnn(p, crBacker3, common.FromUint64(3_000))
		case 2:
			testDelDelegation(p, crBacker2) // undelegate
			testPutZnn(p, crBacker2, common.FromUint64(2_500))
		case 3:
			testPutPillar(t, p, crPillar("Beta", testDelAddr(0x0a, 9))) // update pillar producer
		}
		plasma := crChainPlasma32(20_000 + uint64(i+1)*1_000)
		if i == coalescedFaultIndex {
			switch fault {
			case coalescedFaultDelegIndex:
				k := NomPillarInfoKey("Alpha")
				p.Put(k[:], []byte{0xde, 0xad, 0xbe, 0xef}) // undecodable pillarInfo ABI
			case coalescedFaultTimeIndex:
				ts = prev.TimestampUnix - 1 // non-monotonic momentum timestamp
			case coalescedFaultChainCache:
				plasma = plasma[:31] // ChainPlasma must be exactly 32 bytes
			}
		}
		crPutChainPlasma(p, crAlice, plasma)

		m := makeMomentum(h, ts, prev.Hash, types.ZeroHash)
		fp, err := ensureMomentumFrontierPatch(m, p)
		if err != nil {
			bc.Abort()
			t.Fatalf("ensureMomentumFrontierPatch(%d): %v", h, err)
		}
		if err := bc.Stage(h, m.Hash, fp); err != nil {
			bc.Abort()
			t.Fatalf("bc.Stage(%d): %v", h, err)
		}
		var blocks []*nom.AccountBlock
		if i == 0 {
			blocks = []*nom.AccountBlock{fx.pending}
		}
		items = append(items, CoalescedMomentumItem{
			Detailed:  &nom.DetailedMomentum{Momentum: m, AccountBlocks: blocks},
			FullPatch: fp,
		})
		prev = m
	}
	return bc, items
}

func (fx *coalescedRollbackFixture) insertedSinceBase() []uint64 {
	fx.listener.mu.Lock()
	defer fx.listener.mu.Unlock()
	return append([]uint64(nil), fx.listener.inserted[fx.baseInserted:]...)
}

// assertNoBatchSideEffects checks the effects that must be absent whether or
// not the rollback succeeded: no listener events, no finality advance, and no
// AccountPool reconciliation of the rejected batch.
func (fx *coalescedRollbackFixture) assertNoBatchSideEffects(t *testing.T, label string) {
	t.Helper()
	if got := fx.insertedSinceBase(); len(got) != 0 {
		t.Fatalf("%s: InsertMomentum fired for rejected batch: %v", label, got)
	}
	if got := fx.mp.FinalizedHeight(); got != fx.baseFinalized {
		t.Fatalf("%s: FinalizedHeight = %d, want %d", label, got, fx.baseFinalized)
	}
	if !fx.ap.HasUncommittedBlocks(crAlice) {
		t.Fatalf("%s: AccountPool reconciled a block confirmed only by the rejected batch", label)
	}
}

// assertAtBase checks that the canonical store and every in-memory index and
// cache are back at the pre-batch frontier with pre-batch contents.
func (fx *coalescedRollbackFixture) assertAtBase(t *testing.T, label string, items []CoalescedMomentumItem) {
	t.Helper()
	baseHH := fx.base.Identifier()

	if fx.mp.Height() != baseHH.Height || fx.mp.Hash() != baseHH.Hash {
		t.Fatalf("%s: store frontier = (%d,%s), want (%d,%s)", label, fx.mp.Height(), fx.mp.Hash(), baseHH.Height, baseHH.Hash)
	}
	front, err := fx.mp.Frontier()
	if err != nil || front == nil || front.Hash != baseHH.Hash {
		t.Fatalf("%s: Frontier() = (%v, %v), want hash %s", label, front, err, baseHH.Hash)
	}
	if got := fx.mp.SporkIndex().Identifier(); got != baseHH {
		t.Fatalf("%s: SporkIndex identifier = %+v, want %+v", label, got, baseHH)
	}
	if got := fx.mp.DelegationIndex().Identifier(); got != baseHH {
		t.Fatalf("%s: DelegationIndex identifier = %+v, want %+v", label, got, baseHH)
	}
	if got := fx.mp.TimestampIndex().Identifier(); got != baseHH {
		t.Fatalf("%s: TimestampIndex identifier = %+v, want %+v", label, got, baseHH)
	}
	if _, ok := fx.mp.TimestampIndex().TimestampAt(baseHH.Height + 1); ok {
		t.Fatalf("%s: TimestampIndex still holds height %d", label, baseHH.Height+1)
	}
	if _, _, matched := fx.mp.TimestampIndex().GetHeightBeforeTimeForFrontier(1<<40, baseHH); !matched {
		t.Fatalf("%s: TimestampIndex snapshot does not match the base frontier", label)
	}

	// DelegationIndex contents equal both a full store scan and the pre-batch snapshot.
	verifyIndexMatchesFullScan(t, label, fx.nomStore, fx.mp.DelegationIndex(), crPillars)
	dels, ok := fx.mp.DelegationIndex().DelegationsForFrontier(baseHH)
	if !ok {
		t.Fatalf("%s: DelegationsForFrontier(base) missed", label)
	}
	assertDelegationsEqual(t, label+" (delegations vs pre-batch)", dels, fx.baseDelegations)

	if fx.cc.Height() != baseHH.Height || fx.cc.Hash() != baseHH.Hash {
		t.Fatalf("%s: ChainCache frontier = (%d,%s), want (%d,%s)", label, fx.cc.Height(), fx.cc.Hash(), baseHH.Height, baseHH.Hash)
	}
	tip := items[len(items)-1].Detailed.Momentum.Height
	if got, err := fx.cc.GetChainPlasma(crAlice, tip); err != nil || got != fx.baseChainPlasma {
		t.Fatalf("%s: ChainCache ChainPlasma(alice,%d) = (%s, %v), want pre-batch %s", label, tip, got.String(), err, fx.baseChainPlasma.String())
	}

	// Rolled-back heights are no longer canonical.
	for _, it := range items {
		hh := it.Detailed.Momentum.Identifier()
		if ms, rel, err := fx.mp.GetMomentumStoreAt(hh); err == nil {
			rel()
			t.Fatalf("%s: GetMomentumStoreAt(%d) = (%v, nil) after rollback, want error", label, hh.Height, ms)
		}
	}

	fx.assertNoBatchSideEffects(t, label)
}

func TestCommitCoalescedBatchIndexFailureRollsBackCleanly(t *testing.T) {
	// Reference: a pool that commits the clean batch with no failed attempt.
	control := newCoalescedRollbackFixture(t)
	cbc, citems := control.buildBatch(t, coalescedFaultNone)
	cev, err := control.mp.CommitCoalescedBatch(cbc, citems)
	if err != nil {
		t.Fatalf("control CommitCoalescedBatch: %v", err)
	}
	cev.Notify()

	for _, fault := range []coalescedFault{coalescedFaultDelegIndex, coalescedFaultTimeIndex, coalescedFaultChainCache} {
		t.Run(fault.String(), func(t *testing.T) {
			fx := newCoalescedRollbackFixture(t)
			bc, items := fx.buildBatch(t, fault)

			ev, err := fx.mp.CommitCoalescedBatch(bc, items)
			if err == nil {
				t.Fatalf("CommitCoalescedBatch succeeded despite injected %s fault", fault)
			}
			if !errors.Is(err, fault.wantCause()) {
				t.Fatalf("err = %v, want cause %v", err, fault.wantCause())
			}
			if errors.Is(err, ErrCanonicalStateUncertain) {
				t.Fatalf("err = %v: reported ErrCanonicalStateUncertain although rollback succeeded", err)
			}
			if ev != nil {
				t.Fatalf("CommitCoalescedBatch returned events for a rejected batch: %+v", ev)
			}
			fx.assertAtBase(t, "after-rollback", items)

			// The pool stays fully usable: the clean batch commits on top of the
			// rolled-back base and ends bit-for-bit equal to the control pool.
			bc2, items2 := fx.buildBatch(t, coalescedFaultNone)
			ev2, err := fx.mp.CommitCoalescedBatch(bc2, items2)
			if err != nil {
				t.Fatalf("re-commit clean batch after rollback: %v", err)
			}
			ev2.Notify()
			assertCoalescedPoolsEqual(t, fx, control, items2)
		})
	}
}

func assertCoalescedPoolsEqual(t *testing.T, got, want *coalescedRollbackFixture, items []CoalescedMomentumItem) {
	t.Helper()
	tip := items[len(items)-1].Detailed.Momentum.Identifier()
	if got.mp.Height() != tip.Height || got.mp.Hash() != tip.Hash ||
		want.mp.Height() != tip.Height || want.mp.Hash() != tip.Hash {
		t.Fatalf("frontiers: got (%d,%s) control (%d,%s), want (%d,%s)",
			got.mp.Height(), got.mp.Hash(), want.mp.Height(), want.mp.Hash(), tip.Height, tip.Hash)
	}
	for name, pair := range map[string][2]types.HashHeight{
		"SporkIndex":      {got.mp.SporkIndex().Identifier(), want.mp.SporkIndex().Identifier()},
		"DelegationIndex": {got.mp.DelegationIndex().Identifier(), want.mp.DelegationIndex().Identifier()},
		"TimestampIndex":  {got.mp.TimestampIndex().Identifier(), want.mp.TimestampIndex().Identifier()},
	} {
		if pair[0] != tip || pair[1] != tip {
			t.Fatalf("%s identifier: got %+v control %+v, want %+v", name, pair[0], pair[1], tip)
		}
	}
	verifyIndexMatchesFullScan(t, "recovered", got.nomStore, got.mp.DelegationIndex(), crPillars)
	gotDels, ok1 := got.mp.DelegationIndex().DelegationsForFrontier(tip)
	wantDels, ok2 := want.mp.DelegationIndex().DelegationsForFrontier(tip)
	if !ok1 || !ok2 {
		t.Fatalf("DelegationsForFrontier(tip) matched = (%v, %v)", ok1, ok2)
	}
	assertDelegationsEqual(t, "recovered vs control delegations", gotDels, wantDels)

	for h := uint64(1); h <= tip.Height; h++ {
		gts, gok := got.mp.TimestampIndex().TimestampAt(h)
		wts, wok := want.mp.TimestampIndex().TimestampAt(h)
		if gts != wts || gok != wok {
			t.Fatalf("TimestampAt(%d): got (%d,%v) control (%d,%v)", h, gts, gok, wts, wok)
		}
		gcp, gerr := got.cc.GetChainPlasma(crAlice, h)
		wcp, werr := want.cc.GetChainPlasma(crAlice, h)
		if gerr != nil || werr != nil || gcp != wcp {
			t.Fatalf("ChainPlasma(alice,%d): got (%s,%v) control (%s,%v)", h, gcp.String(), gerr, wcp.String(), werr)
		}
	}
	if got.cc.Height() != tip.Height || got.cc.Hash() != tip.Hash {
		t.Fatalf("ChainCache frontier = (%d,%s), want (%d,%s)", got.cc.Height(), got.cc.Hash(), tip.Height, tip.Hash)
	}
	if got.ap.HasUncommittedBlocks(crAlice) || want.ap.HasUncommittedBlocks(crAlice) {
		t.Fatalf("AccountPool not reconciled after clean batch: got=%v control=%v",
			got.ap.HasUncommittedBlocks(crAlice), want.ap.HasUncommittedBlocks(crAlice))
	}
	gotIns := got.insertedSinceBase()
	if len(gotIns) != len(items) {
		t.Fatalf("recovered pool inserted %v, want exactly the %d clean heights", gotIns, len(items))
	}
	for i, h := range gotIns {
		if h != items[i].Detailed.Momentum.Height {
			t.Fatalf("recovered pool inserted %v, want heights of the clean batch", gotIns)
		}
	}
}

func TestCommitCoalescedBatchIndexFailureWithFailedRollbackIsFatal(t *testing.T) {
	for _, fault := range []coalescedFault{coalescedFaultDelegIndex, coalescedFaultTimeIndex, coalescedFaultChainCache} {
		t.Run(fault.String(), func(t *testing.T) {
			fx := newCoalescedRollbackFixture(t)
			bc, items := fx.buildBatch(t, fault)

			fx.eng.armed.Store(true)
			ev, err := fx.mp.CommitCoalescedBatch(bc, items)
			fx.eng.armed.Store(false)

			if err == nil {
				t.Fatalf("CommitCoalescedBatch succeeded despite injected %s fault", fault)
			}
			if fx.eng.hits.Load() == 0 {
				t.Fatalf("rollback was never attempted (no rollback-patch reads)")
			}
			if !errors.Is(err, ErrCanonicalStateUncertain) {
				t.Fatalf("err = %v, want ErrCanonicalStateUncertain when rollback fails", err)
			}
			if !errors.Is(err, errInjectedRollbackRead) {
				t.Fatalf("err = %v, want the rollback failure joined in", err)
			}
			if !errors.Is(err, fault.wantCause()) {
				t.Fatalf("err = %v, want the original cause %v joined in", err, fault.wantCause())
			}
			if ev != nil {
				t.Fatalf("CommitCoalescedBatch returned events for a rejected batch: %+v", ev)
			}
			// NomStore could not be popped, which is exactly why the state is
			// reported as uncertain (fatal) instead of silently diverging.
			tip := items[len(items)-1].Detailed.Momentum.Identifier()
			if fx.mp.Height() != tip.Height || fx.mp.Hash() != tip.Hash {
				t.Fatalf("store frontier = (%d,%s), want unpopped batch tip (%d,%s)", fx.mp.Height(), fx.mp.Hash(), tip.Height, tip.Hash)
			}
			fx.assertNoBatchSideEffects(t, "failed-rollback")
		})
	}

	// Store pop succeeds but the index resync fails: still uncertain.
	t.Run("chain-cache-closed", func(t *testing.T) {
		fx := newCoalescedRollbackFixture(t)
		bc, items := fx.buildBatch(t, coalescedFaultNone)
		if err := fx.cc.Close(); err != nil {
			t.Fatalf("ChainCache.Close: %v", err)
		}
		ev, err := fx.mp.CommitCoalescedBatch(bc, items)
		if err == nil {
			t.Fatalf("CommitCoalescedBatch succeeded with a closed ChainCache")
		}
		if !errors.Is(err, ErrCanonicalStateUncertain) || !errors.Is(err, storage.ErrClosed) {
			t.Fatalf("err = %v, want ErrCanonicalStateUncertain joined with storage.ErrClosed", err)
		}
		if ev != nil {
			t.Fatalf("CommitCoalescedBatch returned events for a rejected batch: %+v", ev)
		}
		if fx.mp.Height() != fx.base.Height || fx.mp.Hash() != fx.base.Hash {
			t.Fatalf("store frontier = (%d,%s), want popped to base (%d,%s)", fx.mp.Height(), fx.mp.Hash(), fx.base.Height, fx.base.Hash)
		}
		fx.assertNoBatchSideEffects(t, "cache-closed")
	})
}

// TestCommitCoalescedBatchIndexFailureRollbackConcurrentReaders repeatedly
// fails and rolls back coalesced batches while lock-free readers run, so -race
// covers the post-commit rollback path. After every attempt the pool must be
// back at the base frontier with every index matching it.
func TestCommitCoalescedBatchIndexFailureRollbackConcurrentReaders(t *testing.T) {
	fx := newCoalescedRollbackFixture(t)
	baseHH := fx.base.Identifier()

	stop := make(chan struct{})
	var wg sync.WaitGroup
	var readerErr atomic.Pointer[error]
	for r := 0; r < 3; r++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for {
				select {
				case <-stop:
					return
				default:
				}
				ms, rel := fx.mp.GetFrontierMomentumStore()
				if ms == nil {
					continue
				}
				hh, err := ms.Identifier()
				rel()
				if err != nil {
					readerErr.CompareAndSwap(nil, &err)
					return
				}
				if hh.Height < baseHH.Height {
					e := fmt.Errorf("reader observed frontier %d below base %d", hh.Height, baseHH.Height)
					readerErr.CompareAndSwap(nil, &e)
					return
				}
				_, _ = fx.mp.DelegationIndex().DelegationsForFrontier(hh)
				_, _, _ = fx.mp.TimestampIndex().GetHeightBeforeTimeForFrontier(1<<40, hh)
				_, _ = fx.mp.SporkIndex().SporkMaskForFrontier(hh)
				_, _ = fx.cc.GetChainPlasma(crAlice, hh.Height)
			}
		}()
	}

	faults := []coalescedFault{coalescedFaultDelegIndex, coalescedFaultTimeIndex, coalescedFaultChainCache}
	for iter := 0; iter < 24; iter++ {
		fault := faults[iter%len(faults)]
		bc, items := fx.buildBatch(t, fault)
		ev, err := fx.mp.CommitCoalescedBatch(bc, items)
		if err == nil || ev != nil || !errors.Is(err, fault.wantCause()) || errors.Is(err, ErrCanonicalStateUncertain) {
			close(stop)
			wg.Wait()
			t.Fatalf("iter %d (%s): (ev=%v, err=%v), want clean rejection with cause %v", iter, fault, ev, err, fault.wantCause())
		}
		if fx.mp.Height() != baseHH.Height || fx.mp.DelegationIndex().Identifier() != baseHH ||
			fx.mp.TimestampIndex().Identifier() != baseHH || fx.mp.SporkIndex().Identifier() != baseHH ||
			fx.cc.Height() != baseHH.Height {
			close(stop)
			wg.Wait()
			t.Fatalf("iter %d (%s): state not at base after rollback", iter, fault)
		}
	}
	close(stop)
	wg.Wait()
	if p := readerErr.Load(); p != nil {
		t.Fatalf("concurrent reader: %v", *p)
	}

	bc, items := fx.buildBatch(t, coalescedFaultNone)
	bc.Abort()
	fx.assertAtBase(t, "after-concurrent-rollbacks", items)
}
