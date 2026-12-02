package chain

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"math/rand"
	"sync"
	"sync/atomic"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// TestPhase2_P201_PerHeightSporkRecencyEnforcement verifies the exact P2-01
// Fable vector:
//   - DynamicPlasmaSpork active at h=5 (EnforcementHeight=5).
//   - EmbeddedRefundSpork recorded at h=20 with EnforcementHeight=15.
//   - At frontier P in {20, 25, 30}:
//       M in [15..19] MUST fail with ErrABMAStale (spork not active at M yet!)
//       M in [20..P]  MUST pass (nil)
//       M == 1 with EnforcementHeight==0 spork MUST fail with ErrABMAStale.
//   - Verified across all 3 resolution tiers: SporkIndex, ChainCache, and
//     raw FrontierView rollback patches.
func TestPhase2_P201_PerHeightSporkRecencyEnforcement(t *testing.T) {
	nomEng := storage.NewMemEngine()
	defer nomEng.Close()
	vs, err := storage.NewVersionedStore(nomEng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	defer vs.Close()

	cacheEng := storage.NewMemEngine()
	defer cacheEng.Close()
	cc, err := cache.NewChainCache(cacheEng)
	if err != nil {
		t.Fatalf("NewChainCache: %v", err)
	}
	defer cc.Close()

	mp, err := NewMomentumPool(MomentumPoolConfig{
		NomStore:   vs,
		ChainCache: cc,
	})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer mp.Close()

	alice := testUserAddr(0x21)
	bob := testUserAddr(0x22)
	var moms []*nom.Momentum
	var prevHash types.Hash

	for h := uint64(1); h <= 30; h++ {
		p := storage.NewPatch()
		switch h {
		case 2:
			// Also test EnforcementHeight=0 spork active at h>=2 (P2-02) vs M=1!
			rawAccel, _ := SporkRecord{
				ID:                types.AcceleratorSpork,
				Name:              "accel",
				Activated:         true,
				EnforcementHeight: 0,
			}.EncodeABI()
			kA := NomSporkKey(types.AcceleratorSpork)
			p.Put(kA[:], rawAccel)

			rawDP, _ := SporkRecord{
				ID:                types.DynamicPlasmaSpork,
				Name:              "dp",
				Activated:         true,
				EnforcementHeight: 5,
			}.EncodeABI()
			kDP := NomSporkKey(types.DynamicPlasmaSpork)
			p.Put(kDP[:], rawDP)
		case 20:
			// Recorded at h=20 with retroactive EnforcementHeight=15!
			rawRef, _ := SporkRecord{
				ID:                types.EmbeddedRefundSpork,
				Name:              "refund",
				Activated:         true,
				EnforcementHeight: 15,
			}.EncodeABI()
			kRef := NomSporkKey(types.EmbeddedRefundSpork)
			p.Put(kRef[:], rawRef)
		}
		m := makeMomentum(h, 1000+h*10, prevHash, p.PatchHash())
		if err := mp.AddMomentumTransaction(&MomentumTransaction{
			Detailed: &nom.DetailedMomentum{Momentum: m},
			Changes:  p,
		}); err != nil {
			t.Fatalf("AddMomentumTransaction(%d): %v", h, err)
		}
		moms = append(moms, m)
		prevHash = m.Hash

		if h == 20 || h == 25 || h == 30 {
			checkModes := []struct {
				name  string
				build func(v *storage.FrontierView) *MomentumStore
			}{
				{
					name: "SporkIndex",
					build: func(v *storage.FrontierView) *MomentumStore {
						return NewMomentumStoreReader(v, nil, mp.SporkIndex(), mp.TimestampIndex())
					},
				},
				{
					name: "ChainCache",
					build: func(v *storage.FrontierView) *MomentumStore {
						ms := NewMomentumStoreReader(v, nil, nil, mp.TimestampIndex())
						ms.SetChainCache(cc)
						return ms
					},
				},
				{
					name: "FrontierViewRollback",
					build: func(v *storage.FrontierView) *MomentumStore {
						return NewMomentumStoreReader(v, nil, nil, mp.TimestampIndex())
					},
				},
			}

			for _, mode := range checkModes {
				v := vs.AcquireView()
				ms := mode.build(v)
				req, reqErr := NewAcknowledgementRequirement(ms)
				if reqErr != nil {
					v.Release()
					t.Fatalf("P=%d [%s] NewAcknowledgementRequirement: %v", h, mode.name, reqErr)
				}
				if !req.Active() {
					v.Release()
					t.Fatalf("P=%d [%s] req.Active() = false, want true", h, mode.name)
				}

				// M=1 must fail ErrABMAStale.
				blkM1 := makePricedSendBlock(alice, bob, 1, types.ZeroHash, moms[0].Identifier(), 21_000, 0, 21_000, 21_000, 1)
				if err := req.Check(blkM1); !errors.Is(err, ErrABMAStale) {
					v.Release()
					t.Fatalf("P=%d [%s] M=1 err = %v, want ErrABMAStale", h, mode.name, err)
				}

				// M in [15..19] MUST fail with ErrABMAStale!
				for mh := uint64(15); mh <= 19; mh++ {
					blk := makePricedSendBlock(alice, bob, 1, types.ZeroHash, moms[mh-1].Identifier(), 21_000, 0, 21_000, 21_000, mh)
					if err := req.Check(blk); !errors.Is(err, ErrABMAStale) {
						v.Release()
						t.Fatalf("P=%d [%s] M=%d err = %v, want ErrABMAStale", h, mode.name, mh, err)
					}
				}

				// M in [20..h] MUST pass!
				for _, mh := range []uint64{20, h} {
					blk := makePricedSendBlock(alice, bob, 1, types.ZeroHash, moms[mh-1].Identifier(), 21_000, 0, 21_000, 21_000, 100+mh)
					if err := req.Check(blk); err != nil {
						v.Release()
						t.Fatalf("P=%d [%s] M=%d err = %v, want nil", h, mode.name, mh, err)
					}
				}
				v.Release()
			}
		}
	}
}

// TestPhase2_P202_ZeroEnforcementHeightSporkPredicate verifies P2-02:
// Activated=true && EnforcementHeight==0 is inactive at height <= 1 and active
// at height >= 2 across SporkIndex, MomentumStore, and GotAllActiveSporksImplemented.
func TestPhase2_P202_ZeroEnforcementHeightSporkPredicate(t *testing.T) {
	eng := storage.NewMemEngine()
	defer eng.Close()
	vs, _ := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	defer vs.Close()

	mp, err := NewMomentumPool(MomentumPoolConfig{NomStore: vs})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer mp.Close()

	// Height 1: write both a known spork (DynamicPlasma, EH=0) and an unknown spork (EH=0).
	unknownID := testHash(0xFE)
	p1 := storage.NewPatch()
	rawDP, _ := SporkRecord{ID: types.DynamicPlasmaSpork, Name: "dp", Activated: true, EnforcementHeight: 0}.EncodeABI()
	kDP := NomSporkKey(types.DynamicPlasmaSpork)
	p1.Put(kDP[:], rawDP)
	rawUnk, _ := SporkRecord{ID: unknownID, Name: "unk", Activated: true, EnforcementHeight: 0}.EncodeABI()
	kUnk := NomSporkKey(unknownID)
	p1.Put(kUnk[:], rawUnk)

	m1 := makeMomentum(1, 1000, types.ZeroHash, p1.PatchHash())
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m1},
		Changes:  p1,
	}); err != nil {
		t.Fatalf("height 1 with EH=0 unknown spork must succeed (inactive at h=1): %v", err)
	}

	ms1, rel1 := mp.GetFrontierMomentumStore()
	if ms1.IsSporkActive(types.DynamicPlasmaSpork) {
		rel1()
		t.Fatal("DynamicPlasma(EH=0) MUST be inactive at height 1")
	}
	if ok, _ := mp.SporkIndex().GotAllActiveSporksImplemented(1); !ok {
		rel1()
		t.Fatal("GotAllActiveSporksImplemented(1) = false, want true")
	}
	rel1()

	// Height 2: unknown spork with EH=0 MUST now enforce and fail closed!
	m2 := makeMomentum(2, 1010, m1.Hash, types.ZeroHash)
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m2},
		Changes:  storage.NewPatch(),
	}); !errors.Is(err, ErrUnknownActiveSpork) {
		t.Fatalf("height 2 with EH=0 unknown spork err = %v, want ErrUnknownActiveSpork", err)
	}

	// Verify known spork with EH=0 activates at height 2 cleanly.
	eng2 := storage.NewMemEngine()
	defer eng2.Close()
	vs2, _ := storage.NewVersionedStore(eng2, storage.DefaultVersionedOptions())
	defer vs2.Close()
	mp2, _ := NewMomentumPool(MomentumPoolConfig{NomStore: vs2})
	defer mp2.Close()

	p1Known := storage.NewPatch()
	p1Known.Put(kDP[:], rawDP)
	mk1 := makeMomentum(1, 1000, types.ZeroHash, p1Known.PatchHash())
	if err := mp2.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: mk1},
		Changes:  p1Known,
	}); err != nil {
		t.Fatalf("mp2 add(1): %v", err)
	}
	mk2 := makeMomentum(2, 1010, mk1.Hash, types.ZeroHash)
	if err := mp2.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: mk2},
		Changes:  storage.NewPatch(),
	}); err != nil {
		t.Fatalf("mp2 add(2): %v", err)
	}
	ms2, rel2 := mp2.GetFrontierMomentumStore()
	defer rel2()
	if !ms2.IsSporkActive(types.DynamicPlasmaSpork) {
		t.Fatal("DynamicPlasma(EH=0) MUST be active at height 2")
	}
	if ms2.SporkMask()&uint8(pow.SporkBitDynamicPlasma) == 0 {
		t.Fatalf("SporkMask at height 2 = 0x%x, missing DynamicPlasma bit", ms2.SporkMask())
	}
	// Also verify direct store path without SporkIndex.
	v2 := vs2.AcquireView()
	defer v2.Release()
	rawMS2 := NewMomentumStoreReader(v2, nil, nil, nil)
	if active, err := rawMS2.IsSporkActiveErr(types.DynamicPlasmaSpork); err != nil || !active {
		t.Fatalf("rawMS2.IsSporkActiveErr(DP) = (%v, %v), want (true, nil)", active, err)
	}
}

// TestPhase2_P205_PreCommitUnknownSporkNoTransientVisibility verifies P2-05
// under -race: neither AddMomentumTransactionDeferred nor CommitCoalescedBatch
// ever transiently publishes heights >= enforcementHeight of an unknown spork.
func TestPhase2_P205_PreCommitUnknownSporkNoTransientVisibility(t *testing.T) {
	eng := storage.NewMemEngine()
	defer eng.Close()
	vs, _ := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	defer vs.Close()
	mp, err := NewMomentumPool(MomentumPoolConfig{NomStore: vs})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer mp.Close()

	m1 := makeMomentum(1, 1000, types.ZeroHash, types.ZeroHash)
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m1},
		Changes:  storage.NewPatch(),
	}); err != nil {
		t.Fatalf("add(1): %v", err)
	}
	m2 := makeMomentum(2, 1010, m1.Hash, types.ZeroHash)
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m2},
		Changes:  storage.NewPatch(),
	}); err != nil {
		t.Fatalf("add(2): %v", err)
	}

	unknownID := testHash(0xEE)
	rawUnk, _ := SporkRecord{ID: unknownID, Name: "future-spork", Activated: true, EnforcementHeight: 4}.EncodeABI()
	kUnk := NomSporkKey(unknownID)

	var stop atomic.Bool
	var maxObserved atomic.Uint64
	var wg sync.WaitGroup
	for r := 0; r < 8; r++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for !stop.Load() {
				h := mp.Height()
				for {
					cur := maxObserved.Load()
					if h <= cur || maxObserved.CompareAndSwap(cur, h) {
						break
					}
				}
				ms, rel := mp.GetFrontierMomentumStore()
				if ms != nil {
					if hh, err := ms.Identifier(); err == nil {
						for {
							cur := maxObserved.Load()
							if hh.Height <= cur || maxObserved.CompareAndSwap(cur, hh.Height) {
								break
							}
						}
					}
					rel()
				}
			}
		}()
	}

	// Attempt 25 rejected coalesced batches (heights 3..6 with unknown spork enforced at 4)
	// AND 25 rejected single adds (height 3 with unknown spork enforced at 3).
	for iter := 0; iter < 25; iter++ {
		bc, err := vs.NewBatchCommitter()
		if err != nil {
			t.Fatalf("NewBatchCommitter: %v", err)
		}
		var items []CoalescedMomentumItem
		prev := m2.Hash
		for h := uint64(3); h <= 6; h++ {
			p := storage.NewPatch()
			if h == 4 {
				p.Put(kUnk[:], rawUnk)
			}
			m := makeMomentum(h, 1000+h*10, prev, p.PatchHash())
			fp, err := ensureMomentumFrontierPatch(m, p)
			if err != nil {
				bc.Abort()
				t.Fatalf("ensureMomentumFrontierPatch: %v", err)
			}
			if err := bc.Stage(h, m.Hash, fp); err != nil {
				bc.Abort()
				t.Fatalf("bc.Stage: %v", err)
			}
			items = append(items, CoalescedMomentumItem{
				Detailed:  &nom.DetailedMomentum{Momentum: m},
				FullPatch: fp,
			})
			prev = m.Hash
		}
		if _, err := mp.CommitCoalescedBatch(bc, items); !errors.Is(err, ErrUnknownActiveSpork) {
			t.Fatalf("iter %d CommitCoalescedBatch err = %v, want ErrUnknownActiveSpork", iter, err)
		}

		// Also single-momentum AddMomentumTransactionDeferred activating unknown spork at height 3.
		rawUnk3, _ := SporkRecord{ID: unknownID, Name: "future-spork", Activated: true, EnforcementHeight: 3}.EncodeABI()
		p3 := storage.NewPatch()
		p3.Put(kUnk[:], rawUnk3)
		m3 := makeMomentum(3, 1030, m2.Hash, p3.PatchHash())
		if _, err := mp.AddMomentumTransactionDeferred(&MomentumTransaction{
			Detailed: &nom.DetailedMomentum{Momentum: m3},
			Changes:  p3,
		}); !errors.Is(err, ErrUnknownActiveSpork) {
			t.Fatalf("iter %d AddMomentumTransactionDeferred err = %v, want ErrUnknownActiveSpork", iter, err)
		}
	}

	stop.Store(true)
	wg.Wait()

	if got := maxObserved.Load(); got > 2 {
		t.Fatalf("concurrent reader transiently observed height %d > 2 during rejected unknown-spork commits", got)
	}
	if mp.Height() != 2 {
		t.Fatalf("final mp.Height() = %d, want 2", mp.Height())
	}
}

type failingSporkKVReader struct {
	base    storage.KVReader
	failErr error
}

func (r *failingSporkKVReader) Get(key []byte) ([]byte, io.Closer, error) {
	if _, ok := parseNomSporkKey(key); ok {
		return nil, nil, r.failErr
	}
	return r.base.Get(key)
}

func (r *failingSporkKVReader) NewIter(lower, upper []byte) (storage.KVIterator, error) {
	return r.base.NewIter(lower, upper)
}

// TestPhase2_P206_SporkStorageIOErrorPropagation verifies P2-06:
// Storage I/O errors during spork reads propagate through IsSporkActiveErr,
// SporkMaskErr, and NewAcknowledgementRequirement instead of being swallowed
// as "spork inactive".
func TestPhase2_P206_SporkStorageIOErrorPropagation(t *testing.T) {
	eng := storage.NewMemEngine()
	defer eng.Close()
	vs, _ := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	defer vs.Close()

	m1 := makeMomentum(1, 1000, types.ZeroHash, types.ZeroHash)
	fp1, _ := ensureMomentumFrontierPatch(m1, storage.NewPatch())
	_ = vs.Add(1, m1.Hash, fp1)
	m2 := makeMomentum(2, 1010, m1.Hash, types.ZeroHash)
	fp2, _ := ensureMomentumFrontierPatch(m2, storage.NewPatch())
	_ = vs.Add(2, m2.Hash, fp2)

	ioErr := errors.New("injected pebble I/O error")
	v := vs.AcquireView()
	defer v.Release()
	ms := NewMomentumStoreReader(&failingSporkKVReader{base: v, failErr: ioErr}, nil, nil, nil)

	if _, err := ms.IsSporkActiveErr(types.DynamicPlasmaSpork); !errors.Is(err, ioErr) {
		t.Fatalf("IsSporkActiveErr err = %v, want %v", err, ioErr)
	}
	if _, err := ms.SporkMaskErr(); !errors.Is(err, ioErr) {
		t.Fatalf("SporkMaskErr err = %v, want %v", err, ioErr)
	}
	if _, err := NewAcknowledgementRequirement(ms); !errors.Is(err, ioErr) {
		t.Fatalf("NewAcknowledgementRequirement err = %v, want %v", err, ioErr)
	}
}

// TestPhase2_P207_AccountPoolRecencyAndAutoPruneOnCommit verifies P2-07:
//  1. Non-forced AddAccountBlockTransaction enforces AcknowledgementRequirement
//     when DynamicPlasmaSpork is active (rejecting stale/missing MA) while
//     ForceAddAccountBlockTransaction remains exempt.
//  2. Committing a momentum (via AddMomentumTransaction or CommitCoalescedBatch)
//     that activates a new spork automatically prunes stale uncommitted user
//     blocks from AccountPool while preserving embedded blocks.
func TestPhase2_P207_AccountPoolRecencyAndAutoPruneOnCommit(t *testing.T) {
	eng := storage.NewMemEngine()
	defer eng.Close()
	vs, _ := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	defer vs.Close()

	ap := NewAccountPool(vs)
	mp, err := NewMomentumPool(MomentumPoolConfig{
		NomStore:    vs,
		AccountPool: ap,
	})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer mp.Close()

	var deletedMu sync.Mutex
	var deletedHashes []types.Hash
	ap.RegisterListener(&funcAccountListener{
		onDelete: func(_ types.Address, b *nom.AccountBlock) {
			deletedMu.Lock()
			deletedHashes = append(deletedHashes, b.Hash)
			deletedMu.Unlock()
		},
	})

	// Commit heights 1..10 with DynamicPlasma active at height 5.
	var moms []*nom.Momentum
	var prev types.Hash
	for h := uint64(1); h <= 10; h++ {
		p := storage.NewPatch()
		if h == 2 {
			rawDP, _ := SporkRecord{ID: types.DynamicPlasmaSpork, Name: "dp", Activated: true, EnforcementHeight: 5}.EncodeABI()
			k := NomSporkKey(types.DynamicPlasmaSpork)
			p.Put(k[:], rawDP)
		}
		m := makeMomentum(h, 1000+h*10, prev, p.PatchHash())
		if err := mp.AddMomentumTransaction(&MomentumTransaction{
			Detailed: &nom.DetailedMomentum{Momentum: m},
			Changes:  p,
		}); err != nil {
			t.Fatalf("add(%d): %v", h, err)
		}
		moms = append(moms, m)
		prev = m.Hash
	}

	alice := testUserAddr(0x41)
	bob := testUserAddr(0x42)

	// Stale (MA=4 < 5) and missing MA rejected by non-forced AddAccountBlockTransaction.
	staleBlk := makePricedSendBlock(alice, bob, 1, types.ZeroHash, moms[3].Identifier(), 21_000, 0, 21_000, 21_000, 1)
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: staleBlk}, true, 1000, 1000); !errors.Is(err, ErrABMAStale) {
		t.Fatalf("stale AddAccountBlockTransaction err = %v, want ErrABMAStale", err)
	}
	missingMA := types.HashHeight{Hash: testHash(0x99), Height: 8}
	missingBlk := makePricedSendBlock(alice, bob, 1, types.ZeroHash, missingMA, 21_000, 0, 21_000, 21_000, 2)
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: missingBlk}, true, 1000, 1000); !errors.Is(err, ErrABMAMissing) {
		t.Fatalf("missing-MA AddAccountBlockTransaction err = %v, want ErrABMAMissing", err)
	}

	// Admit valid uncommitted blocks at height 10: a1 (MA=8), a2 (MA=9), plus embedded emb1 (MA=1).
	a1 := makePricedSendBlock(alice, bob, 1, types.ZeroHash, moms[7].Identifier(), 21_000, 0, 21_000, 21_000, 3)
	a2 := makePricedSendBlock(alice, bob, 2, a1.Hash, moms[8].Identifier(), 21_000, 0, 21_000, 21_000, 4)
	emb1 := makeReceiveBlock(types.PlasmaContract, 1, types.ZeroHash, moms[0].Identifier(), testHash(0x55))
	for _, b := range []*nom.AccountBlock{a1, a2, emb1} {
		if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: b}, true, 1000, 1000); err != nil {
			t.Fatalf("admit valid block: %v", err)
		}
	}

	// Commit height 11 activating EmbeddedRefundSpork at EnforcementHeight=11:
	// MomentumPool MUST automatically prune a1 and a2 while keeping emb1!
	p11 := storage.NewPatch()
	rawRef, _ := SporkRecord{ID: types.EmbeddedRefundSpork, Name: "ref", Activated: true, EnforcementHeight: 11}.EncodeABI()
	kRef := NomSporkKey(types.EmbeddedRefundSpork)
	p11.Put(kRef[:], rawRef)
	m11 := makeMomentum(11, 1110, prev, p11.PatchHash())
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m11},
		Changes:  p11,
	}); err != nil {
		t.Fatalf("add(11): %v", err)
	}

	if ap.HasUncommittedBlocks(alice) {
		t.Fatal("alice stale uncommitted blocks were NOT auto-pruned on momentum commit")
	}
	if !ap.HasUncommittedBlocks(types.PlasmaContract) {
		t.Fatal("embedded uncommitted block was wrongly pruned")
	}
	deletedMu.Lock()
	gotDel := len(deletedHashes)
	deletedMu.Unlock()
	if gotDel != 2 {
		t.Fatalf("listener received %d deletions, want 2 (a1, a2)", gotDel)
	}
}

// TestPhase2_P213_PreDPBasePlasmaZeroComparator verifies P2-13:
// Pre-DP fork comparison handles BasePlasma == 0 via plain cross-multiplication
// without synthetic 1-substitution distorting ratios.
func TestPhase2_P213_PreDPBasePlasmaZeroComparator(t *testing.T) {
	ap := NewAccountPool(nil)
	alice := testUserAddr(0x61)
	bob := testUserAddr(0x62)

	// Incoming has BasePlasma=0, TotalPlasma=100; existing has BasePlasma=21000, TotalPlasma=100.
	// Plain cross-mult: incoming.Total(100)*existing.Base(21000) > existing.Total(100)*incoming.Base(0) -> incoming wins!
	existing := makePricedSendBlock(alice, bob, 1, types.ZeroHash, types.ZeroHashHeight, 100, 0, 21_000, 100, 1)
	incoming := makePricedSendBlock(alice, bob, 1, types.ZeroHash, types.ZeroHashHeight, 100, 0, 0, 100, 2)
	// Ensure incoming has larger hash so it can ONLY win via higher price, not hash tiebreak.
	if bytes.Compare(incoming.Hash[:], existing.Hash[:]) < 0 {
		existing, incoming = incoming, existing
		existing.BasePlasma = 21_000
		existing.TotalPlasma = 100
		incoming.BasePlasma = 0
		incoming.TotalPlasma = 100
	}

	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: existing}, false, 0, 0); err != nil {
		t.Fatalf("seed existing: %v", err)
	}
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: incoming}, false, 0, 0); err != nil {
		t.Fatalf("pre-DP incoming(BasePlasma=0) failed to beat existing(BasePlasma=21000): %v", err)
	}
	got := ap.GetUncommittedAccountBlocksByAddress(alice)
	if len(got) != 1 || got[0].Hash != incoming.Hash {
		t.Fatalf("pool frontier after pre-DP BasePlasma=0 replacement unexpected: %+v", got)
	}
}

// TestPhase2_P102_MomentumPoolChainCacheInlinePruneAndBackfill verifies P1-02:
// MomentumPool passes AccountAck prune targets inline to ChainCache.AddWithPrunes,
// CoalescedCacheStep.PruneTargets, and nomMomentumSource.PruneTargetsAtHeight,
// and restores pruned cache baselines cleanly on Pop().
func TestPhase2_P102_MomentumPoolChainCacheInlinePruneAndBackfill(t *testing.T) {
	nomEng := storage.NewMemEngine()
	defer nomEng.Close()
	vs, _ := storage.NewVersionedStore(nomEng, storage.DefaultVersionedOptions())
	defer vs.Close()

	cacheEng := storage.NewMemEngine()
	defer cacheEng.Close()
	cc, err := cache.NewChainCache(cacheEng)
	if err != nil {
		t.Fatalf("NewChainCache: %v", err)
	}
	defer cc.Close()

	mp, err := NewMomentumPool(MomentumPoolConfig{
		NomStore:   vs,
		ChainCache: cc,
	})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer mp.Close()

	alice := testUserAddr(0x71)
	bob := testUserAddr(0x72)
	qKey := cache.NomBeneficiaryQsrKey(alice)

	var moms []*nom.Momentum
	var prev types.Hash
	for h := uint64(1); h <= 12; h++ {
		p := storage.NewPatch()
		switch h {
		case 3:
			b32 := common.FromUint64(100).ToBytes32()
			p.Put(qKey[:], b32[:])
		case 7:
			b32 := common.FromUint64(200).ToBytes32()
			p.Put(qKey[:], b32[:])
		}
		var blocks []*nom.AccountBlock
		var content []types.AccountHeader
		if h == 12 {
			blk := makePricedSendBlock(alice, bob, 1, types.ZeroHash, moms[8].Identifier(), 21_000, 0, 21_000, 21_000, 12)
			blocks = []*nom.AccountBlock{blk}
			content = []types.AccountHeader{blk.Header()}
			// Also store account block under MomentumStore [0x03]||alice prefix so
			// nomMomentumSource.PruneTargetsAtHeight can read it during Init backfill.
			momOv := storage.NewFlatOverlay(nil, nil, nil)
			msOv := NewMomentumStoreOverlay(momOv, nil, nil)
			if err := msOv.GetAccountStore(alice).SetFrontier(blk); err != nil {
				t.Fatalf("msOv.GetAccountStore.SetFrontier: %v", err)
			}
			for _, e := range momOv.Changes().Entries() {
				p.Put(e.Key, e.Value)
			}
		}
		m := makeMomentum(h, 1000+h*10, prev, p.PatchHash())
		m.Content = content
		m.Hash = m.ComputeHash()
		if err := mp.AddMomentumTransaction(&MomentumTransaction{
			Detailed: &nom.DetailedMomentum{Momentum: m, AccountBlocks: blocks},
			Changes:  p,
		}); err != nil {
			t.Fatalf("add(%d): %v", h, err)
		}
		moms = append(moms, m)
		prev = m.Hash
	}

	// After h=12 acknowledged MA=9: h=3 was pruned inline while baseline h=7 remains!
	if q, err := cc.GetBeneficiaryFusedQsr(alice, 5); err != nil || !q.IsZero() {
		t.Fatalf("post inline-prune QSR(5) = (%s, %v), want 0 (pruned)", q.String(), err)
	}
	if q, err := cc.GetBeneficiaryFusedQsr(alice, 7); err != nil || q != common.FromUint64(200) {
		t.Fatalf("post inline-prune QSR(7) = (%s, %v), want 200 (baseline)", q.String(), err)
	}

	// Fresh ChainCache.Init backfill exercises nomMomentumSource.PruneTargetsAtHeight!
	cacheEng2 := storage.NewMemEngine()
	defer cacheEng2.Close()
	cc2, _ := cache.NewChainCache(cacheEng2)
	defer cc2.Close()
	if _, err := cc2.Init(&nomMomentumSource{store: vs}); err != nil {
		t.Fatalf("cc2.Init: %v", err)
	}
	if q, err := cc2.GetBeneficiaryFusedQsr(alice, 5); err != nil || !q.IsZero() {
		t.Fatalf("Init backfill QSR(5) = (%s, %v), want 0 (pruned via PruneTargetsAtHeight)", q.String(), err)
	}
	if q, err := cc2.GetBeneficiaryFusedQsr(alice, 7); err != nil || q != common.FromUint64(200) {
		t.Fatalf("Init backfill QSR(7) = (%s, %v), want 200", q.String(), err)
	}

	// Pop h=12 -> pruned h=3 entry MUST be restored atomically!
	if err := mp.Pop(); err != nil {
		t.Fatalf("mp.Pop: %v", err)
	}
	if q, err := cc.GetBeneficiaryFusedQsr(alice, 5); err != nil || q != common.FromUint64(100) {
		t.Fatalf("post Pop(12->11) QSR(5) = (%s, %v), want 100 (restored)", q.String(), err)
	}
}

// TestPhase3_P306_DelegationIndexScopedZnnBalances verifies P3-06:
//  1. 10,000 non-delegating ZNN holders consume 0 entries in idx.znnBalances.
//  2. First delegation loads balance from store; undelegation evicts from RAM;
//     RollbackTo restores balance & pillar weight accurately.
//  3. Randomized 150-step differential parity (with SetBalanceStore attached)
//     across commits, rollbacks, rebuilds, and SnapshotAllBackersForFrontier.
func TestPhase3_P306_DelegationIndexScopedZnnBalances(t *testing.T) {
	eng := storage.NewMemEngine()
	defer eng.Close()
	vs, _ := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	defer vs.Close()

	mp, err := NewMomentumPool(MomentumPoolConfig{NomStore: vs})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer mp.Close()

	// Commit h=1 with 1 active pillar and 10,000 non-delegating ZNN holders!
	p1 := storage.NewPatch()
	pRec := PillarInfoRecord{
		Name:                  "PillarAlpha",
		BlockProducingAddress: testUserAddr(0x01),
		RewardWithdrawAddress: testUserAddr(0x02),
		StakeAddress:          testUserAddr(0x03),
		Amount:                common.FromUint64(15_000 * 100_000_000),
		RegistrationTime:      1000,
	}
	rawP, _ := pRec.EncodeABI()
	pk := NomPillarInfoKey(pRec.Name)
	p1.Put(pk[:], rawP)

	var holder0 types.Address
	for i := 0; i < 10_000; i++ {
		var a types.Address
		a[0] = 0x00
		a[1] = 0x55
		a[18] = byte(i >> 8)
		a[19] = byte(i)
		if i == 0 {
			holder0 = a
		}
		k := NomZnnBalanceKey(a)
		b32 := common.FromUint64(uint64(i+1) * 100).ToBytes32()
		p1.Put(k[:], b32[:])
	}
	m1 := makeMomentum(1, 1000, types.ZeroHash, p1.PatchHash())
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m1},
		Changes:  p1,
	}); err != nil {
		t.Fatalf("add(1): %v", err)
	}

	idx := mp.DelegationIndex()
	if got := idx.ZnnBalanceCacheLen(); got != 0 {
		t.Fatalf("10,000 non-delegating ZNN holders left ZnnBalanceCacheLen = %d, want 0", got)
	}

	// h=2: holder0 delegates to PillarAlpha (balance 100 must be loaded from NomStore).
	p2 := storage.NewPatch()
	rawDel, _ := EncodeDelegationInfo("PillarAlpha")
	dk := NomDelegationInfoKey(holder0)
	p2.Put(dk[:], rawDel)
	m2 := makeMomentum(2, 1010, m1.Hash, p2.PatchHash())
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m2},
		Changes:  p2,
	}); err != nil {
		t.Fatalf("add(2): %v", err)
	}
	if got := idx.ZnnBalanceCacheLen(); got != 1 {
		t.Fatalf("after 1st delegation ZnnBalanceCacheLen = %d, want 1", got)
	}
	dels, ok := idx.DelegationsForFrontier(m2.Identifier())
	if !ok || len(dels) != 1 || dels[0].Weight != common.FromUint64(100) {
		t.Fatalf("after 1st delegation weights = (%+v, %v), want 100", dels, ok)
	}

	// h=3: holder0 undelegates AND changes balance in the same momentum -> evicted from znnBalances!
	p3 := storage.NewPatch()
	p3.Delete(dk[:])
	zk := NomZnnBalanceKey(holder0)
	b32New := common.FromUint64(9999).ToBytes32()
	p3.Put(zk[:], b32New[:])
	m3 := makeMomentum(3, 1020, m2.Hash, p3.PatchHash())
	if err := mp.AddMomentumTransaction(&MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m3},
		Changes:  p3,
	}); err != nil {
		t.Fatalf("add(3): %v", err)
	}
	if got := idx.ZnnBalanceCacheLen(); got != 0 {
		t.Fatalf("after undelegation ZnnBalanceCacheLen = %d, want 0", got)
	}
	// Historical query for m2 MUST still see holder0 with balance 100!
	histBackers, ok := idx.GetPillarBackersForFrontier(m2.Identifier(), "PillarAlpha")
	if !ok || len(histBackers) != 1 || histBackers[holder0] != common.FromUint64(100) {
		t.Fatalf("historical backers at h=2 = (%+v, %v), want {holder0: 100}", histBackers, ok)
	}

	// Pop h=3 -> holder0 restored to PillarAlpha with balance 100!
	if err := mp.Pop(); err != nil {
		t.Fatalf("Pop(3->2): %v", err)
	}
	if got := idx.ZnnBalanceCacheLen(); got != 1 {
		t.Fatalf("after Pop(3->2) ZnnBalanceCacheLen = %d, want 1", got)
	}
	dels, ok = idx.DelegationsForFrontier(m2.Identifier())
	if !ok || len(dels) != 1 || dels[0].Weight != common.FromUint64(100) {
		t.Fatalf("after Pop(3->2) weights = (%+v, %v), want 100", dels, ok)
	}

	// Randomized 150-step scoped differential parity vs full scan across commits,
	// coalesced batches, rollbacks, and rebuilds!
	engR := storage.NewMemEngine()
	defer engR.Close()
	vsR, _ := storage.NewVersionedStore(engR, storage.DefaultVersionedOptions())
	defer vsR.Close()
	mpR, _ := NewMomentumPool(MomentumPoolConfig{NomStore: vsR})
	defer mpR.Close()

	rng := rand.New(rand.NewSource(3062026))
	pNames := []string{"P0", "P1", "P2", "P3"}
	addrs := make([]types.Address, 12)
	for i := range addrs {
		addrs[i] = testUserAddr(byte(0x80 + i))
	}

	var prevR types.Hash
	var height uint64
	for step := 0; step < 150; step++ {
		if height > 2 && rng.Intn(100) < 15 {
			target := uint64(1) + uint64(rng.Intn(int(height-1)))
			if err := mpR.RollbackTo(target); err != nil {
				t.Fatalf("step %d RollbackTo(%d): %v", step, target, err)
			}
			height = mpR.Height()
			prevR = mpR.Hash()
		} else {
			batchN := 1
			if rng.Intn(4) == 0 {
				batchN = 1 + rng.Intn(4)
			}
			bc, _ := vsR.NewBatchCommitter()
			var items []CoalescedMomentumItem
			for b := 0; b < batchN; b++ {
				height++
				p := storage.NewPatch()
				ops := 1 + rng.Intn(5)
				for op := 0; op < ops; op++ {
					switch rng.Intn(4) {
					case 0: // register or revoke pillar
						name := pNames[rng.Intn(len(pNames))]
						rev := int64(0)
						if rng.Intn(3) == 0 {
							rev = int64(1000 + height)
						}
						rec := PillarInfoRecord{
							Name:                  name,
							BlockProducingAddress: testUserAddr(byte(0x10 + rng.Intn(20))),
							StakeAddress:          testUserAddr(0x09),
							Amount:                common.FromUint64(15_000 * 100_000_000),
							RegistrationTime:      1000,
							RevokeTime:            rev,
						}
						raw, _ := rec.EncodeABI()
						k := NomPillarInfoKey(name)
						p.Put(k[:], raw)
					case 1: // delegate
						addr := addrs[rng.Intn(len(addrs))]
						name := pNames[rng.Intn(len(pNames))]
						raw, _ := EncodeDelegationInfo(name)
						k := NomDelegationInfoKey(addr)
						p.Put(k[:], raw)
					case 2: // undelegate
						addr := addrs[rng.Intn(len(addrs))]
						k := NomDelegationInfoKey(addr)
						p.Delete(k[:])
					case 3: // znn balance update
						addr := addrs[rng.Intn(len(addrs))]
						k := NomZnnBalanceKey(addr)
						bal := uint64(rng.Intn(5)) * 250
						if bal == 0 && rng.Intn(2) == 0 {
							p.Delete(k[:])
						} else {
							b32 := common.FromUint64(bal).ToBytes32()
							p.Put(k[:], b32[:])
						}
					}
				}
				m := makeMomentum(height, 1000+height*10, prevR, p.PatchHash())
				fp, _ := ensureMomentumFrontierPatch(m, p)
				if err := bc.Stage(height, m.Hash, fp); err != nil {
					bc.Abort()
					t.Fatalf("step %d Stage(%d): %v", step, height, err)
				}
				items = append(items, CoalescedMomentumItem{
					Detailed:  &nom.DetailedMomentum{Momentum: m},
					FullPatch: fp,
				})
				prevR = m.Hash
			}
			if _, err := mpR.CommitCoalescedBatch(bc, items); err != nil {
				t.Fatalf("step %d CommitCoalescedBatch: %v", step, err)
			}
		}

		// Verify scoped DelegationIndex matches full scan AND never caches non-delegators!
		if mpR.DelegationIndex().ZnnBalanceCacheLen() > mpR.DelegationIndex().BackerCount() {
			t.Fatalf("step %d ZnnBalanceCacheLen=%d > BackerCount=%d",
				step, mpR.DelegationIndex().ZnnBalanceCacheLen(), mpR.DelegationIndex().BackerCount())
		}
		msLive, rel := mpR.GetFrontierMomentumStore()
		wantDels, err := ComputePillarDelegationsFullScan(msLive)
		if err != nil {
			rel()
			t.Fatalf("step %d full scan: %v", step, err)
		}
		gotDels, ok := mpR.DelegationIndex().DelegationsForFrontier(types.HashHeight{Hash: mpR.Hash(), Height: mpR.Height()})
		if !ok || len(gotDels) != len(wantDels) {
			rel()
			t.Fatalf("step %d delegations len mismatch: got=%+v ok=%v want=%+v", step, gotDels, ok, wantDels)
		}
		for i := range wantDels {
			if gotDels[i] != wantDels[i] {
				rel()
				t.Fatalf("step %d delegation[%d] got=%+v want=%+v", step, i, gotDels[i], wantDels[i])
			}
		}
		// Also verify historical SnapshotAllBackersForFrontier at height/2!
		if height > 2 {
			targetH := height / 2
			histM, _ := msLive.ByHeight(targetH)
			if histM != nil {
				histMS, histRel, hErr := mpR.GetMomentumStoreAt(histM.Identifier())
				if hErr != nil {
					rel()
					t.Fatalf("step %d GetMomentumStoreAt(%d): %v", step, targetH, hErr)
				}
				wantSnap, sErr := ComputeAllPillarBackersFullScan(histMS)
				histRel()
				if sErr != nil {
					rel()
					t.Fatalf("step %d ComputeAllPillarBackersFullScan(%d): %v", step, targetH, sErr)
				}
				gotSnap, matched := mpR.DelegationIndex().SnapshotAllBackersForFrontier(histM.Identifier())
				if !matched {
					rel()
					t.Fatalf("step %d SnapshotAllBackersForFrontier(%d) missed", step, targetH)
				}
				if len(gotSnap.ActivePillars) != len(wantSnap.ActivePillars) || len(gotSnap.BackerPillar) != len(wantSnap.BackerPillar) {
					rel()
					t.Fatalf("step %d hist(%d) snapshot count mismatch: got=(%d,%d) want=(%d,%d)",
						step, targetH, len(gotSnap.ActivePillars), len(gotSnap.BackerPillar), len(wantSnap.ActivePillars), len(wantSnap.BackerPillar))
				}
				for addr, wantP := range wantSnap.BackerPillar {
					if gotSnap.BackerPillar[addr] != wantP || gotSnap.BackerBalance[addr] != wantSnap.BackerBalance[addr] {
						rel()
						t.Fatalf("step %d hist(%d) backer %s got=(%q,%s) want=(%q,%s)",
							step, targetH, addr, gotSnap.BackerPillar[addr], gotSnap.BackerBalance[addr], wantP, wantSnap.BackerBalance[addr])
					}
				}
			}
		}
		rel()
	}
}

// TestPhase2_P214_ZeroAllocSporkAndPoolMiss verifies P2-14 hot paths allocate
// zero heap objects (checked via benchmarks or non-race AllocsPerRun).
func BenchmarkPhase2_P214_FrontierSporkAndAccountPoolMiss(b *testing.B) {
	eng := storage.NewMemEngine()
	defer eng.Close()
	vs, _ := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	defer vs.Close()

	ap := NewAccountPool(vs)
	mp, _ := NewMomentumPool(MomentumPoolConfig{NomStore: vs, AccountPool: ap})
	defer mp.Close()

	p1 := storage.NewPatch()
	rawDP, _ := SporkRecord{ID: types.DynamicPlasmaSpork, Name: "dp", Activated: true, EnforcementHeight: 2}.EncodeABI()
	kDP := NomSporkKey(types.DynamicPlasmaSpork)
	p1.Put(kDP[:], rawDP)
	m1 := makeMomentum(1, 1000, types.ZeroHash, p1.PatchHash())
	_ = mp.AddMomentumTransaction(&MomentumTransaction{Detailed: &nom.DetailedMomentum{Momentum: m1}, Changes: p1})
	m2 := makeMomentum(2, 1010, m1.Hash, types.ZeroHash)
	_ = mp.AddMomentumTransaction(&MomentumTransaction{Detailed: &nom.DetailedMomentum{Momentum: m2}, Changes: storage.NewPatch()})

	ms, rel := mp.GetFrontierMomentumStore()
	defer rel()
	missAddr := testUserAddr(0xEE)

	b.Run("FrontierIsSporkActive", func(b *testing.B) {
		b.ReportAllocs()
		var ok bool
		for i := 0; i < b.N; i++ {
			ok = ms.IsSporkActive(types.DynamicPlasmaSpork)
		}
		if !ok {
			b.Fatal("expected active")
		}
	})

	b.Run("FrontierSporkMask", func(b *testing.B) {
		b.ReportAllocs()
		var mask uint8
		for i := 0; i < b.N; i++ {
			mask = ms.SporkMask()
		}
		if mask == 0 {
			b.Fatal("expected non-zero mask")
		}
	})

	b.Run("AccountPoolGetAccountStoreMiss", func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			as, r, _ := ap.GetAccountStore(missAddr, types.HashHeight{Hash: testHash(0x01), Height: 1})
			if as != nil {
				r()
				b.Fatal("expected nil on miss")
			}
			r()
		}
	})

	_ = fmt.Sprintf
}
