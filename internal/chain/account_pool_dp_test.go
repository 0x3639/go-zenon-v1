package chain

import (
	"bytes"
	"context"
	"errors"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

func TestAccountPoolPriceGraceAdmissionAndForkPriority(t *testing.T) {
	ap := NewAccountPool(nil)
	alice := testUserAddr(101)
	bob := testUserAddr(102)
	ma := types.HashHeight{Hash: testHash(1), Height: 1}

	// Exact testnet scenario: parent pF=1194 (25,074 fused for 21,000 base),
	// frontier pF=1240 (requires 26,040 fused).
	blk1194 := makePricedSendBlock(alice, bob, 1, types.ZeroHash, ma, 25_074, 0, 21_000, 25_074, 1)

	// 1. Strict RPC path (no grace) MUST reject 25,074 at frontier pF=1240.
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: blk1194}, true, 1240, 1000); !errors.Is(err, pow.ErrBlockPriceTooSmall) {
		t.Fatalf("strict add err = %v, want pow.ErrBlockPriceTooSmall", err)
	}
	if ap.UncommittedAccountCount() != 0 {
		t.Fatalf("rejected strict block polluted pool: accounts=%d", ap.UncommittedAccountCount())
	}

	// 2. Block underpriced against BOTH frontier (1240, 1000) AND parent grace (1194, 1000) MUST reject.
	blkUnderBoth := makePricedSendBlock(alice, bob, 1, types.ZeroHash, ma, 25_073, 0, 21_000, 25_073, 2)
	grace := PriceGrace{FusionPrice: 1194, WorkPrice: 1000}
	if err := ap.AddAccountBlockTransactionWithGrace(&AccountBlockTransaction{Block: blkUnderBoth}, true, 1240, 1000, grace); !errors.Is(err, pow.ErrBlockPriceTooSmall) {
		t.Fatalf("underpriced against both frontier and parent err = %v, want pow.ErrBlockPriceTooSmall", err)
	}

	// 3. Opposing price move: frontier=(1240, 1000), parent=(1194, 1100).
	// A mixed block with F=12_537 (50% of 1194-price) and W=10_500 (50% of 1000-price)
	// would pass component-wise min (1194, 1000), but passes NEITHER (1240, 1000) NOR (1194, 1100)!
	mixedInvalid := makePricedSendBlock(alice, bob, 1, types.ZeroHash, ma, 12_537, 10_500*pow.PoWDifficultyPerPlasma, 21_000, 23_037, 3)
	if pow.ValidPrice(mixedInvalid.FusedPlasma, mixedInvalid.Difficulty, 21_000, 1240, 1000, true) ||
		pow.ValidPrice(mixedInvalid.FusedPlasma, mixedInvalid.Difficulty, 21_000, 1194, 1100, true) {
		t.Fatal("test setup failed: mixed block must fail both frontier and parent")
	}
	if err := ap.AddAccountBlockTransactionWithGrace(&AccountBlockTransaction{Block: mixedInvalid}, true, 1240, 1000, PriceGrace{FusionPrice: 1194, WorkPrice: 1100}); !errors.Is(err, pow.ErrBlockPriceTooSmall) {
		t.Fatalf("mixed block invalid on both frontier & parent err = %v, want pow.ErrBlockPriceTooSmall", err)
	}

	// 4. Gossip path with parent grace (1194, 1000) MUST admit 25,074 at frontier (1240, 1000).
	if err := ap.AddAccountBlockTransactionWithGrace(&AccountBlockTransaction{Block: blk1194}, true, 1240, 1000, grace); err != nil {
		t.Fatalf("parent-grace add failed: %v", err)
	}
	if !ap.HasUncommittedBlock(alice, blk1194.Identifier()) {
		t.Fatal("HasUncommittedBlock = false after parent-grace admission")
	}

	// 5. Case-2 competing fork replacement MUST evaluate HigherPrice strictly
	// against primary frontier (pF, pW), NOT against grace prices!
	// Frontier=(2000, 1000), parent grace=(1000, 2000).
	// Existing block at h=1 (carol): pure PoW W=30_000 (priceValue at frontier = 30_000 * 2000 = 60M; at grace = 30_000 * 1000 = 30M).
	// Competing block at h=1 (carol): pure Fusion F=45_000 (priceValue at frontier = 45_000 * 1000 = 45M < 60M; at grace = 45_000 * 2000 = 90M > 30M).
	// At primary frontier (2000, 1000), PoW (60M) beats Fusion (45M), so Fusion MUST lose with ErrBlockPriceWorse!
	carol := testUserAddr(103)
	powBlk := makePricedSendBlock(carol, bob, 1, types.ZeroHash, ma, 0, 30_000*pow.PoWDifficultyPerPlasma, 21_000, 30_000, 10)
	fusedBlk := makePricedSendBlock(carol, bob, 1, types.ZeroHash, ma, 45_000, 0, 21_000, 45_000, 11)
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: powBlk}, true, 2000, 1000); err != nil {
		t.Fatalf("add powBlk: %v", err)
	}
	err := ap.AddAccountBlockTransactionWithGrace(&AccountBlockTransaction{Block: fusedBlk}, true, 2000, 1000, PriceGrace{FusionPrice: 1000, WorkPrice: 2000})
	if !errors.Is(err, pow.ErrBlockPriceWorse) {
		t.Fatalf("Case-2 competing fork with opposing grace err = %v, want pow.ErrBlockPriceWorse", err)
	}

	// 6. AdmitAccountBlockTransactionWithGrace respects LUP-196 reorg fence.
	dave := testUserAddr(104)
	daveBlk := makePricedSendBlock(dave, bob, 1, types.ZeroHash, ma, 25_074, 0, 21_000, 25_074, 20)
	snap := ap.BeginReorgWindow()
	err = ap.AdmitAccountBlockTransactionWithGrace(context.Background(), AdmissionWaitPolicy{NoWait: true}, func(admit AdmitWithGraceFunc) error {
		return admit(&AccountBlockTransaction{Block: daveBlk}, true, 1240, 1000, grace)
	})
	if !errors.Is(err, ErrAccountPoolReorgInProgress) {
		t.Fatalf("grace admission under open reorg window err = %v, want ErrAccountPoolReorgInProgress", err)
	}
	ap.EndReorgWindow(snap)
	err = ap.AdmitAccountBlockTransactionWithGrace(context.Background(), AdmissionWaitPolicy{NoWait: true}, func(admit AdmitWithGraceFunc) error {
		return admit(&AccountBlockTransaction{Block: daveBlk}, true, 1240, 1000, grace)
	})
	if err != nil {
		t.Fatalf("grace admission after EndReorgWindow failed: %v", err)
	}
	if !ap.HasUncommittedBlock(dave, daveBlk.Identifier()) {
		t.Fatal("dave block missing after fenced grace admission")
	}
}

func TestAccountPoolUncommittedUserBlockTTLEvictionAndProgress(t *testing.T) {
	eng := storage.NewMemEngine()
	defer eng.Close()
	vs, err := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	defer vs.Close()

	// Commit heights 1..5 in NomStore.
	commitEmpty := func(h uint64) {
		t.Helper()
		var mh types.Hash
		mh[0] = 0x55
		mh[31] = byte(h)
		if err := vs.Add(h, mh, storage.NewPatch()); err != nil {
			t.Fatalf("vs.Add(%d): %v", h, err)
		}
	}
	for h := uint64(1); h <= 5; h++ {
		commitEmpty(h)
	}

	const testTTL = 10
	ap := NewAccountPoolWithConfig(AccountPoolConfig{
		Stable:                  vs,
		UncommittedUserBlockTTL: testTTL,
	})

	var evictedMu []types.Address
	var evictedHashes []types.Hash
	ap.RegisterListener(&funcAccountListener{
		onDelete: func(addr types.Address, blk *nom.AccountBlock) {
			evictedMu = append(evictedMu, addr)
			evictedHashes = append(evictedHashes, blk.Hash)
		},
	})

	alice := testUserAddr(201)
	carol := testUserAddr(202)
	bob := testUserAddr(203)
	ma := types.HashHeight{Hash: testHash(1), Height: 1}

	// Read misses must never pollute ap.managers.
	if ap.HasAnyUncommitted() {
		t.Fatal("HasAnyUncommitted = true on empty pool")
	}
	if ap.HasUncommittedBlock(alice, types.HashHeight{Hash: testHash(9), Height: 1}) {
		t.Fatal("HasUncommittedBlock = true on miss")
	}
	if got := ap.SnapshotUncommittedUserBlocks(alice, 4); len(got) != 0 {
		t.Fatalf("SnapshotUncommittedUserBlocks miss len = %d", len(got))
	}
	if ap.UncommittedAccountCount() != 0 {
		t.Fatalf("read misses polluted ap.managers: %d", ap.UncommittedAccountCount())
	}

	// Admit at height 5:
	//   - alice: stalled chain h=1, h=2
	//   - carol: chain h=1, h=2 (will confirm h=1 at height 10!)
	//   - PlasmaContract (embedded): h=1 (must NEVER TTL-evict!)
	a1 := makePricedSendBlock(alice, bob, 1, types.ZeroHash, ma, 21_000, 0, 21_000, 21_000, 1)
	a2 := makePricedSendBlock(alice, bob, 2, a1.Hash, ma, 21_000, 0, 21_000, 21_000, 2)
	c1 := makePricedSendBlock(carol, bob, 1, types.ZeroHash, ma, 21_000, 0, 21_000, 21_000, 3)
	c2 := makePricedSendBlock(carol, bob, 2, c1.Hash, ma, 21_000, 0, 21_000, 21_000, 4)
	emb1 := makeReceiveBlock(types.PlasmaContract, 1, types.ZeroHash, ma, testHash(0xaa))

	for _, b := range []*nom.AccountBlock{a1, a2, c1, c2, emb1} {
		if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: b}, false, 1000, 1000); err != nil {
			t.Fatalf("add %s@%d: %v", b.Address, b.Height, err)
		}
	}

	if !ap.HasAnyUncommitted() {
		t.Fatal("HasAnyUncommitted = false after inserts")
	}
	userAddrs := ap.GetAllUncommittedUserAddresses()
	if len(userAddrs) != 2 {
		t.Fatalf("GetAllUncommittedUserAddresses len = %d, want 2 (embedded excluded)", len(userAddrs))
	}
	aMeta := ap.SnapshotUncommittedUserBlocks(alice, 8)
	if len(aMeta) != 2 || aMeta[0].AdmittedAtHeight != 5 || aMeta[1].AdmittedAtHeight != 5 {
		t.Fatalf("alice meta = %+v, want 2 entries admitted at height 5", aMeta)
	}

	// Capture full snapshot before confirming carol h=1 so we can also test Snapshot/Restore.
	fullSnap := ap.SnapshotUncommitted()

	// At height 10: carol confirms h=1 -> carol's headSinceHeight advances from 5 to 10!
	for h := uint64(6); h <= 10; h++ {
		commitEmpty(h)
	}
	batches := ap.reconcileMomentumCommittedAt([]*nom.AccountBlock{c1}, 10)
	ap.notifyDeletionBatches(batches)
	evictedMu = nil
	evictedHashes = nil

	// Through height 14 (5 + 10 - 1): nothing expires yet.
	if n := ap.PruneExpiredUncommitted(14); n != 0 {
		t.Fatalf("PruneExpiredUncommitted(14) = %d, want 0", n)
	}

	// At height 15 (5 + 10): alice (headSince=5) MUST be evicted (a2, a1),
	// while carol (headSince=10 -> expires at 20) and PlasmaContract (embedded) MUST remain!
	if n := ap.PruneExpiredUncommitted(15); n != 2 {
		t.Fatalf("PruneExpiredUncommitted(15) = %d, want 2 (alice h=1,2)", n)
	}
	if ap.HasUncommittedBlocks(alice) {
		t.Fatal("alice should have been TTL-evicted at height 15")
	}
	if !ap.HasUncommittedBlock(carol, c2.Identifier()) {
		t.Fatal("carol h=2 should survive at height 15 because head advanced at height 10")
	}
	if !ap.HasUncommittedBlock(types.PlasmaContract, emb1.Identifier()) {
		t.Fatal("embedded PlasmaContract block must never be TTL-evicted")
	}
	if len(evictedMu) != 2 || evictedMu[0] != alice || evictedMu[1] != alice {
		t.Fatalf("evicted listener addrs = %v, want [alice, alice]", evictedMu)
	}
	if !bytes.Equal(evictedHashes[0][:], a2.Hash[:]) || !bytes.Equal(evictedHashes[1][:], a1.Hash[:]) {
		t.Fatalf("evicted listener hashes = %v, want [a2, a1]", evictedHashes)
	}

	// At height 19: carol still survives.
	if n := ap.PruneExpiredUncommitted(19); n != 0 {
		t.Fatalf("PruneExpiredUncommitted(19) = %d, want 0", n)
	}
	// At height 20 (10 + 10): carol expires; embedded PlasmaContract still survives even at height 500!
	if n := ap.PruneExpiredUncommitted(20); n != 1 {
		t.Fatalf("PruneExpiredUncommitted(20) = %d, want 1 (carol h=2)", n)
	}
	if ap.HasUncommittedBlocks(carol) {
		t.Fatal("carol should have been TTL-evicted at height 20")
	}
	if n := ap.PruneExpiredUncommitted(500); n != 0 {
		t.Fatalf("PruneExpiredUncommitted(500) = %d, want 0 (only embedded remains)", n)
	}
	if !ap.HasUncommittedBlock(types.PlasmaContract, emb1.Identifier()) {
		t.Fatal("embedded block disappeared at height 500")
	}

	// Restore fullSnap (captured at height 5) -> both alice and carol must have
	// headSinceHeight=5 restored and earliestExpiryHeight=15 recomputed!
	ap.RestoreUncommitted(fullSnap)
	if !ap.HasUncommittedBlock(alice, a1.Identifier()) || !ap.HasUncommittedBlock(carol, c1.Identifier()) {
		t.Fatal("RestoreUncommitted did not restore alice and carol")
	}
	if n := ap.PruneExpiredUncommitted(14); n != 0 {
		t.Fatalf("after restore, PruneExpiredUncommitted(14) = %d, want 0", n)
	}
	if n := ap.PruneExpiredUncommitted(15); n != 4 {
		t.Fatalf("after restore, PruneExpiredUncommitted(15) = %d, want 4 (alice 2 + carol 2)", n)
	}
}

func TestMomentumPoolAutomaticUncommittedTTLEviction(t *testing.T) {
	eng := storage.NewMemEngine()
	defer eng.Close()
	vs, err := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	defer vs.Close()

	const ttl = 4
	ap := NewAccountPoolWithConfig(AccountPoolConfig{
		Stable:                  vs,
		UncommittedUserBlockTTL: ttl,
	})
	mp, err := NewMomentumPool(MomentumPoolConfig{
		NomStore:    vs,
		AccountPool: ap,
	})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer mp.Close()

	commitEmptyMom := func(h uint64, prev types.Hash) *nom.Momentum {
		t.Helper()
		m := &nom.Momentum{
			Version:         1,
			ChainIdentifier: 1,
			PreviousHash:    prev,
			Height:          h,
			TimestampUnix:   1_700_000_000 + h*10,
		}
		m.Hash = m.ComputeHash()
		if err := mp.AddMomentumTransaction(&MomentumTransaction{
			Detailed: &nom.DetailedMomentum{Momentum: m},
			Changes:  storage.NewPatch(),
		}); err != nil {
			t.Fatalf("AddMomentumTransaction(%d): %v", h, err)
		}
		return m
	}

	m1 := commitEmptyMom(1, types.ZeroHash)
	m2 := commitEmptyMom(2, m1.Hash)

	var deletedAddrs []types.Address
	ap.RegisterListener(&funcAccountListener{
		onDelete: func(addr types.Address, _ *nom.AccountBlock) {
			// Verify Unlock-Before-Callback Law: listener may safely acquire
			// AccountPool.RLock without deadlocking!
			_ = ap.UncommittedBlockCount()
			deletedAddrs = append(deletedAddrs, addr)
		},
	})

	alice := testUserAddr(211)
	bob := testUserAddr(212)
	a1 := makePricedSendBlock(alice, bob, 1, types.ZeroHash, m1.Identifier(), 21_000, 0, 21_000, 21_000, 1)
	a2 := makePricedSendBlock(alice, bob, 2, a1.Hash, m1.Identifier(), 21_000, 0, 21_000, 21_000, 2)
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: a1}, false, 1000, 1000); err != nil {
		t.Fatalf("add a1: %v", err)
	}
	if err := ap.AddAccountBlockTransaction(&AccountBlockTransaction{Block: a2}, false, 1000, 1000); err != nil {
		t.Fatalf("add a2: %v", err)
	}

	// Admitted at height 2, TTL = 4 -> survives through heights 3, 4, 5; automatically evicted at height 6!
	prev := m2.Hash
	for h := uint64(3); h <= 5; h++ {
		m := commitEmptyMom(h, prev)
		prev = m.Hash
		if !ap.HasUncommittedBlock(alice, a1.Identifier()) {
			t.Fatalf("alice evicted prematurely at height %d", h)
		}
	}
	_ = commitEmptyMom(6, prev)
	if ap.HasUncommittedBlocks(alice) {
		t.Fatal("MomentumPool commit at height 6 (2 + TTL=4) did not automatically evict stalled alice chain")
	}
	if len(deletedAddrs) != 2 || deletedAddrs[0] != alice || deletedAddrs[1] != alice {
		t.Fatalf("deleted listener events = %v, want [alice, alice]", deletedAddrs)
	}
}
