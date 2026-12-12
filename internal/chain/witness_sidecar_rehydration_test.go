package chain_test

import (
	"bytes"
	"encoding/binary"
	"errors"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/storage/pebble"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

func makeTestV2Block(t *testing.T, height uint64, prev types.Hash, ma types.HashHeight, sigByte byte) *nom.AccountBlock {
	t.Helper()
	pk := make([]byte, crypto.WireMLDSA44PubSize)
	pk[0] = crypto.AlgMLDSA44
	for i := 1; i < len(pk); i++ {
		pk[i] = byte((i*29 + 5) & 0xff)
	}
	sig := make([]byte, crypto.WireMLDSA44SigSize)
	sig[0] = crypto.AlgMLDSA44
	for i := 1; i < len(sig); i++ {
		sig[i] = sigByte ^ byte(i&0xff)
	}
	proof := make([]byte, 256)
	proof[0] = crypto.AlgProofWHIRSha3V1
	for i := 1; i < len(proof); i++ {
		proof[i] = sigByte + byte(i)
	}
	equix := bytes.Repeat([]byte{sigByte}, crypto.EquiXSolutionSize)
	addr, err := types.DerivePQAddressFromWire(pk)
	if err != nil {
		t.Fatalf("DerivePQAddressFromWire: %v", err)
	}

	desc := &nom.AccountBlock{
		Version:              2,
		ChainIdentifier:      1,
		BlockType:            nom.BlockTypeContractSend,
		Height:               height,
		Address:              types.AuthRegistryContract,
		ToAddress:            addr,
		TokenStandard:        types.ZnnTokenStandard,
		MomentumAcknowledged: ma,
		ChangesHash:          types.Hash{0x77},
	}
	desc.Hash = desc.ComputeHash()

	blk := &nom.AccountBlock{
		Version:              2,
		ChainIdentifier:      1,
		BlockType:            nom.BlockTypeUserSend,
		PreviousHash:         prev,
		Height:               height,
		MomentumAcknowledged: ma,
		Address:              addr,
		ToAddress:            types.AuthRegistryContract,
		Amount:               common.FromUint64(1000),
		TokenStandard:        types.ZnnTokenStandard,
		DescendantBlocks:     []*nom.AccountBlock{desc},
		Data:                 []byte{0xeb, 0x35, 0xf1, 0x42},
		FusedPlasma:          52_500,
		Difficulty:           1 << 16,
		Nonce:                nom.Nonce{Data: [8]byte{1, 2, 3, 4, 5, 6, 7, 8}},
		BasePlasma:           73_500,
		TotalPlasma:          126_000,
		ChangesHash:          types.Hash{0xaa},
		PublicKey:            pk,
		Signature:            sig,
		ProofWitness:         proof,
		EquiXSolution:        equix,
	}
	blk.Hash = blk.ComputeHash()
	return blk
}

func buildMomentumTxWithBlocks(t *testing.T, parentMS *chain.MomentumStore, height uint64, prev types.Hash, stateRoot types.Hash, blocks []*nom.AccountBlock) *chain.MomentumTransaction {
	t.Helper()
	ov := storage.NewFlatOverlay(parentMS.KVReader(), nil, nil)
	ms := chain.NewMomentumStoreOverlay(ov, nil, nil)
	ms.SetWitnessReader(parentMS.WitnessReader())

	for _, blk := range blocks {
		acctOv := storage.NewFlatOverlay(ms.GetAccountStore(blk.Address).KVReader(), nil, nil)
		as := chain.NewAccountStoreOverlay(blk.Address, acctOv)
		if err := as.SetFrontier(blk); err != nil {
			t.Fatalf("SetFrontier: %v", err)
		}
		if err := ms.ApplyAccountBlockCommit(blk, acctOv.Changes(), height); err != nil {
			t.Fatalf("ApplyAccountBlockCommit: %v", err)
		}
	}

	changes := ms.MomentumChanges()
	m := &nom.Momentum{
		Version:         3,
		ChainIdentifier: 1,
		PreviousHash:    prev,
		Height:          height,
		TimestampUnix:   1_700_000_000 + height*10,
		Content:         nom.NewMomentumContent(blocks),
		ChangesHash:     changes.PatchHash(),
		NextFusionPrice: 1,
		NextWorkPrice:   1,
		StateRoot:       stateRoot,
	}
	m.Hash = m.ComputeHash()
	return &chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{
			Momentum:      m,
			AccountBlocks: blocks,
		},
		Changes: changes,
	}
}

func TestWitnessSidecarPersistenceRehydrationAndHedgedForkReorg(t *testing.T) {
	t.Parallel()

	pebDB, err := pebble.Open(t.TempDir(), pebble.DefaultConfig(nil))
	if err != nil {
		t.Fatalf("pebble.Open: %v", err)
	}
	defer func() { _ = pebDB.Close() }()
	eng := pebDB.AsKVEngine()

	opts := storage.DefaultVersionedOptions()
	opts.KnownNewKey = storage.IsNomKnownNewKey
	vs, err := storage.NewVersionedStore(eng, opts)
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	defer func() { _ = vs.Close() }()

	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{NomStore: vs})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer func() { _ = mp.Close() }()

	// Commit Genesis Momentum (Height 1).
	m1 := &nom.Momentum{
		Version:         1,
		ChainIdentifier: 1,
		Height:          1,
		TimestampUnix:   1_700_000_000,
		ChangesHash:     storage.NewPatch().PatchHash(),
	}
	m1.Hash = m1.ComputeHash()
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m1},
		Changes:  storage.NewPatch(),
	}); err != nil {
		t.Fatalf("AddMomentumTransaction(1): %v", err)
	}

	// Commit Height 2 with AccountBlock v2 (Witness_A, sigByte = 0x11).
	ms1, rel1 := mp.GetFrontierMomentumStore()
	blk2A := makeTestV2Block(t, 1, types.ZeroHash, m1.Identifier(), 0x11)
	tx2A := buildMomentumTxWithBlocks(t, ms1, 2, m1.Hash, types.Hash{0x02}, []*nom.AccountBlock{blk2A})
	rel1()

	if err := mp.AddMomentumTransaction(tx2A); err != nil {
		t.Fatalf("AddMomentumTransaction(2A): %v", err)
	}

	// 1. Verify raw [0x55][0x03][addr][0x02][be_u64(1)] on Pebble stores the STRIPPED body + tag 26!
	var physKey [1 + 1 + types.AddressSize + 9]byte
	physKey[0] = storage.PrefixFrontier
	acctPref := chain.AccountStorePrefix(blk2A.Address)
	copy(physKey[1:22], acctPref[:])
	physKey[22] = chain.PrefixEntryByHeight
	binary.BigEndian.PutUint64(physKey[23:31], 1)

	rawStored, closer, err := eng.Get(physKey[:])
	if err != nil {
		t.Fatalf("eng.Get([0x02]): %v", err)
	}
	storedCopy := append([]byte(nil), rawStored...)
	_ = closer.Close()

	wantStripped, err := blk2A.SerializeStrippedBodyProto()
	if err != nil {
		t.Fatalf("SerializeStrippedBodyProto: %v", err)
	}
	if !bytes.Equal(storedCopy, wantStripped) {
		t.Fatal("on-disk [0x02] entry did not match stripped-body Protobuf")
	}

	// 2. Verify AccountStore.ByHeight / ByHash / MoreByHeight transparently rehydrate full witness!
	ms2, rel2 := mp.GetFrontierMomentumStore()
	gotByHeight, err := ms2.GetAccountStore(blk2A.Address).ByHeight(1)
	if err != nil {
		rel2()
		t.Fatalf("ByHeight(1): %v", err)
	}
	if !blk2A.EqualBytes(gotByHeight) || gotByHeight.HasStoredWitnessCommitment {
		rel2()
		t.Fatal("ByHeight(1) did not rehydrate full v2 witness bytes")
	}
	gotByHash, err := ms2.GetAccountStore(blk2A.Address).ByHash(blk2A.Hash)
	if err != nil || !blk2A.EqualBytes(gotByHash) {
		rel2()
		t.Fatalf("ByHash: err=%v equal=%v", err, blk2A.EqualBytes(gotByHash))
	}
	gotMore, err := ms2.GetAccountStore(blk2A.Address).MoreByHeight(1, 5)
	rel2()
	if err != nil || len(gotMore) != 1 || !blk2A.EqualBytes(gotMore[0]) {
		t.Fatalf("MoreByHeight: len=%d err=%v", len(gotMore), err)
	}

	// 3. Hedged-signature fork + Pop/PopTo reorg safety:
	// Build blk2B with the EXACT SAME header Hash as blk2A, but a different hedged signature (0x99)!
	blk2B := makeTestV2Block(t, 1, types.ZeroHash, m1.Identifier(), 0x99)
	if blk2B.Hash != blk2A.Hash {
		t.Fatalf("blk2B.Hash (%s) != blk2A.Hash (%s)", blk2B.Hash, blk2A.Hash)
	}
	if blk2B.WitnessCommitment() == blk2A.WitnessCommitment() {
		t.Fatal("blk2B and blk2A unexpectedly had identical WitnessCommitment")
	}

	// Extend chain A to height 3 via CommitCoalescedBatch with blk3, then PopTo(1),
	// commit Fork B (overwriting primary [0x11]||H with Witness_B), PopTo(1), and
	// re-verify that historical/restored views for BOTH W_A and W_B remain intact!
	ms2For3, rel2For3 := mp.GetFrontierMomentumStore()
	blk3A := makeTestV2Block(t, 2, blk2A.Hash, tx2A.Detailed.Momentum.Identifier(), 0x33)
	tx3A := buildMomentumTxWithBlocks(t, ms2For3, 3, tx2A.Detailed.Momentum.Hash, types.Hash{0x03}, []*nom.AccountBlock{blk3A})
	rel2For3()

	bc, err := vs.NewBatchCommitter()
	if err != nil {
		t.Fatalf("NewBatchCommitter: %v", err)
	}
	full3Patch := tx3A.Changes.Clone()
	m3Bytes, _ := tx3A.Detailed.Momentum.SerializeProto()
	full3Patch.Put([]byte{chain.KeyFrontierIdentifier}, nom.SerializeHashHeightProto(tx3A.Detailed.Momentum.Identifier()))
	var h3HashKey [33]byte
	h3HashKey[0] = chain.PrefixHeightByHash
	copy(h3HashKey[1:], tx3A.Detailed.Momentum.Hash[:])
	var h3Val [8]byte
	binary.BigEndian.PutUint64(h3Val[:], 3)
	var h3Key [9]byte
	h3Key[0] = chain.PrefixEntryByHeight
	copy(h3Key[1:], h3Val[:])
	full3Patch.Put(h3HashKey[:], h3Val[:])
	full3Patch.Put(h3Key[:], m3Bytes)
	if err := bc.Stage(3, tx3A.Detailed.Momentum.Hash, full3Patch); err != nil {
		t.Fatalf("bc.Stage(3): %v", err)
	}
	ev, err := mp.CommitCoalescedBatch(bc, []chain.CoalescedMomentumItem{{
		Detailed:  tx3A.Detailed,
		FullPatch: full3Patch,
	}})
	if err != nil {
		t.Fatalf("CommitCoalescedBatch(3): %v", err)
	}
	ev.Notify()

	// M-2: Verify blk3A committed via CommitCoalescedBatch (bc.StageSidecars) rehydrates cleanly!
	ms3AfterBatch, rel3AfterBatch := mp.GetFrontierMomentumStore()
	got3A, err3A := ms3AfterBatch.GetAccountStore(blk3A.Address).ByHeight(2)
	rel3AfterBatch()
	if err3A != nil || !blk3A.EqualBytes(got3A) || got3A.HasStoredWitnessCommitment {
		t.Fatalf("CommitCoalescedBatch blk3A ByHeight(2) failed to rehydrate: err=%v equal=%v", err3A, blk3A.EqualBytes(got3A))
	}
	// Verify empty-witness v2 descendant of blk3A emitted ZERO [0x11] records while still rehydrating!
	descHash := blk3A.DescendantBlocks[0].Hash
	var descSCKey [1 + types.HashSize]byte
	descSCKey[0] = storage.PrefixWitnessSidecar
	copy(descSCKey[1:], descHash[:])
	if _, c, dErr := eng.Get(descSCKey[:]); !errors.Is(dErr, storage.ErrNotFound) {
		if c != nil {
			_ = c.Close()
		}
		t.Fatalf("empty-witness v2 descendant unexpectedly wrote a [0x11] record (L-6/H-1): err=%v", dErr)
	}

	// Historical GetMomentumStoreAt(height=2) must also rehydrate blk2A!
	hist2, relHist2, err := mp.GetMomentumStoreAt(tx2A.Detailed.Momentum.Identifier())
	if err != nil {
		t.Fatalf("GetMomentumStoreAt(2): %v", err)
	}
	histBlk2A, err := hist2.GetAccountStore(blk2A.Address).ByHeight(1)
	relHist2()
	if err != nil || !blk2A.EqualBytes(histBlk2A) {
		t.Fatalf("historical ByHeight(1) failed to rehydrate blk2A: err=%v", err)
	}

	// Now suppose height 3 instead included another block or we rollback to 1 and commit Fork B (Witness_B),
	// overwriting [0x11]||blk2A.Hash with Witness_B while pinning histViewA before Pop!
	pinnedMS2A, relPinned2A, err := mp.GetMomentumStoreAt(tx2A.Detailed.Momentum.Identifier())
	if err != nil {
		t.Fatalf("pin GetMomentumStoreAt(2A): %v", err)
	}
	defer relPinned2A()

	if err := mp.RollbackTo(1); err != nil {
		t.Fatalf("RollbackTo(1): %v", err)
	}
	ms1Again, rel1Again := mp.GetFrontierMomentumStore()
	tx2B := buildMomentumTxWithBlocks(t, ms1Again, 2, m1.Hash, types.Hash{0x2b}, []*nom.AccountBlock{blk2B})
	rel1Again()
	if err := mp.AddMomentumTransaction(tx2B); err != nil {
		t.Fatalf("AddMomentumTransaction(2B): %v", err)
	}

	// Frontier now serves Witness_B...
	ms2B, rel2B := mp.GetFrontierMomentumStore()
	got2B, err := ms2B.GetAccountStore(blk2B.Address).ByHeight(1)
	rel2B()
	if err != nil || !blk2B.EqualBytes(got2B) {
		t.Fatalf("Fork B ByHeight(1) mismatch: err=%v", err)
	}
	// ...AND even a fresh reader expecting W_A (via [0x11]||H||W_A) still recovers Witness_A!
	gotPinned2A, err := pinnedMS2A.GetAccountStore(blk2A.Address).ByHeight(1)
	if err != nil || !blk2A.EqualBytes(gotPinned2A) {
		t.Fatalf("pinned Fork A view clobbered by Fork B: err=%v", err)
	}
	// Even on a brand-new snapshot after Fork B committed, [0x11]||H||W_A preserved Witness_A!
	latestView := vs.AcquireView()
	wrLatest := nom.NewSidecarGetterWitnessReader(latestView)
	decA, okA, errA := wrLatest.GetWitnessSidecar(blk2A.Hash, blk2A.WitnessCommitment())
	latestView.Release()
	if errA != nil || !okA || !bytes.Equal(decA.Signature, blk2A.Signature) {
		t.Fatalf("64-byte fork-disambiguated witness W_A missing after Fork B overwrite: ok=%v err=%v", okA, errA)
	}

	// 4. Corrupting the [0x11] record on disk MUST fail closed with ErrCorruptEncoding!
	var scPhysKey [1 + types.HashSize]byte
	scPhysKey[0] = storage.PrefixWitnessSidecar
	copy(scPhysKey[1:], blk2B.Hash[:])
	var scPhysKey64 [1 + 2*types.HashSize]byte
	scPhysKey64[0] = storage.PrefixWitnessSidecar
	wcB := blk2B.WitnessCommitment()
	copy(scPhysKey64[1:33], blk2B.Hash[:])
	copy(scPhysKey64[33:65], wcB[:])

	corruptBatch := eng.NewBatch()
	_ = corruptBatch.Set(scPhysKey[:], []byte{0xff, 0x00})
	_ = corruptBatch.Set(scPhysKey64[:], []byte{0xff, 0x00})
	if err := corruptBatch.Commit(false); err != nil {
		corruptBatch.Close()
		t.Fatalf("corruptBatch.Commit: %v", err)
	}
	corruptBatch.Close()

	// Publish a fresh height so a new FrontierView snapshot sees the corrupted [0x11] bytes.
	msBefore3, relBefore3 := mp.GetFrontierMomentumStore()
	tx3Empty := buildMomentumTxWithBlocks(t, msBefore3, 3, tx2B.Detailed.Momentum.Hash, types.Hash{0x33}, nil)
	relBefore3()
	if err := mp.AddMomentumTransaction(tx3Empty); err != nil {
		t.Fatalf("AddMomentumTransaction(3 empty): %v", err)
	}

	msCorrupt, relCorrupt := mp.GetFrontierMomentumStore()
	defer relCorrupt()
	if _, err := msCorrupt.GetAccountStore(blk2B.Address).ByHeight(1); !errors.Is(err, chain.ErrCorruptEncoding) {
		t.Fatalf("ByHeight with corrupted [0x11] sidecar err = %v, want ErrCorruptEncoding", err)
	}
}

func TestH1StandaloneContractSendAndUncommittedPatchFilterWriteZeroSidecars(t *testing.T) {
	t.Parallel()

	eng := storage.NewMemEngine()
	defer func() { _ = eng.Close() }()
	opts := storage.DefaultVersionedOptions()
	opts.KnownNewKey = storage.IsNomKnownNewKey
	vs, err := storage.NewVersionedStore(eng, opts)
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	defer func() { _ = vs.Close() }()

	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{NomStore: vs})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer func() { _ = mp.Close() }()

	m1 := &nom.Momentum{
		Version:         1,
		ChainIdentifier: 1,
		Height:          1,
		TimestampUnix:   1_700_000_000,
		ChangesHash:     storage.NewPatch().PatchHash(),
	}
	m1.Hash = m1.ComputeHash()
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m1},
		Changes:  storage.NewPatch(),
	}); err != nil {
		t.Fatalf("AddMomentumTransaction(1): %v", err)
	}

	// Simulate H-1 exploit payload: standalone ContractSend (or unpatched block)
	// spoofed to Version=2 with attacker-chosen ProofWitness bytes while patch
	// only commits a Version=1 ContractReceive!
	spoofCS := &nom.AccountBlock{
		Version:         2,
		ChainIdentifier: 1,
		BlockType:       nom.BlockTypeContractSend,
		Height:          1,
		Address:         types.PlasmaContract,
		Hash:            types.Hash{0xde, 0xad, 0x01},
		PublicKey:       bytes.Repeat([]byte{0x01}, crypto.WireMLDSA44PubSize),
		Signature:       bytes.Repeat([]byte{0x01}, crypto.WireMLDSA44SigSize),
		ProofWitness:    append([]byte{crypto.AlgProofWHIRSha3V1}, bytes.Repeat([]byte{0xee}, 4096)...),
	}
	unpatchedUserV2 := makeTestV2Block(t, 1, types.ZeroHash, m1.Identifier(), 0x55)

	m2 := &nom.Momentum{
		Version:         1,
		ChainIdentifier: 1,
		PreviousHash:    m1.Hash,
		Height:          2,
		TimestampUnix:   1_700_000_010,
		ChangesHash:     storage.NewPatch().PatchHash(),
	}
	m2.Hash = m2.ComputeHash()
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{
			Momentum:      m2,
			AccountBlocks: []*nom.AccountBlock{spoofCS, unpatchedUserV2},
		},
		Changes: storage.NewPatch(), // neither block's tag-26 commitment is in fullPatch!
	}); err != nil {
		t.Fatalf("AddMomentumTransaction(2): %v", err)
	}

	it, err := eng.NewIter([]byte{storage.PrefixWitnessSidecar}, []byte{storage.PrefixWitnessSidecar + 1})
	if err != nil {
		t.Fatalf("eng.NewIter([0x11]): %v", err)
	}
	hasAny := it.First()
	_ = it.Close()
	if hasAny {
		t.Fatal("H-1 regression: [0x11] sidecar written for standalone ContractSend / unpatched v2 block!")
	}
}

func TestM1BlockPointerWitnessViewZeroCopyAndResetAllReclaimsSidecars(t *testing.T) {
	t.Parallel()

	eng := storage.NewMemEngine()
	defer func() { _ = eng.Close() }()
	vs, err := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	defer func() { _ = vs.Close() }()

	ap := chain.NewAccountPool(vs)

	// Build 128 uncommitted v2 blocks, each carrying a maximal 128 KiB ProofWitness (16 MiB total).
	const count = 128
	sharedProof := make([]byte, crypto.MaxSingleProofWitnessBytes)
	sharedProof[0] = crypto.AlgProofWHIRSha3V1
	pk := make([]byte, crypto.WireMLDSA44PubSize)
	pk[0] = crypto.AlgMLDSA44
	sig := make([]byte, crypto.WireMLDSA44SigSize)
	sig[0] = crypto.AlgMLDSA44
	addr, _ := types.DerivePQAddressFromWire(pk)

	var prev types.Hash
	blocks := make([]*nom.AccountBlock, count)
	for i := 0; i < count; i++ {
		blk := &nom.AccountBlock{
			Version:         2,
			ChainIdentifier: 1,
			BlockType:       nom.BlockTypeUserSend,
			PreviousHash:    prev,
			Height:          uint64(i + 1),
			Address:         addr,
			ToAddress:       types.AuthRegistryContract,
			TokenStandard:   types.ZnnTokenStandard,
			PublicKey:       pk,
			Signature:       sig,
			ProofWitness:    sharedProof,
		}
		blk.Hash = blk.ComputeHash()
		prev = blk.Hash
		blocks[i] = blk
		if err := ap.ForceAddAccountBlockTransaction(&chain.AccountBlockTransaction{
			Block:   blk,
			Changes: storage.NewPatch(),
		}); err != nil {
			t.Fatalf("ForceAdd #%d: %v", i+1, err)
		}
	}

	// M-1: Acquiring 50 frontier views over 128 x 128 KiB uncommitted v2 blocks
	// without reading every witness must finish in milliseconds (zero upfront proof copy/hash).
	start := time.Now()
	for iter := 0; iter < 50; iter++ {
		as, rel := ap.GetFrontierAccountStore(addr)
		hh, err := as.Identifier()
		rel()
		if err != nil || hh.Height != count {
			t.Fatalf("Identifier() = (%v, %v), want height %d", hh, err, count)
		}
	}
	if elapsed := time.Since(start); elapsed > 250*time.Millisecond {
		t.Fatalf("M-1 regression: 50 GetFrontierAccountStore views took %v (expected lazy zero-copy pointer reader)", elapsed)
	}

	// Lazy ByHeight on uncommitted height MUST still rehydrate full 128 KiB ProofWitness!
	asMid, relMid, err := ap.GetAccountStore(addr, blocks[63].Identifier())
	if err != nil || asMid == nil {
		t.Fatalf("GetAccountStore(64): as=%v err=%v", asMid, err)
	}
	got64, err := asMid.ByHeight(64)
	relMid()
	if err != nil || !blocks[63].EqualBytes(got64) {
		t.Fatalf("uncommitted AccountPool ByHeight(64) failed to rehydrate 128 KiB ProofWitness: err=%v", err)
	}

	// L-9: SetWitnessReader on writable AccountStore overlay must NOT discard staged witnesses.
	ov := storage.NewFlatOverlay(storage.NewMemEngine(), nil, nil)
	wAS := chain.NewAccountStoreOverlay(addr, ov)
	if err := wAS.SetFrontier(blocks[0]); err != nil {
		t.Fatalf("SetFrontier: %v", err)
	}
	wAS.SetWitnessReader(nom.NewWitnessMemStore(nil))
	gotOverlay0, err := wAS.ByHeight(1)
	if err != nil || !blocks[0].EqualBytes(gotOverlay0) {
		t.Fatalf("L-9 regression: SetWitnessReader discarded staged overlay witness: err=%v", err)
	}

	// L-7: VersionedStore.ResetAll() must wipe [0x11] sidecars completely.
	if err := vs.AddWithSidecars(1, types.Hash{0x01}, storage.NewPatch(), []storage.SidecarEntry{{
		RelKey: blocks[0].Hash[:],
		Value:  []byte{0x01, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0},
	}}); err != nil {
		t.Fatalf("AddWithSidecars: %v", err)
	}
	if err := vs.ResetAll(); err != nil {
		t.Fatalf("ResetAll: %v", err)
	}
	it, err := eng.NewIter([]byte{storage.PrefixWitnessSidecar}, []byte{storage.PrefixWitnessSidecar + 1})
	if err != nil {
		t.Fatalf("NewIter: %v", err)
	}
	rem := it.First()
	_ = it.Close()
	if rem {
		t.Fatal("L-7 regression: VersionedStore.ResetAll() left [0x11] records behind")
	}
}

func TestCollectPatchVerifiedWitnessSidecarWritesEnforcesNonEmptyAllowlistMembership(t *testing.T) {
	t.Parallel()

	ma := types.HashHeight{Hash: types.Hash{0xaa}, Height: 1}
	legit := makeTestV2Block(t, 1, types.ZeroHash, ma, 0x11)
	attacker1 := makeTestV2Block(t, 2, legit.Hash, ma, 0x22)
	attacker2 := makeTestV2Block(t, 3, attacker1.Hash, ma, 0x33)
	tamperedSameHash := legit.Copy()
	tamperedSameHash.Signature = append([]byte(nil), legit.Signature...)
	tamperedSameHash.Signature[5] ^= 0xff

	// Build a patch that commits ONLY legit's stripped [0x03]||addr||[0x02] record!
	strippedLegit, err := legit.SerializeStrippedBodyProto()
	if err != nil {
		t.Fatalf("SerializeStrippedBodyProto: %v", err)
	}
	patch := storage.NewPatch()
	acctKey := make([]byte, 0, 1+types.AddressSize+1+8)
	acctKey = append(acctKey, 0x03)
	acctKey = append(acctKey, legit.Address[:]...)
	acctKey = append(acctKey, 0x02)
	acctKey = binary.BigEndian.AppendUint64(acctKey, legit.Height)
	patch.Put(acctKey, strippedLegit)

	// Mix legit with uncommitted attacker v2 blocks AND a same-Hash forged-witness copy in both orders.
	for _, order := range [][]*nom.AccountBlock{
		{legit, attacker1, attacker2, tamperedSameHash},
		{tamperedSameHash, attacker2, attacker1, legit},
	} {
		entries, err := nom.CollectPatchVerifiedWitnessSidecarWrites(order, []*storage.Patch{patch}, nil)
		if err != nil {
			t.Fatalf("CollectPatchVerifiedWitnessSidecarWrites: %v", err)
		}
		if len(entries) != 1 {
			t.Fatalf("got %d sidecar entries, want exactly 1 (non-empty allowlist membership failed!)", len(entries))
		}
		if !bytes.Equal(entries[0].RelKey, legit.Hash[:]) {
			t.Fatalf("emitted sidecar key %x != legit %x", entries[0].RelKey, legit.Hash[:])
		}
		ws, err := nom.DecodeWitnessSidecar(entries[0].Value)
		if err != nil || ws.Commitment != legit.WitnessCommitment() {
			t.Fatalf("emitted sidecar commitment mismatch: err=%v", err)
		}
	}
}
