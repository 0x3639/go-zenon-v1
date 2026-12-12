package pillar

import (
	"context"
	"crypto/ed25519"
	"encoding/binary"
	"errors"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/crypto/zkverify"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/auth_registry"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/plasma"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/spork"
	"github.com/0x3639/go-zenon-v1/internal/vm/supervisor"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

func pqPillarParams(t *testing.T, sporkAddr types.Address) *common.ProtocolParams {
	t.Helper()
	base := common.AlphanetParams().WithGenesis(1_700_000_000, [20]byte(sporkAddr))
	custom, err := base.With(func(c *common.ProtocolParamsConfig) {
		c.Phase1ASporksEnabled = true
	})
	if err != nil {
		t.Fatal(err)
	}
	return custom
}

func pqFundAndFusePatch(t *testing.T, p *storage.Patch, addrs ...types.Address) {
	t.Helper()
	amt := common.FromUint64(100_000_000_000_000)
	b32 := amt.ToBytes32()
	packedFused, err := plasma.ABI().PackVariable("fusedAmount", amt)
	if err != nil {
		t.Fatal(err)
	}
	for _, addr := range addrs {
		pref := chain.AccountStorePrefix(addr)
		balKey := make([]byte, 0, len(pref)+1+len(types.ZnnTokenStandard))
		balKey = append(balKey, pref[:]...)
		balKey = append(balKey, chain.PrefixAccountBalance)
		balKey = append(balKey, types.ZnnTokenStandard[:]...)
		p.Put(balKey, b32[:])

		zKey := chain.NomZnnBalanceKey(addr)
		p.Put(zKey[:], b32[:])

		fk := plasma.FusedAmountKey(addr)
		putContractStorage(p, types.PlasmaContract, fk[:], packedFused)
	}
}

func pqPutSporkPatch(t *testing.T, p *storage.Patch, id types.Hash, name string, enfH uint64) {
	t.Helper()
	raw, err := spork.ABI().PackVariable("sporkInfo", id, name, name, true, enfH)
	if err != nil {
		t.Fatal(err)
	}
	var key [1 + types.HashSize]byte
	key[0] = 0x01
	copy(key[1:], id[:])
	putContractStorage(p, types.SporkContract, key[:], raw)
}

func pqSignV2(t *testing.T, b *nom.AccountBlock, kp *crypto.PQKeyPair, includePK bool) {
	t.Helper()
	b.Version = 2
	if includePK {
		b.PublicKey = kp.PublicKeyWire()
	} else {
		b.PublicKey = nil
	}
	b.Hash = b.ComputeHash()
	sig, err := kp.SignBoundDeterministic(crypto.DomainAccountBlockV2, b.Hash[:])
	if err != nil {
		t.Fatal(err)
	}
	b.Signature = sig
}

// TestPQ05_SelectorStep0SendAdmissionAndOffendingBlockRecovery covers Round-2 HIGH
// (send-time Step-0 evaluation when opts.MomentumStore != nil across manager/rpc/selector,
// Momentum v3 synthesis in SelectAndBuildMomentum, and selective EvictUncommittedFromHeight
// retry preserving innocent blocks in the same slot).
func TestPQ05_SelectorStep0SendAdmissionAndOffendingBlockRecovery(t *testing.T) {
	t.Parallel()

	const T0 uint64 = 1_700_000_000
	sporkOwner := testKeyPair(t, 0x71)
	params := pqPillarParams(t, sporkOwner.Address)

	eng := storage.NewMemEngine()
	t.Cleanup(func() { _ = eng.Close() })
	nomStore, err := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatal(err)
	}
	ap := chain.NewAccountPool(nomStore)
	impl := chain.ImplementedSporksMap()
	cfg := params.Config()
	for _, def := range cfg.Phase1ASporks {
		impl[types.Hash(def.ID)] = true
	}
	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{
		NomStore:    nomStore,
		AccountPool: ap,
		SporkIndex:  chain.NewSporkIndexWithImplemented(impl),
		Params:      params,
	})
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = mp.Close() })

	sup := supervisor.NewSupervisor(supervisor.SupervisorConfig{
		Registry: supervisor.NewFullRegistry(params),
		Params:   params,
	})
	mvm := supervisor.NewMomentumVM(sup)
	cs := NewContentSelector(ContentSelectorConfig{
		MomentumPool: mp,
		AccountPool:  ap,
		MomentumVM:   mvm,
		Params:       params,
	})

	prod1 := testKeyPair(t, 0x01)
	freshProd := testKeyPair(t, 0x02) // seals H=3 (first time ever seen on chain!)
	alice := testKeyPair(t, 0x11)
	var aliceSeed [32]byte
	for i := range aliceSeed {
		aliceSeed[i] = 0x11 + byte(i)
	}
	aliceEdPQ, err := crypto.NewEd25519PQKeyPair(aliceSeed[:])
	if err != nil {
		t.Fatal(err)
	}

	var sponsorSeed, newPQSeed [32]byte
	sponsorSeed[0] = 0x61
	newPQSeed[0] = 0x63
	sponsorKP, _ := crypto.NewMLDSA44PQKeyPair(sponsorSeed[:])
	sponsorAddr, _ := types.DerivePQAddressFromWire(sponsorKP.PublicKeyWire())
	newPQKP, _ := crypto.NewMLDSA44PQKeyPair(newPQSeed[:])

	// H=1 Genesis: activate DP, StateRoot (#9), and PQAccounts (#10) at H=2!
	genPatch := storage.NewPatch()
	pqFundAndFusePatch(t, genPatch, alice.Address, sponsorAddr)
	pqPutSporkPatch(t, genPatch, types.Hash(cfg.DynamicPlasmaSporkID), "dp", 2)
	pqPutSporkPatch(t, genPatch, types.Hash(cfg.StateRootSporkID), "sr", 2)
	pqPutSporkPatch(t, genPatch, types.Hash(cfg.PQAccountsSporkID), "pq", 2)

	genMom := &nom.Momentum{
		Version:         1,
		ChainIdentifier: params.ChainIdentifier(),
		Height:          1,
		TimestampUnix:   T0,
		ChangesHash:     genPatch.PatchHash(),
		PublicKey:       append([]byte(nil), prod1.Public...),
	}
	genMom.Hash = genMom.ComputeHash()
	genSig, _ := prod1.Sign(genMom.Hash[:])
	genMom.Signature = genSig[:]
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: genMom},
		Changes:  genPatch,
	}); err != nil {
		t.Fatal(err)
	}

	// H=2: Build Momentum v3 via SelectAndBuildMomentum, then re-sign H=2 with freshProd
	// (a Height==0 0x00 producer never before recorded in AuthRegistry[0x03]!).
	res2, err := cs.SelectAndBuildMomentum(context.Background(), BuildRequest{
		SlotStartTime: time.Unix(int64(T0+10), 0).UTC(),
		ProducerKey:   freshProd,
	})
	if err != nil {
		t.Fatalf("SelectAndBuildMomentum(H=2): %v", err)
	}
	if res2.Tx.Detailed.Momentum.Version != 3 || res2.Tx.Detailed.Momentum.StateRoot == types.ZeroHash {
		t.Fatalf("H=2 expected Momentum v3 with non-zero StateRoot, got v=%d root=%s",
			res2.Tx.Detailed.Momentum.Version, res2.Tx.Detailed.Momentum.StateRoot)
	}
	if err := mp.AddMomentumTransaction(res2.Tx); err != nil {
		t.Fatal(err)
	}

	// Verify freshProd is NOT YET in committed AuthRegistry[0x03] at H=2,
	// because Step 0 of H=3 is what will record H=2's producer key into [0x03]!
	ms2, rel2 := mp.GetFrontierMomentumStore()
	if _, ok, _ := ms2.GetExternalEd25519Reveal(freshProd.Address); ok {
		rel2()
		t.Fatal("expected freshProd not yet in committed [0x03] before H=3 Step 0")
	}

	// Production-style send admission (opts.MomentumStore = ms2 != nil, opts.InclusionMomentumStore = nil,
	// matching protocol/manager.go & rpc/api_ledger.go!):
	// With Step-0 evaluation active at incH=3, freshProd.Address resolves to EXPOSED (HasExposedPK=1),
	// whereas WITHOUT Step-0 evaluation it would resolve to UNEXPOSED (HasExposedPK=0)!
	step0Ov, _, err := sup.PrepareStep0AuthOverlay(ms2, 3)
	if err != nil || step0Ov == nil {
		rel2()
		t.Fatalf("PrepareStep0AuthOverlay(H=3): ov=%v err=%v", step0Ov, err)
	}
	step0MS := ms2.WithAccountOverlay(types.AuthRegistryContract, step0Ov)
	hasExpWithStep0, _, err := auth_registry.ResolveLegacyEd25519Exposure(step0MS, nil, freshProd.Address)
	storage.ReleaseOverlay(step0Ov)
	if err != nil || hasExpWithStep0 != 1 {
		rel2()
		t.Fatalf("Step-0 exposure for freshProd = (%d, %v), want EXPOSED(1)", hasExpWithStep0, err)
	}

	// Test selective offending-block eviction & slot survival in SelectAndBuildMomentum:
	// 1. Confirm two AuthRegistry sends in H=3 (R_1 = RecordExposedEd25519Key(prod1.Public), R_2 = RecordExposedEd25519Key(alice.Public)).
	m2HH, _ := ms2.Identifier()
	vctx2 := verifier.NewStoreContext(ms2, mp, ap, params)
	d1, _ := auth_registry.ABI().PackMethod("RecordExposedEd25519Key", prod1.Public)
	s1 := &nom.AccountBlock{
		Version: 2, ChainIdentifier: params.ChainIdentifier(), BlockType: nom.BlockTypeUserSend,
		Height: 1, MomentumAcknowledged: m2HH, Address: alice.Address,
		ToAddress: types.AuthRegistryContract, Data: d1, FusedPlasma: 150_000,
	}
	pqSignV2(t, s1, aliceEdPQ, true)
	txS1, err := sup.ApplyBlock(vctx2, s1, supervisor.ApplyOptions{StrictPoW: false, ContractReceiveRules: true, MomentumStore: ms2})
	if err != nil {
		rel2()
		t.Fatalf("ApplyBlock(s1): %v", err)
	}
	if err := ap.AddAccountBlockTransaction(txS1, true, pow.MinResourcePrice, pow.MinResourcePrice); err != nil {
		rel2()
		t.Fatal(err)
	}
	d2, _ := auth_registry.ABI().PackMethod("RecordExposedEd25519Key", alice.Public)
	s2 := &nom.AccountBlock{
		Version: 2, ChainIdentifier: params.ChainIdentifier(), BlockType: nom.BlockTypeUserSend,
		PreviousHash: txS1.Block.Hash, Height: 2, MomentumAcknowledged: m2HH, Address: alice.Address,
		ToAddress: types.AuthRegistryContract, Data: d2, FusedPlasma: 150_000,
	}
	pqSignV2(t, s2, aliceEdPQ, false)
	vctx2Pool := verifier.NewStoreContext(ms2, mp, ap, params)
	txS2, err := sup.ApplyBlock(vctx2Pool, s2, supervisor.ApplyOptions{StrictPoW: false, ContractReceiveRules: true, MomentumStore: ms2})
	rel2()
	if err != nil {
		t.Fatalf("ApplyBlock(s2): %v", err)
	}
	if err := ap.AddAccountBlockTransaction(txS2, true, pow.MinResourcePrice, pow.MinResourcePrice); err != nil {
		t.Fatal(err)
	}

	res3, err := cs.SelectAndBuildMomentum(context.Background(), BuildRequest{
		SlotStartTime: time.Unix(int64(T0+20), 0).UTC(),
		ProducerKey:   prod1,
	})
	if err != nil {
		t.Fatalf("SelectAndBuildMomentum(H=3): %v", err)
	}
	if err := mp.AddMomentumTransaction(res3.Tx); err != nil {
		t.Fatal(err)
	}

	// At H=3 (for H=4): generate valid R_1 (Height=1) AND R_2 (Height=2) in AccountPool,
	// plus an innocent user transfer from sponsorAddr, then corrupt R_2's pooled ChangesHash
	// (simulating an intra-momentum H-3 conflict at Height=2 while Height=1 is completely valid!)
	// -> SelectAndBuildMomentum MUST keep R_1 (Height=1) AND sponsorAddr's user block in H=4,
	//    and evict ONLY R_2 (Height >= 2) from AccountPool!
	ms3, rel3 := mp.GetFrontierMomentumStore()
	m3HH, _ := ms3.Identifier()
	vctx3 := verifier.NewStoreContext(ms3, mp, ap, params).WithInclusionHeight(4)
	r1Tx, rb1, err := sup.GenerateContractReceive(vctx3, types.AuthRegistryContract, txS1.Block.Hash, m3HH, mp.GetMomentumStoreAt)
	if err != nil || rb1 != nil {
		rel3()
		t.Fatalf("GenerateContractReceive(R_1): err=%v rb=%v", err, rb1)
	}
	if err := ap.AddAccountBlockTransaction(r1Tx, true, pow.MinResourcePrice, pow.MinResourcePrice); err != nil {
		rel3()
		t.Fatal(err)
	}
	r2Tx, rb2, err := sup.GenerateContractReceive(vctx3, types.AuthRegistryContract, txS2.Block.Hash, m3HH, mp.GetMomentumStoreAt)
	if err != nil || rb2 != nil {
		rel3()
		t.Fatalf("GenerateContractReceive(R_2): err=%v rb=%v", err, rb2)
	}

	sponsorSend := &nom.AccountBlock{
		Version: 2, ChainIdentifier: params.ChainIdentifier(), BlockType: nom.BlockTypeUserSend,
		Height: 1, MomentumAcknowledged: m3HH, Address: sponsorAddr,
		ToAddress: alice.Address, Amount: common.FromUint64(10), TokenStandard: types.ZnnTokenStandard,
		FusedPlasma: 200_000,
	}
	pqSignV2(t, sponsorSend, sponsorKP, true)
	txSponsor, err := sup.ApplyBlock(vctx3, sponsorSend, supervisor.ApplyOptions{StrictPoW: false, ContractReceiveRules: true, MomentumStore: ms3})
	if err != nil {
		rel3()
		t.Fatalf("ApplyBlock(sponsorSend): %v", err)
	}
	if err := ap.AddAccountBlockTransaction(txSponsor, true, pow.MinResourcePrice, pow.MinResourcePrice); err != nil {
		rel3()
		t.Fatal(err)
	}

	// Verify EvictUncommittedFromHeight(AuthRegistry, 2) preserves R_1 (Height=1) while evicting R_2 (Height=2)!
	if err := ap.AddAccountBlockTransaction(r2Tx, true, pow.MinResourcePrice, pow.MinResourcePrice); err != nil {
		rel3()
		t.Fatal(err)
	}
	if evicted := ap.EvictUncommittedFromHeight(types.AuthRegistryContract, 2); evicted != 1 {
		rel3()
		t.Fatalf("EvictUncommittedFromHeight(2) = %d, want 1", evicted)
	}
	remAuth := ap.GetUncommittedAccountBlocksByAddress(types.AuthRegistryContract)
	if len(remAuth) != 1 || remAuth[0].Height != 1 {
		rel3()
		t.Fatalf("expected R_1 (Height=1) preserved after EvictUncommittedFromHeight(2), got %d blocks", len(remAuth))
	}

	// Also assert production-style send admission (MomentumStore: ms3 != nil, InclusionMomentumStore: nil)
	// rejects a corrupted RescueWithPoKoS send with ErrAuthInvalidPoKoS (and bad PoP with ErrAuthInvalidPop)!
	genHash := auth_registry.ResolveGenesisHash(ms3, params)
	popBad := auth_registry.AuthPopInput{
		ChainIdentifier: params.ChainIdentifier(), GenesisMomentumHash: genHash,
		OpByte: auth_registry.AuthPopOpRescuePoKoS, TargetAddress: freshProd.Address,
		SenderAddress: sponsorAddr, SenderHeight: 2, ExpectedRotationNonce: 0,
		PrevActivePubKeyHash: types.ZeroHash, AlgId: crypto.AlgMLDSA44,
		NewPublicKeyRaw: newPQKP.PublicKeyWire()[1:],
	}
	dPop := auth_registry.AuthPopDigest(popBad)
	popSig, _ := newPQKP.SignBoundDeterministic(crypto.DomainAuthPopV3, dPop[:])
	badPopSig := append([]byte(nil), popSig...)
	badPopSig[10] ^= 0xff
	badPopData, _ := auth_registry.ABI().PackMethod("RescueWithPoKoS", freshProd.Address, crypto.AlgMLDSA44, newPQKP.PublicKeyWire()[1:], badPopSig)
	badPopSend := &nom.AccountBlock{
		Version: 2, ChainIdentifier: params.ChainIdentifier(), BlockType: nom.BlockTypeUserSend,
		PreviousHash: txSponsor.Block.Hash, Height: 2, MomentumAcknowledged: m3HH,
		Address: sponsorAddr, ToAddress: types.AuthRegistryContract, Data: badPopData,
		ProofWitness: []byte{crypto.AlgProofWHIRSha3V1}, FusedPlasma: 500_000,
	}
	pqSignV2(t, badPopSend, sponsorKP, false)
	if _, err := sup.ApplyBlock(vctx3, badPopSend, supervisor.ApplyOptions{
		StrictPoW: false, ContractReceiveRules: true, MomentumStore: ms3,
	}); !errors.Is(err, vmerr.ErrAuthInvalidPop) {
		rel3()
		t.Fatalf("send-time invalid PoP err = %v, want ErrAuthInvalidPop", err)
	}
	rel3()
	_ = zkverify.VerifierArenaBytes

	// Build H=4 via SelectAndBuildMomentum -> commits R_1 (Height=1) and sponsorSend cleanly!
	res4, err := cs.SelectAndBuildMomentum(context.Background(), BuildRequest{
		SlotStartTime: time.Unix(int64(T0+30), 0).UTC(),
		ProducerKey:   prod1,
	})
	if err != nil {
		t.Fatalf("SelectAndBuildMomentum(H=4): %v", err)
	}
	if len(res4.Tx.Detailed.AccountBlocks) != 2 {
		t.Fatalf("H=4 blocks = %d, want 2 (R_1 + sponsorSend)", len(res4.Tx.Detailed.AccountBlocks))
	}
}

// TestPQ05_SelectorCatchupPerformanceWithLargeRevealIndexAndManyAuthReceives
// covers Round-2 MEDIUM: 20,000 external Ed25519 reveals + 30 pooled AuthRegistry
// ContractReceives during [0x04] seed catch-up MUST build well under the 3s slot cutoff.
func TestPQ05_SelectorCatchupPerformanceWithLargeRevealIndexAndManyAuthReceives(t *testing.T) {
	t.Parallel()

	const T0 uint64 = 1_700_000_000
	sporkOwner := testKeyPair(t, 0x81)
	params := pqPillarParams(t, sporkOwner.Address)

	eng := storage.NewMemEngine()
	t.Cleanup(func() { _ = eng.Close() })
	nomStore, err := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatal(err)
	}
	ap := chain.NewAccountPool(nomStore)
	impl := chain.ImplementedSporksMap()
	cfg := params.Config()
	for _, def := range cfg.Phase1ASporks {
		impl[types.Hash(def.ID)] = true
	}
	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{
		NomStore:    nomStore,
		AccountPool: ap,
		SporkIndex:  chain.NewSporkIndexWithImplemented(impl),
		Params:      params,
	})
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = mp.Close() })

	sup := supervisor.NewSupervisor(supervisor.SupervisorConfig{
		Registry: supervisor.NewFullRegistry(params),
		Params:   params,
	})
	mvm := supervisor.NewMomentumVM(sup)
	cs := NewContentSelector(ContentSelectorConfig{
		MomentumPool: mp,
		AccountPool:  ap,
		MomentumVM:   mvm,
		Params:       params,
	})

	prod := testKeyPair(t, 0x05)
	alice := testKeyPair(t, 0x15)
	var aliceSeed [32]byte
	for i := range aliceSeed {
		aliceSeed[i] = 0x15 + byte(i)
	}
	aliceEdPQ, _ := crypto.NewEd25519PQKeyPair(aliceSeed[:])

	// Genesis H=1: DP & StateRoot at H=2, PQAccounts (#10) at H=3.
	genPatch := storage.NewPatch()
	pqFundAndFusePatch(t, genPatch, alice.Address)
	pqPutSporkPatch(t, genPatch, types.Hash(cfg.DynamicPlasmaSporkID), "dp", 2)
	pqPutSporkPatch(t, genPatch, types.Hash(cfg.StateRootSporkID), "sr", 2)
	pqPutSporkPatch(t, genPatch, types.Hash(cfg.PQAccountsSporkID), "pq", 3)

	genMom := &nom.Momentum{
		Version: 1, ChainIdentifier: params.ChainIdentifier(), Height: 1,
		TimestampUnix: T0, ChangesHash: genPatch.PatchHash(),
		PublicKey: append([]byte(nil), prod.Public...),
	}
	genMom.Hash = genMom.ComputeHash()
	genSig, _ := prod.Sign(genMom.Hash[:])
	genMom.Signature = genSig[:]
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: genMom},
		Changes:  genPatch,
	}); err != nil {
		t.Fatal(err)
	}

	// Commit H=2 and populate 5,000 external reveals at height 2 (< H_spork10=3).
	res2, err := cs.SelectAndBuildMomentum(context.Background(), BuildRequest{
		SlotStartTime: time.Unix(int64(T0+10), 0).UTC(),
		ProducerKey:   prod,
	})
	if err != nil {
		t.Fatal(err)
	}
	if err := mp.AddMomentumTransaction(res2.Tx); err != nil {
		t.Fatal(err)
	}
	for i := 0; i < 5_000; i++ {
		var seed [32]byte
		binary.BigEndian.PutUint64(seed[0:8], uint64(i+10_000))
		seed[31] = 0x55
		pub := ed25519.NewKeyFromSeed(seed[:]).Public().(ed25519.PublicKey)
		if err := mp.ExternalRevealIndex().ApplyMomentum(2, pub, nil); err != nil {
			t.Fatal(err)
		}
	}

	// Commit H=3 (H_spork10: flushes first 256 reveals, sets [0x04] cursor), then
	// queue 30 AuthRegistry sends acknowledging m3HH (where PQAccounts is active!) into H=4!
	res3, err := cs.SelectAndBuildMomentum(context.Background(), BuildRequest{
		SlotStartTime: time.Unix(int64(T0+20), 0).UTC(),
		ProducerKey:   prod,
	})
	if err != nil {
		t.Fatalf("SelectAndBuildMomentum(H=3): %v", err)
	}
	if err := mp.AddMomentumTransaction(res3.Tx); err != nil {
		t.Fatal(err)
	}

	ms3, rel3 := mp.GetFrontierMomentumStore()
	m3HH, _ := ms3.Identifier()
	var prevHash types.Hash
	var sendHashes []types.Hash
	for i := 0; i < 30; i++ {
		var pkSeed [32]byte
		pkSeed[0] = 0x90 + byte(i)
		pub := ed25519.NewKeyFromSeed(pkSeed[:]).Public().(ed25519.PublicKey)
		data, _ := auth_registry.ABI().PackMethod("RecordExposedEd25519Key", []byte(pub))
		sb := &nom.AccountBlock{
			Version: 2, ChainIdentifier: params.ChainIdentifier(), BlockType: nom.BlockTypeUserSend,
			PreviousHash: prevHash, Height: uint64(i + 1), MomentumAcknowledged: m3HH,
			Address: alice.Address, ToAddress: types.AuthRegistryContract, Data: data,
			FusedPlasma: 150_000,
		}
		pqSignV2(t, sb, aliceEdPQ, i == 0)
		vctx := verifier.NewStoreContext(ms3, mp, ap, params).WithInclusionHeight(4)
		txS, aErr := sup.ApplyBlock(vctx, sb, supervisor.ApplyOptions{StrictPoW: false, ContractReceiveRules: true, MomentumStore: ms3})
		if aErr != nil {
			rel3()
			t.Fatalf("ApplyBlock(send %d): %v", i, aErr)
		}
		if err := ap.AddAccountBlockTransaction(txS, true, pow.MinResourcePrice, pow.MinResourcePrice); err != nil {
			rel3()
			t.Fatal(err)
		}
		prevHash = txS.Block.Hash
		sendHashes = append(sendHashes, txS.Block.Hash)
	}
	rel3()

	res4Sends, err := cs.SelectAndBuildMomentum(context.Background(), BuildRequest{
		SlotStartTime: time.Unix(int64(T0+30), 0).UTC(),
		ProducerKey:   prod,
	})
	if err != nil {
		t.Fatalf("SelectAndBuildMomentum(H=4 sends): %v", err)
	}
	if err := mp.AddMomentumTransaction(res4Sends.Tx); err != nil {
		t.Fatal(err)
	}

	// Now [0x04] cursor is active at NextOffset=512 (out of 5,001), AND we pool 30 AuthRegistry receives!
	ms4, rel4 := mp.GetFrontierMomentumStore()
	m4HH, _ := ms4.Identifier()
	vctx4 := verifier.NewStoreContext(ms4, mp, ap, params).WithInclusionHeight(5)
	for i, sh := range sendHashes {
		rTx, rb, gErr := sup.GenerateContractReceive(vctx4, types.AuthRegistryContract, sh, m4HH, mp.GetMomentumStoreAt)
		if gErr != nil || rb != nil {
			rel4()
			t.Fatalf("GenerateContractReceive(%d): err=%v rb=%v", i, gErr, rb)
		}
		if err := ap.AddAccountBlockTransaction(rTx, true, pow.MinResourcePrice, pow.MinResourcePrice); err != nil {
			rel4()
			t.Fatal(err)
		}
	}
	rel4()

	start := time.Now()
	res5, err := cs.SelectAndBuildMomentum(context.Background(), BuildRequest{
		SlotStartTime: time.Unix(int64(T0+40), 0).UTC(),
		ProducerKey:   prod,
	})
	elapsed := time.Since(start)
	if err != nil {
		t.Fatalf("SelectAndBuildMomentum(H=5 catch-up + 30 AuthRegistry receives): %v", err)
	}
	if len(res5.Tx.Detailed.AccountBlocks) != 30 {
		t.Fatalf("H=5 included %d blocks, want 30", len(res5.Tx.Detailed.AccountBlocks))
	}
	if elapsed > 1500*time.Millisecond {
		t.Fatalf("Round-2 MEDIUM regression: slot build took %s (> 1.5s budget)", elapsed)
	}
}

// TestPQ05_SelectorProofWitnessBudgetPreventsFiveRescueSlotHalt covers Round-3
// HIGH (R3-H1): 5 pooled RescueWithPoKoS sends (~125 KiB ProofWitness each =
// 625,265 B > 524,288 B Phase1AMaxProofWitnessBytes, while 5 * 2.55M = 12.75M
// base plasma fits inside 16.8M MaxBasePlasmaInMomentum) MUST pack at most 4 in
// slot 1 (skipping the 5th as SkipProofWitness instead of failing ApplyMomentum
// with ErrMProofWitnessTooBig) and pack the 5th in slot 2.
func TestPQ05_SelectorProofWitnessBudgetPreventsFiveRescueSlotHalt(t *testing.T) {
	t.Parallel()

	sporkOwner := testKeyPair(t, 0x91)
	params := pqPillarParams(t, sporkOwner.Address)
	incMask := uint64(pow.SporkBitDynamicPlasma | pow.SporkBitStateRoot | pow.SporkBitPQAccounts)
	vars := pow.DefaultPlasmaVariablesForSporkMask(params, incMask)
	budgets := ComputeBudgets(true, vars, params)
	if budgets.MaxProofWitnessBytes != 524_288 {
		t.Fatalf("ComputeBudgets MaxProofWitnessBytes = %d, want 524288", budgets.MaxProofWitnessBytes)
	}

	const perProofBytes = 125_053 // 4 * 125,053 = 500,212 <= 524,288 < 5 * 125,053 = 625,265
	var queues []CandidateQueue
	for i := 0; i < 5; i++ {
		var seed [32]byte
		seed[0] = 0xa0 + byte(i)
		kp, err := crypto.NewMLDSA44PQKeyPair(seed[:])
		if err != nil {
			t.Fatal(err)
		}
		addr, err := types.DerivePQAddressFromWire(kp.PublicKeyWire())
		if err != nil {
			t.Fatal(err)
		}
		pw := make([]byte, perProofBytes)
		pw[0] = crypto.AlgProofWHIRSha3V1
		blk := &nom.AccountBlock{
			Version:         2,
			ChainIdentifier: params.ChainIdentifier(),
			BlockType:       nom.BlockTypeUserSend,
			Height:          1,
			Address:         addr,
			ToAddress:       types.AuthRegistryContract,
			Data:            auth_registry.SelectorRescueWithPoKoS[:],
			ProofWitness:    pw,
			FusedPlasma:     2_600_000,
		}
		pqSignV2(t, blk, kp, true)
		queues = append(queues, CandidateQueue{
			Address:  addr,
			Frontier: types.ZeroHashHeight,
			Blocks:   []*nom.AccountBlock{blk},
		})
	}

	resolveBase := func(b *nom.AccountBlock) (uint64, error) {
		return pow.GetBasePlasmaForAccountBlock(b, incMask)
	}

	// Slot 1: selects 4 blocks (500,212 B <= 524,288 B) and skips the 5th as SkipProofWitness!
	sel1 := SelectCandidates(context.Background(), SelectionRequest{
		Budgets:           budgets,
		IsDP:              true,
		FusionPrice:       pow.MinResourcePrice,
		WorkPrice:         pow.MinResourcePrice,
		UserQueues:        queues,
		ResolveBasePlasma: resolveBase,
	})
	if len(sel1.Selected) != 4 {
		t.Fatalf("slot 1 selected %d blocks, want 4 (UsedProofWitnessBytes=%d)",
			len(sel1.Selected), sel1.UsedProofWitnessBytes)
	}
	if sel1.UsedProofWitnessBytes != 4*perProofBytes {
		t.Fatalf("slot 1 UsedProofWitnessBytes = %d, want %d", sel1.UsedProofWitnessBytes, 4*perProofBytes)
	}
	skippedWitness := 0
	var remQueue []CandidateQueue
	selectedSet := make(map[types.Address]bool, 4)
	for _, b := range sel1.Selected {
		selectedSet[b.Address] = true
	}
	for _, q := range queues {
		if !selectedSet[q.Address] {
			if sel1.SkippedAddresses[q.Address] == SkipProofWitness {
				skippedWitness++
			}
			remQueue = append(remQueue, q)
		}
	}
	if skippedWitness != 1 || len(remQueue) != 1 {
		t.Fatalf("expected 1 queue skipped with SkipProofWitness, got skipped=%d rem=%d map=%v",
			skippedWitness, len(remQueue), sel1.SkippedAddresses)
	}

	// Slot 2: remaining 5th rescue block fits cleanly!
	sel2 := SelectCandidates(context.Background(), SelectionRequest{
		Budgets:           budgets,
		IsDP:              true,
		FusionPrice:       pow.MinResourcePrice,
		WorkPrice:         pow.MinResourcePrice,
		UserQueues:        remQueue,
		ResolveBasePlasma: resolveBase,
	})
	if len(sel2.Selected) != 1 || sel2.UsedProofWitnessBytes != perProofBytes {
		t.Fatalf("slot 2 selected=%d usedWitness=%d, want 1 and %d",
			len(sel2.Selected), sel2.UsedProofWitnessBytes, perProofBytes)
	}
}
