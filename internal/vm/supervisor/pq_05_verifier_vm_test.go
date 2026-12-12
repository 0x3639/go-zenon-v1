package supervisor

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"encoding/binary"
	"errors"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage/smt"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/auth_registry"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/plasma"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/ptlc"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/spork"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

func pqTestParams(t *testing.T, sporkAddr types.Address) *common.ProtocolParams {
	t.Helper()
	base := common.AlphanetParams().WithGenesis(1_700_000_000, [20]byte(sporkAddr))
	custom, err := base.With(func(c *common.ProtocolParamsConfig) {
		c.Phase1ASporksEnabled = true
	})
	if err != nil {
		t.Fatalf("ProtocolParams.With(Phase1ASporksEnabled): %v", err)
	}
	return custom
}

func putActiveSporkInStore(t *testing.T, ms *chain.MomentumStore, id types.Hash, name string, enforcementHeight uint64) {
	t.Helper()
	raw, err := spork.ABI().PackVariable("sporkInfo", id, name, name, true, enforcementHeight)
	if err != nil {
		t.Fatalf("PackVariable(sporkInfo %s): %v", name, err)
	}
	var key [1 + types.HashSize]byte
	key[0] = 0x01
	copy(key[1:], id[:])
	if err := ms.GetAccountStore(types.SporkContract).SetStorage(key[:], raw); err != nil {
		t.Fatalf("SetStorage(%s): %v", name, err)
	}
}

func fundZnnAndFusionInGenesis(t *testing.T, ms *chain.MomentumStore, addrs ...types.Address) {
	t.Helper()
	amt := common.FromUint64(100_000_000_000_000)
	packedFused, err := plasma.ABI().PackVariable("fusedAmount", amt)
	if err != nil {
		t.Fatal(err)
	}
	for _, addr := range addrs {
		if err := ms.GetAccountStore(addr).AddBalance(types.ZnnTokenStandard, amt); err != nil {
			t.Fatal(err)
		}
		zKey := chain.NomZnnBalanceKey(addr)
		_ = zKey
		if err := ms.SetZnnBalance(addr, amt); err != nil {
			t.Fatal(err)
		}
		fk := plasma.FusedAmountKey(addr)
		if err := ms.GetAccountStore(types.PlasmaContract).SetStorage(fk[:], packedFused); err != nil {
			t.Fatal(err)
		}
	}
}

func signV2Block(t *testing.T, b *nom.AccountBlock, kp *crypto.PQKeyPair, includePubKey bool) {
	t.Helper()
	b.Version = 2
	if includePubKey {
		b.PublicKey = kp.PublicKeyWire()
	} else {
		b.PublicKey = nil
	}
	if b.Difficulty > 0 {
		nonce, sol, err := pow.MineEquiXPoW(context.Background(), b.ChainIdentifier, b.Address, b.PreviousHash, b.Difficulty)
		if err != nil {
			t.Fatalf("MineEquiXPoW: %v", err)
		}
		b.Nonce = nonce
		b.EquiXSolution = sol[:]
	}
	b.Hash = b.ComputeHash()
	sig, err := kp.SignBoundDeterministic(crypto.DomainAccountBlockV2, b.Hash[:])
	if err != nil {
		t.Fatalf("SignBoundDeterministic: %v", err)
	}
	b.Signature = sig
}

func TestPQ05_StateRootLifecycleVerifierRulesAuthRegistryAndSunset(t *testing.T) {
	t.Parallel()

	sporkKP := newKP(0x88)
	params := pqTestParams(t, sporkKP.addr)
	h := newSupHarness(t, params)

	aliceLegacy := newKP(0x11)
	aliceSeed := [32]byte{}
	for i := range aliceSeed {
		aliceSeed[i] = 0x11 + byte(i*11)
	}
	aliceEdPQ, err := crypto.NewEd25519PQKeyPair(aliceSeed[:])
	if err != nil {
		t.Fatal(err)
	}

	bobV1 := newKP(0x12)
	ptlcClaimKP := newKP(0x13)

	var mlSeed [32]byte
	mlSeed[0] = 0xa1
	pqKP, err := crypto.NewMLDSA44PQKeyPair(mlSeed[:])
	if err != nil {
		t.Fatal(err)
	}
	pqAddr, err := types.DerivePQAddressFromWire(pqKP.PublicKeyWire())
	if err != nil {
		t.Fatal(err)
	}

	var hybEdSeed, hybMLSeed [32]byte
	hybEdSeed[0] = 0xb1
	hybMLSeed[0] = 0xb2
	hybKP, err := crypto.NewHybridEdMLDSA44KeyPair(hybEdSeed[:], hybMLSeed[:])
	if err != nil {
		t.Fatal(err)
	}
	hybPureMLKP, err := crypto.NewMLDSA44PQKeyPair(hybMLSeed[:])
	if err != nil {
		t.Fatal(err)
	}
	hybAddr, err := types.DerivePQAddressFromWire(hybKP.PublicKeyWire())
	if err != nil {
		t.Fatal(err)
	}

	cfg := params.Config()
	// Genesis at H=1: activate Phase-0 sporks at H=2, StateRoot (#9) at H=4, PQAccounts (#10) at H=5.
	h.commitGenesis(func(ms *chain.MomentumStore) {
		fundZnnAndFusionInGenesis(t, ms, aliceLegacy.addr, bobV1.addr, pqAddr, hybAddr)
		putActiveSporkInStore(t, ms, types.Hash(cfg.AcceleratorSporkID), "accel", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.BridgeAndLiquiditySporkID), "bl", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.HtlcSporkID), "htlc", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.DynamicPlasmaSporkID), "dp", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.PtlcSporkID), "ptlc", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.EmbeddedRefundSporkID), "refund", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.StateRootSporkID), "stateroot", 4)
		putActiveSporkInStore(t, ms, types.Hash(cfg.PQAccountsSporkID), "pqaccounts", 5)
	})

	sup := NewSupervisor(SupervisorConfig{
		Registry:   NewFullRegistry(params),
		Params:     params,
		ChainCache: h.chainCache,
	})
	mvm := NewMomentumVM(sup)

	buildAndCommitMomentum := func(ts uint64, blocks []*nom.AccountBlock) *nom.Momentum {
		t.Helper()
		parentMS, rel := h.mp.GetFrontierMomentumStore()
		defer rel()
		prevM, err := parentMS.FrontierHeader()
		if err != nil || prevM == nil {
			t.Fatalf("FrontierHeader: %v", err)
		}
		nextH := prevM.Height + 1
		incMask, err := parentMS.SporkMaskAtHeight(nextH, params)
		if err != nil {
			t.Fatal(err)
		}
		isDPAtParent := prevM.Height > 1 && parentMS.IsSporkActive(types.Hash(cfg.DynamicPlasmaSporkID))
		ver := uint64(1)
		if (incMask & uint64(pow.SporkBitStateRoot)) != 0 {
			ver = 3
		} else if isDPAtParent {
			ver = 2
		}

		ordered := sortAccountBlocks(blocks)
		content := make(nom.MomentumContent, len(ordered))
		var nextF, nextW uint64
		if ver >= 2 {
			pF, pW := pow.ActivePrices(prevM.Version, prevM.NextFusionPrice, prevM.NextWorkPrice)
			vars := pow.DefaultPlasmaVariablesForSporkMask(params, incMask)
			var usedFused, usedWork uint64
			for i, b := range ordered {
				content[i] = b.Header()
				if !types.IsEmbeddedAddress(b.Address) {
					bMask, _ := parentMS.SporkMaskAtHeight(b.MomentumAcknowledged.Height, params)
					cb, cErr := pow.GetBasePlasmaForAccountBlock(b, bMask)
					if cErr != nil {
						t.Fatalf("GetBasePlasmaForAccountBlock: %v", cErr)
					}
					bf, bw := pow.ComputeBasePlasma(false, b.FusedPlasma, b.Difficulty, cb, pF, pW, true)
					usedFused += bf
					usedWork += bw
				}
			}
			nextF = pow.NextResourcePrice(pF, usedFused, vars.FusedPlasmaTarget, vars)
			nextW = pow.NextResourcePrice(pW, usedWork, vars.PowPlasmaTarget, vars)
		} else {
			for i, b := range ordered {
				content[i] = b.Header()
			}
		}

		cand := &nom.Momentum{
			Version:         ver,
			ChainIdentifier: params.ChainIdentifier(),
			PreviousHash:    prevM.Hash,
			Height:          nextH,
			TimestampUnix:   ts,
			Content:         content,
			NextFusionPrice: nextF,
			NextWorkPrice:   nextW,
		}
		dm := &nom.DetailedMomentum{
			Momentum:      cand,
			AccountBlocks: ordered,
		}
		tx, err := mvm.ApplyMomentum(parentMS, dm, ApplyMomentumOptions{
			NowUnix:          ts,
			StoreLoader:      h.mp.GetMomentumStoreAt,
			BuildChangesHash: true,
		})
		if err != nil {
			t.Fatalf("ApplyMomentum(BuildChangesHash, H=%d): %v", nextH, err)
		}
		signMom(tx.Detailed.Momentum, h.producer)

		// Re-verify full Momentum with BuildChangesHash=false!
		verifiedTx, err := mvm.ApplyMomentum(parentMS, tx.Detailed, ApplyMomentumOptions{
			NowUnix:     ts,
			StoreLoader: h.mp.GetMomentumStoreAt,
		})
		if err != nil {
			t.Fatalf("ApplyMomentum(Verify, H=%d): %v", nextH, err)
		}
		if err := h.mp.AddMomentumTransaction(verifiedTx); err != nil {
			t.Fatalf("AddMomentumTransaction(H=%d): %v", nextH, err)
		}
		return verifiedTx.Detailed.Momentum
	}

	// H=2 (Momentum v2, pre-StateRoot & pre-PQAccounts):
	// 1. Verify 0x02 sender is rejected before Spork #10 with ErrABUnsupportedAddressClass.
	{
		ms1, rel1 := h.mp.GetFrontierMomentumStore()
		genHH, _ := ms1.Identifier()
		prematurePQ := &nom.AccountBlock{
			Version:              1,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			Height:               1,
			MomentumAcknowledged: genHH,
			Address:              pqAddr,
			ToAddress:            bobV1.addr,
			FusedPlasma:          21_000,
		}
		prematurePQ.Hash = prematurePQ.ComputeHash()
		vctx1 := verifier.NewStoreContext(ms1, h.mp, nil, params).WithInclusionHeight(2)
		if err := verifier.VerifyAccountBlock(vctx1, prematurePQ, true); !errors.Is(err, vmerr.ErrABUnsupportedAddressClass) {
			rel1()
			t.Fatalf("pre-Spork10 0x02 sender err = %v, want ErrABUnsupportedAddressClass", err)
		}
		// Unassigned 0x03 address class rejected in all eras.
		badClass := prematurePQ.Copy()
		badClass.Address = types.Address{0x03, 0x01, 0x02}
		badClass.Hash = badClass.ComputeHash()
		if err := verifier.VerifyAccountBlock(vctx1, badClass, true); !errors.Is(err, vmerr.ErrABUnsupportedAddressClass) {
			rel1()
			t.Fatalf("0x03 sender err = %v, want ErrABUnsupportedAddressClass", err)
		}
		rel1()
	}

	// H=2 (empty Momentum v1 so H=2 unlocks Phase-0 sporks for MomentumAcknowledged >= 2!),
	// then H=3 creates a Phase-0 PTLC with PointTypeEd25519 lock so H=5 (H_spork10)
	// Step 0 seeds BOTH h.producer.addr AND ptlcClaimKP.addr into AuthRegistry[0x03] (D-5)!
	_ = buildAndCommitMomentum(1_700_000_010, nil)
	var ptlcSendHash types.Hash
	{
		ms2a, rel2a := h.mp.GetFrontierMomentumStore()
		m2aHH, _ := ms2a.Identifier()
		ptlcData, err := ptlc.ABI().PackMethod(
			"Create",
			int64(1_700_005_000),
			ptlc.PointTypeEd25519,
			[]byte(ptlcClaimKP.pub),
			types.ZeroAddress,
		)
		if err != nil {
			rel2a()
			t.Fatal(err)
		}
		ptlcSend := &nom.AccountBlock{
			Version:              1,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			Height:               1,
			MomentumAcknowledged: m2aHH,
			Address:              bobV1.addr,
			ToAddress:            types.PtlcContract,
			Amount:               common.FromUint64(1000),
			TokenStandard:        types.ZnnTokenStandard,
			Data:                 ptlcData,
			FusedPlasma:          105_000,
		}
		signAB(ptlcSend, bobV1)
		vctx2a := verifier.NewStoreContext(ms2a, h.mp, nil, params).WithInclusionHeight(3)
		execSend, err := sup.ApplyBlock(vctx2a, ptlcSend, ApplyOptions{StrictPoW: false, ContractReceiveRules: true})
		rel2a()
		if err != nil {
			t.Fatalf("ApplyBlock(ptlcSend): %v", err)
		}
		ptlcSendHash = execSend.Block.Hash
		m3pre := buildAndCommitMomentum(1_700_000_015, []*nom.AccountBlock{execSend.Block})
		if m3pre.Version != 2 || m3pre.StateRoot != types.ZeroHash {
			t.Fatalf("H=3 unexpected version/StateRoot: v=%d root=%s", m3pre.Version, m3pre.StateRoot)
		}
	}

	// H=4 (Spork #9 StateRootSpork activates -> Momentum v3 + smt-v1 StateRoot!):
	// Include PtlcContract's ContractReceive(ptlcSendHash) (still Version=1 pre-Spork #10).
	var m3 *nom.Momentum
	{
		ms2, rel2 := h.mp.GetFrontierMomentumStore()
		m2HH, _ := ms2.Identifier()
		vctx2 := verifier.NewStoreContext(ms2, h.mp, nil, params).WithInclusionHeight(4)
		ptlcRecvTx, rbCause, err := sup.GenerateContractReceive(vctx2, types.PtlcContract, ptlcSendHash, m2HH, h.mp.GetMomentumStoreAt)
		rel2()
		if err != nil || rbCause != nil {
			t.Fatalf("GenerateContractReceive(Ptlc H=4): err=%v rb=%v", err, rbCause)
		}
		if ptlcRecvTx.Block.Version != 1 {
			t.Fatalf("pre-Spork10 ContractReceive Version = %d, want 1", ptlcRecvTx.Block.Version)
		}
		m3 = buildAndCommitMomentum(1_700_000_020, []*nom.AccountBlock{ptlcRecvTx.Block})
		if m3.Version != 3 || m3.StateRoot == types.ZeroHash {
			t.Fatalf("H=4 Momentum v3 StateRoot missing: v=%d root=%s", m3.Version, m3.StateRoot)
		}
		view3 := h.nomStore.AcquireView()
		ephemRoot3, err := smt.ComputeEphemeralStateRoot(view3, nil)
		view3.Release()
		if err != nil || ephemRoot3 != m3.StateRoot || h.mp.StateTree().Root() != m3.StateRoot {
			t.Fatalf("H=4 smt-v1 root mismatch: m3=%s ephem=%s tree=%s err=%v",
				m3.StateRoot, ephemRoot3, h.mp.StateTree().Root(), err)
		}

		// Tampering StateRoot MUST return ErrMStateRootMismatch.
		ms2Check, rel2Check, lErr := h.mp.GetMomentumStoreAt(types.HashHeight{Hash: m3.PreviousHash, Height: 3})
		if lErr != nil {
			t.Fatal(lErr)
		}
		badDetailed := &nom.DetailedMomentum{
			Momentum:      m3.Copy(),
			AccountBlocks: []*nom.AccountBlock{ptlcRecvTx.Block},
		}
		badDetailed.Momentum.StateRoot[0] ^= 0xff
		signMom(badDetailed.Momentum, h.producer)
		_, badErr := mvm.ApplyMomentum(ms2Check, badDetailed, ApplyMomentumOptions{
			NowUnix:     1_700_000_020,
			StoreLoader: h.mp.GetMomentumStoreAt,
		})
		rel2Check()
		if !errors.Is(badErr, vmerr.ErrMStateRootMismatch) {
			t.Fatalf("tampered StateRoot err = %v, want ErrMStateRootMismatch", badErr)
		}
	}

	// H=5 (Spork #10 PQAccountsSpork activates!):
	// - Step 0a flushes ExternalEd25519RevealIndex (h.producer + ptlcClaimKP) into AuthRegistry[0x03] (D-5)!
	// - Native 0x02 ML-DSA-44 user sends feeless Equi-X v2 block (Path C -> writes [0x09]).
	// - Native 0x02 Hybrid 0x81 user sends v2 block (Path C -> writes [0x09]).
	// - F-04.1: Legacy v1 block by bobV1 does NOT write [0x09] or [0x0a].
	// - R4-01: Rejects 0x00 Path-C block signed with 0x81 hybrid (ErrABPublicKeyWrongAddress)
	//   and rejects 0x81 -> 0x01 signature stripping (ErrABSignatureInvalid).
	var m4 *nom.Momentum
	{
		ms3, rel3 := h.mp.GetFrontierMomentumStore()
		m3HH, _ := ms3.Identifier()
		vctx3 := verifier.NewStoreContext(ms3, h.mp, nil, params).WithInclusionHeight(5)

		// R4-01 Attack 1: 0x00 Path-C block attempting to splice a 0x81 hybrid public key.
		spliceBlk := &nom.AccountBlock{
			Version:              2,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			Height:               1,
			MomentumAcknowledged: m3HH,
			Address:              aliceLegacy.addr,
			ToAddress:            bobV1.addr,
			FusedPlasma:          210_000,
		}
		signV2Block(t, spliceBlk, hybKP, true)
		if _, err := sup.ApplyBlock(vctx3, spliceBlk, ApplyOptions{External: true, InclusionHeight: 5}); !errors.Is(err, vmerr.ErrABPublicKeyWrongAddress) {
			rel3()
			t.Fatalf("R4-01 0x00->0x81 Path-C splice err = %v, want ErrABPublicKeyWrongAddress", err)
		}

		// R4-01 Attack 2: 0x81 hybrid block with stripped 0x01 signature.
		stripBlk := &nom.AccountBlock{
			Version:              2,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			Height:               1,
			MomentumAcknowledged: m3HH,
			Address:              hybAddr,
			ToAddress:            bobV1.addr,
			FusedPlasma:          210_000,
		}
		signV2Block(t, stripBlk, hybPureMLKP, false)
		stripBlk.PublicKey = hybKP.PublicKeyWire()
		if _, err := sup.ApplyBlock(vctx3, stripBlk, ApplyOptions{External: true, InclusionHeight: 5}); !errors.Is(err, vmerr.ErrABSignatureInvalid) {
			rel3()
			t.Fatalf("R4-01 0x81->0x01 signature strip err = %v, want ErrABSignatureInvalid", err)
		}

		// Valid native 0x02 ML-DSA-44 first-reveal block exercising real Equi-X PoW + fused plasma.
		pqBlk1 := &nom.AccountBlock{
			Version:              2,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			Height:               1,
			MomentumAcknowledged: m3HH,
			Address:              pqAddr,
			ToAddress:            bobV1.addr,
			Amount:               common.FromUint64(500),
			TokenStandard:        types.ZnnTokenStandard,
			FusedPlasma:          135_000,
			Difficulty:           4,
		}
		signV2Block(t, pqBlk1, pqKP, true)
		execPQ1, err := sup.ApplyBlock(vctx3, pqBlk1, ApplyOptions{StrictPoW: false, ContractReceiveRules: true, InclusionHeight: 5})
		if err != nil {
			rel3()
			t.Fatalf("ApplyBlock(pqBlk1 Equi-X): %v", err)
		}

		// Valid native 0x02 0x81 Hybrid first-reveal block.
		hybBlk1 := &nom.AccountBlock{
			Version:              2,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			Height:               1,
			MomentumAcknowledged: m3HH,
			Address:              hybAddr,
			ToAddress:            bobV1.addr,
			FusedPlasma:          210_000,
		}
		signV2Block(t, hybBlk1, hybKP, true)
		execHyb1, err := sup.ApplyBlock(vctx3, hybBlk1, ApplyOptions{StrictPoW: false, ContractReceiveRules: true, InclusionHeight: 5})
		if err != nil {
			rel3()
			t.Fatalf("ApplyBlock(hybBlk1): %v", err)
		}

		// F-04.1: Bob sends a legacy Version=1 block post-Spork #10 -> [0x09] and [0x0a] MUST stay absent!
		bobPrev, _ := ms3.GetAccountStore(bobV1.addr).Identifier()
		bobBlk2 := &nom.AccountBlock{
			Version:              1,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			PreviousHash:         bobPrev.Hash,
			Height:               2,
			MomentumAcknowledged: m3HH,
			Address:              bobV1.addr,
			ToAddress:            pqAddr,
			Amount:               common.FromUint64(10),
			TokenStandard:        types.ZnnTokenStandard,
			FusedPlasma:          21_000,
		}
		signAB(bobBlk2, bobV1)
		execBob2, err := sup.ApplyBlock(vctx3, bobBlk2, ApplyOptions{StrictPoW: false, ContractReceiveRules: true, InclusionHeight: 5})
		rel3()
		if err != nil {
			t.Fatalf("ApplyBlock(bobBlk2 v1): %v", err)
		}

		m4 = buildAndCommitMomentum(1_700_000_030, []*nom.AccountBlock{execPQ1.Block, execHyb1.Block, execBob2.Block})

		ms4, rel4 := h.mp.GetFrontierMomentumStore()
		// Verify D-5 Step-0 seeding of BOTH h.producer.addr AND ptlcClaimKP.addr in AuthRegistry[0x03]!
		if pk, ok, err := ms4.GetExternalEd25519Reveal(h.producer.addr); err != nil || !ok || !bytes.Equal(pk[:], h.producer.pub) {
			rel4()
			t.Fatalf("D-5 producer [0x03] reveal missing at H=4: ok=%v err=%v", ok, err)
		}
		if pk, ok, err := ms4.GetExternalEd25519Reveal(ptlcClaimKP.addr); err != nil || !ok || !bytes.Equal(pk[:], ptlcClaimKP.pub) {
			rel4()
			t.Fatalf("D-5 PTLC [0x03] reveal missing at H=4: ok=%v err=%v", ok, err)
		}
		// Verify [0x09] cached on pqAddr & hybAddr, while absent on v1 bobV1.addr (F-04.1)!
		if cached, ok, _ := ms4.GetAccountStore(pqAddr).GetCachedPublicKey(); !ok || !bytes.Equal(cached, pqKP.PublicKeyWire()) {
			rel4()
			t.Fatal("pqAddr [0x09] cached PK missing after H=4")
		}
		if _, ok, _ := ms4.GetAccountStore(bobV1.addr).GetCachedPublicKey(); ok {
			rel4()
			t.Fatal("F-04.1 violation: v1 block wrote [0x09] cached PK!")
		}
		if _, ok, _ := ms4.GetAccountStore(bobV1.addr).GetLegacyEd25519PK(); ok {
			rel4()
			t.Fatal("F-04.1 violation: v1 block wrote [0x0a] legacy Ed25519 PK!")
		}
		rel4()
	}

	// H=5: Cached-PK repeat spend (ErrABPublicKeyMustBeCached if PK included),
	// competing RotateKey sends S_1 & S_2 by Alice, and PTLC unlock to 0x02 pqAddr (F-10.2)!
	var rotSend1Hash, rotSend2Hash types.Hash
	var aliceRotKP *crypto.PQKeyPair
	{
		ms4, rel4 := h.mp.GetFrontierMomentumStore()
		m4HH, _ := ms4.Identifier()
		vctx4 := verifier.NewStoreContext(ms4, h.mp, nil, params).WithInclusionHeight(6)

		// Repeat v2 spend on pqAddr MUST omit PublicKey (Path B [0x09] cached!).
		pqPrev, _ := ms4.GetAccountStore(pqAddr).Identifier()
		pqRepeat := &nom.AccountBlock{
			Version:              2,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			PreviousHash:         pqPrev.Hash,
			Height:               2,
			MomentumAcknowledged: m4HH,
			Address:              pqAddr,
			ToAddress:            bobV1.addr,
			Amount:               common.FromUint64(100),
			TokenStandard:        types.ZnnTokenStandard,
			FusedPlasma:          120_000,
		}
		signV2Block(t, pqRepeat, pqKP, true) // erroneously includes PublicKey!
		if _, err := sup.ApplyBlock(vctx4, pqRepeat, ApplyOptions{External: true, InclusionHeight: 6}); !errors.Is(err, vmerr.ErrABPublicKeyMustBeCached) {
			rel4()
			t.Fatalf("repeat spend with inline PK err = %v, want ErrABPublicKeyMustBeCached", err)
		}
		signV2Block(t, pqRepeat, pqKP, false) // omit PublicKey -> succeeds!
		execPQ2, err := sup.ApplyBlock(vctx4, pqRepeat, ApplyOptions{StrictPoW: false, ContractReceiveRules: true, InclusionHeight: 6})
		if err != nil {
			rel4()
			t.Fatalf("ApplyBlock(pqRepeat cached PK): %v", err)
		}

		// Alice emits two competing RotateKey UserSends (S_1 at Height=1, S_2 at Height=2)
		// both with expectedRotationNonce=0 before AuthRegistry executes ContractReceive!
		var rotSeed1, rotSeed2 [32]byte
		rotSeed1[0] = 0xc1
		rotSeed2[0] = 0xc2
		aliceRotKP, err = crypto.NewMLDSA44PQKeyPair(rotSeed1[:])
		if err != nil {
			rel4()
			t.Fatal(err)
		}
		aliceRotKP2, err := crypto.NewMLDSA44PQKeyPair(rotSeed2[:])
		if err != nil {
			rel4()
			t.Fatal(err)
		}
		genHash := auth_registry.ResolveGenesisHash(ms4, params)

		popS1 := auth_registry.AuthPopInput{
			ChainIdentifier:       params.ChainIdentifier(),
			GenesisMomentumHash:   genHash,
			OpByte:                auth_registry.AuthPopOpRotateKey,
			TargetAddress:         aliceLegacy.addr,
			SenderAddress:         aliceLegacy.addr,
			SenderHeight:          1,
			ExpectedRotationNonce: 0,
			PrevActivePubKeyHash:  types.ZeroHash,
			AlgId:                 crypto.AlgMLDSA44,
			NewPublicKeyRaw:       aliceRotKP.PublicKeyWire()[1:],
		}
		dS1 := auth_registry.AuthPopDigest(popS1)
		sigS1, _ := aliceRotKP.SignBoundDeterministic(crypto.DomainAuthPopV3, dS1[:])
		dataS1, _ := auth_registry.ABI().PackMethod("RotateKey", crypto.AlgMLDSA44, uint64(0), aliceRotKP.PublicKeyWire()[1:], sigS1)
		aliceS1 := &nom.AccountBlock{
			Version:              2,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			Height:               1,
			MomentumAcknowledged: m4HH,
			Address:              aliceLegacy.addr,
			ToAddress:            types.AuthRegistryContract,
			Data:                 dataS1,
			FusedPlasma:          350_000,
		}
		signV2Block(t, aliceS1, aliceEdPQ, true) // Path C first reveal writes [0x09] & [0x0a]

		popS2 := auth_registry.AuthPopInput{
			ChainIdentifier:       params.ChainIdentifier(),
			GenesisMomentumHash:   genHash,
			OpByte:                auth_registry.AuthPopOpRotateKey,
			TargetAddress:         aliceLegacy.addr,
			SenderAddress:         aliceLegacy.addr,
			SenderHeight:          2,
			ExpectedRotationNonce: 0, // competing stale generation!
			PrevActivePubKeyHash:  types.ZeroHash,
			AlgId:                 crypto.AlgMLDSA44,
			NewPublicKeyRaw:       aliceRotKP2.PublicKeyWire()[1:],
		}
		dS2 := auth_registry.AuthPopDigest(popS2)
		sigS2, _ := aliceRotKP2.SignBoundDeterministic(crypto.DomainAuthPopV3, dS2[:])
		dataS2, _ := auth_registry.ABI().PackMethod("RotateKey", crypto.AlgMLDSA44, uint64(0), aliceRotKP2.PublicKeyWire()[1:], sigS2)
		aliceS2 := &nom.AccountBlock{
			Version:              2,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			PreviousHash:         aliceS1.Hash,
			Height:               2,
			MomentumAcknowledged: m4HH,
			Address:              aliceLegacy.addr,
			ToAddress:            types.AuthRegistryContract,
			Data:                 dataS2,
			FusedPlasma:          350_000,
		}
		signV2Block(t, aliceS2, aliceEdPQ, false) // Path B omits PublicKey in same momentum!
		rel4()

		// Execute both contiguous blocks in H=5!
		m5 := buildAndCommitMomentum(1_700_000_040, []*nom.AccountBlock{execPQ2.Block, aliceS1, aliceS2})
		_ = m5
		rotSend1Hash = aliceS1.Hash
		rotSend2Hash = aliceS2.Hash
	}

	// H=6: AuthRegistry executes ContractReceive(S_1) -> Version=2, Data=be_u64(1) (pendingEffectiveHeight = 7),
	// AND ContractReceive(S_2) -> Version=2, Data=be_u64(2) clean rollback (ErrAuthStaleGeneration)!
	{
		ms5, rel5 := h.mp.GetFrontierMomentumStore()
		m5HH, _ := ms5.Identifier()

		// Verify Alice's [0x0a] legacyEd25519PK was persisted by H=5 first reveal.
		if lpk, ok, _ := ms5.GetAccountStore(aliceLegacy.addr).GetLegacyEd25519PK(); !ok || !bytes.Equal(lpk[:], aliceLegacy.pub) {
			rel5()
			t.Fatal("Alice [0x0a] legacyEd25519PK missing after v2 first reveal")
		}

		vctx5 := verifier.NewStoreContext(ms5, h.mp, h.ap, params).WithInclusionHeight(7)
		recv1Tx, rb1, err := sup.GenerateContractReceive(vctx5, types.AuthRegistryContract, rotSend1Hash, m5HH, h.mp.GetMomentumStoreAt)
		if err != nil || rb1 != nil {
			rel5()
			t.Fatalf("GenerateContractReceive(S_1): err=%v rb=%v", err, rb1)
		}
		if recv1Tx.Block.Version != 2 || binary.BigEndian.Uint64(recv1Tx.Block.Data) != 1 {
			rel5()
			t.Fatalf("ContractReceive(S_1) version=%d status=%d, want 2 and 1",
				recv1Tx.Block.Version, binary.BigEndian.Uint64(recv1Tx.Block.Data))
		}
		if err := h.ap.AddAccountBlockTransaction(recv1Tx, true, pow.MinResourcePrice, pow.MinResourcePrice); err != nil {
			rel5()
			t.Fatalf("AccountPool.Add(recv1Tx): %v", err)
		}

		recv2Tx, rb2, err := sup.GenerateContractReceive(vctx5, types.AuthRegistryContract, rotSend2Hash, m5HH, h.mp.GetMomentumStoreAt)
		rel5()
		if err != nil || !errors.Is(rb2, vmerr.ErrAuthStaleGeneration) {
			t.Fatalf("GenerateContractReceive(S_2): err=%v rb=%v, want ErrAuthStaleGeneration rollback", err, rb2)
		}
		if recv2Tx.Block.Version != 2 || binary.BigEndian.Uint64(recv2Tx.Block.Data) != 2 {
			t.Fatalf("ContractReceive(S_2) version=%d status=%d, want 2 and 2 (rollback)",
				recv2Tx.Block.Version, binary.BigEndian.Uint64(recv2Tx.Block.Data))
		}

		buildAndCommitMomentum(1_700_000_050, []*nom.AccountBlock{recv1Tx.Block, recv2Tx.Block})
	}

	// H=7: Step 0 promotes Alice's pending ML-DSA-44 key onto postPromoStore (Landmine #8)!
	// Inside H=7's m.Content:
	// - Alice's old Ed25519 key AND any v1 downgrade are REJECTED!
	// - Alice's new ML-DSA-44 key (with omitted PublicKey!) SUCCEEDS inside H=7!
	{
		ms6, rel6 := h.mp.GetFrontierMomentumStore()
		m6HH, _ := ms6.Identifier()
		alicePrev, _ := ms6.GetAccountStore(aliceLegacy.addr).Identifier()
		vctx6At7 := verifier.NewStoreContext(ms6, h.mp, nil, params).WithInclusionHeight(8)

		// v1 downgrade attempt on rotated 0x00 Alice -> ErrABVersionInvalid!
		downgrade := &nom.AccountBlock{
			Version:              1,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			PreviousHash:         alicePrev.Hash,
			Height:               3,
			MomentumAcknowledged: m6HH,
			Address:              aliceLegacy.addr,
			ToAddress:            bobV1.addr,
			FusedPlasma:          21_000,
		}
		signAB(downgrade, aliceLegacy)
		if err := verifier.VerifyAccountBlock(vctx6At7, downgrade, false); !errors.Is(err, vmerr.ErrABVersionInvalid) {
			rel6()
			t.Fatalf("v1 downgrade on rotated 0x00 account err = %v, want ErrABVersionInvalid", err)
		}

		// Old Ed25519 v2 signature on rotated 0x00 Alice -> ErrABSignatureInvalid!
		oldKeyAttempt := &nom.AccountBlock{
			Version:              2,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			PreviousHash:         alicePrev.Hash,
			Height:               3,
			MomentumAcknowledged: m6HH,
			Address:              aliceLegacy.addr,
			ToAddress:            bobV1.addr,
			FusedPlasma:          120_000,
		}
		signV2Block(t, oldKeyAttempt, aliceEdPQ, false)
		if _, err := sup.ApplyBlock(vctx6At7, oldKeyAttempt, ApplyOptions{External: true, InclusionHeight: 8}); !errors.Is(err, vmerr.ErrABSignatureInvalid) {
			rel6()
			t.Fatalf("old Ed25519 key post-promotion err = %v, want ErrABSignatureInvalid", err)
		}

		// Promoted ML-DSA-44 key (PublicKey omitted!) succeeds in H=7!
		alicePromoted := oldKeyAttempt.Copy()
		signV2Block(t, alicePromoted, aliceRotKP, false)
		rel6()

		m7 := buildAndCommitMomentum(1_700_000_060, []*nom.AccountBlock{alicePromoted})
		view7 := h.nomStore.AcquireView()
		ephemRoot7, err := smt.ComputeEphemeralStateRoot(view7, nil)
		view7.Release()
		if err != nil || ephemRoot7 != m7.StateRoot {
			t.Fatalf("H=7 smt-v1 StateRoot mismatch after Step-0 promotion: m7=%s ephem=%s err=%v",
				m7.StateRoot, ephemRoot7, err)
		}
	}

	// Test Rollback across H_spork10 and H_spork9 (8 -> 4 -> 3)!
	{
		if err := h.mp.RollbackTo(4); err != nil {
			t.Fatalf("RollbackTo(4): %v", err)
		}
		if h.mp.StateTree().Root() != m3.StateRoot {
			t.Fatalf("RollbackTo(4) StateTree root = %s, want m3 %s", h.mp.StateTree().Root(), m3.StateRoot)
		}
		if err := h.mp.RollbackTo(3); err != nil {
			t.Fatalf("RollbackTo(3): %v", err)
		}
		if h.mp.StateTree().Initialized() {
			t.Fatal("expected smt-v1 StateTree reset after rolling back below H_spork9")
		}
	}
	_ = m4
}

func TestPQ05_PostSunsetEnforcementAndHybridEscapeHatch(t *testing.T) {
	t.Parallel()

	sporkKP := newKP(0x77)
	params := pqTestParams(t, sporkKP.addr)
	h := newSupHarness(t, params)

	legacyUser := newKP(0x31)
	var hybEdSeed, hybMLSeed [32]byte
	hybEdSeed[0] = 0xd1
	hybMLSeed[0] = 0xd2
	hybKP, err := crypto.NewHybridEdMLDSA44KeyPair(hybEdSeed[:], hybMLSeed[:])
	if err != nil {
		t.Fatal(err)
	}
	pureMLKP, err := crypto.NewMLDSA44PQKeyPair(hybMLSeed[:])
	if err != nil {
		t.Fatal(err)
	}
	hybAddr, err := types.DerivePQAddressFromWire(hybKP.PublicKeyWire())
	if err != nil {
		t.Fatal(err)
	}

	cfg := params.Config()
	// Activate DP, StateRoot (#9), PQAccounts (#10) at H=2, and LegacyCryptoSunset (#14) at H=3!
	h.commitGenesis(func(ms *chain.MomentumStore) {
		fundZnnAndFusionInGenesis(t, ms, legacyUser.addr, hybAddr)
		putActiveSporkInStore(t, ms, types.Hash(cfg.DynamicPlasmaSporkID), "dp", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.StateRootSporkID), "sr", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.PQAccountsSporkID), "pq", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.LegacyCryptoSunsetSporkID), "sunset", 3)
	})

	sup := NewSupervisor(SupervisorConfig{
		Registry:   NewFullRegistry(params),
		Params:     params,
		ChainCache: h.chainCache,
	})
	mvm := NewMomentumVM(sup)

	// H=2 (pre-sunset): cache hybAddr's 0x81 hybrid public key in [0x09].
	ms1, rel1 := h.mp.GetFrontierMomentumStore()
	genHH, _ := ms1.Identifier()
	hybBlk1 := &nom.AccountBlock{
		Version:              2,
		ChainIdentifier:      params.ChainIdentifier(),
		BlockType:            nom.BlockTypeUserSend,
		Height:               1,
		MomentumAcknowledged: genHH,
		Address:              hybAddr,
		ToAddress:            legacyUser.addr,
		FusedPlasma:          210_000,
	}
	signV2Block(t, hybBlk1, hybKP, true)
	cand2 := &nom.Momentum{
		Version:         3,
		ChainIdentifier: params.ChainIdentifier(),
		PreviousHash:    genHH.Hash,
		Height:          2,
		TimestampUnix:   1_700_000_010,
		Content:         nom.MomentumContent{hybBlk1.Header()},
		NextFusionPrice: pow.MinResourcePrice,
		NextWorkPrice:   pow.MinResourcePrice,
	}
	tx2, err := mvm.ApplyMomentum(ms1, &nom.DetailedMomentum{
		Momentum:      cand2,
		AccountBlocks: []*nom.AccountBlock{hybBlk1},
	}, ApplyMomentumOptions{NowUnix: 1_700_000_010, BuildChangesHash: true})
	rel1()
	if err != nil {
		t.Fatalf("H=2 ApplyMomentum: %v", err)
	}
	signMom(tx2.Detailed.Momentum, h.producer)
	if err := h.mp.AddMomentumTransaction(tx2); err != nil {
		t.Fatal(err)
	}

	// H=3 (H_inc == H_sunset!):
	// 1. Version=1 user block rejected with ErrABLegacyCryptoDisabled.
	// 2. Normal 0x81 transfer rejected with ErrABLegacyCryptoDisabled.
	// 3. 0x81 UpgradeHybridToPureMLDSA44 signed with ML-DSA-44 half (zeroed 64B Ed25519 slot) SUCCEEDS!
	ms2, rel2 := h.mp.GetFrontierMomentumStore()
	defer rel2()
	m2HH, _ := ms2.Identifier()
	vctxAt3 := verifier.NewStoreContext(ms2, h.mp, nil, params).WithInclusionHeight(3)

	v1PostSunset := &nom.AccountBlock{
		Version:              1,
		ChainIdentifier:      params.ChainIdentifier(),
		BlockType:            nom.BlockTypeUserSend,
		Height:               1,
		MomentumAcknowledged: m2HH,
		Address:              legacyUser.addr,
		ToAddress:            hybAddr,
		FusedPlasma:          21_000,
	}
	signAB(v1PostSunset, legacyUser)
	if _, err := sup.ApplyBlock(vctxAt3, v1PostSunset, ApplyOptions{External: true, InclusionHeight: 3}); !errors.Is(err, vmerr.ErrABLegacyCryptoDisabled) {
		t.Fatalf("post-sunset v1 err = %v, want ErrABLegacyCryptoDisabled", err)
	}

	hybPrev, _ := ms2.GetAccountStore(hybAddr).Identifier()
	hybNormalSend := &nom.AccountBlock{
		Version:              2,
		ChainIdentifier:      params.ChainIdentifier(),
		BlockType:            nom.BlockTypeUserSend,
		PreviousHash:         hybPrev.Hash,
		Height:               2,
		MomentumAcknowledged: m2HH,
		Address:              hybAddr,
		ToAddress:            legacyUser.addr,
		FusedPlasma:          210_000,
	}
	signV2Block(t, hybNormalSend, hybKP, false)
	if _, err := sup.ApplyBlock(vctxAt3, hybNormalSend, ApplyOptions{External: true, InclusionHeight: 3}); !errors.Is(err, vmerr.ErrABLegacyCryptoDisabled) {
		t.Fatalf("post-sunset normal 0x81 err = %v, want ErrABLegacyCryptoDisabled", err)
	}

	// Build post-sunset UpgradeHybridToPureMLDSA44 escape-hatch UserSend!
	genHash := auth_registry.ResolveGenesisHash(ms2, params)
	popUpg := auth_registry.AuthPopInput{
		ChainIdentifier:       params.ChainIdentifier(),
		GenesisMomentumHash:   genHash,
		OpByte:                auth_registry.AuthPopOpUpgradeHybrid,
		TargetAddress:         hybAddr,
		SenderAddress:         hybAddr,
		SenderHeight:          2,
		ExpectedRotationNonce: 0,
		PrevActivePubKeyHash:  types.ZeroHash,
		AlgId:                 crypto.AlgMLDSA44,
		NewPublicKeyRaw:       pureMLKP.PublicKeyWire()[1:],
	}
	dUpg := auth_registry.AuthPopDigest(popUpg)
	popSig, err := pureMLKP.SignBoundDeterministic(crypto.DomainAuthPopV3, dUpg[:])
	if err != nil {
		t.Fatal(err)
	}
	upgData, _ := auth_registry.ABI().PackMethod("UpgradeHybridToPureMLDSA44", uint64(0), popSig)
	hybEscape := &nom.AccountBlock{
		Version:              2,
		ChainIdentifier:      params.ChainIdentifier(),
		BlockType:            nom.BlockTypeUserSend,
		PreviousHash:         hybPrev.Hash,
		Height:               2,
		MomentumAcknowledged: m2HH,
		Address:              hybAddr,
		ToAddress:            types.AuthRegistryContract,
		Data:                 upgData,
		FusedPlasma:          350_000,
	}
	hybEscape.Hash = hybEscape.ComputeHash()
	halfSig, err := hybKP.SignBoundDeterministic(crypto.DomainAccountBlockV2, hybEscape.Hash[:])
	if err != nil {
		t.Fatalf("SignBoundDeterministic(hybKP): %v", err)
	}
	clear(halfSig[1 : 1+crypto.Ed25519SigSize])
	hybEscape.Signature = halfSig

	if _, err := sup.ApplyBlock(vctxAt3, hybEscape, ApplyOptions{StrictPoW: false, ContractReceiveRules: true, InclusionHeight: 3}); err != nil {
		t.Fatalf("post-sunset UpgradeHybridToPureMLDSA44 escape hatch rejected: %v", err)
	}

	// Verify Momentum v3 524,288 B ProofWitness budget enforcement (ErrMProofWitnessTooBig, uncommitted body error).
	var witnessBlocks []*nom.AccountBlock
	var witnessHeaders nom.MomentumContent
	for i := 0; i < 5; i++ {
		var seed [32]byte
		seed[0] = 0xe0 + byte(i)
		wKP, kErr := crypto.NewMLDSA44PQKeyPair(seed[:])
		if kErr != nil {
			t.Fatal(kErr)
		}
		wAddr, aErr := types.DerivePQAddressFromWire(wKP.PublicKeyWire())
		if aErr != nil {
			t.Fatal(aErr)
		}
		wb := &nom.AccountBlock{
			Version:              2,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			Height:               1,
			MomentumAcknowledged: m2HH,
			Address:              wAddr,
			ToAddress:            types.AuthRegistryContract,
			ProofWitness:         bytes.Repeat([]byte{0x5a}, 110_000), // 5 * 110,000 = 550,000 > 524,288
			Difficulty:           4,
		}
		signV2Block(t, wb, wKP, true)
		witnessBlocks = append(witnessBlocks, wb)
		witnessHeaders = append(witnessHeaders, wb.Header())
	}
	overBudgetMom := &nom.Momentum{
		Version:         3,
		ChainIdentifier: params.ChainIdentifier(),
		PreviousHash:    m2HH.Hash,
		Height:          3,
		TimestampUnix:   1_700_000_020,
		Content:         witnessHeaders,
		NextFusionPrice: pow.MinResourcePrice,
		NextWorkPrice:   pow.MinResourcePrice,
	}
	wErr := verifier.VerifyMomentum(vctxAt3, &nom.DetailedMomentum{
		Momentum:      overBudgetMom,
		AccountBlocks: witnessBlocks,
	}, 1_700_000_020)
	if !errors.Is(wErr, vmerr.ErrMProofWitnessTooBig) {
		t.Fatalf("over-budget ProofWitness momentum err = %v, want ErrMProofWitnessTooBig", wErr)
	}
	if !vmerr.IsBodyDeliveryError(wErr) {
		t.Fatalf("expected ErrMProofWitnessTooBig to be classified as body-delivery error, got %v", wErr)
	}

	// L-3: Post-sunset v2 [0x00||32B] Ed25519 user block MUST also be rejected with ErrABLegacyCryptoDisabled!
	var edSeedPost [32]byte
	edSeedPost[0] = 0xf1
	edPQPost, err := crypto.NewEd25519PQKeyPair(edSeedPost[:])
	if err != nil {
		t.Fatal(err)
	}
	edAddrPost := types.PubKeyToAddress(edPQPost.PublicKeyWire()[1:])
	v2EdPostSunset := &nom.AccountBlock{
		Version:              2,
		ChainIdentifier:      params.ChainIdentifier(),
		BlockType:            nom.BlockTypeUserSend,
		Height:               1,
		MomentumAcknowledged: m2HH,
		Address:              edAddrPost,
		ToAddress:            hybAddr,
		Difficulty:           4,
	}
	signV2Block(t, v2EdPostSunset, edPQPost, true)
	if _, err := sup.ApplyBlock(vctxAt3, v2EdPostSunset, ApplyOptions{External: true, InclusionHeight: 3}); !errors.Is(err, vmerr.ErrABLegacyCryptoDisabled) {
		t.Fatalf("post-sunset v2 [0x00||32B] Ed25519 err = %v, want ErrABLegacyCryptoDisabled", err)
	}
}

func TestPQ05_Round1AuditRegressions_H1_H2_H3_M1_M2_L3(t *testing.T) {
	t.Parallel()

	sporkKP := newKP(0x91)
	params := pqTestParams(t, sporkKP.addr)
	h := newSupHarness(t, params)

	alice00 := newKP(0x21)
	bob00 := newKP(0x22)
	var bobSeed [32]byte
	for i := range bobSeed {
		bobSeed[i] = 0x22 + byte(i*11)
	}
	bobEdPQ, err := crypto.NewEd25519PQKeyPair(bobSeed[:])
	if err != nil {
		t.Fatal(err)
	}
	unexpTarget := newKP(0x23)
	extraProd := newKP(0x24)
	postPtlcKP := newKP(0x25)

	var pqSeed1, pqSeed2 [32]byte
	pqSeed1[0] = 0xa7
	pqSeed2[0] = 0xa8
	pqKP1, err := crypto.NewMLDSA44PQKeyPair(pqSeed1[:])
	if err != nil {
		t.Fatal(err)
	}
	pqKP2, err := crypto.NewMLDSA44PQKeyPair(pqSeed2[:])
	if err != nil {
		t.Fatal(err)
	}
	pqAddr1, err := types.DerivePQAddressFromWire(pqKP1.PublicKeyWire())
	if err != nil {
		t.Fatal(err)
	}

	cfg := params.Config()
	// Genesis H=1: activate Phase-0 sporks + StateRoot (#9) at H=2, PQAccounts (#10) at H=5.
	h.commitGenesis(func(ms *chain.MomentumStore) {
		fundZnnAndFusionInGenesis(t, ms, alice00.addr, bob00.addr, pqAddr1)
		putActiveSporkInStore(t, ms, types.Hash(cfg.AcceleratorSporkID), "accel", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.BridgeAndLiquiditySporkID), "bl", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.HtlcSporkID), "htlc", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.DynamicPlasmaSporkID), "dp", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.PtlcSporkID), "ptlc", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.StateRootSporkID), "sr", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.PQAccountsSporkID), "pq", 5)
	})

	sup := NewSupervisor(SupervisorConfig{
		Registry:   NewFullRegistry(params),
		Params:     params,
		ChainCache: h.chainCache,
	})
	mvm := NewMomentumVM(sup)

	commitAt := func(ts uint64, signer testKP, blocks []*nom.AccountBlock) *nom.Momentum {
		t.Helper()
		ms, rel := h.mp.GetFrontierMomentumStore()
		prevM, err := ms.Frontier()
		if err != nil {
			rel()
			t.Fatal(err)
		}
		isDP := prevM.Height >= 2
		pF, pW := pow.ActivePrices(prevM.Version, prevM.NextFusionPrice, prevM.NextWorkPrice)
		incMask, _ := ms.SporkMaskAtHeight(prevM.Height+1, params)
		vars := pow.DefaultPlasmaVariablesForSporkMask(params, incMask)
		var usedF, usedW uint64
		ordered := sortAccountBlocks(blocks)
		headers := make(nom.MomentumContent, len(ordered))
		for i, b := range ordered {
			headers[i] = b.Header()
			if !types.IsEmbeddedAddress(b.Address) && isDP {
				maMask, _ := ms.SporkMaskAtHeight(b.MomentumAcknowledged.Height, params)
				baseP, bErr := pow.GetBasePlasmaForAccountBlock(b, maMask)
				if bErr != nil {
					rel()
					t.Fatal(bErr)
				}
				bf, bw := pow.ComputeBasePlasma(false, b.FusedPlasma, b.Difficulty, baseP, pF, pW, true)
				usedF += bf
				usedW += bw
			}
		}
		ver := uint64(3)
		var nextF, nextW uint64
		if isDP {
			nextF = pow.NextResourcePrice(pF, usedF, vars.FusedPlasmaTarget, vars)
			nextW = pow.NextResourcePrice(pW, usedW, vars.PowPlasmaTarget, vars)
		} else {
			nextF = pow.MinResourcePrice
			nextW = pow.MinResourcePrice
		}
		cand := &nom.Momentum{
			Version:         ver,
			ChainIdentifier: params.ChainIdentifier(),
			PreviousHash:    prevM.Hash,
			Height:          prevM.Height + 1,
			TimestampUnix:   ts,
			Content:         headers,
			NextFusionPrice: nextF,
			NextWorkPrice:   nextW,
		}
		tx, err := mvm.ApplyMomentum(ms, &nom.DetailedMomentum{
			Momentum:      cand,
			AccountBlocks: ordered,
		}, ApplyMomentumOptions{NowUnix: ts, StoreLoader: h.mp.GetMomentumStoreAt, BuildChangesHash: true})
		rel()
		if err != nil {
			t.Fatalf("ApplyMomentum(H=%d): %v", cand.Height, err)
		}
		signMom(tx.Detailed.Momentum, signer)
		if err := h.mp.AddMomentumTransaction(tx); err != nil {
			t.Fatalf("AddMomentumTransaction(H=%d): %v", cand.Height, err)
		}
		return tx.Detailed.Momentum
	}

	// Commit empty H=2 so Phase-0 sporks (including PtlcSpork & DP) are active at MA=H=2!
	commitAt(1_700_000_005, h.producer, nil)

	// H=3: Alice sends a PTLC.Create UserSend acknowledging H=2 (before Spork #10!).
	var ptlcSendHash types.Hash
	{
		ms2, rel2 := h.mp.GetFrontierMomentumStore()
		m2HH, _ := ms2.Identifier()
		ptlcData, err := ptlc.ABI().PackMethod("Create", int64(1_800_000_000), ptlc.PointTypeEd25519, []byte(postPtlcKP.pub), bob00.addr)
		if err != nil {
			rel2()
			t.Fatal(err)
		}
		ptlcSend := &nom.AccountBlock{
			Version:              1,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			Height:               1,
			MomentumAcknowledged: m2HH,
			Address:              alice00.addr,
			ToAddress:            types.PtlcContract,
			Amount:               common.FromUint64(50),
			TokenStandard:        types.ZnnTokenStandard,
			Data:                 ptlcData,
			FusedPlasma:          105_000,
		}
		signAB(ptlcSend, alice00)
		vctx2 := verifier.NewStoreContext(ms2, h.mp, nil, params).WithInclusionHeight(3)
		execSend, err := sup.ApplyBlock(vctx2, ptlcSend, ApplyOptions{StrictPoW: false, ContractReceiveRules: true, InclusionHeight: 3})
		rel2()
		if err != nil {
			t.Fatal(err)
		}
		ptlcSendHash = execSend.Block.Hash
		commitAt(1_700_000_010, h.producer, []*nom.AccountBlock{execSend.Block})
	}

	// M-1: Generate a Version=1 PTLC ContractReceive at H=3 (for H_inc=4 < H_spork10=5)
	// and insert it into AccountPool, then commit an EMPTY H=4 so H_inc crosses into H=5 (H_spork10)!
	// AccountPool MUST evict the stale Version=1 PTLC receive automatically!
	var syntheticSpamAddrs []types.Address
	{
		ms3, rel3 := h.mp.GetFrontierMomentumStore()
		m3HH, _ := ms3.Identifier()
		vctx3 := verifier.NewStoreContext(ms3, h.mp, h.ap, params).WithInclusionHeight(4)
		ptlcRecvV1, rb, err := sup.GenerateContractReceive(vctx3, types.PtlcContract, ptlcSendHash, m3HH, h.mp.GetMomentumStoreAt)
		rel3()
		if err != nil || rb != nil || ptlcRecvV1.Block.Version != 1 {
			t.Fatalf("pre-Spork10 PTLC receive: err=%v rb=%v ver=%d, want ver=1", err, rb, ptlcRecvV1.Block.Version)
		}
		if err := h.ap.AddAccountBlockTransaction(ptlcRecvV1, true, pow.MinResourcePrice, pow.MinResourcePrice); err != nil {
			t.Fatalf("AccountPool.Add(ptlcRecvV1): %v", err)
		}
		if got := len(h.ap.GetUncommittedAccountBlocksByAddress(types.PtlcContract)); got != 1 {
			t.Fatalf("expected 1 uncommitted PTLC receive before H=4 commit, got %d", got)
		}

		// Also inject 300 pre-Spork10 external reveals into ExternalRevealIndex to exercise H-2 batching at H=5 & H=6.
		for i := 0; i < 300; i++ {
			var seed [32]byte
			binary.BigEndian.PutUint64(seed[0:8], uint64(i+500))
			seed[31] = 0x7e
			pub := ed25519.NewKeyFromSeed(seed[:]).Public().(ed25519.PublicKey)
			if err := h.mp.ExternalRevealIndex().ApplyMomentum(3, pub, nil); err != nil {
				t.Fatal(err)
			}
			syntheticSpamAddrs = append(syntheticSpamAddrs, types.PubKeyToAddress(pub))
		}

		// Commit empty H=4 -> next inclusion height is H=5 == H_spork10!
		commitAt(1_700_000_020, h.producer, nil)

		if got := len(h.ap.GetUncommittedAccountBlocksByAddress(types.PtlcContract)); got != 0 {
			t.Fatalf("M-1 regression: expected stale v1 PTLC receive evicted at H_spork10 boundary, still have %d", got)
		}
	}

	// H=5 (H_spork10!):
	// - L-3 delayed targetMA pin: regenerate PTLC receive acknowledging m3HH (< H_spork10!) for inclusion at H=5 -> MUST emit Version=2!
	// - Post-content PTLC [0x03] indexing records postPtlcKP.addr in AuthRegistry[0x03]!
	// - H-2 amortized seed flushes first 256 reveals and leaves [0x04] cursor active for H=6!
	// - Seal H=5 with extraProd (unrotated 0x00 producer) so H=6 Step 0 records extraProd in [0x03]!
	{
		ms4, rel4 := h.mp.GetFrontierMomentumStore()
		m3Hdr, _ := ms4.HeaderByHeight(3)
		m3HH := m3Hdr.Identifier()
		vctx4At5 := verifier.NewStoreContext(ms4, h.mp, h.ap, params).WithInclusionHeight(5)

		// L-3: v1 embedded ContractReceive at H_inc=5 >= H_spork10 MUST be rejected with ErrABVersionInvalid!
		ptlcRecvV2, rb, err := sup.GenerateContractReceive(vctx4At5, types.PtlcContract, ptlcSendHash, m3HH, h.mp.GetMomentumStoreAt)
		if err != nil || rb != nil || ptlcRecvV2.Block.Version != 2 {
			rel4()
			t.Fatalf("delayed targetMA PTLC receive at H_inc=5: err=%v rb=%v ver=%d, want ver=2", err, rb, ptlcRecvV2.Block.Version)
		}
		v1Embedded := ptlcRecvV2.Block.Copy()
		v1Embedded.Version = 1
		v1Embedded.Hash = v1Embedded.ComputeHash()
		if err := verifier.VerifyAccountBlock(vctx4At5, v1Embedded, false); !errors.Is(err, vmerr.ErrABVersionInvalid) {
			rel4()
			t.Fatalf("v1 embedded block post-Spork10 err = %v, want ErrABVersionInvalid", err)
		}

		// L-3: 0x02 first-reveal block carrying valid signature from WRONG 0x02 key -> ErrABPublicKeyWrongAddress!
		m4HH, _ := ms4.Identifier()
		wrong0x02 := &nom.AccountBlock{
			Version:              2,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			Height:               1,
			MomentumAcknowledged: m4HH,
			Address:              pqAddr1,
			ToAddress:            bob00.addr,
			FusedPlasma:          150_000,
		}
		signV2Block(t, wrong0x02, pqKP2, true)
		if err := verifier.VerifyAccountBlockTransaction(
			vctx4At5,
			&chain.AccountBlockTransaction{Block: wrong0x02},
			true,
			false,
		); !errors.Is(err, vmerr.ErrABPublicKeyWrongAddress) {
			rel4()
			t.Fatalf("0x02 wrong-address derivation err = %v, want ErrABPublicKeyWrongAddress", err)
		}
		rel4()

		commitAt(1_700_000_030, extraProd, []*nom.AccountBlock{ptlcRecvV2.Block})

		ms5, rel5 := h.mp.GetFrontierMomentumStore()
		// Verify [0x04] seed cursor is active after H=5 (256 of ~301 reveals flushed) AND post-content PTLC key is recorded!
		if cur, hasCur, cErr := ms5.GetAuthExternalSeedCursor(); cErr != nil || !hasCur || cur.NextOffset != 256 {
			rel5()
			t.Fatalf("H=5 [0x04] cursor = (%+v, %v, %v), want active NextOffset=256", cur, hasCur, cErr)
		}
		if pk, ok, _ := ms5.GetExternalEd25519Reveal(postPtlcKP.addr); !ok || !bytes.Equal(pk[:], postPtlcKP.pub) {
			rel5()
			t.Fatal("post-m.Content PTLC [0x03] reveal missing after H=5")
		}
		rel5()
	}

	// H=6:
	// - Step 0 finishes flushing the remaining >256 reveals, deletes [0x04], AND records extraProd (H=5's producer) in [0x03]!
	// - M-2: RescueWithPoKoS UserSend with 1-byte garbage ProofWitness is REJECTED by ApplyBlock before confirmation!
	// - Bob sends 1st v2 block (caches [0x09] ONLY, NO AuthRecord!) AND sends RotateKey + RecordExposedEd25519Key(extraProd.pub)!
	var bobRotHash, bobRecExpHash types.Hash
	{
		ms5, rel5 := h.mp.GetFrontierMomentumStore()
		m5HH, _ := ms5.Identifier()
		vctx5At6 := verifier.NewStoreContext(ms5, h.mp, nil, params).WithInclusionHeight(6)

		// M-2: Garbage ProofWitness on RescueWithPoKoS UserSend MUST fail ApplyBlock with ErrAuthInvalidPoKoS!
		genHash := auth_registry.ResolveGenesisHash(ms5, params)
		popRescue := auth_registry.AuthPopInput{
			ChainIdentifier:       params.ChainIdentifier(),
			GenesisMomentumHash:   genHash,
			OpByte:                auth_registry.AuthPopOpRescuePoKoS,
			TargetAddress:         unexpTarget.addr,
			SenderAddress:         pqAddr1,
			SenderHeight:          1,
			ExpectedRotationNonce: 0,
			PrevActivePubKeyHash:  types.ZeroHash,
			AlgId:                 crypto.AlgMLDSA44,
			NewPublicKeyRaw:       pqKP2.PublicKeyWire()[1:],
		}
		dRescue := auth_registry.AuthPopDigest(popRescue)
		sigRescue, _ := pqKP2.SignBoundDeterministic(crypto.DomainAuthPopV3, dRescue[:])
		rescueData, _ := auth_registry.ABI().PackMethod("RescueWithPoKoS", unexpTarget.addr, crypto.AlgMLDSA44, pqKP2.PublicKeyWire()[1:], sigRescue)
		badRescueSend := &nom.AccountBlock{
			Version:              2,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			Height:               1,
			MomentumAcknowledged: m5HH,
			Address:              pqAddr1,
			ToAddress:            types.AuthRegistryContract,
			Data:                 rescueData,
			ProofWitness:         []byte{crypto.AlgProofWHIRSha3V1}, // 1-byte garbage proof!
			FusedPlasma:          500_000,
		}
		signV2Block(t, badRescueSend, pqKP1, true)
		maMask5, _ := ms5.SporkMaskAtHeight(m5HH.Height, params)
		badRescueBase, _ := pow.GetBasePlasmaForAccountBlock(badRescueSend, maMask5)
		badRescueSend.BasePlasma = badRescueBase
		badRescueSend.TotalPlasma = badRescueSend.FusedPlasma
		signV2Block(t, badRescueSend, pqKP1, true)
		if _, err := sup.ApplyBlock(vctx5At6, badRescueSend, ApplyOptions{External: true, ContractReceiveRules: true, InclusionHeight: 6}); !errors.Is(err, vmerr.ErrAuthInvalidPoKoS) {
			rel5()
			t.Fatalf("M-2 garbage ProofWitness RescueWithPoKoS send err = %v, want ErrAuthInvalidPoKoS", err)
		}

		// Bob sends RotateKey (S_1) and RecordExposedEd25519Key(extraProd.pub) (S_2).
		popBob := auth_registry.AuthPopInput{
			ChainIdentifier:       params.ChainIdentifier(),
			GenesisMomentumHash:   genHash,
			OpByte:                auth_registry.AuthPopOpRotateKey,
			TargetAddress:         bob00.addr,
			SenderAddress:         bob00.addr,
			SenderHeight:          1,
			ExpectedRotationNonce: 0,
			PrevActivePubKeyHash:  types.ZeroHash,
			AlgId:                 crypto.AlgMLDSA44,
			NewPublicKeyRaw:       pqKP2.PublicKeyWire()[1:],
		}
		dBob := auth_registry.AuthPopDigest(popBob)
		sigBob, _ := pqKP2.SignBoundDeterministic(crypto.DomainAuthPopV3, dBob[:])
		rotData, _ := auth_registry.ABI().PackMethod("RotateKey", crypto.AlgMLDSA44, uint64(0), pqKP2.PublicKeyWire()[1:], sigBob)
		bobS1 := &nom.AccountBlock{
			Version:              2,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			Height:               1,
			MomentumAcknowledged: m5HH,
			Address:              bob00.addr,
			ToAddress:            types.AuthRegistryContract,
			Data:                 rotData,
			FusedPlasma:          500_000,
		}
		signV2Block(t, bobS1, bobEdPQ, true)

		recData, _ := auth_registry.ABI().PackMethod("RecordExposedEd25519Key", []byte(extraProd.pub))
		bobS2 := &nom.AccountBlock{
			Version:              2,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			PreviousHash:         bobS1.Hash,
			Height:               2,
			MomentumAcknowledged: m5HH,
			Address:              bob00.addr,
			ToAddress:            types.AuthRegistryContract,
			Data:                 recData,
			FusedPlasma:          200_000,
		}
		signV2Block(t, bobS2, bobEdPQ, false)

		// L-3: PreverifyAccountBlockWithView fast-path auth-tuple hit on pqAddr1!
		pqSend := &nom.AccountBlock{
			Version:              2,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			Height:               1,
			MomentumAcknowledged: m5HH,
			Address:              pqAddr1,
			ToAddress:            alice00.addr,
			FusedPlasma:          200_000,
		}
		signV2Block(t, pqSend, pqKP1, true)
		pqBase, _ := pow.GetBasePlasmaForAccountBlock(pqSend, maMask5)
		pqSend.BasePlasma = pqBase
		pqSend.TotalPlasma = pqSend.FusedPlasma
		pqSend.ChangesHash = types.ZeroHash
		// Populate canonical ChangesHash via local dry-run, then test External=true with PreverifiedBlock!
		dryTx, err := sup.ApplyBlock(vctx5At6, pqSend, ApplyOptions{StrictPoW: false, ContractReceiveRules: true, InclusionHeight: 6})
		if err != nil {
			rel5()
			t.Fatalf("dry ApplyBlock(pqSend): %v", err)
		}
		pqSend = dryTx.Block.Copy()
		fv := h.mp.AcquireFrontierView()
		pvBlk := verifier.PreverifyAccountBlockWithView(pqSend, fv, 6, false, h.mp.ActiveKeyCache())
		fv.Release()
		if pvBlk == nil || pvBlk.ValidMask&verifier.PreverifyAuthSig == 0 || !pvBlk.SigOK {
			rel5()
			t.Fatalf("expected PreverifyAccountBlockWithView PreverifyAuthSig=true, got %+v", pvBlk)
		}
		vctxWithPV := vctx5At6.WithPreverified(pvBlk)
		execPQ, err := sup.ApplyBlock(vctxWithPV, pqSend, ApplyOptions{External: true, ContractReceiveRules: true, InclusionHeight: 6})
		rel5()
		if err != nil {
			t.Fatalf("ApplyBlock(pqSend with PreverifiedBlock): %v", err)
		}

		// H-1: VerifyMomentum on a canonical momentum with in-bounds stripped v2 witness
		// returns an UncommittedBodyError (IsBodyDeliveryError == true) on NextFusionPrice mismatch!
		ms5Check, rel5Check := h.mp.GetFrontierMomentumStore()
		strippedCopy := execPQ.Block.Copy()
		strippedCopy.PublicKey = nil // strip 1313B PublicKey witness -> lowers canonicalBase & usedFused!
		tamperedMom := &nom.Momentum{
			Version:         3,
			ChainIdentifier: params.ChainIdentifier(),
			PreviousHash:    m5HH.Hash,
			Height:          6,
			TimestampUnix:   1_700_000_040,
			Content:         nom.MomentumContent{strippedCopy.Header()},
			NextFusionPrice: pow.MinResourcePrice + 50, // non-matching price triggers ErrMFusionPriceMismatch!
			NextWorkPrice:   pow.MinResourcePrice,
		}
		h1Err := verifier.VerifyMomentum(
			verifier.NewStoreContext(ms5Check, h.mp, nil, params).WithInclusionHeight(6),
			&nom.DetailedMomentum{Momentum: tamperedMom, AccountBlocks: []*nom.AccountBlock{strippedCopy}},
			1_700_000_040,
		)
		rel5Check()
		if !errors.Is(h1Err, vmerr.ErrMFusionPriceMismatch) || !vmerr.IsBodyDeliveryError(h1Err) {
			t.Fatalf("H-1 stripped v2 witness err = %v (bodyDelivery=%v), want bodyDelivery ErrMFusionPriceMismatch",
				h1Err, vmerr.IsBodyDeliveryError(h1Err))
		}

		bobRotHash = bobS1.Hash
		bobRecExpHash = bobS2.Hash
		commitAt(1_700_000_040, extraProd, []*nom.AccountBlock{bobS1, bobS2, execPQ.Block})

		ms6, rel6 := h.mp.GetFrontierMomentumStore()
		// H-2: [0x04] cursor MUST now be finished & deleted, all 300 synthetic reveals present, AND extraProd recorded!
		if _, hasCur, cErr := ms6.GetAuthExternalSeedCursor(); cErr != nil || hasCur {
			rel6()
			t.Fatalf("H=6 expected [0x04] seed cursor completed & deleted, got has=%v err=%v", hasCur, cErr)
		}
		if _, ok, _ := ms6.GetExternalEd25519Reveal(syntheticSpamAddrs[299]); !ok {
			rel6()
			t.Fatal("H-2 tail reveal missing after H=6 amortized flush")
		}
		if _, ok, _ := ms6.GetExternalEd25519Reveal(extraProd.addr); !ok {
			rel6()
			t.Fatal("Step-0 prevM producer [0x03] reveal missing at H=6")
		}
		// L-3: Bob currently has [0x09] cached PK ONLY (NO active AuthRecord yet!).
		// A Version=1 downgrade block on Bob MUST be rejected by the [0x09]-only check!
		bobPrev, _ := ms6.GetAccountStore(bob00.addr).Identifier()
		v1OnCachedOnly := &nom.AccountBlock{
			Version:              1,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			PreviousHash:         bobPrev.Hash,
			Height:               3,
			MomentumAcknowledged: m5HH,
			Address:              bob00.addr,
			ToAddress:            alice00.addr,
			FusedPlasma:          21_000,
		}
		signAB(v1OnCachedOnly, bob00)
		if err := verifier.VerifyAccountBlock(
			verifier.NewStoreContext(ms6, h.mp, nil, params).WithInclusionHeight(7),
			v1OnCachedOnly,
			false,
		); !errors.Is(err, vmerr.ErrABVersionInvalid) {
			rel6()
			t.Fatalf("[0x09]-only v1 downgrade err = %v, want ErrABVersionInvalid", err)
		}
		rel6()
	}

	// H=7 (H-3 Trigger 2!):
	// - Generate TWO consecutive uncommitted AuthRegistry receives in AccountPool:
	//     R_1 = RotateKey(Bob), R_2 = RecordExposedEd25519Key(extraProd.pub) (which Step 0 ALSO seeds at H=7!).
	// - Verify external pool admission (VerifyAndApplyContractReceive) on R_2 AND commit [R_1, R_2] via MomentumVM!
	// - At H=8: Bob's rotation promotes -> Path-A block with inline PublicKey is rejected with ErrABPublicKeyMustBeCached!
	{
		ms6, rel6 := h.mp.GetFrontierMomentumStore()
		m6HH, _ := ms6.Identifier()
		vctx6At7 := verifier.NewStoreContext(ms6, h.mp, h.ap, params).WithInclusionHeight(7)

		r1Tx, rb1, err := sup.GenerateContractReceive(vctx6At7, types.AuthRegistryContract, bobRotHash, m6HH, h.mp.GetMomentumStoreAt)
		if err != nil || rb1 != nil {
			rel6()
			t.Fatalf("GenerateContractReceive(R_1): err=%v rb=%v", err, rb1)
		}
		if err := h.ap.AddAccountBlockTransaction(r1Tx, true, pow.MinResourcePrice, pow.MinResourcePrice); err != nil {
			rel6()
			t.Fatal(err)
		}
		r2Tx, rb2, err := sup.GenerateContractReceive(vctx6At7, types.AuthRegistryContract, bobRecExpHash, m6HH, h.mp.GetMomentumStoreAt)
		if err != nil || rb2 != nil {
			rel6()
			t.Fatalf("GenerateContractReceive(R_2 RecordExposedEd25519Key): err=%v rb=%v", err, rb2)
		}
		// H-3 Trigger 2: VerifyAndApplyContractReceive on 2nd uncommitted AuthRegistry receive MUST match!
		if _, err := sup.VerifyAndApplyContractReceive(vctx6At7, r2Tx.Block, ApplyOptions{
			ContractReceiveRules: true,
			External:             true,
			StoreLoader:          h.mp.GetMomentumStoreAt,
			InclusionHeight:      7,
		}); err != nil {
			rel6()
			t.Fatalf("H-3 Trigger 2 VerifyAndApplyContractReceive(R_2): %v", err)
		}
		rel6()

		commitAt(1_700_000_050, extraProd, []*nom.AccountBlock{r1Tx.Block, r2Tx.Block})

		// Commit empty H=8 so Bob's AuthRecord is promoted in committed state, then verify Path-A inline PK rejection!
		commitAt(1_700_000_060, h.producer, nil)

		ms8, rel8 := h.mp.GetFrontierMomentumStore()
		defer rel8()
		m8HH, _ := ms8.Identifier()
		bobPrev, _ := ms8.GetAccountStore(bob00.addr).Identifier()
		vctx8At9 := verifier.NewStoreContext(ms8, h.mp, nil, params).WithInclusionHeight(9)

		pathAInlinePK := &nom.AccountBlock{
			Version:              2,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			PreviousHash:         bobPrev.Hash,
			Height:               bobPrev.Height + 1,
			MomentumAcknowledged: m8HH,
			Address:              bob00.addr,
			ToAddress:            alice00.addr,
			FusedPlasma:          150_000,
		}
		signV2Block(t, pathAInlinePK, pqKP2, true) // erroneously includes PublicKey on Path-A active AuthRecord!
		if _, err := sup.ApplyBlock(vctx8At9, pathAInlinePK, ApplyOptions{External: true, InclusionHeight: 9}); !errors.Is(err, vmerr.ErrABPublicKeyMustBeCached) {
			t.Fatalf("Path-A inline PublicKey err = %v, want ErrABPublicKeyMustBeCached", err)
		}
	}
}
