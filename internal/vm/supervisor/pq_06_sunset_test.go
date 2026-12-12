package supervisor

import (
	"bytes"
	"crypto/sha256"
	"encoding/base64"
	"errors"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/bridge"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/ptlc"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/swap"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

func pq06SwapSecpSig(t *testing.T, privByte byte, msgPrefix string, sender types.Address) (pubB64, sigB64 string) {
	t.Helper()
	var priv, probe [32]byte
	priv[31], probe[0] = privByte, 0x55
	probeSig, err := crypto.SignRecoverable(probe[:], priv[:])
	if err != nil {
		t.Fatal(err)
	}
	pub65, err := crypto.RecoverPubkey(probe[:], probeSig[:])
	if err != nil {
		t.Fatal(err)
	}
	pubB64 = base64.StdEncoding.EncodeToString(pub65[:])
	body := msgPrefix + pubB64 + " " + sender.String()
	hdr := "Zenon secp256k1 signature:"
	pre := make([]byte, 0, 2+len(hdr)+len(body))
	pre = append(pre, byte(len(hdr)))
	pre = append(pre, hdr...)
	pre = append(pre, uint8(len(body)&0xff))
	pre = append(pre, body...)
	h1 := sha256.Sum256(pre)
	digest := sha256.Sum256(h1[:])
	recSig, err := crypto.SignRecoverable(digest[:], priv[:])
	if err != nil {
		t.Fatal(err)
	}
	var wire [65]byte
	wire[0] = 31 + recSig[64]
	copy(wire[1:], recSig[:64])
	return pubB64, base64.StdEncoding.EncodeToString(wire[:])
}

func signMomentumPQ(t *testing.T, m *nom.Momentum, kp *crypto.PQKeyPair) {
	t.Helper()
	m.PublicKey = kp.PublicKeyWire()
	m.Hash = m.ComputeHash()
	sig, err := kp.SignBoundDeterministic(crypto.DomainMomentumV3, m.Hash[:])
	if err != nil {
		t.Fatalf("SignBoundDeterministic(MomentumV3): %v", err)
	}
	m.Signature = sig
}

// TestPQ06_SunsetInclusionSendRejects_DelayedReceiveRollbacks_AndPtlcReclaimCleanup
// covers Gates ZP-Q23, ZP-Q24, ZP-Q26, and R4-03:
//  1. User sends acknowledging MA < H_sunset included at H_inc >= H_sunset are
//     rejected in VM.ApplySend with ErrABLegacyCryptoDisabled across all sunset
//     Bridge, Swap, Pillar, and classical PTLC selectors (while PQ-admin Bridge.Halt("")
//     remains callable!).
//  2. Pre-sunset sends confirmed at H = H_sunset - 1 whose ContractReceives execute
//     at H_inc >= H_sunset roll back cleanly with ErrABLegacyCryptoDisabled, emit
//     Version=2 ContractReceive + Version=2 refund ContractSend, and advance [0x07]
//     mailbox cursors without stalling.
//  3. Pre-sunset CreateWithReclaimLock (classical pointType 0 / reclaimPointType 0)
//     rejects Unlock & ReclaimWithSignature post-sunset, while allowing TimeLocked
//     to call Ptlc.Reclaim(id) post-expiry to recover 100% of funds and delete BOTH
//     [0x01] ptlcInfo and [0x02] ptlcReclaimLock (zero stranded funds, zero key leaks).
func TestPQ06_SunsetInclusionSendRejects_DelayedReceiveRollbacks_AndPtlcReclaimCleanup(t *testing.T) {
	t.Parallel()

	var prodSeed, adminSeed, userSeed [32]byte
	prodSeed[0], adminSeed[0], userSeed[0] = 0x31, 0x32, 0x33
	pqProd, err := crypto.NewMLDSA44PQKeyPair(prodSeed[:])
	if err != nil {
		t.Fatal(err)
	}

	pqAdmin, err := crypto.NewMLDSA44PQKeyPair(adminSeed[:])
	if err != nil {
		t.Fatal(err)
	}
	pqAdminAddr, _ := types.DerivePQAddressFromWire(pqAdmin.PublicKeyWire())

	pqUser, err := crypto.NewMLDSA44PQKeyPair(userSeed[:])
	if err != nil {
		t.Fatal(err)
	}
	pqUserAddr, _ := types.DerivePQAddressFromWire(pqUser.PublicKeyWire())

	legacyLockKP := newKP(0x44)
	legacyReclaimKP := newKP(0x45)

	baseParams := pqTestParams(t, pqAdminAddr)
	params, err := baseParams.With(func(c *common.ProtocolParamsConfig) {
		c.InitialBridgeAdministrator = [20]byte(pqAdminAddr)
	})
	if err != nil {
		t.Fatal(err)
	}
	cfg := params.Config()
	h := newSupHarness(t, params)

	const (
		genesisTs = 1_700_000_000
		hSunset   = 6
	)
	beSuccess := []byte{0, 0, 0, 0, 0, 0, 0, 1}
	beRollback := []byte{0, 0, 0, 0, 0, 0, 0, 2}

	// Genesis H=1:
	// - Phase-0 sporks + StateRoot (#9) + PQAccounts (#10) active at H=2
	// - LegacyCryptoSunset (#14) active at H_sunset = 6
	h.commitGenesis(func(ms *chain.MomentumStore) {
		fundZnnAndFusionInGenesis(t, ms, pqAdminAddr, pqUserAddr)
		putActiveSporkInStore(t, ms, types.Hash(cfg.AcceleratorSporkID), "accel", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.HtlcSporkID), "htlc", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.BridgeAndLiquiditySporkID), "bridge", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.DynamicPlasmaSporkID), "dp", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.EpochRewardTermsSporkID), "ert", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.PtlcSporkID), "ptlc", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.EmbeddedRefundSporkID), "refund", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.StateRootSporkID), "stateroot", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.PQAccountsSporkID), "pqaccounts", 2)
		putActiveSporkInStore(t, ms, types.Hash(cfg.LegacyCryptoSunsetSporkID), "sunset", hSunset)

		// Seed BridgeInfo with pqAdminAddr as BridgeAdministrator.
		biRaw, pErr := bridge.ABI().PackVariable("bridgeInfo", pqAdminAddr, "", "", false, false, uint64(0), uint64(10), uint64(0), "{}")
		if pErr != nil {
			t.Fatal(pErr)
		}
		biKey := bridge.BridgeInfoKey()
		if sErr := ms.GetAccountStore(types.BridgeContract).SetStorage(biKey[:], biRaw); sErr != nil {
			t.Fatal(sErr)
		}
	})

	sup := NewSupervisor(SupervisorConfig{
		Registry:   NewFullRegistry(params),
		Params:     params,
		ChainCache: h.chainCache,
	})
	mvm := NewMomentumVM(sup)

	buildAndCommit := func(ts uint64, blocks []*nom.AccountBlock) *nom.Momentum {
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
		ordered := sortAccountBlocks(blocks)
		content := make(nom.MomentumContent, len(ordered))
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
		cand := &nom.Momentum{
			Version:         3,
			ChainIdentifier: params.ChainIdentifier(),
			PreviousHash:    prevM.Hash,
			Height:          nextH,
			TimestampUnix:   ts,
			Content:         content,
			NextFusionPrice: pow.NextResourcePrice(pF, usedFused, vars.FusedPlasmaTarget, vars),
			NextWorkPrice:   pow.NextResourcePrice(pW, usedWork, vars.PowPlasmaTarget, vars),
		}
		dm := &nom.DetailedMomentum{Momentum: cand, AccountBlocks: ordered}
		tx, err := mvm.ApplyMomentum(parentMS, dm, ApplyMomentumOptions{
			NowUnix:          ts,
			StoreLoader:      h.mp.GetMomentumStoreAt,
			BuildChangesHash: true,
		})
		if err != nil {
			t.Fatalf("ApplyMomentum(BuildChangesHash, H=%d): %v", nextH, err)
		}
		signMomentumPQ(t, tx.Detailed.Momentum, pqProd)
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

	makePQSend := func(
		ms *chain.MomentumStore,
		kp *crypto.PQKeyPair,
		addr types.Address,
		prevHash types.Hash,
		height uint64,
		ma types.HashHeight,
		to types.Address,
		zts types.ZenonTokenStandard,
		amt common.Uint256,
		data []byte,
	) *nom.AccountBlock {
		t.Helper()
		includePK := height == 1
		var pk []byte
		if includePK {
			pk = kp.PublicKeyWire()
		}
		probeSig := make([]byte, crypto.WireMLDSA44SigSize)
		probeSig[0] = kp.AlgID()
		probe := &nom.AccountBlock{
			Version:              2,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			PreviousHash:         prevHash,
			Height:               height,
			MomentumAcknowledged: ma,
			Address:              addr,
			ToAddress:            to,
			Amount:               amt,
			TokenStandard:        zts,
			Data:                 data,
			PublicKey:            pk,
			Signature:            probeSig,
		}
		maMask, _ := ms.SporkMaskAtHeight(ma.Height, params)
		base, err := pow.GetBasePlasmaForAccountBlock(probe, maMask)
		if err != nil {
			t.Fatalf("GetBasePlasmaForAccountBlock: %v", err)
		}
		blk := &nom.AccountBlock{
			Version:              2,
			ChainIdentifier:      params.ChainIdentifier(),
			BlockType:            nom.BlockTypeUserSend,
			PreviousHash:         prevHash,
			Height:               height,
			MomentumAcknowledged: ma,
			Address:              addr,
			ToAddress:            to,
			Amount:               amt,
			TokenStandard:        zts,
			Data:                 data,
			FusedPlasma:          base,
		}
		signV2Block(t, blk, kp, includePK)
		return blk
	}

	// H=2 (empty Momentum v3): activates Phase-0 + Sporks #9 & #10 for MA >= 2.
	m2 := buildAndCommit(genesisTs+10, nil)
	ma2 := m2.Identifier()

	// H=3 (pre-sunset): pqUser sends CreateWithReclaimLock (classical pointType 0 / reclaimPointType 0).
	const ptlcExp = genesisTs + 500
	ptlcAmount := common.FromUint64(5_00000000)
	createLockData, err := ptlc.ABI().PackMethod(
		"CreateWithReclaimLock",
		int64(ptlcExp),
		ptlc.PointTypeEd25519,
		[]byte(legacyLockKP.pub),
		types.ZeroAddress,
		ptlc.PointTypeEd25519,
		[]byte(legacyReclaimKP.pub),
	)
	if err != nil {
		t.Fatal(err)
	}
	var userSend1 *nom.AccountBlock
	{
		ms2, rel2 := h.mp.GetFrontierMomentumStore()
		vctx3 := verifier.NewStoreContext(ms2, h.mp, nil, params).WithInclusionHeight(3)
		rawSend1 := makePQSend(ms2, pqUser, pqUserAddr, types.ZeroHash, 1, ma2, types.PtlcContract, types.ZnnTokenStandard, ptlcAmount, createLockData)
		execSend1, sErr := sup.ApplyBlock(vctx3, rawSend1, ApplyOptions{ContractReceiveRules: true, InclusionHeight: 3})
		rel2()
		if sErr != nil {
			t.Fatalf("ApplyBlock(CreateWithReclaimLock pre-sunset): %v", sErr)
		}
		userSend1 = execSend1.Block
	}
	m3 := buildAndCommit(genesisTs+20, []*nom.AccountBlock{userSend1})
	ma3 := m3.Identifier()
	createdPtlcID := userSend1.Hash

	// H=4 (pre-sunset): PtlcContract executes CreateWithReclaimLock -> writes [0x01] and [0x02].
	{
		ms3, rel3 := h.mp.GetFrontierMomentumStore()
		vctx4 := verifier.NewStoreContext(ms3, h.mp, nil, params).WithInclusionHeight(4)
		recvTx1, rb1, rErr := sup.GenerateContractReceive(vctx4, types.PtlcContract, userSend1.Hash, ma3, h.mp.GetMomentumStoreAt)
		rel3()
		if rErr != nil || rb1 != nil {
			t.Fatalf("GenerateContractReceive(CreateWithReclaimLock): err=%v rb=%v", rErr, rb1)
		}
		_ = buildAndCommit(genesisTs+25, []*nom.AccountBlock{recvTx1.Block})
	}

	// Verify both [0x01] ptlcInfo and [0x02] ptlcReclaimLock exist at H=4.
	{
		ms4Check, rel4Check := h.mp.GetFrontierMomentumStore()
		var k1, k2 [1 + types.HashSize]byte
		k1[0], k2[0] = 0x01, 0x02
		copy(k1[1:], createdPtlcID[:])
		copy(k2[1:], createdPtlcID[:])
		if _, ok, _ := ms4Check.GetAccountStore(types.PtlcContract).GetStorage(k1[:]); !ok {
			rel4Check()
			t.Fatal("missing [0x01] ptlcInfo after pre-sunset CreateWithReclaimLock")
		}
		if _, ok, _ := ms4Check.GetAccountStore(types.PtlcContract).GetStorage(k2[:]); !ok {
			rel4Check()
			t.Fatal("missing [0x02] ptlcReclaimLock after pre-sunset CreateWithReclaimLock")
		}
		rel4Check()
	}

	// H=5 (= H_sunset - 1, LAST pre-sunset momentum!):
	// Confirm 5 user sends WITHOUT including their ContractReceives yet, so their
	// ContractReceives execute at H_inc >= 6 (= H_sunset) while targetMA < H_sunset!
	//   - userSend2: Ptlc.Create (classical PointTypeEd25519, locking 2 ZNN)
	//   - userSend3: Swap.RetrieveAssets
	//   - userSend4: Ptlc.ReclaimWithSignature on createdPtlcID
	//   - userSend5: Bridge.WrapToken (locking 1 ZNN)
	//   - userSend6: Pillar.RegisterLegacy (locking 15,000 ZNN)
	delayedPtlcAmt := common.FromUint64(2_00000000)
	delayedBridgeAmt := common.FromUint64(1_00000000)
	delayedPillarAmt := cfg.PillarRegisterZnnAmount
	delayedCreateData, _ := ptlc.ABI().PackMethod("Create", int64(genesisTs+900), ptlc.PointTypeEd25519, []byte(legacyLockKP.pub), types.ZeroAddress)
	swapPubB64, swapSigB64 := pq06SwapSecpSig(t, 0x07, "ZNN swap retrieve assets ", pqUserAddr)
	swapData, _ := swap.ABI().PackMethod("RetrieveAssets", swapPubB64, swapSigB64)
	reclaimSigData, _ := ptlc.ABI().PackMethod("ReclaimWithSignature", createdPtlcID, make([]byte, 64))
	wrapData, _ := bridge.ABI().PackMethod("WrapToken", uint32(1), uint32(1), "0x1111111111111111111111111111111111111111")
	legPubB64, legSigB64 := pq06SwapSecpSig(t, 0x08, "ZNN swap retrieve legacy pillar ", pqUserAddr)
	regLegacyData, _ := pillar.ABI().PackMethod("RegisterLegacy", "LegSun", pqUserAddr, pqUserAddr, uint8(0), uint8(0), legPubB64, legSigB64)

	var userSend2, userSend3, userSend4, userSend5, userSend6 *nom.AccountBlock
	{
		ms4, rel4 := h.mp.GetFrontierMomentumStore()
		ma4, _ := ms4.Identifier()
		raw2 := makePQSend(ms4, pqUser, pqUserAddr, userSend1.Hash, 2, ma4, types.PtlcContract, types.ZnnTokenStandard, delayedPtlcAmt, delayedCreateData)
		raw3 := makePQSend(ms4, pqUser, pqUserAddr, raw2.Hash, 3, ma4, types.SwapContract, types.ZnnTokenStandard, common.ZeroUint256(), swapData)
		raw4 := makePQSend(ms4, pqUser, pqUserAddr, raw3.Hash, 4, ma4, types.PtlcContract, types.ZnnTokenStandard, common.ZeroUint256(), reclaimSigData)
		raw5 := makePQSend(ms4, pqUser, pqUserAddr, raw4.Hash, 5, ma4, types.BridgeContract, types.ZnnTokenStandard, delayedBridgeAmt, wrapData)
		raw6 := makePQSend(ms4, pqUser, pqUserAddr, raw5.Hash, 6, ma4, types.PillarContract, types.ZnnTokenStandard, delayedPillarAmt, regLegacyData)
		rel4()

		// Execute through MomentumVM BuildChangesHash in buildAndCommit(H=5)!
		m5Pre := buildAndCommit(genesisTs+30, []*nom.AccountBlock{raw2, raw3, raw4, raw5, raw6})
		ms5Check, rel5Check := h.mp.GetFrontierMomentumStore()
		b2, _ := ms5Check.GetAccountStore(pqUserAddr).ByHeight(2)
		b3, _ := ms5Check.GetAccountStore(pqUserAddr).ByHeight(3)
		b4, _ := ms5Check.GetAccountStore(pqUserAddr).ByHeight(4)
		b5, _ := ms5Check.GetAccountStore(pqUserAddr).ByHeight(5)
		b6, _ := ms5Check.GetAccountStore(pqUserAddr).ByHeight(6)
		rel5Check()
		userSend2, userSend3, userSend4, userSend5, userSend6 = b2, b3, b4, b5, b6
		_ = m5Pre
	}

	ms5, rel5 := h.mp.GetFrontierMomentumStore()
	ma5, _ := ms5.Identifier() // ma5.Height == 5 < hSunset (6)!

	// -------------------------------------------------------------------------
	// PART 1: Inclusion-time send rejection at H_inc = 6 = H_sunset EVEN WHEN
	//         the send acknowledges pre-sunset MA = ma5 (Height 5 < 6)!
	// -------------------------------------------------------------------------
	type sunsetSendCase struct {
		name string
		to   types.Address
		amt  common.Uint256
		data []byte
	}
	b64Sig65 := base64.StdEncoding.EncodeToString(make([]byte, 65))
	updWrapData, _ := bridge.ABI().PackMethod("UpdateWrapRequest", types.Hash{0x01}, b64Sig65)
	unwrapData, pErr := bridge.ABI().PackMethod("UnwrapToken", uint32(2), uint32(1), types.Hash{0x02}, uint32(0), pqUserAddr, "0x1111111111111111111111111111111111111111", common.FromUint64(100), b64Sig65)
	if pErr != nil {
		t.Fatal(pErr)
	}
	redeemData, _ := bridge.ABI().PackMethod("Redeem", types.Hash{0x02}, uint32(0))
	rawPub65, _ := base64.StdEncoding.DecodeString(swapPubB64)
	compPub33, cErr := crypto.CompressPubkey(rawPub65)
	if cErr != nil {
		t.Fatal(cErr)
	}
	compPubB64 := base64.StdEncoding.EncodeToString(compPub33[:])
	changeTssData, _ := bridge.ABI().PackMethod("ChangeTssECDSAPubKey", compPubB64, b64Sig65, b64Sig65)
	haltNonAdminData, _ := bridge.ABI().PackMethod("Halt", b64Sig65)
	unlockData, _ := ptlc.ABI().PackMethod("Unlock", createdPtlcID, make([]byte, 64))
	proxyUnlockData, pErr := ptlc.ABI().PackMethod("ProxyUnlock", createdPtlcID, pqUserAddr, make([]byte, 64))
	if pErr != nil {
		t.Fatal(pErr)
	}

	rejectedSends := []sunsetSendCase{
		{"Bridge.WrapToken", types.BridgeContract, common.FromUint64(1_00000000), wrapData},
		{"Bridge.UpdateWrapRequest", types.BridgeContract, common.ZeroUint256(), updWrapData},
		{"Bridge.UnwrapToken", types.BridgeContract, common.ZeroUint256(), unwrapData},
		{"Bridge.Redeem", types.BridgeContract, common.ZeroUint256(), redeemData},
		{"Bridge.ChangeTssECDSAPubKey", types.BridgeContract, common.ZeroUint256(), changeTssData},
		{"Bridge.Halt(non-admin TSS)", types.BridgeContract, common.ZeroUint256(), haltNonAdminData},
		{"Swap.RetrieveAssets", types.SwapContract, common.ZeroUint256(), swapData},
		{"Pillar.RegisterLegacy", types.PillarContract, cfg.PillarRegisterZnnAmount, regLegacyData},
		{"Ptlc.Create(Ed25519)", types.PtlcContract, common.FromUint64(1_00000000), delayedCreateData},
		{"Ptlc.CreateWithReclaimLock(Ed25519)", types.PtlcContract, common.FromUint64(1_00000000), createLockData},
		{"Ptlc.Unlock", types.PtlcContract, common.ZeroUint256(), unlockData},
		{"Ptlc.ProxyUnlock", types.PtlcContract, common.ZeroUint256(), proxyUnlockData},
		{"Ptlc.ReclaimWithSignature", types.PtlcContract, common.ZeroUint256(), reclaimSigData},
	}

	vctx6Reject := verifier.NewStoreContext(ms5, h.mp, nil, params).WithInclusionHeight(hSunset)
	for _, tc := range rejectedSends {
		badSend := makePQSend(ms5, pqUser, pqUserAddr, userSend6.Hash, 7, ma5, tc.to, types.ZnnTokenStandard, tc.amt, tc.data)
		// Run with External: false first so ApplySend runs directly without pre-ChangesHash check!
		if _, applyErr := sup.ApplyBlock(vctx6Reject, badSend, ApplyOptions{ContractReceiveRules: true, InclusionHeight: hSunset}); !errors.Is(applyErr, vmerr.ErrABLegacyCryptoDisabled) {
			rel5()
			t.Fatalf("%s with MA=5 included at H_inc=6 err = %v, want ErrABLegacyCryptoDisabled", tc.name, applyErr)
		}
	}

	balBeforeH6, err := ms5.GetAccountStore(pqUserAddr).GetBalance(types.ZnnTokenStandard)
	if err != nil {
		rel5()
		t.Fatal(err)
	}

	// -------------------------------------------------------------------------
	// PART 2: At H_inc = 6 (= H_sunset):
	//   - PQ-admin Bridge.Halt("") send SUCCEEDS even with MA = ma5 (< H_sunset)!
	//   - SwapContract delayed receive for userSend3 (targetMA = ma5 < H_sunset)
	//     rolls back cleanly with ErrABLegacyCryptoDisabled!
	//   - PtlcContract delayed receive #1 (userSend2: Create 2 ZNN, targetMA = ma5 < H_sunset)
	//     rolls back cleanly with ErrABLegacyCryptoDisabled and emits a Version=2
	//     2-ZNN refund ContractSend!
	// -------------------------------------------------------------------------
	haltAdminData, _ := bridge.ABI().PackMethod("Halt", "")
	rawAdminHalt := makePQSend(ms5, pqAdmin, pqAdminAddr, types.ZeroHash, 1, ma5, types.BridgeContract, types.ZnnTokenStandard, common.ZeroUint256(), haltAdminData)
	execAdminHalt, err := sup.ApplyBlock(vctx6Reject, rawAdminHalt, ApplyOptions{ContractReceiveRules: true, InclusionHeight: hSunset})
	if err != nil {
		rel5()
		t.Fatalf("ApplyBlock(PQ-admin Bridge.Halt at H_sunset): %v", err)
	}

	swapRecvTx, rbSwap, err := sup.GenerateContractReceive(vctx6Reject, types.SwapContract, userSend3.Hash, ma5, h.mp.GetMomentumStoreAt)
	if err != nil || !errors.Is(rbSwap, vmerr.ErrABLegacyCryptoDisabled) {
		rel5()
		t.Fatalf("Swap delayed receive = (err=%v, rb=%v), want rb=ErrABLegacyCryptoDisabled", err, rbSwap)
	}
	if swapRecvTx.Block.Version != 2 || !bytes.Equal(swapRecvTx.Block.Data, beRollback) {
		rel5()
		t.Fatalf("Swap delayed receive block = (ver=%d, data=%x), want (2, %x)", swapRecvTx.Block.Version, swapRecvTx.Block.Data, beRollback)
	}

	bridgeDelayedWrapTx, rbBridgeWrap, err := sup.GenerateContractReceive(vctx6Reject, types.BridgeContract, userSend5.Hash, ma5, h.mp.GetMomentumStoreAt)
	if err != nil || !errors.Is(rbBridgeWrap, vmerr.ErrABLegacyCryptoDisabled) || len(bridgeDelayedWrapTx.Block.DescendantBlocks) != 1 {
		rel5()
		t.Fatalf("Bridge.WrapToken delayed receive = (err=%v, rb=%v, desc=%d)", err, rbBridgeWrap, len(bridgeDelayedWrapTx.Block.DescendantBlocks))
	}
	bridgeRefundDesc := bridgeDelayedWrapTx.Block.DescendantBlocks[0]
	if bridgeDelayedWrapTx.Block.Version != 2 || !bytes.Equal(bridgeDelayedWrapTx.Block.Data, beRollback) ||
		bridgeRefundDesc.Version != 2 || bridgeRefundDesc.ToAddress != pqUserAddr || bridgeRefundDesc.Amount != delayedBridgeAmt {
		rel5()
		t.Fatalf("Bridge.WrapToken delayed refund = %+v", bridgeRefundDesc)
	}
	bridgeRefundHash := bridgeRefundDesc.Hash

	pillarDelayedLegTx, rbPillarLeg, err := sup.GenerateContractReceive(vctx6Reject, types.PillarContract, userSend6.Hash, ma5, h.mp.GetMomentumStoreAt)
	if err != nil || !errors.Is(rbPillarLeg, vmerr.ErrABLegacyCryptoDisabled) || len(pillarDelayedLegTx.Block.DescendantBlocks) != 1 {
		rel5()
		t.Fatalf("Pillar.RegisterLegacy delayed receive = (err=%v, rb=%v, desc=%d)", err, rbPillarLeg, len(pillarDelayedLegTx.Block.DescendantBlocks))
	}
	pillarRefundDesc := pillarDelayedLegTx.Block.DescendantBlocks[0]
	if pillarDelayedLegTx.Block.Version != 2 || !bytes.Equal(pillarDelayedLegTx.Block.Data, beRollback) ||
		pillarRefundDesc.Version != 2 || pillarRefundDesc.ToAddress != pqUserAddr || pillarRefundDesc.Amount != delayedPillarAmt {
		rel5()
		t.Fatalf("Pillar.RegisterLegacy delayed refund = %+v", pillarRefundDesc)
	}
	pillarRefundHash := pillarRefundDesc.Hash

	ptlcRecvTx1, rbPtlc1, err := sup.GenerateContractReceive(vctx6Reject, types.PtlcContract, userSend2.Hash, ma5, h.mp.GetMomentumStoreAt)
	rel5()
	if err != nil || !errors.Is(rbPtlc1, vmerr.ErrABLegacyCryptoDisabled) || len(ptlcRecvTx1.Block.DescendantBlocks) != 1 {
		t.Fatalf("Ptlc.Create delayed receive = (err=%v, rb=%v, desc=%d)", err, rbPtlc1, len(ptlcRecvTx1.Block.DescendantBlocks))
	}
	refundDesc := ptlcRecvTx1.Block.DescendantBlocks[0]
	if ptlcRecvTx1.Block.Version != 2 || !bytes.Equal(ptlcRecvTx1.Block.Data, beRollback) ||
		refundDesc.Version != 2 || refundDesc.ToAddress != pqUserAddr || refundDesc.Amount != delayedPtlcAmt {
		t.Fatalf("Ptlc.Create delayed refund = %+v", refundDesc)
	}
	refundSendHash := refundDesc.Hash

	m6 := buildAndCommit(ptlcExp+10, []*nom.AccountBlock{
		execAdminHalt.Block,
		swapRecvTx.Block,
		bridgeDelayedWrapTx.Block,
		pillarDelayedLegTx.Block,
		ptlcRecvTx1.Block,
	})
	ma6 := m6.Identifier()

	// H=7 (> H_sunset, post-expiry):
	//   - BridgeContract receives PQ-admin Bridge.Halt("") -> SUCCEEDS (rbBridge == nil, Data == beSuccess)!
	//   - PtlcContract delayed receive #2 (userSend4: ReclaimWithSignature, targetMA = ma5 < H_sunset!)
	//     rolls back cleanly with ErrABLegacyCryptoDisabled AND advances [0x07] cursor!
	//   - pqUser receives 2-ZNN refund (refundSendHash) AND submits Ptlc.Reclaim(createdPtlcID)!
	var reclaimSend, userRecvRefund *nom.AccountBlock
	var recvBase uint64
	{
		ms6, rel6 := h.mp.GetFrontierMomentumStore()
		vctx7 := verifier.NewStoreContext(ms6, h.mp, nil, params).WithInclusionHeight(7)

		bridgeRecvTx, rbBridge, bErr := sup.GenerateContractReceive(vctx7, types.BridgeContract, execAdminHalt.Block.Hash, ma6, h.mp.GetMomentumStoreAt)
		if bErr != nil || rbBridge != nil || bridgeRecvTx.Block.Version != 2 || !bytes.Equal(bridgeRecvTx.Block.Data, beSuccess) {
			rel6()
			t.Fatalf("PQ-admin Bridge.Halt receive = (err=%v, rb=%v, ver=%d, data=%x)", bErr, rbBridge, bridgeRecvTx.Block.Version, bridgeRecvTx.Block.Data)
		}

		// Notice targetMA = ma5 (< H_sunset)! Even with pre-sunset targetMA, H_inc = 7 enforces sunset!
		ptlcRecvTx2, rbPtlc2, pErr2 := sup.GenerateContractReceive(vctx7, types.PtlcContract, userSend4.Hash, ma5, h.mp.GetMomentumStoreAt)
		if pErr2 != nil || !errors.Is(rbPtlc2, vmerr.ErrABLegacyCryptoDisabled) || !bytes.Equal(ptlcRecvTx2.Block.Data, beRollback) {
			rel6()
			t.Fatalf("Ptlc.ReclaimWithSignature delayed receive = (err=%v, rb=%v, data=%x)", pErr2, rbPtlc2, ptlcRecvTx2.Block.Data)
		}

		reclaimData, _ := ptlc.ABI().PackMethod("Reclaim", createdPtlcID)
		rawReclaim := makePQSend(ms6, pqUser, pqUserAddr, userSend6.Hash, 7, ma6, types.PtlcContract, types.ZnnTokenStandard, common.ZeroUint256(), reclaimData)

		mkUserRecv := func(prev types.Hash, h uint64, from types.Hash) *nom.AccountBlock {
			rb := &nom.AccountBlock{
				Version:              2,
				ChainIdentifier:      params.ChainIdentifier(),
				BlockType:            nom.BlockTypeUserReceive,
				PreviousHash:         prev,
				Height:               h,
				MomentumAcknowledged: ma6,
				Address:              pqUserAddr,
				FromBlockHash:        from,
			}
			pr := rb.Copy()
			pr.Signature = make([]byte, crypto.WireMLDSA44SigSize)
			pr.Signature[0] = pqUser.AlgID()
			ma6Mask, _ := ms6.SporkMaskAtHeight(ma6.Height, params)
			var bErr error
			recvBase, bErr = pow.GetBasePlasmaForAccountBlock(pr, ma6Mask)
			if bErr != nil {
				rel6()
				t.Fatal(bErr)
			}
			rb.FusedPlasma = recvBase
			signV2Block(t, rb, pqUser, false)
			return rb
		}
		rawRecvRefund1 := mkUserRecv(rawReclaim.Hash, 8, refundSendHash)
		rawRecvRefund2 := mkUserRecv(rawRecvRefund1.Hash, 9, bridgeRefundHash)
		rawRecvRefund3 := mkUserRecv(rawRecvRefund2.Hash, 10, pillarRefundHash)
		rel6()

		// Notice BridgeContract ALSO advances cleanly past userSend5's rollback to receive PQ-admin Bridge.Halt("")!
		m7 := buildAndCommit(ptlcExp+20, []*nom.AccountBlock{
			bridgeRecvTx.Block,
			ptlcRecvTx2.Block,
			rawReclaim,
			rawRecvRefund1,
			rawRecvRefund2,
			rawRecvRefund3,
		})
		_ = m7
		ms7Check, rel7Check := h.mp.GetFrontierMomentumStore()
		reclaimSend, _ = ms7Check.GetAccountStore(pqUserAddr).ByHeight(7)
		userRecvRefund, _ = ms7Check.GetAccountStore(pqUserAddr).ByHeight(10)
		rel7Check()
	}

	// -------------------------------------------------------------------------
	// PART 3: At H=8 (> H_sunset, post-expiry):
	//   - PtlcContract executes Ptlc.Reclaim(createdPtlcID): SUCCEEDS despite
	//     classical [0x02] PtlcReclaimLock, emits Version=2 5-ZNN refund ContractSend,
	//     and deletes BOTH [0x01] ptlcInfo and [0x02] ptlcReclaimLock!
	// -------------------------------------------------------------------------
	var ptlcReclaimRecv *nom.AccountBlock
	{
		ms7, rel7 := h.mp.GetFrontierMomentumStore()
		ma7, _ := ms7.Identifier()
		vctx8 := verifier.NewStoreContext(ms7, h.mp, nil, params).WithInclusionHeight(8)
		reclaimRecvTx, rbRec, prErr := sup.GenerateContractReceive(vctx8, types.PtlcContract, reclaimSend.Hash, ma7, h.mp.GetMomentumStoreAt)
		rel7()
		if prErr != nil || rbRec != nil || !bytes.Equal(reclaimRecvTx.Block.Data, beSuccess) {
			t.Fatalf("GenerateContractReceive(Ptlc.Reclaim post-sunset): err=%v rb=%v data=%x", prErr, rbRec, reclaimRecvTx.Block.Data)
		}
		if len(reclaimRecvTx.Block.DescendantBlocks) != 1 || reclaimRecvTx.Block.DescendantBlocks[0].Amount != ptlcAmount {
			t.Fatalf("Ptlc.Reclaim post-sunset descendants = %+v, want %s refund", reclaimRecvTx.Block.DescendantBlocks, ptlcAmount)
		}
		ptlcReclaimRecv = reclaimRecvTx.Block
	}
	m8 := buildAndCommit(ptlcExp+30, []*nom.AccountBlock{ptlcReclaimRecv})
	ma8 := m8.Identifier()

	// H=9: pqUser receives the 5-ZNN PTLC reclaim refund -> verify 100% balance recovery + zero [0x01]/[0x02] keys!
	rawRecvPtlc := &nom.AccountBlock{
		Version:              2,
		ChainIdentifier:      params.ChainIdentifier(),
		BlockType:            nom.BlockTypeUserReceive,
		PreviousHash:         userRecvRefund.Hash,
		Height:               11,
		MomentumAcknowledged: ma8,
		Address:              pqUserAddr,
		FromBlockHash:        ptlcReclaimRecv.DescendantBlocks[0].Hash,
		FusedPlasma:          recvBase,
	}
	signV2Block(t, rawRecvPtlc, pqUser, false)
	_ = buildAndCommit(ptlcExp+40, []*nom.AccountBlock{rawRecvPtlc})

	ms9, rel9 := h.mp.GetFrontierMomentumStore()
	defer rel9()
	var k1, k2 [1 + types.HashSize]byte
	k1[0], k2[0] = 0x01, 0x02
	copy(k1[1:], createdPtlcID[:])
	copy(k2[1:], createdPtlcID[:])
	if _, ok, _ := ms9.GetAccountStore(types.PtlcContract).GetStorage(k1[:]); ok {
		t.Fatal("[0x01] ptlcInfo must be deleted after post-sunset Ptlc.Reclaim")
	}
	if _, ok, _ := ms9.GetAccountStore(types.PtlcContract).GetStorage(k2[:]); ok {
		t.Fatal("[0x02] ptlcReclaimLock must be deleted after post-sunset Ptlc.Reclaim (no smt-v1 key leak!)")
	}
	balAfterH9, err := ms9.GetAccountStore(pqUserAddr).GetBalance(types.ZnnTokenStandard)
	if err != nil {
		t.Fatal(err)
	}
	wantBal, _ := balBeforeH6.Add(delayedPtlcAmt)
	wantBal, _ = wantBal.Add(delayedBridgeAmt)
	wantBal, _ = wantBal.Add(delayedPillarAmt)
	wantBal, _ = wantBal.Add(ptlcAmount)
	if balAfterH9 != wantBal {
		t.Fatalf("pqUser final ZNN balance = %s, want %s (100%% refunded + reclaimed)", balAfterH9, wantBal)
	}
}
