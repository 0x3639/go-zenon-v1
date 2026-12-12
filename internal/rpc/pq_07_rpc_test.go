package rpc_test

import (
	"bytes"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/election"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/consensus/points"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/rpc"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/storage/smt"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/plasma"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/spork"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/token"
	"github.com/0x3639/go-zenon-v1/internal/vm/supervisor"
	"github.com/0x3639/go-zenon-v1/internal/wallet"
)

func TestPQ07StateProofEmbeddedAuthPillarAndPublishV2(t *testing.T) {
	params := common.AlphanetParams()
	genTs := uint64(params.Config().GenesisTimestampSec)
	producer := makeKey(1)
	alice := makeKey(41)

	pqKS, err := wallet.NewRandomPQSeedKeyStore(crypto.AlgMLDSA44)
	if err != nil {
		t.Fatalf("NewRandomPQSeedKeyStore: %v", err)
	}
	defer pqKS.Zeroize()
	pqAlice, err := pqKS.DerivePQForIndex(crypto.AlgMLDSA44, 0)
	if err != nil {
		t.Fatalf("DerivePQForIndex: %v", err)
	}
	defer pqAlice.Zeroize()

	nomEng := storage.NewMemEngine()
	nomStore, err := storage.NewVersionedStore(nomEng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	cacheEng := storage.NewMemEngine()
	cc, err := cache.NewChainCache(cacheEng)
	if err != nil {
		t.Fatalf("NewChainCache: %v", err)
	}
	ap := chain.NewAccountPool(nomStore)
	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{
		NomStore:    nomStore,
		ChainCache:  cc,
		AccountPool: ap,
		Params:      params,
	})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer func() {
		_ = mp.Close()
		_ = cc.Close()
		_ = nomStore.Close()
	}()

	patch := storage.NewPatch()

	// Seed ZNN & QSR tokens.
	znnRaw, _ := token.ABI().PackVariable("tokenInfo",
		types.TokenContract, "Zenon", "ZNN", "zenon.network",
		common.FromUint64(10_000_000_000), common.FromUint64(100_000_000_000),
		uint8(8), true, true, true,
	)
	qsrRaw, _ := token.ABI().PackVariable("tokenInfo",
		types.TokenContract, "Quasar", "QSR", "zenon.network",
		common.FromUint64(50_000_000_000), common.FromUint64(500_000_000_000),
		uint8(8), true, true, true,
	)
	zk := token.TokenInfoKey(types.ZnnTokenStandard)
	qk := token.TokenInfoKey(types.QsrTokenStandard)
	patch.Put(contractStorageKey(types.TokenContract, zk[:]), znnRaw)
	patch.Put(contractStorageKey(types.TokenContract, qk[:]), qsrRaw)

	// Pre-activate StateRootSpork (0x09) and PQAccountsSpork (0x0a) + Phase-0 sporks in genesis!
	for _, spID := range []types.SporkId{
		types.AcceleratorSpork,
		types.HtlcSpork,
		types.BridgeAndLiquiditySpork,
		types.EmbeddedRefundSpork,
		types.DynamicPlasmaSpork,
		types.EpochRewardTermsSpork,
		types.PtlcSpork,
		types.Libp2pSpork,
		types.StateRootSpork,
		types.PQAccountsSpork,
	} {
		spRaw, sErr := spork.ABI().PackVariable("sporkInfo", types.Hash(spID), "pq-spork", "pq-spork", true, uint64(0))
		if sErr != nil {
			t.Fatalf("pack spork %s: %v", spID, sErr)
		}
		sk := spork.SporkInfoKey(spID)
		patch.Put(contractStorageKey(types.SporkContract, sk[:]), spRaw)
	}

	// Fund both classical alice and 0x02 pqAlice with ZNN + ample fused plasma.
	for _, addr := range []types.Address{alice.addr, pqAlice.Address} {
		balKey := make([]byte, 1+types.AddressSize+1+types.ZTSSize)
		balKey[0] = chain.PrefixMomentumAccountStore
		copy(balKey[1:], addr[:])
		balKey[1+types.AddressSize] = chain.PrefixAccountBalance
		copy(balKey[1+types.AddressSize+1:], types.ZnnTokenStandard[:])
		balBytes := common.FromUint64(5_000_000).ToBytes32()
		patch.Put(balKey, balBytes[:])

		znnMirror := make([]byte, 1+types.AddressSize)
		znnMirror[0] = chain.PrefixMomentumZnnBalance
		copy(znnMirror[1:], addr[:])
		patch.Put(znnMirror, balBytes[:])

		fusedRaw, _ := plasma.ABI().PackVariable("fusedAmount", common.FromUint64(5_000_000_000_000))
		fak := plasma.FusedAmountKey(addr)
		patch.Put(contractStorageKey(types.PlasmaContract, fak[:]), fusedRaw)
	}

	// Seed an active Pillar "AlphaPillar" with protocolVersion (v2) and PQ consensusKeys.
	piRaw, err := pillar.ABI().PackVariable("pillarInfo",
		"AlphaPillar", producer.addr, producer.addr, producer.addr,
		common.FromUint64(15_000*100_000_000), int64(genTs), int64(0),
		uint8(0), uint8(100), uint8(1),
	)
	if err != nil {
		t.Fatalf("pack pillarInfo: %v", err)
	}
	pik := pillar.PillarInfoKey("AlphaPillar")
	patch.Put(contractStorageKey(types.PillarContract, pik[:]), piRaw)

	pvRaw, err := pillar.ABI().PackVariable("pillarProtocolVersion", uint16(2), uint64(0), uint16(1), uint64(0))
	if err != nil {
		t.Fatalf("pack pillarProtocolVersion: %v", err)
	}
	pvk := pillar.PillarProtocolVersionKey("AlphaPillar")
	patch.Put(contractStorageKey(types.PillarContract, pvk[:]), pvRaw)

	ckRaw, err := pillar.ABI().PackVariable("pillarConsensusKeys",
		uint8(crypto.AlgMLDSA44), pqAlice.PublicKeyWire()[1:], []byte(nil), []byte(nil), []byte(nil), pqAlice.PublicKeyWire()[1:],
	)
	if err != nil {
		t.Fatalf("pack pillarConsensusKeys: %v", err)
	}
	ckk := pillar.PillarConsensusKeysKey("AlphaPillar")
	patch.Put(contractStorageKey(types.PillarContract, ckk[:]), ckRaw)

	genMom := &nom.Momentum{
		Version:         1,
		ChainIdentifier: params.ChainIdentifier(),
		Height:          1,
		TimestampUnix:   genTs,
		ChangesHash:     patch.PatchHash(),
		PublicKey:       append([]byte(nil), producer.pub...),
	}
	genMom.Hash = genMom.ComputeHash()
	sig1, _ := crypto.SignEd25519(producer.priv, genMom.Hash[:])
	genMom.Signature = sig1[:]
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: genMom},
		Changes:  patch,
	}); err != nil {
		t.Fatalf("commit genesis: %v", err)
	}

	// Commit Momentum Height 2 (Version 3) where StateRootSpork & PQAccountsSpork become active!
	view1 := nomStore.AcquireView()
	emptyPatch2 := storage.NewPatch()
	stagedSMT, stateRoot, err := mp.StateTree().StageFromLogicalReaderAndPatch(view1, emptyPatch2)
	view1.Release()
	if err != nil {
		t.Fatalf("StageFromLogicalReaderAndPatch: %v", err)
	}
	mom2 := &nom.Momentum{
		Version:         3,
		ChainIdentifier: params.ChainIdentifier(),
		PreviousHash:    genMom.Hash,
		Height:          2,
		TimestampUnix:   genTs + 10,
		ChangesHash:     types.ZeroHash,
		NextFusionPrice: pow.MinResourcePrice,
		NextWorkPrice:   pow.MinResourcePrice,
		StateRoot:       stateRoot,
		PublicKey:       append([]byte(nil), producer.pub...),
	}
	mom2.Hash = mom2.ComputeHash()
	sig2, _ := crypto.SignEd25519(producer.priv, mom2.Hash[:])
	mom2.Signature = sig2[:]
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed:  &nom.DetailedMomentum{Momentum: mom2},
		Changes:   emptyPatch2,
		StagedSMT: stagedSMT,
	}); err != nil {
		t.Fatalf("commit v3 momentum 2: %v", err)
	}

	sup := supervisor.NewSupervisor(supervisor.SupervisorConfig{
		Params:     params,
		Registry:   supervisor.NewFullRegistry(params),
		ChainCache: cc,
	})
	consEng := storage.NewMemEngine()
	elStore, err := election.NewElectionStore(consEng, 16)
	if err != nil {
		t.Fatalf("NewElectionStore: %v", err)
	}
	ticker := election.NewTickerFromParams(params)
	ptStore, err := points.NewPointStore(consEng, elStore, ticker, nil, mp, 16)
	if err != nil {
		t.Fatalf("NewPointStore: %v", err)
	}
	dpos, err := engine.NewLegacyDposV1(elStore, ptStore, ticker, nil, nil, mp)
	if err != nil {
		t.Fatalf("NewLegacyDposV1: %v", err)
	}
	srv := rpc.NewServer(rpc.DefaultConfig(), rpc.Backend{
		MomentumPool: mp,
		AccountPool:  ap,
		ChainCache:   cc,
		Supervisor:   sup,
		Consensus:    dpos,
		Params:       params,
		Clock:        common.NewMockClock(time.Unix(int64(genTs)+30, 0)),
	})

	// 1. Verify ledger.getFrontierMomentum includes stateRoot on Momentum v3.
	rawFront, rpcErr := callRPC(t, srv.Dispatcher(), "ledger.getFrontierMomentum", []any{})
	if rpcErr != nil {
		t.Fatalf("getFrontierMomentum: %v", rpcErr)
	}
	var rpcMom struct {
		Version   uint64 `json:"version"`
		StateRoot string `json:"stateRoot"`
	}
	if err := json.Unmarshal(rawFront, &rpcMom); err != nil {
		t.Fatalf("unmarshal frontier momentum: %v", err)
	}
	if rpcMom.Version != 3 || rpcMom.StateRoot != stateRoot.String() {
		t.Fatalf("frontier momentum = %+v, want version=3 stateRoot=%s", rpcMom, stateRoot)
	}

	// 2. Verify ledger.getStateProof (both inclusion and non-inclusion) against stateRoot!
	znnLogicalKey := make([]byte, 1+types.AddressSize)
	znnLogicalKey[0] = chain.PrefixMomentumZnnBalance
	copy(znnLogicalKey[1:], pqAlice.Address[:])
	rawProofJSON, rpcErr := callRPC(t, srv.Dispatcher(), "ledger.getStateProof", []any{"0x" + hex.EncodeToString(znnLogicalKey)})
	if rpcErr != nil {
		t.Fatalf("ledger.getStateProof (inclusion): %v", rpcErr)
	}
	var spResp struct {
		Height    uint64 `json:"height"`
		StateRoot string `json:"stateRoot"`
		Value     string `json:"value"`
		Proof     string `json:"proof"`
		Exists    bool   `json:"exists"`
	}
	if err := json.Unmarshal(rawProofJSON, &spResp); err != nil {
		t.Fatalf("unmarshal state proof: %v", err)
	}
	if !spResp.Exists || spResp.StateRoot != stateRoot.String() {
		t.Fatalf("unexpected inclusion proof response: %+v", spResp)
	}
	valBytes, _ := base64.StdEncoding.DecodeString(spResp.Value)
	proofBytes, _ := base64.StdEncoding.DecodeString(spResp.Proof)
	if !smt.VerifySMTInclusionBytes(stateRoot, znnLogicalKey, valBytes, proofBytes) {
		t.Fatalf("smt.VerifySMTInclusionBytes failed on RPC state proof")
	}

	// Non-inclusion proof for an unfunded address.
	unfunded := makeKey(99).addr
	unfundedKey := make([]byte, 1+types.AddressSize)
	unfundedKey[0] = chain.PrefixMomentumZnnBalance
	copy(unfundedKey[1:], unfunded[:])
	rawNonInc, rpcErr := callRPC(t, srv.Dispatcher(), "ledger.getStateProof", []any{hex.EncodeToString(unfundedKey), uint64(2)})
	if rpcErr != nil {
		t.Fatalf("ledger.getStateProof (non-inclusion): %v", rpcErr)
	}
	var nonIncResp struct {
		Value  *string `json:"value"`
		Proof  string  `json:"proof"`
		Exists bool    `json:"exists"`
	}
	if err := json.Unmarshal(rawNonInc, &nonIncResp); err != nil {
		t.Fatalf("unmarshal non-inclusion proof: %v", err)
	}
	if nonIncResp.Exists || nonIncResp.Value != nil {
		t.Fatalf("expected non-inclusion proof Exists=false Value=null, got %+v", nonIncResp)
	}
	nonIncProofBytes, _ := base64.StdEncoding.DecodeString(nonIncResp.Proof)
	if !smt.VerifySMTNonInclusionBytes(stateRoot, unfundedKey, nonIncProofBytes) {
		t.Fatalf("smt.VerifySMTNonInclusionBytes failed on RPC state proof")
	}

	// 3. Verify embedded.auth.{getSecurityInfo, getExposureStatus, getAuthInfo}.
	rawSec, rpcErr := callRPC(t, srv.Dispatcher(), "embedded.auth.getSecurityInfo", []any{})
	if rpcErr != nil {
		t.Fatalf("embedded.auth.getSecurityInfo: %v", rpcErr)
	}
	var secInfo struct {
		StateRootSporkActive          bool `json:"stateRootSporkActive"`
		PQAccountsSporkActive         bool `json:"pqAccountsSporkActive"`
		LegacyCryptoSunsetSporkActive bool `json:"legacyCryptoSunsetSporkActive"`
	}
	_ = json.Unmarshal(rawSec, &secInfo)
	if !secInfo.StateRootSporkActive || !secInfo.PQAccountsSporkActive || secInfo.LegacyCryptoSunsetSporkActive {
		t.Fatalf("unexpected embedded.auth.getSecurityInfo: %+v", secInfo)
	}

	rawExp, rpcErr := callRPC(t, srv.Dispatcher(), "embedded.auth.getExposureStatus", []any{alice.addr.String()})
	if rpcErr != nil {
		t.Fatalf("embedded.auth.getExposureStatus: %v", rpcErr)
	}
	var expInfo struct {
		Status              string `json:"status"`
		HasExposedPublicKey bool   `json:"hasExposedPublicKey"`
	}
	_ = json.Unmarshal(rawExp, &expInfo)
	if expInfo.Status != "unexposed" || expInfo.HasExposedPublicKey {
		t.Fatalf("expected unexposed status for height-0 alice, got %+v", expInfo)
	}

	rawAuth, rpcErr := callRPC(t, srv.Dispatcher(), "embedded.auth.getAuthInfo", []any{pqAlice.Address.String()})
	if rpcErr != nil {
		t.Fatalf("embedded.auth.getAuthInfo: %v", rpcErr)
	}
	var authInfo struct {
		HasRecord       bool   `json:"hasRecord"`
		ChainIdentifier uint64 `json:"chainIdentifier"`
	}
	_ = json.Unmarshal(rawAuth, &authInfo)
	if authInfo.HasRecord || authInfo.ChainIdentifier != params.ChainIdentifier() {
		t.Fatalf("unexpected initial authInfo: %+v", authInfo)
	}

	// 4. Verify embedded.pillar.{getProtocolVersion, getConsensusKeys}.
	rawPV, rpcErr := callRPC(t, srv.Dispatcher(), "embedded.pillar.getProtocolVersion", []any{"AlphaPillar"})
	if rpcErr != nil {
		t.Fatalf("embedded.pillar.getProtocolVersion: %v", rpcErr)
	}
	var pvResp struct {
		Name       string `json:"name"`
		MaxVersion uint16 `json:"maxVersion"`
	}
	_ = json.Unmarshal(rawPV, &pvResp)
	if pvResp.Name != "AlphaPillar" || pvResp.MaxVersion != 2 {
		t.Fatalf("unexpected pillar protocol version: %+v", pvResp)
	}

	rawCK, rpcErr := callRPC(t, srv.Dispatcher(), "embedded.pillar.getConsensusKeys", []any{"AlphaPillar"})
	if rpcErr != nil {
		t.Fatalf("embedded.pillar.getConsensusKeys: %v", rpcErr)
	}
	var ckResp struct {
		ConsensusAlgId uint8 `json:"consensusAlgId"`
	}
	_ = json.Unmarshal(rawCK, &ckResp)
	if ckResp.ConsensusAlgId != crypto.AlgMLDSA44 {
		t.Fatalf("unexpected pillar consensus keys: %+v", ckResp)
	}

	// 5. Publish an AccountBlock v2 signed with ML-DSA-44 (0x02 PQ address) over ledger.publishRawTransaction!
	v2Send := &nom.AccountBlock{
		Version:              2,
		ChainIdentifier:      params.ChainIdentifier(),
		BlockType:            nom.BlockTypeUserSend,
		Height:               1,
		MomentumAcknowledged: mom2.Identifier(),
		Address:              pqAlice.Address,
		ToAddress:            alice.addr,
		Amount:               common.FromUint64(250),
		TokenStandard:        types.ZnnTokenStandard,
		FusedPlasma:          120_000,
	}
	v2Send.PublicKey = pqAlice.PublicKeyWire()
	v2Send.Signature = make([]byte, crypto.WireMLDSA44SigSize)
	v2Send.Signature[0] = crypto.AlgMLDSA44
	basePlasma, err := pow.GetBasePlasmaForAccountBlock(v2Send, uint64(pow.SporkBitStateRoot|pow.SporkBitPQAccounts))
	if err != nil {
		t.Fatalf("GetBasePlasmaForAccountBlock: %v", err)
	}
	v2Send.BasePlasma = basePlasma
	v2Send.FusedPlasma = basePlasma
	v2Send.TotalPlasma = v2Send.FusedPlasma
	v2Send.Hash = v2Send.ComputeHash()
	pubW, sigW, err := wallet.SignAccountBlockHashV2(pqAlice, v2Send.Hash)
	if err != nil {
		t.Fatalf("SignAccountBlockHashV2: %v", err)
	}
	v2Send.PublicKey = pubW
	v2Send.Signature = sigW

	wireJSON := rpc.ToRPCAccountBlock(v2Send, nil, params, false)
	if _, rpcErr := callRPC(t, srv.Dispatcher(), "ledger.publishRawTransaction", []any{wireJSON}); rpcErr != nil {
		t.Fatalf("ledger.publishRawTransaction (AccountBlock v2 ML-DSA-44): %v", rpcErr)
	}

	// 6. Verify v1 Momentum JSON omits "stateRoot" completely while 33B SLH-DSA-128s derives 0x02 Producer (LOW-1, LOW-6).
	v1MomJSON, err := json.Marshal(rpc.ToRPCMomentum(genMom))
	if err != nil {
		t.Fatalf("json.Marshal v1 RPCMomentum: %v", err)
	}
	if bytes.Contains(v1MomJSON, []byte(`"stateRoot"`)) {
		t.Fatalf("Version 1 RPCMomentum unexpectedly emitted stateRoot: %s", v1MomJSON)
	}
	slhKS, err := wallet.NewRandomPQSeedKeyStore(crypto.AlgSLHDSA128s)
	if err != nil {
		t.Fatalf("NewRandomPQSeedKeyStore(SLH-DSA-128s): %v", err)
	}
	defer slhKS.Zeroize()
	slhKP, err := slhKS.DerivePQForIndex(crypto.AlgSLHDSA128s, 0)
	if err != nil {
		t.Fatalf("DerivePQForIndex(SLH-DSA-128s): %v", err)
	}
	defer slhKP.Zeroize()
	slhMom := &nom.Momentum{
		Version:   3,
		Height:    5,
		PublicKey: slhKP.PublicKeyWire(), // 33 bytes ([0x03] || pk32)
		StateRoot: stateRoot,
	}
	if gotProd := rpc.ToRPCMomentum(slhMom).Producer; gotProd != slhKP.Address.String() {
		t.Fatalf("SLH-DSA-128s ToRPCMomentum Producer = %s, want %s", gotProd, slhKP.Address)
	}

	// 7. Verify AuthRegistry-rotated 0x00 Pillar sealing Momentum v3 resolves its 0x00 Producer via Consensus!
	view2 := nomStore.AcquireView()
	emptyPatch3 := storage.NewPatch()
	stagedSMT3, stateRoot3, err := mp.StateTree().StageFromLogicalReaderAndPatch(view2, emptyPatch3)
	view2.Release()
	if err != nil {
		t.Fatalf("StageFromLogicalReaderAndPatch 3: %v", err)
	}
	mom3 := &nom.Momentum{
		Version:         3,
		ChainIdentifier: params.ChainIdentifier(),
		PreviousHash:    mom2.Hash,
		Height:          3,
		TimestampUnix:   genTs + 20,
		ChangesHash:     types.ZeroHash,
		NextFusionPrice: pow.MinResourcePrice,
		NextWorkPrice:   pow.MinResourcePrice,
		StateRoot:       stateRoot3,
		PublicKey:       pqAlice.PublicKeyWire(),
	}
	mom3.Hash = mom3.ComputeHash()
	_, mom3Sig, err := wallet.SignMomentumHashV3(pqAlice, mom3.Hash)
	if err != nil {
		t.Fatalf("SignMomentumHashV3: %v", err)
	}
	mom3.Signature = mom3Sig
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed:  &nom.DetailedMomentum{Momentum: mom3},
		Changes:   emptyPatch3,
		StagedSMT: stagedSMT3,
	}); err != nil {
		t.Fatalf("commit rotated v3 momentum 3: %v", err)
	}
	rawMom3, rpcErr := callRPC(t, srv.Dispatcher(), "ledger.getMomentumByHash", []any{mom3.Hash.String()})
	if rpcErr != nil {
		t.Fatalf("getMomentumByHash(mom3): %v", rpcErr)
	}
	var rpcMom3 struct {
		Producer string `json:"producer"`
	}
	_ = json.Unmarshal(rawMom3, &rpcMom3)
	if rpcMom3.Producer != producer.addr.String() {
		t.Fatalf("rotated 0x00 Pillar Momentum v3 Producer = %s, want %s", rpcMom3.Producer, producer.addr)
	}

	// 8. Verify embedded.plasma.getRequiredPoWForAccountBlock on v2 WITHOUT signature synthesizes suite dummy sig (LOW-5).
	rawPoW, rpcErr := callRPC(t, srv.Dispatcher(), "embedded.plasma.getRequiredPoWForAccountBlock", []any{map[string]any{
		"version":   2,
		"address":   pqAlice.Address.String(),
		"blockType": nom.BlockTypeUserSend,
		"toAddress": alice.addr.String(),
		"publicKey": rpc.NullableB64Bytes(pqAlice.PublicKeyWire()),
	}})
	if rpcErr != nil {
		t.Fatalf("getRequiredPoWForAccountBlock v2 without signature: %v", rpcErr)
	}
	var powResp struct {
		BasePlasma uint64 `json:"basePlasma"`
	}
	_ = json.Unmarshal(rawPoW, &powResp)
	if powResp.BasePlasma != basePlasma {
		t.Fatalf("v2 getRequiredPoWForAccountBlock without signature basePlasma = %d, want %d", powResp.BasePlasma, basePlasma)
	}

	// 9. Verify ParseIncomingAccountBlockJSON round-trips proofWitness and equiXSolution (LOW-6).
	v2WithProof := v2Send.Copy()
	v2WithProof.ProofWitness = bytes.Repeat([]byte{0xcd}, 128)
	v2WithProof.EquiXSolution = bytes.Repeat([]byte{0xef}, 16)
	marshaledV2, err := json.Marshal(rpc.ToRPCAccountBlock(v2WithProof, nil, params, false))
	if err != nil {
		t.Fatalf("json.Marshal v2WithProof: %v", err)
	}
	parsedV2, err := rpc.ParseIncomingAccountBlockJSON(marshaledV2)
	if err != nil {
		t.Fatalf("ParseIncomingAccountBlockJSON: %v", err)
	}
	if !bytes.Equal(parsedV2.ProofWitness, v2WithProof.ProofWitness) || !bytes.Equal(parsedV2.EquiXSolution, v2WithProof.EquiXSolution) {
		t.Fatalf("ParseIncomingAccountBlockJSON failed to round-trip ProofWitness/EquiXSolution")
	}
}
