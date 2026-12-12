package node

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"crypto/mlkem"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/crypto/zkverify"
	"github.com/0x3639/go-zenon-v1/internal/genesis"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/p2p/switcher"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/rpc"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/storage/smt"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/auth_registry"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/plasma"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/spork"
	"github.com/0x3639/go-zenon-v1/internal/wallet"
)

func deterministicSeed32(tag byte) [32]byte {
	var out [32]byte
	for i := range out {
		out[i] = tag + byte(i*17+11)
	}
	return out
}

func deterministicSeedSlice(tag byte) []byte {
	s := deterministicSeed32(tag)
	return s[:]
}

func deterministicMLKEM768Pub(t *testing.T, tag byte) []byte {
	t.Helper()
	var seed [mlkem.SeedSize]byte
	for i := range seed {
		seed[i] = tag + byte(i*5+3)
	}
	dk, err := mlkem.NewDecapsulationKey768(seed[:])
	if err != nil {
		t.Fatalf("NewDecapsulationKey768: %v", err)
	}
	return dk.EncapsulationKey().Bytes()
}

type pqTestPillarSpec struct {
	Name        string
	ProducerKey *wallet.KeyPair
	StakeKey    *wallet.KeyPair
}

// buildChain69PQGenesis constructs a conservation-checked ChainID=69 GenesisConfig
// with distinct BlockProducingAddress and StakeAddress per Pillar, all 8 Phase-0 +
// 3 Phase-1A/1E sporks seeded inactive at height 1, funded user accounts (with QSR
// fusion), and an unexposed classical 0x00 genesis account (GenesisReceive only,
// zero fused QSR / zero sends so its Ed25519 public key is never exposed on-chain).
func buildChain69PQGenesis(
	chainID uint64,
	genesisTs int64,
	pillars []pqTestPillarSpec,
	sporkKey *wallet.KeyPair,
	fundedUsers []*wallet.KeyPair,
	unexposedAddr types.Address,
	params *common.ProtocolParams,
) (*genesis.GenesisConfig, error) {
	cfg := params.Config()
	oneCoin := cfg.OneCoin

	pillarStake := cfg.PillarRegisterZnnAmount
	acctZnn, _ := common.FromUint64(100_000).Mul(oneCoin)
	acctQsr, _ := common.FromUint64(100_000).Mul(oneCoin)
	fusionAmt, _ := common.FromUint64(10_000).Mul(oneCoin) // 10,000 QSR fused each

	var (
		pillarInfos []*genesis.PillarGenesisInfo
		delegations []*genesis.DelegationGenesisInfo
		fusions     []*genesis.FusionGenesisInfo
		blocks      []*genesis.GenesisBlockConfig
	)

	totalZnn := common.ZeroUint256()
	totalQsr := common.ZeroUint256()
	pillarZnnPool := common.ZeroUint256()
	plasmaQsrPool := common.ZeroUint256()

	addFundedAccount := func(tag string, addr types.Address, fuse bool) {
		if fuse {
			fid := types.Hash(crypto.SHA3256([]byte("chain69-fusion-" + tag)))
			fusions = append(fusions, &genesis.FusionGenesisInfo{
				Owner:            addr,
				Id:               fid,
				Amount:           fusionAmt,
				ExpirationHeight: 1,
				Beneficiary:      addr,
			})
			plasmaQsrPool, _ = plasmaQsrPool.Add(fusionAmt)
		}
		blocks = append(blocks, &genesis.GenesisBlockConfig{
			Address: addr,
			BalanceList: map[types.ZenonTokenStandard]common.Uint256{
				types.ZnnTokenStandard: acctZnn,
				types.QsrTokenStandard: acctQsr,
			},
		})
		totalZnn, _ = totalZnn.Add(acctZnn)
		totalQsr, _ = totalQsr.Add(acctQsr)
	}

	for i, ps := range pillars {
		pillarInfos = append(pillarInfos, &genesis.PillarGenesisInfo{
			Name:                         ps.Name,
			BlockProducingAddress:        ps.ProducerKey.Address,
			RewardWithdrawAddress:        ps.StakeKey.Address,
			StakeAddress:                 ps.StakeKey.Address,
			Amount:                       pillarStake,
			RegistrationTime:             genesisTs,
			RevokeTime:                   0,
			GiveBlockRewardPercentage:    0,
			GiveDelegateRewardPercentage: 100,
			PillarType:                   1,
		})
		pillarZnnPool, _ = pillarZnnPool.Add(pillarStake)
		delegations = append(delegations, &genesis.DelegationGenesisInfo{
			Name:   ps.Name,
			Backer: ps.StakeKey.Address,
		})
		addFundedAccount(fmt.Sprintf("pillar-prod-%d", i), ps.ProducerKey.Address, true)
		addFundedAccount(fmt.Sprintf("pillar-stake-%d", i), ps.StakeKey.Address, true)
	}

	addFundedAccount("spork-admin", sporkKey.Address, true)
	for i, u := range fundedUsers {
		addFundedAccount(fmt.Sprintf("user-%d", i), u.Address, true)
	}
	// Unexposed genesis 0x00 account: funded via GenesisReceive + fused QSR as beneficiary
	// so once rescued via R_PoKoS STARK it can spend immediately without revealing Ed25519!
	addFundedAccount("unexposed-pokos-target", unexposedAddr, true)

	blocks = append(blocks,
		&genesis.GenesisBlockConfig{
			Address: types.PillarContract,
			BalanceList: map[types.ZenonTokenStandard]common.Uint256{
				types.ZnnTokenStandard: pillarZnnPool,
			},
		},
		&genesis.GenesisBlockConfig{
			Address: types.PlasmaContract,
			BalanceList: map[types.ZenonTokenStandard]common.Uint256{
				types.QsrTokenStandard: plasmaQsrPool,
			},
		},
	)
	totalZnn, _ = totalZnn.Add(pillarZnnPool)
	totalQsr, _ = totalQsr.Add(plasmaQsrPool)

	var sporks []*genesis.SporkGenesisInfo
	for _, def := range cfg.ImplementedSporks {
		sporks = append(sporks, &genesis.SporkGenesisInfo{
			Id:                types.Hash(def.ID),
			Name:              def.Name,
			Description:       def.Name + " spork",
			Activated:         false,
			EnforcementHeight: 0,
		})
	}
	for _, def := range cfg.Phase1ASporks {
		sporks = append(sporks, &genesis.SporkGenesisInfo{
			Id:                types.Hash(def.ID),
			Name:              def.Name,
			Description:       def.Name + " pq spork",
			Activated:         false,
			EnforcementHeight: 0,
		})
	}

	sporkAddr := sporkKey.Address
	maxSupply, _ := common.FromUint64(1_000_000_000).Mul(oneCoin)
	genCfg := &genesis.GenesisConfig{
		ChainIdentifier:     chainID,
		ExtraData:           "zenon-pq-testnet-chain69",
		GenesisTimestampSec: genesisTs,
		SporkAddress:        &sporkAddr,
		PillarConfig: &genesis.PillarGenesisConfig{
			Pillars:     pillarInfos,
			Delegations: delegations,
		},
		TokenConfig: &genesis.TokenGenesisConfig{
			Tokens: []*genesis.TokenGenesisInfo{
				{
					Owner:         types.TokenContract,
					TokenName:     "ZNN",
					TokenSymbol:   "ZNN",
					TokenDomain:   "zenon.network",
					TotalSupply:   totalZnn,
					MaxSupply:     maxSupply,
					Decimals:      8,
					IsMintable:    true,
					IsBurnable:    true,
					IsUtility:     true,
					TokenStandard: types.ZnnTokenStandard,
				},
				{
					Owner:         types.TokenContract,
					TokenName:     "QSR",
					TokenSymbol:   "QSR",
					TokenDomain:   "zenon.network",
					TotalSupply:   totalQsr,
					MaxSupply:     maxSupply,
					Decimals:      8,
					IsMintable:    true,
					IsBurnable:    true,
					IsUtility:     true,
					TokenStandard: types.QsrTokenStandard,
				},
			},
		},
		PlasmaConfig: &genesis.PlasmaGenesisConfig{
			Fusions: fusions,
		},
		SwapConfig: &genesis.SwapGenesisConfig{},
		SporkConfig: &genesis.SporkGenesisConfig{
			Sporks: sporks,
		},
		GenesisBlocks: blocks,
	}
	if err := genesis.CheckGenesis(genCfg); err != nil {
		return nil, err
	}
	return genCfg, nil
}

func loadChain69GoldenPoKoSProof(
	t *testing.T,
	seed [32]byte,
	pi zkverify.PoKoSPublicInputs,
) []byte {
	t.Helper()
	path := filepath.Join("testdata", "golden_chain69_pokos_rescue.bin")
	piDigest, err := zkverify.ComputePoKoSPublicInputsDigest(pi)
	if err != nil {
		t.Fatalf("ComputePoKoSPublicInputsDigest: %v", err)
	}
	var arena [zkverify.VerifierArenaBytes]byte
	if os.Getenv("ZENON_REGEN_GOLDEN_POKOS") == "1" {
		if err := os.MkdirAll("testdata", 0o755); err != nil {
			t.Fatalf("MkdirAll testdata: %v", err)
		}
		proof, pErr := zkverify.ProvePoKoSV1(seed, pi)
		if pErr != nil {
			t.Fatalf("ProvePoKoSV1(ChainID=69 unexposed): %v", pErr)
		}
		if !zkverify.VerifyWHIRStarkV1(&arena, zkverify.VKeyCommitmentRPoKoSV1(), piDigest, proof) {
			t.Fatal("VerifyWHIRStarkV1 failed on freshly generated ChainID=69 PoKoS proof")
		}
		if err := os.WriteFile(path, proof, 0o644); err != nil {
			t.Fatalf("WriteFile %s: %v", path, err)
		}
		return proof
	}
	raw, err := os.ReadFile(path)
	if err != nil || len(raw) == 0 {
		t.Fatalf("missing committed golden PoKoS fixture %s (set ZENON_REGEN_GOLDEN_POKOS=1 to regenerate): %v", path, err)
	}
	if !zkverify.VerifyWHIRStarkV1(&arena, zkverify.VKeyCommitmentRPoKoSV1(), piDigest, raw) {
		t.Fatalf("committed golden PoKoS fixture %s failed VerifyWHIRStarkV1 (fail-closed; R1-L2)", path)
	}
	return raw
}

func currentPowSporkMask(m *MockNode) uint64 {
	ms, rel := m.MomentumPool().GetFrontierMomentumStore()
	defer rel()
	var mask uint64
	if ms.IsSporkActive(types.AcceleratorSpork) {
		mask |= uint64(pow.SporkBitAccelerator)
	}
	if ms.IsSporkActive(types.BridgeAndLiquiditySpork) {
		mask |= uint64(pow.SporkBitBridgeAndLiquidity)
	}
	if ms.IsSporkActive(types.HtlcSpork) {
		mask |= uint64(pow.SporkBitHtlc)
	}
	if ms.IsSporkActive(types.DynamicPlasmaSpork) {
		mask |= uint64(pow.SporkBitDynamicPlasma)
	}
	if ms.IsSporkActive(types.PtlcSpork) {
		mask |= uint64(pow.SporkBitPtlc)
	}
	if ms.IsSporkActive(types.StateRootSpork) {
		mask |= uint64(pow.SporkBitStateRoot)
	}
	if ms.IsSporkActive(types.PQAccountsSpork) {
		mask |= uint64(pow.SporkBitPQAccounts)
	}
	if ms.IsSporkActive(types.LegacyCryptoSunsetSpork) {
		mask |= uint64(pow.SporkBitLegacyCryptoSunset)
	}
	return mask
}

func dummySigLenForAlg(algID uint8) int {
	switch algID {
	case crypto.AlgEd25519:
		return crypto.WireEd25519SigSize
	case crypto.AlgMLDSA44:
		return crypto.WireMLDSA44SigSize
	case crypto.AlgFNDSA512:
		return crypto.WireFNDSA512SigSize
	case crypto.AlgSLHDSA128s:
		return crypto.WireSLHDSA128sSigSize
	case crypto.AlgHybridEdMLDSA44:
		return crypto.WireHybridSigSize
	default:
		return crypto.WireEd25519SigSize
	}
}

func v2WirePublicKeyIfUncached(m *MockNode, signer wallet.BlockSigner) []byte {
	addr := signer.SignerAddress()
	ms, relMS := m.MomentumPool().GetFrontierMomentumStore()
	frontier, _ := ms.Frontier()
	incH := uint64(1)
	if frontier != nil {
		incH = frontier.Height + 1
	}
	rec, hasRec, _ := ms.EffectiveAuthRecordAt(addr, incH)
	relMS()
	if hasRec && rec.HasActiveKey() {
		return nil
	}
	as, relAS := m.AccountPool().GetFrontierAccountStore(addr)
	_, hasCached, _ := as.GetCachedPublicKey()
	relAS()
	if hasCached {
		return nil
	}
	return signer.PublicKeyWire()
}

func buildSignedAccountBlockV2(
	t *testing.T,
	m *MockNode,
	signer wallet.BlockSigner,
	blkType uint64,
	to types.Address,
	fromHash types.Hash,
	zts types.ZenonTokenStandard,
	amount common.Uint256,
	data []byte,
	proofWitness []byte,
) *nom.AccountBlock {
	t.Helper()
	addr := signer.SignerAddress()
	as, relAS := m.AccountPool().GetFrontierAccountStore(addr)
	prevHH, err := as.Identifier()
	relAS()
	if err != nil {
		t.Fatalf("Identifier(%s): %v", addr, err)
	}
	frontier, err := m.MomentumPool().Frontier()
	if err != nil || frontier == nil {
		t.Fatalf("Frontier: %v", err)
	}

	pubWire := v2WirePublicKeyIfUncached(m, signer)
	algID := signer.AlgID()
	dummySig := make([]byte, dummySigLenForAlg(algID))
	dummySig[0] = algID

	blk := &nom.AccountBlock{
		Version:              2,
		ChainIdentifier:      frontier.ChainIdentifier,
		BlockType:            blkType,
		PreviousHash:         prevHH.Hash,
		Height:               prevHH.Height + 1,
		MomentumAcknowledged: frontier.Identifier(),
		Address:              addr,
		ToAddress:            to,
		Amount:               amount,
		TokenStandard:        zts,
		FromBlockHash:        fromHash,
		Data:                 data,
		PublicKey:            pubWire,
		Signature:            dummySig,
		ProofWitness:         proofWitness,
	}
	mask := currentPowSporkMask(m)
	basePlasma, err := pow.GetBasePlasmaForAccountBlock(blk, mask)
	if err != nil {
		t.Fatalf("GetBasePlasmaForAccountBlock: %v", err)
	}
	// Scale FusedPlasma slightly above basePlasma * pF / 1000 so DynamicPlasma ValidPrice always holds.
	pF := frontier.NextFusionPrice
	if pF < pow.MinResourcePrice {
		pF = pow.MinResourcePrice
	}
	fused := (basePlasma*pF)/pow.PriceScaleFactor + 2_100
	blk.BasePlasma = basePlasma
	blk.FusedPlasma = fused
	blk.TotalPlasma = fused
	blk.Hash = blk.ComputeHash()
	_, sigW, err := wallet.SignAccountBlockHashV2(signer, blk.Hash)
	if err != nil {
		t.Fatalf("SignAccountBlockHashV2: %v", err)
	}
	blk.PublicKey = pubWire
	blk.Signature = sigW
	return blk
}

// TestPQTestnet_ChainID69_FullLifecycle_Spork9_10_14_STARKRescue_AndPurePQP2PCutover
// runs a deterministic 3-Pillar + 1-Observer ChainID=69 multi-node network end-to-end
// across all 7 PQ architectural stages (ZNN-IMP-PQ-V1 · v4 / PR-PQ-08):
//  1. Legacy DevP2P -> Libp2pSpork (#8) + StateRootSpork (#9) -> Momentum v3 + smt-v1 proofs
//  2. D-2 >= 85% (8,500 bps) 2-Full-Epoch Pillar readiness gate + SetMaxProtocolVersion + SetConsensusKeys -> PQAccountsSpork (#10)
//  3. Native 0x02 accounts across all 4 PQ suites (0x01, 0x02, 0x03, 0x81), Two-Stage Equi-X PoW, and [0x11] witness sidecar RPC rehydration
//  4. In-place Pillar AuthRegistry.RotateKey, D-0 Pillar.TransferStakeAddress, encrypted v2 PQ keyfile Pillar restart, and PQ Momentum v3 PointStore credit
//  5. AuthRegistry.UpgradeHybridToPureMLDSA44 + real 32-bit-ground WHIR-SHA3-v1 R_PoKoS STARK rescue of an unexposed 0x00 genesis account
//  6. D-2 pure-PQ governance precondition + Spork #14 (LegacyCryptoSunsetSpork) + live P2P cutover to Pure-PQ /znn/tls-pq/1.0.0 + classical/hybrid rejection
//  7. Reverse-topological teardown of all 4 nodes with zero goroutine leaks
func TestPQTestnet_ChainID69_FullLifecycle_Spork9_10_14_STARKRescue_AndPurePQP2PCutover(t *testing.T) {
	runtime.GC()
	time.Sleep(25 * time.Millisecond)
	runtime.GC()
	baselineGoroutines := runtime.NumGoroutine()

	const (
		chainID          uint64 = 69
		genesisTs        int64  = 1_700_000_100 // divisible by 30s ElectionTickSec / EpochDurationSec
		pillar3KeyPasswd        = "chain69-pq-pillar3-v2-secret"
	)

	// Fast 3-slot epochs (BlockTimeSec=10, NodeCount=3, ElectionTickSec=30, EpochDurationSec=30, MomentumsPerEpoch=3)
	// so real multi-epoch D-2 readiness gates and PointStore epoch credits run in a few seconds.
	pCfg := common.AlphanetParams().Config()
	pCfg.ChainIdentifier = chainID
	pCfg.GenesisTimestampSec = genesisTs
	pCfg.BlockTimeSec = 10
	pCfg.NodeCount = 3
	pCfg.RandCount = 2
	pCfg.ElectionTickSec = 30
	pCfg.TicksPerEpoch = 1
	pCfg.EpochDurationSec = 30
	pCfg.MomentumsPerEpoch = 3
	pCfg.SporkEnforcementDelay = 2
	pCfg.HardForkEnforcementDelay = 2
	pCfg.Phase1ASporksEnabled = true

	// Pillar-1 & Pillar-2 deterministic classical keys; Pillar-3 derived from a BIP-39 KeyStore
	// saved as an encrypted v2 PQ keyfile so Stage 4 exercises disk restart via ProducerConfig!
	p1ProdKey := NewDeterministicKeyPair(0x11)
	p1StakeKey := NewDeterministicKeyPair(0x12)
	p2ProdKey := NewDeterministicKeyPair(0x21)
	p2StakeKey := NewDeterministicKeyPair(0x22)

	p3Entropy := deterministicSeed32(0x31)
	p3KS, err := wallet.NewKeyStoreFromEntropy(p3Entropy[:])
	if err != nil {
		t.Fatalf("NewKeyStoreFromEntropy(p3): %v", err)
	}
	defer p3KS.Zeroize()
	p3ProdKey, err := p3KS.DeriveForIndexPath(0)
	if err != nil {
		t.Fatalf("DeriveForIndexPath(p3, 0): %v", err)
	}
	p3StakeKey := NewDeterministicKeyPair(0x32)

	sporkKey := NewDeterministicKeyPair(0x41)
	funderKey := NewDeterministicKeyPair(0x51)

	// Unexposed classical 0x00 genesis account (never sends an Ed25519 tx; rescued via 32-bit R_PoKoS STARK in Stage 5).
	unexposedSeed := deterministicSeed32(0x77)
	unexposedEdPriv := ed25519.NewKeyFromSeed(unexposedSeed[:])
	unexposedEdPub := unexposedEdPriv.Public().(ed25519.PublicKey)
	unexposedAddr := types.PubKeyToAddress(unexposedEdPub)

	pCfg.SporkAddress = sporkKey.Address
	pCfg.InitialBridgeAdministrator = sporkKey.Address

	params, err := common.NewProtocolParams(pCfg)
	if err != nil {
		t.Fatalf("NewProtocolParams(ChainID=69): %v", err)
	}

	pillarSpecs := []pqTestPillarSpec{
		{Name: "pillar-1", ProducerKey: p1ProdKey, StakeKey: p1StakeKey},
		{Name: "pillar-2", ProducerKey: p2ProdKey, StakeKey: p2StakeKey},
		{Name: "pillar-3", ProducerKey: p3ProdKey, StakeKey: p3StakeKey},
	}
	genCfg, err := buildChain69PQGenesis(
		chainID,
		genesisTs,
		pillarSpecs,
		sporkKey,
		[]*wallet.KeyPair{funderKey},
		unexposedAddr,
		params,
	)
	if err != nil {
		t.Fatalf("buildChain69PQGenesis: %v", err)
	}

	baseTmp := t.TempDir()
	p3DataPath := filepath.Join(baseTmp, "p3")
	if err := os.MkdirAll(p3DataPath, 0o700); err != nil {
		t.Fatalf("MkdirAll p3DataPath: %v", err)
	}
	p3KeyFilePath := filepath.Join(p3DataPath, "pillar3-v2.json")
	p3KF, err := p3KS.EncryptV2(pillar3KeyPasswd, crypto.AlgMLDSA44)
	if err != nil {
		t.Fatalf("EncryptV2(p3KS): %v", err)
	}
	if err := p3KF.Write(p3KeyFilePath); err != nil {
		t.Fatalf("Write(p3KF): %v", err)
	}

	clk := common.NewMockClock(time.Unix(genesisTs+10, 0).UTC())
	ctx := context.Background()

	pillarPaths := []string{
		filepath.Join(baseTmp, "p1"),
		filepath.Join(baseTmp, "p2"),
		p3DataPath,
	}
	pillarNodes := make([]*MockNode, 3)
	pillarByAddr := make(map[types.Address]*MockNode, 3)
	for i, ps := range pillarSpecs {
		n, startErr := NewMockNode(ctx, MockNodeOptions{
			Name:              ps.Name,
			DataPath:          pillarPaths[i],
			GenesisConfig:     genCfg,
			Params:            params,
			ProducerKey:       ps.ProducerKey,
			Clock:             clk,
			P2PBackend:        switcher.ModeAuto,
			EnableRPC:         i == 0,
			SporkPollInterval: 25 * time.Millisecond,
		})
		if startErr != nil {
			t.Fatalf("start %s: %v", ps.Name, startErr)
		}
		pillarNodes[i] = n
		pillarByAddr[ps.ProducerKey.Address] = n
	}

	observer, err := NewMockNode(ctx, MockNodeOptions{
		Name:              "observer",
		DataPath:          filepath.Join(baseTmp, "observer"),
		GenesisConfig:     genCfg,
		Params:            params,
		Clock:             clk,
		P2PBackend:        switcher.ModeAuto,
		EnableRPC:         true,
		SporkPollInterval: 25 * time.Millisecond,
	})
	if err != nil {
		for _, p := range pillarNodes {
			_ = p.Stop()
		}
		t.Fatalf("start observer: %v", err)
	}

	allNodes := func() []*MockNode {
		out := make([]*MockNode, 0, 4)
		for _, p := range pillarNodes {
			if p != nil {
				out = append(out, p)
			}
		}
		if observer != nil {
			out = append(out, observer)
		}
		return out
	}
	stopped := false
	stopAll := func() {
		if stopped {
			return
		}
		stopped = true
		for _, n := range allNodes() {
			if n != nil {
				if sErr := n.Stop(); sErr != nil {
					t.Errorf("Stop %s: %v", n.Config().Name, sErr)
				}
			}
		}
	}
	defer stopAll()

	dialAllPairs := func(nodes []*MockNode, usePQAddr bool) {
		t.Helper()
		for i := 0; i < len(nodes); i++ {
			for j := i + 1; j < len(nodes); j++ {
				var targetA, targetB string
				if usePQAddr {
					targetB = nodes[j].SelfPQDialAddr()
					targetA = nodes[i].SelfPQDialAddr()
				} else {
					targetB = nodes[j].SelfDialAddr()
					targetA = nodes[i].SelfDialAddr()
				}
				if targetB != "" {
					_ = nodes[i].P2P().AddPeer(targetB)
				}
				if targetA != "" {
					_ = nodes[j].P2P().AddPeer(targetA)
				}
			}
		}
	}

	connectMesh := func(wantMinPeers int, usePQAddr bool) {
		t.Helper()
		nodes := allNodes()
		deadline := time.Now().Add(12 * time.Second)
		lastDial := time.Time{}
		for time.Now().Before(deadline) {
			if time.Since(lastDial) >= 120*time.Millisecond {
				dialAllPairs(nodes, usePQAddr)
				lastDial = time.Now()
			}
			ok := true
			for _, n := range nodes {
				if usePQAddr && !n.P2P().IsPQOnlyActive() {
					ok = false
					break
				}
				// Require BOTH P2P transport connectivity AND completed /znn/eth/1
				// ProtocolManager Status handshakes (pm.PeerCount() >= wantMinPeers)
				// so subsequent ProduceSlotAt broadcasts never fire with 0 protocol peers (R1-H2).
				if n.P2P().PeerCount() < wantMinPeers ||
					n.ProtocolManager().PeerCount() < wantMinPeers ||
					!n.ProtocolManager().ReadyToProduce() {
					ok = false
					break
				}
			}
			if ok {
				return
			}
			time.Sleep(20 * time.Millisecond)
		}
		for _, n := range nodes {
			t.Logf("mesh %s (backend=%s pqOnly=%v): p2pPeers=%d protoPeers=%d ready=%v",
				n.Config().Name, n.P2P().ActiveBackend(), n.P2P().IsPQOnlyActive(),
				n.P2P().PeerCount(), n.ProtocolManager().PeerCount(), n.ProtocolManager().ReadyToProduce())
		}
		t.Fatalf("timed out waiting for %d-peer protocol mesh (usePQAddr=%v)", wantMinPeers, usePQAddr)
	}

	nextSlotUnix := uint64(genesisTs + 10)
	expectV3Momentums := false
	usePurePQMesh := false
	var (
		lastProducer *MockNode
		lastDetailed *nom.DetailedMomentum
	)

	waitHeightAndStateRoot := func(targetHeight uint64, expectV3 bool) (types.Hash, types.Hash) {
		t.Helper()
		nodes := allNodes()
		startWait := time.Now()
		lastHeal := time.Time{}
		deadline := startWait.Add(15 * time.Second)
		for time.Now().Before(deadline) {
			converged := true
			var refHash, refRoot types.Hash
			for i, n := range nodes {
				mp := n.MomentumPool()
				fr, fErr := mp.Frontier()
				if fErr != nil || fr == nil || fr.Height < targetHeight {
					converged = false
					break
				}
				if expectV3 {
					if fr.Version != 3 || fr.StateRoot == types.ZeroHash {
						converged = false
						break
					}
					// Wait until MomentumPool has committed fr.StateRoot into StateTree
					// before returning, preventing lock-free RPC readers (ledger.getStateProof)
					// from racing the NomStore->StateTree commit window under -race (R2-H2).
					if st := mp.StateTree(); st == nil || st.Height() < fr.Height || st.Root() != fr.StateRoot {
						converged = false
						break
					}
				}
				if i == 0 {
					refHash = fr.Hash
					refRoot = fr.StateRoot
				} else if fr.Hash != refHash || fr.StateRoot != refRoot {
					converged = false
					break
				}
			}
			if converged && refHash != types.ZeroHash {
				return refHash, refRoot
			}

			// Self-heal cutover-block broadcast race (H=5 Libp2pSpork & sunset cutover):
			// when the momentum that activates a P2P transport cutover commits to NomStore on
			// the producer, SwitcherServer's poll loop can tear down the producer's old backend
			// before PillarWorker reaches BroadcastMomentum, leaving peers on the old transport
			// at targetHeight-1. Handing lastDetailed to lagging nodes via Fetcher().Enqueue
			// exercises the exact gossiped-block import path and triggers their cutover (R3-H2).
			if time.Since(startWait) >= 200*time.Millisecond && time.Since(lastHeal) >= 200*time.Millisecond {
				lastHeal = time.Now()
				if lastProducer != nil && lastDetailed != nil && lastDetailed.Momentum.Height == targetHeight {
					prodPeerID := lastProducer.P2P().SelfID()
					for _, n := range nodes {
						if n == lastProducer {
							continue
						}
						// Only bridge the transport split this race creates (producer already cut over, peer still
						// on the old transport). Peers on the producer's transport must receive the block by gossip.
						if n.P2P().ActiveBackend() == lastProducer.P2P().ActiveBackend() && n.P2P().IsPQOnlyActive() == lastProducer.P2P().IsPQOnlyActive() {
							continue
						}
						if fr, _ := n.MomentumPool().Frontier(); fr != nil && fr.Height < targetHeight {
							_, _ = n.ProtocolManager().Fetcher().Enqueue(prodPeerID, lastDetailed)
						}
					}
				}
			}
			time.Sleep(20 * time.Millisecond)
		}
		for _, n := range nodes {
			fr, _ := n.MomentumPool().Frontier()
			if fr != nil {
				t.Logf("node %s: h=%d ver=%d hash=%s root=%s stRoot=%s p2p=%s pqOnly=%v peers=%d",
					n.Config().Name, fr.Height, fr.Version, fr.Hash, fr.StateRoot,
					n.MomentumPool().StateTree().Root(), n.P2P().ActiveBackend(),
					n.P2P().IsPQOnlyActive(), n.ProtocolManager().PeerCount())
			}
		}
		t.Fatalf("timed out waiting for 4-node convergence at height %d (expectV3=%v)", targetHeight, expectV3)
		return types.ZeroHash, types.ZeroHash
	}

	produceNext := func() *MockNode {
		t.Helper()
		for guard := 0; guard < 32; guard++ {
			clk.SetUnix(int64(nextSlotUnix))
			electedAddr, rErr := pillarNodes[0].ResolveSlotProducer(nextSlotUnix)
			if rErr != nil {
				t.Fatalf("ResolveSlotProducer(%d): %v", nextSlotUnix, rErr)
			}
			producer, ok := pillarByAddr[electedAddr]
			if !ok || producer == nil {
				// Elected Pillar is currently offline (e.g., pillar-3 pre-upgrade in Stage 2b):
				// advance to the next 10s slot just like real LegacyDposV1 missed-slot liveness!
				nextSlotUnix += 10
				continue
			}
			// Ensure every active node has completed /znn/eth/1 Status handshakes and
			// producer is ReadyToProduce before firing single-shot ProduceSlotAt (R1-H2).
			wantPeers := len(allNodes()) - 1
			connectMesh(wantPeers, usePurePQMesh)

			res, pErr := producer.ProduceSlotAt(ctx, nextSlotUnix)
			if pErr != nil {
				t.Fatalf("ProduceSlotAt(%s, ts=%d): %v", producer.Config().Name, nextSlotUnix, pErr)
			}
			if !res.Broadcasted {
				t.Fatalf("expected momentum h=%d to broadcast", res.Detailed.Momentum.Height)
			}
			lastProducer = producer
			lastDetailed = res.Detailed
			nextSlotUnix += 10
			waitHeightAndStateRoot(res.Detailed.Momentum.Height, expectV3Momentums)
			return producer
		}
		t.Fatal("unable to find an online elected Pillar across 32 consecutive slots")
		return nil
	}
	produceN := func(count int) {
		t.Helper()
		for i := 0; i < count; i++ {
			produceNext()
		}
	}

	publishV2 := func(blk *nom.AccountBlock) {
		t.Helper()
		wireJSON := rpc.ToRPCAccountBlock(blk, nil, params, false)
		if _, pErr := observer.HTTPCall("ledger.publishRawTransaction", []any{wireJSON}); pErr != nil {
			t.Fatalf("ledger.publishRawTransaction(addr=%s h=%d): %v", blk.Address, blk.Height, pErr)
		}
		// Wait until every Pillar's mempool/accountPool sees blk at addr's frontier height before producing!
		deadline := time.Now().Add(3 * time.Second)
		for time.Now().Before(deadline) {
			seenByAll := true
			for _, p := range pillarNodes {
				if p == nil {
					continue
				}
				as, rel := p.AccountPool().GetFrontierAccountStore(blk.Address)
				hh, _ := as.Identifier()
				rel()
				if hh.Height < blk.Height {
					seenByAll = false
					break
				}
			}
			if seenByAll {
				return
			}
			time.Sleep(15 * time.Millisecond)
		}
	}

	publishV1 := func(blk *nom.AccountBlock) {
		t.Helper()
		if _, pErr := observer.HTTPCall("ledger.publishRawTransaction", []any{blk}); pErr != nil {
			t.Fatalf("ledger.publishRawTransaction v1 (addr=%s h=%d): %v", blk.Address, blk.Height, pErr)
		}
		deadline := time.Now().Add(3 * time.Second)
		for time.Now().Before(deadline) {
			seenByAll := true
			for _, p := range pillarNodes {
				if p == nil {
					continue
				}
				as, rel := p.AccountPool().GetFrontierAccountStore(blk.Address)
				hh, _ := as.Identifier()
				rel()
				if hh.Height < blk.Height {
					seenByAll = false
					break
				}
			}
			if seenByAll {
				return
			}
			time.Sleep(15 * time.Millisecond)
		}
	}

	// =========================================================================
	// STAGE 1: Legacy DevP2P -> Phase-0 + Libp2pSpork (#8) + StateRootSpork (#9)
	//          -> Live libp2p Cutover + Momentum v3 + smt-v1 State Proofs
	// =========================================================================
	for _, n := range allNodes() {
		if got := n.P2P().ActiveBackend(); got != switcher.ModeLegacy {
			t.Fatalf("%s initial backend = %q, want %q", n.Config().Name, got, switcher.ModeLegacy)
		}
	}
	connectMesh(3, false)
	produceNext() // Height 2 (Momentum v1 over Legacy DevP2P)

	stage1Sporks := []types.SporkId{
		types.AcceleratorSpork,
		types.BridgeAndLiquiditySpork,
		types.HtlcSpork,
		types.EmbeddedRefundSpork,
		types.DynamicPlasmaSpork,
		types.EpochRewardTermsSpork,
		types.PtlcSpork,
		types.Libp2pSpork,
		types.StateRootSpork, // Spork #9 -> Momentum v3 + smt-v1!
	}
	for _, sid := range stage1Sporks {
		actBlk, bErr := observer.BuildActivateSporkSend(sporkKey, sid, pow.EmbeddedSimplePlasma)
		if bErr != nil {
			t.Fatalf("BuildActivateSporkSend(%s): %v", sid, bErr)
		}
		publishV1(actBlk)
	}
	// Height 3 confirms the 9 ActivateSpork UserSends;
	// Height 4 auto-receives SporkContract ContractReceives (setting EnforcementHeight = 3 + 2 = 5);
	// Height 5 enforces all 9 sporks (including Libp2pSpork & StateRootSpork -> Momentum v3)!
	produceNext() // H=3
	produceNext() // H=4
	expectV3Momentums = true
	produceNext() // H=5 (first Momentum v3!)

	// Wait for live Libp2pSpork cutover across all 4 nodes.
	cutoverDeadline := time.Now().Add(10 * time.Second)
	for time.Now().Before(cutoverDeadline) {
		allModern := true
		for _, n := range allNodes() {
			if n.P2P().ActiveBackend() != switcher.ModeLibp2p {
				allModern = false
				break
			}
		}
		if allModern {
			break
		}
		time.Sleep(25 * time.Millisecond)
	}
	for _, n := range allNodes() {
		if got := n.P2P().ActiveBackend(); got != switcher.ModeLibp2p {
			t.Fatalf("%s did not cut over to libp2p: got %q", n.Config().Name, got)
		}
	}
	connectMesh(3, false)
	produceNext() // H=6 over Modern libp2p (Momentum v3)

	_, stage1Root := waitHeightAndStateRoot(observer.MomentumPool().Height(), true)

	// Verify ledger.getStateProof HTTP RPC (both inclusion & non-inclusion) against live StateRoot!
	funderZnnKey := make([]byte, 1+types.AddressSize)
	funderZnnKey[0] = chain.PrefixMomentumZnnBalance
	copy(funderZnnKey[1:], funderKey.Address[:])
	incProofRaw, err := observer.HTTPCall("ledger.getStateProof", []any{"0x" + hex.EncodeToString(funderZnnKey)})
	if err != nil {
		t.Fatalf("ledger.getStateProof(inclusion): %v", err)
	}
	var incProofResp struct {
		StateRoot string `json:"stateRoot"`
		Value     string `json:"value"`
		Proof     string `json:"proof"`
		Exists    bool   `json:"exists"`
	}
	if err := json.Unmarshal(incProofRaw, &incProofResp); err != nil {
		t.Fatalf("unmarshal inclusion state proof: %v", err)
	}
	if !incProofResp.Exists || incProofResp.StateRoot != stage1Root.String() {
		t.Fatalf("inclusion proof mismatch: %+v vs root %s", incProofResp, stage1Root)
	}
	incValBytes, _ := base64.StdEncoding.DecodeString(incProofResp.Value)
	incPrfBytes, _ := base64.StdEncoding.DecodeString(incProofResp.Proof)
	if !smt.VerifySMTInclusionBytes(stage1Root, funderZnnKey, incValBytes, incPrfBytes) {
		t.Fatal("smt.VerifySMTInclusionBytes failed on live ChainID=69 Momentum v3 StateRoot")
	}

	unfundedAddr := types.Address{types.PQUserAddrByte, 0xde, 0xad, 0xbe, 0xef}
	unfundedKey := make([]byte, 1+types.AddressSize)
	unfundedKey[0] = chain.PrefixMomentumZnnBalance
	copy(unfundedKey[1:], unfundedAddr[:])
	nonIncRaw, err := observer.HTTPCall("ledger.getStateProof", []any{"0x" + hex.EncodeToString(unfundedKey)})
	if err != nil {
		t.Fatalf("ledger.getStateProof(non-inclusion): %v", err)
	}
	var nonIncResp struct {
		Value  *string `json:"value"`
		Proof  string  `json:"proof"`
		Exists bool    `json:"exists"`
	}
	if err := json.Unmarshal(nonIncRaw, &nonIncResp); err != nil {
		t.Fatalf("unmarshal non-inclusion proof: %v", err)
	}
	if nonIncResp.Exists || nonIncResp.Value != nil {
		t.Fatalf("expected Exists=false Value=null on non-inclusion proof, got %+v", nonIncResp)
	}
	nonIncPrfBytes, _ := base64.StdEncoding.DecodeString(nonIncResp.Proof)
	if !smt.VerifySMTNonInclusionBytes(stage1Root, unfundedKey, nonIncPrfBytes) {
		t.Fatal("smt.VerifySMTNonInclusionBytes failed on live ChainID=69 Momentum v3 StateRoot")
	}

	// =========================================================================
	// STAGE 2: D-2 >= 85% (8,500 bps) 2-Full-Epoch Pillar Readiness Gate
	//          + Automatic ContractUpdater SetMaxProtocolVersion(3) + SetConsensusKeys -> Spork #10
	// =========================================================================
	// Stop pillar-3 BEFORE it auto-attests SetMaxProtocolVersion(3) after StateRootSpork (#9),
	// simulating an operator who has not yet upgraded pillar-3 (so max ready stake is 2/3 = 66.67% < 85%).
	// Wait: check if pillar-3 happened to produce H=6; to guarantee pillar-3 has NOT auto-attested yet,
	// we explicitly downgrade/pin pillar-3 to ProtocolVersionPhase10 (1) while keeping pillar-3 stopped!
	if err := pillarNodes[2].Stop(); err != nil {
		t.Fatalf("Stop pillar-3 for pre-upgrade simulation: %v", err)
	}
	pillarNodes[2] = nil
	pillarByAddr[p3ProdKey.Address] = nil

	p3Ver1Data, err := pillar.ABI().PackMethod("SetMaxProtocolVersion", common.ProtocolVersionPhase10)
	if err != nil {
		t.Fatalf("PackMethod(SetMaxProtocolVersion 1): %v", err)
	}
	p3Ver1Blk, err := observer.BuildSignedUserSend(p3ProdKey, types.PillarContract, types.ZnnTokenStandard, common.ZeroUint256(), p3Ver1Data, pow.EmbeddedSimplePlasma*2)
	if err != nil {
		t.Fatalf("BuildSignedUserSend(p3 v1): %v", err)
	}
	publishV1(p3Ver1Blk)

	// 2a. Before 2 full epochs of readiness complete (and with pillar-3 pinned at v1):
	// ActivateSpork(PQAccountsSpork) MUST revert inside SporkContract.ReceiveBlock!
	actPQEarly, err := observer.BuildActivateSporkSend(sporkKey, types.PQAccountsSpork, pow.EmbeddedSimplePlasma*2)
	if err != nil {
		t.Fatalf("BuildActivateSporkSend(PQ early): %v", err)
	}
	publishV1(actPQEarly)
	produceN(3)
	for _, n := range allNodes() {
		ms, rel := n.MomentumPool().GetFrontierMomentumStore()
		active := ms.IsSporkActive(types.PQAccountsSpork)
		rel()
		if active {
			t.Fatalf("%s: PQAccountsSpork unexpectedly activated before 2-epoch >=85%% readiness!", n.Config().Name)
		}
	}

	// Helper for a Pillar's classical BlockProducingAddress to register pure-PQ ConsensusKeys.
	registerPillarConsensusKeys := func(prodKP *wallet.KeyPair, seedTag byte, consAlg uint8) {
		t.Helper()
		s32 := deterministicSeed32(seedTag)
		var (
			consRaw []byte
			popSig  []byte
		)
		mlTransSeed := deterministicSeed32(seedTag + 0x40)
		mlTransKP, mErr := crypto.NewMLDSA44PQKeyPair(mlTransSeed[:])
		if mErr != nil {
			t.Fatalf("NewMLDSA44PQKeyPair(transport): %v", mErr)
		}
		transRaw := mlTransKP.PublicKeyWire()[1:]
		kemPub := deterministicMLKEM768Pub(t, seedTag)
		dagRoot := bytes.Repeat([]byte{seedTag ^ 0xa5}, 32)
		qcRoot := bytes.Repeat([]byte{seedTag ^ 0x5a}, 32)

		if consAlg == crypto.AlgFNDSA512 {
			fnKP, fErr := crypto.NewFNDSA512PQKeyPair(crypto.DeriveFNDSA512KeygenSeed(s32))
			if fErr != nil {
				t.Fatalf("NewFNDSA512PQKeyPair: %v", fErr)
			}
			consRaw = fnKP.PublicKeyWire()[1:]
			popDigest := pillar.BuildConsensusKeysPopDigest(chainID, prodKP.Address, consAlg, consRaw, dagRoot, qcRoot, kemPub, transRaw)
			popSig, err = fnKP.SignBoundDeterministic(pillar.DomainPillarConsensusKeysV1, popDigest[:])
			if err != nil {
				t.Fatalf("SignBoundDeterministic(FN-DSA-512): %v", err)
			}
		} else {
			mlKP, kErr := crypto.NewMLDSA44PQKeyPair(s32[:])
			if kErr != nil {
				t.Fatalf("NewMLDSA44PQKeyPair: %v", kErr)
			}
			consRaw = mlKP.PublicKeyWire()[1:]
			popDigest := pillar.BuildConsensusKeysPopDigest(chainID, prodKP.Address, consAlg, consRaw, dagRoot, qcRoot, kemPub, transRaw)
			popSig, err = mlKP.SignBoundDeterministic(pillar.DomainPillarConsensusKeysV1, popDigest[:])
			if err != nil {
				t.Fatalf("SignBoundDeterministic(ML-DSA-44): %v", err)
			}
		}

		ckData, pErr := pillar.ABI().PackMethod("SetConsensusKeys", consAlg, consRaw, dagRoot, qcRoot, kemPub, transRaw, popSig)
		if pErr != nil {
			t.Fatalf("PackMethod(SetConsensusKeys): %v", pErr)
		}
		ckPlasma := uint64(pow.EmbeddedSimplePlasma + uint64(len(ckData))*pow.ABByteDataPlasma + 21_000)
		ckBlk, bErr := observer.BuildSignedUserSend(prodKP, types.PillarContract, types.ZnnTokenStandard, common.ZeroUint256(), ckData, ckPlasma*2)
		if bErr != nil {
			t.Fatalf("BuildSignedUserSend(SetConsensusKeys): %v", bErr)
		}
		publishV1(ckBlk)
	}

	// 2b. Only pillar-1 & pillar-2 are upgraded (2/3 = 66.67% < 85%, while pillar-3 is at v1):
	// even after 4+ full epochs elapse, ActivateSpork(PQAccountsSpork) MUST STILL fail!
	registerPillarConsensusKeys(p1ProdKey, 0x61, crypto.AlgFNDSA512)
	registerPillarConsensusKeys(p2ProdKey, 0x62, crypto.AlgMLDSA44)
	produceN(10) // >3 full epochs elapse with pillar-1 & pillar-2 auto-attested at v3 and pillar-3 at v1

	actPQ66, err := observer.BuildActivateSporkSend(sporkKey, types.PQAccountsSpork, pow.EmbeddedSimplePlasma*2)
	if err != nil {
		t.Fatalf("BuildActivateSporkSend(PQ 66%%): %v", err)
	}
	publishV1(actPQ66)
	produceN(4)
	for _, n := range allNodes() {
		ms, rel := n.MomentumPool().GetFrontierMomentumStore()
		active := ms.IsSporkActive(types.PQAccountsSpork)
		rel()
		if active {
			t.Fatalf("%s: PQAccountsSpork unexpectedly activated at 66.67%% (< 85%%) Pillar readiness!", n.Config().Name)
		}
	}

	// 2c. Restart pillar-3 on the upgraded Phase 1A binary configured with its encrypted
	// v2 BIP-39/PQ keyfile (ProducerConfig)! It catches up over libp2p, automatically attests
	// SetMaxProtocolVersion(3) via ContractUpdater when it produces slots, registers its
	// ConsensusKeys, and after 2 FULL completed epochs (100% >= 85%), Spork #10 activates!
	upgradedP3, err := NewMockNode(ctx, MockNodeOptions{
		Name:     "pillar-3",
		DataPath: p3DataPath,
		Params:   params,
		ProducerConfig: &ProducerConfig{
			Address:     p3ProdKey.Address.String(),
			Index:       0,
			KeyFilePath: p3KeyFilePath,
			Password:    pillar3KeyPasswd,
		},
		Clock:             clk,
		P2PBackend:        switcher.ModeAuto,
		SporkPollInterval: 25 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("restart upgraded pillar-3: %v", err)
	}
	pillarNodes[2] = upgradedP3
	pillarByAddr[p3ProdKey.Address] = upgradedP3
	connectMesh(3, false)
	waitHeightAndStateRoot(observer.MomentumPool().Height(), true)

	registerPillarConsensusKeys(p3ProdKey, 0x63, crypto.AlgFNDSA512)
	produceN(12) // pillar-3 auto-attests SetMaxProtocolVersion(3) + 2 full epochs complete!

	pvRaw, err := observer.HTTPCall("embedded.pillar.getProtocolVersion", []any{"pillar-3"})
	if err != nil {
		t.Fatalf("embedded.pillar.getProtocolVersion(pillar-3): %v", err)
	}
	var pvInfo struct {
		MaxVersion uint16 `json:"maxVersion"`
	}
	if err := json.Unmarshal(pvRaw, &pvInfo); err != nil || pvInfo.MaxVersion != common.CurrentProtocolVersion {
		t.Fatalf("pillar-3 protocolVersion = %+v (err=%v), want maxVersion=%d", pvInfo, err, common.CurrentProtocolVersion)
	}
	ckRaw, err := observer.HTTPCall("embedded.pillar.getConsensusKeys", []any{"pillar-1"})
	if err != nil {
		t.Fatalf("embedded.pillar.getConsensusKeys(pillar-1): %v", err)
	}
	var ckInfo struct {
		ConsensusAlgId uint8 `json:"consensusAlgId"`
	}
	if err := json.Unmarshal(ckRaw, &ckInfo); err != nil || ckInfo.ConsensusAlgId != crypto.AlgFNDSA512 {
		t.Fatalf("pillar-1 consensusKeys = %+v (err=%v), want FN-DSA-512", ckInfo, err)
	}

	actPQ100, err := observer.BuildActivateSporkSend(sporkKey, types.PQAccountsSpork, pow.EmbeddedSimplePlasma*2)
	if err != nil {
		t.Fatalf("BuildActivateSporkSend(PQ 100%%): %v", err)
	}
	publishV1(actPQ100)
	produceN(4) // confirms send -> ContractReceive -> reaches HardForkEnforcementDelay=2!

	for _, n := range allNodes() {
		ms, rel := n.MomentumPool().GetFrontierMomentumStore()
		active := ms.IsSporkActive(types.PQAccountsSpork)
		rel()
		if !active {
			t.Fatalf("%s: PQAccountsSpork failed to activate at 100%% 2-epoch readiness!", n.Config().Name)
		}
	}

	// =========================================================================
	// STAGE 3: All 4 PQ Suites (0x01 ML-DSA-44, 0x02 FN-DSA-512, 0x03 SLH-DSA-128s,
	//          0x81 Hybrid) + Two-Stage Equi-X PoW + [0x11] Sidecar RPC Rehydration
	// =========================================================================
	makePQUser := func(tag byte, algID uint8) *wallet.PQKeyPair {
		t.Helper()
		s := deterministicSeed32(tag)
		if algID == crypto.AlgHybridEdMLDSA44 {
			ks, kErr := wallet.NewKeyStoreFromEntropy(s[:])
			if kErr != nil {
				t.Fatalf("NewKeyStoreFromEntropy(0x81): %v", kErr)
			}
			t.Cleanup(ks.Zeroize)
			kp, dErr := ks.DeriveHybridForIndex(0)
			if dErr != nil {
				t.Fatalf("DeriveHybridForIndex(0): %v", dErr)
			}
			t.Cleanup(kp.Zeroize)
			return kp
		}
		ks, kErr := wallet.NewKeyStoreFromPQSeed(s[:], algID)
		if kErr != nil {
			t.Fatalf("NewKeyStoreFromPQSeed(0x%02x): %v", algID, kErr)
		}
		t.Cleanup(ks.Zeroize)
		kp, dErr := ks.DerivePQForIndex(algID, 0)
		if dErr != nil {
			t.Fatalf("DerivePQForIndex(0x%02x): %v", algID, dErr)
		}
		t.Cleanup(kp.Zeroize)
		return kp
	}

	mlUser := makePQUser(0x81, crypto.AlgMLDSA44)
	fnUser := makePQUser(0x82, crypto.AlgFNDSA512)
	slhUser := makePQUser(0x83, crypto.AlgSLHDSA128s)
	hybUser := makePQUser(0x84, crypto.AlgHybridEdMLDSA44)
	rescueSponsor := makePQUser(0x85, crypto.AlgMLDSA44) // dedicated sponsor at SenderHeight=1 for deterministic R_PoKoS fixture!
	vaultPQ := makePQUser(0x86, crypto.AlgFNDSA512)      // D-0 0x02 cold stake vault for pillar-1

	oneCoin := pCfg.OneCoin
	fundZnn, _ := common.FromUint64(500).Mul(oneCoin)
	fuseForPQ, _ := common.FromUint64(2_000).Mul(oneCoin)

	pqUsersToFund := []*wallet.PQKeyPair{mlUser, fnUser, slhUser, hybUser, rescueSponsor}
	fundSendHashes := make(map[types.Address]types.Hash, len(pqUsersToFund))
	for _, pqU := range pqUsersToFund {
		// 1. Fuse 500 QSR to pqU.Address so pqU has ample fusion plasma for PQ & STARK sends.
		fuseData, pErr := plasma.ABI().PackMethod("Fuse", pqU.Address)
		if pErr != nil {
			t.Fatalf("PackMethod(Fuse): %v", pErr)
		}
		fuseSend, bErr := observer.BuildSignedUserSend(funderKey, types.PlasmaContract, types.QsrTokenStandard, fuseForPQ, fuseData, pow.EmbeddedSimplePlasma*2)
		if bErr != nil {
			t.Fatalf("BuildSignedUserSend(Fuse %s): %v", pqU.Address, bErr)
		}
		publishV1(fuseSend)

		// 2. Send 500 ZNN to pqU.Address.
		znnSend, bErr := observer.BuildSignedUserSend(funderKey, pqU.Address, types.ZnnTokenStandard, fundZnn, nil, pow.AccountBlockBasePlasma*2)
		if bErr != nil {
			t.Fatalf("BuildSignedUserSend(ZNN %s): %v", pqU.Address, bErr)
		}
		publishV1(znnSend)
		fundSendHashes[pqU.Address] = znnSend.Hash
	}
	produceN(3) // confirms all Fuse + ZNN sends and PlasmaContract ContractReceives!

	// Receive ZNN on mlUser, fnUser, slhUser, hybUser, and rescueSponsor using AccountBlock v2 (revealing & caching PublicKey at H=1),
	// then send ZNN out from all 4 PQ suites (0x01, 0x02, 0x03, 0x81) omitting cached PublicKey at H=2!
	suiteRecvHashes := make([]types.Hash, 0, len(pqUsersToFund))
	for _, pqU := range pqUsersToFund {
		recvV2 := buildSignedAccountBlockV2(
			t, observer, pqU,
			nom.BlockTypeUserReceive, types.ZeroAddress, fundSendHashes[pqU.Address],
			types.ZeroTokenStandard, common.ZeroUint256(), nil, nil,
		)
		publishV2(recvV2)
		suiteRecvHashes = append(suiteRecvHashes, recvV2.Hash)
	}
	produceN(2)

	suiteSendHashes := make([]types.Hash, 0, 4)
	for _, pqU := range []*wallet.PQKeyPair{mlUser, fnUser, slhUser, hybUser} {
		sendV2 := buildSignedAccountBlockV2(
			t, observer, pqU,
			nom.BlockTypeUserSend, funderKey.Address, types.ZeroHash,
			types.ZnnTokenStandard, common.FromUint64(10_000), []byte("pq-suite-check"), nil,
		)
		publishV2(sendV2)
		suiteSendHashes = append(suiteSendHashes, sendV2.Hash)
	}
	produceN(2)

	// Verify [0x11] witness sidecar rehydration via ledger.getAccountBlockByHash across ALL 4 suites!
	for idx, h := range suiteRecvHashes[:4] {
		blkRaw, hErr := observer.HTTPCall("ledger.getAccountBlockByHash", []any{h.String()})
		if hErr != nil {
			t.Fatalf("ledger.getAccountBlockByHash(recv suite %d): %v", idx, hErr)
		}
		var rpcBlk struct {
			Version   uint64 `json:"version"`
			PublicKey string `json:"publicKey"`
			Signature string `json:"signature"`
		}
		if err := json.Unmarshal(blkRaw, &rpcBlk); err != nil {
			t.Fatalf("unmarshal recv AccountBlock v2 RPC: %v", err)
		}
		pkBytes, _ := base64.StdEncoding.DecodeString(rpcBlk.PublicKey)
		sigBytes, _ := base64.StdEncoding.DecodeString(rpcBlk.Signature)
		if rpcBlk.Version != 2 || len(pkBytes) == 0 || len(sigBytes) == 0 {
			t.Fatalf("recv suite %d missing rehydrated [0x11] witness sidecar: ver=%d pk=%d sig=%d",
				idx, rpcBlk.Version, len(pkBytes), len(sigBytes))
		}
	}
	for idx, h := range suiteSendHashes {
		blkRaw, hErr := observer.HTTPCall("ledger.getAccountBlockByHash", []any{h.String()})
		if hErr != nil {
			t.Fatalf("ledger.getAccountBlockByHash(send suite %d): %v", idx, hErr)
		}
		var rpcBlk struct {
			Version   uint64 `json:"version"`
			PublicKey string `json:"publicKey"`
			Signature string `json:"signature"`
		}
		if err := json.Unmarshal(blkRaw, &rpcBlk); err != nil {
			t.Fatalf("unmarshal send AccountBlock v2 RPC: %v", err)
		}
		sigBytes, _ := base64.StdEncoding.DecodeString(rpcBlk.Signature)
		if rpcBlk.Version != 2 || len(sigBytes) == 0 {
			t.Fatalf("send suite %d missing rehydrated [0x11] signature sidecar: ver=%d sig=%d",
				idx, rpcBlk.Version, len(sigBytes))
		}
	}

	// Stage 3b: Real Two-Stage Equi-X PoW on AccountBlock v2!
	// Construct an mlUser send whose FusedPlasma alone is strictly below DynamicPlasma ValidPrice,
	// prove publishing without Equi-X fails, then mine a real 16-byte Equi-X solution and confirm!
	{
		asML, relML := observer.AccountPool().GetFrontierAccountStore(mlUser.Address)
		prevML, _ := asML.Identifier()
		relML()
		fr, _ := observer.MomentumPool().Frontier()
		pF := fr.NextFusionPrice
		pW := fr.NextWorkPrice

		equixPubWire := v2WirePublicKeyIfUncached(observer, mlUser)
		dummySig := make([]byte, crypto.WireMLDSA44SigSize)
		dummySig[0] = crypto.AlgMLDSA44
		equixBlk := &nom.AccountBlock{
			Version:              2,
			ChainIdentifier:      chainID,
			BlockType:            nom.BlockTypeUserSend,
			PreviousHash:         prevML.Hash,
			Height:               prevML.Height + 1,
			MomentumAcknowledged: fr.Identifier(),
			Address:              mlUser.Address,
			ToAddress:            funderKey.Address,
			Amount:               common.FromUint64(777),
			TokenStandard:        types.ZnnTokenStandard,
			PublicKey:            equixPubWire,
			Signature:            dummySig,
		}
		basePNoSol, bErr := pow.GetBasePlasmaForAccountBlock(equixBlk, currentPowSporkMask(observer))
		if bErr != nil {
			t.Fatalf("GetBasePlasmaForAccountBlock(noSol): %v", bErr)
		}
		insufficientFused := basePNoSol - 120

		// Verify PoW-less submission (TotalPlasma = basePNoSol - 120 < basePNoSol) is rejected fail-closed!
		noPowBlk := equixBlk.Copy()
		noPowBlk.BasePlasma = basePNoSol
		noPowBlk.FusedPlasma = insufficientFused
		noPowBlk.TotalPlasma = insufficientFused
		noPowBlk.Hash = noPowBlk.ComputeHash()
		_, noSig, _ := wallet.SignAccountBlockHashV2(mlUser, noPowBlk.Hash)
		noPowBlk.PublicKey = equixPubWire
		noPowBlk.Signature = noSig
		if _, badErr := observer.HTTPCall("ledger.publishRawTransaction", []any{rpc.ToRPCAccountBlock(noPowBlk, nil, params, false)}); badErr == nil {
			t.Fatal("expected AccountBlock v2 with insufficient FusedPlasma and 0 Equi-X PoW to be rejected")
		}

		// Account for the 16-byte EquiXSolution in WitnessByteLen when sizing real Two-Stage Equi-X PoW!
		equixBlk.Difficulty = 1
		equixBlk.EquiXSolution = make([]byte, pow.EquiXSolutionSize)
		baseP, bErr := pow.GetBasePlasmaForAccountBlock(equixBlk, currentPowSporkMask(observer))
		if bErr != nil {
			t.Fatalf("GetBasePlasmaForAccountBlock(withEquiX): %v", bErr)
		}
		// Mine real Two-Stage Equi-X PoW (effectiveTarget >= 3, covering both TotalPlasma >= baseP and ValidPrice)!
		powDiff := uint64(500) * pow.PoWDifficultyPerPlasma
		if (powDiff >> 16) < 2 {
			powDiff = uint64(3) << 16
		}
		for insufficientFused+pow.PoWPlasma(powDiff, true) < baseP || !pow.ValidPrice(insufficientFused, powDiff, baseP, pF, pW, true) {
			powDiff += 100 * pow.PoWDifficultyPerPlasma
		}
		nonce, sol16, mErr := pow.MineEquiXPoW(ctx, chainID, mlUser.Address, prevML.Hash, powDiff)
		if mErr != nil {
			t.Fatalf("MineEquiXPoW: %v", mErr)
		}
		equixBlk.Difficulty = powDiff
		equixBlk.Nonce = nonce
		equixBlk.EquiXSolution = sol16
		equixBlk.BasePlasma = baseP
		equixBlk.FusedPlasma = insufficientFused
		equixBlk.TotalPlasma = insufficientFused + pow.PoWPlasma(powDiff, true)
		equixBlk.Hash = equixBlk.ComputeHash()
		_, eqSig, sErr := wallet.SignAccountBlockHashV2(mlUser, equixBlk.Hash)
		if sErr != nil {
			t.Fatalf("SignAccountBlockHashV2(equix): %v", sErr)
		}
		equixBlk.PublicKey = equixPubWire
		equixBlk.Signature = eqSig

		publishV2(equixBlk)
		produceNext()

		for _, n := range allNodes() {
			ms, rel := n.MomentumPool().GetFrontierMomentumStore()
			got, gErr := ms.GetAccountBlockByHash(equixBlk.Hash)
			rel()
			if gErr != nil || got == nil || len(got.EquiXSolution) != pow.EquiXSolutionSize {
				t.Fatalf("%s missing confirmed Equi-X AccountBlock v2 (err=%v)", n.Config().Name, gErr)
			}
		}
	}

	// =========================================================================
	// STAGE 4: D-0 Pillar.TransferStakeAddress, In-Place Pillar AuthRegistry.RotateKey,
	//          Encrypted v2 Keyfile Restart of pillar-3, & PQ Momentum v3 PointStore Credit
	// =========================================================================
	genHash := observer.GenesisHash()

	// 4a. Precommit vaultPQ (0x02 FN-DSA-512 cold vault) via AuthRegistry.PrecommitKey so its pure-PQ
	// public key is bound on-chain without vaultPQ ever signing a hot spend, then transfer pillar-1's
	// StakeAddress to vaultPQ via Pillar.TransferStakeAddress!
	{
		asP1S, relP1S := observer.AccountPool().GetFrontierAccountStore(p1StakeKey.Address)
		p1SHH, _ := asP1S.Identifier()
		relP1S()
		vaultRaw := vaultPQ.PublicKeyWire()[1:]
		popPre := auth_registry.AuthPopInput{
			ChainIdentifier:       chainID,
			GenesisMomentumHash:   genHash,
			OpByte:                auth_registry.AuthPopOpPrecommitKey,
			TargetAddress:         vaultPQ.Address,
			SenderAddress:         p1StakeKey.Address,
			SenderHeight:          p1SHH.Height + 1,
			ExpectedRotationNonce: 0,
			PrevActivePubKeyHash:  types.ZeroHash,
			AlgId:                 crypto.AlgFNDSA512,
			NewPublicKeyRaw:       vaultRaw,
		}
		popPreDigest := auth_registry.AuthPopDigest(popPre)
		popPreSig, sErr := vaultPQ.Key.SignBoundDeterministic(crypto.DomainAuthPopV3, popPreDigest[:])
		if sErr != nil {
			t.Fatalf("SignBoundDeterministic(PrecommitKey): %v", sErr)
		}
		preData, pErr := auth_registry.ABI().PackMethod("PrecommitKey", vaultPQ.Address, crypto.AlgFNDSA512, vaultRaw, popPreSig)
		if pErr != nil {
			t.Fatalf("PackMethod(PrecommitKey): %v", pErr)
		}
		preBlk := buildSignedAccountBlockV2(
			t, observer, p1StakeKey,
			nom.BlockTypeUserSend, types.AuthRegistryContract, types.ZeroHash,
			types.ZnnTokenStandard, common.ZeroUint256(), preData, nil,
		)
		publishV2(preBlk)

		txStakeData, pErr := pillar.ABI().PackMethod("TransferStakeAddress", "pillar-1", vaultPQ.Address)
		if pErr != nil {
			t.Fatalf("PackMethod(TransferStakeAddress): %v", pErr)
		}
		txStakeBlk := buildSignedAccountBlockV2(
			t, observer, p1StakeKey,
			nom.BlockTypeUserSend, types.PillarContract, types.ZeroHash,
			types.ZnnTokenStandard, common.ZeroUint256(), txStakeData, nil,
		)
		publishV2(txStakeBlk)
		produceN(3) // confirms PrecommitKey + TransferStakeAddress ContractReceives!

		// D-0 duplicate check: pillar-2 attempting to TransferStakeAddress onto vaultPQ MUST revert (1 StakeAddress = At Most 1 Active Pillar)!
		dupData, _ := pillar.ABI().PackMethod("TransferStakeAddress", "pillar-2", vaultPQ.Address)
		dupBlk, bErr := observer.BuildSignedUserSend(p2StakeKey, types.PillarContract, types.ZnnTokenStandard, common.ZeroUint256(), dupData, pow.EmbeddedSimplePlasma*2)
		if bErr != nil {
			t.Fatalf("BuildSignedUserSend(dup TransferStakeAddress): %v", bErr)
		}
		publishV1(dupBlk)
		produceN(3)

		msCheck, relCheck := observer.MomentumPool().GetFrontierMomentumStore()
		activeList, lErr := pillar.ListActivePillarsFromStore(msCheck)
		relCheck()
		if lErr != nil {
			t.Fatalf("ListActivePillarsFromStore: %v", lErr)
		}
		var p1Info, p2Info *pillar.PillarInfo
		for _, pi := range activeList {
			switch pi.Name {
			case "pillar-1":
				p1Info = pi
			case "pillar-2":
				p2Info = pi
			}
		}
		if p1Info == nil || p1Info.StakeAddress != vaultPQ.Address {
			t.Fatalf("pillar-1 StakeAddress = %v, want %s", p1Info, vaultPQ.Address)
		}
		if p2Info == nil || p2Info.StakeAddress != p2StakeKey.Address {
			t.Fatalf("duplicate TransferStakeAddress onto vaultPQ was not rejected: pillar-2 StakeAddress = %v", p2Info)
		}
	}

	// 4b. Rotate all 3 Pillars' 0x00 BlockProducingAddresses + pillar-2 & pillar-3 0x00 StakeAddresses
	// in-place via AuthRegistry.RotateKey!
	rotateClassicalToPQ := func(oldKP *wallet.KeyPair, newRawKP *crypto.PQKeyPair) *wallet.PQKeyPair {
		t.Helper()
		asOld, relOld := observer.AccountPool().GetFrontierAccountStore(oldKP.Address)
		oldHH, _ := asOld.Identifier()
		relOld()

		rawPub := newRawKP.PublicKeyWire()[1:]
		algID := newRawKP.AlgID()
		popIn := auth_registry.AuthPopInput{
			ChainIdentifier:       chainID,
			GenesisMomentumHash:   genHash,
			OpByte:                auth_registry.AuthPopOpRotateKey,
			TargetAddress:         oldKP.Address,
			SenderAddress:         oldKP.Address,
			SenderHeight:          oldHH.Height + 1,
			ExpectedRotationNonce: 0,
			PrevActivePubKeyHash:  types.ZeroHash,
			AlgId:                 algID,
			NewPublicKeyRaw:       rawPub,
		}
		popDig := auth_registry.AuthPopDigest(popIn)
		popSig, sErr := newRawKP.SignBoundDeterministic(crypto.DomainAuthPopV3, popDig[:])
		if sErr != nil {
			t.Fatalf("SignBoundDeterministic(RotateKey %s): %v", oldKP.Address, sErr)
		}
		rotData, pErr := auth_registry.ABI().PackMethod("RotateKey", algID, uint64(0), rawPub, popSig)
		if pErr != nil {
			t.Fatalf("PackMethod(RotateKey): %v", pErr)
		}
		rotSend := buildSignedAccountBlockV2(
			t, observer, oldKP,
			nom.BlockTypeUserSend, types.AuthRegistryContract, types.ZeroHash,
			types.ZnnTokenStandard, common.ZeroUint256(), rotData, nil,
		)
		publishV2(rotSend)

		boundSigner, bErr := wallet.NewPQKeyPairForAddress(oldKP.Address, newRawKP)
		if bErr != nil {
			t.Fatalf("NewPQKeyPairForAddress(%s): %v", oldKP.Address, bErr)
		}
		return boundSigner
	}

	p1NewMLRaw, err := crypto.NewMLDSA44PQKeyPair(deterministicSeedSlice(0x91))
	if err != nil {
		t.Fatalf("NewMLDSA44PQKeyPair(p1): %v", err)
	}
	p2NewFNRaw, err := crypto.NewFNDSA512PQKeyPair(crypto.DeriveFNDSA512KeygenSeed(deterministicSeed32(0x92)))
	if err != nil {
		t.Fatalf("NewFNDSA512PQKeyPair(p2): %v", err)
	}
	// Derive pillar-3's new ML-DSA-44 key at index 0 from p3KS (its encrypted v2 BIP-39/PQ keyfile)!
	p3DerivedPQ, err := p3KS.DerivePQForIndex(crypto.AlgMLDSA44, 0)
	if err != nil {
		t.Fatalf("p3KS.DerivePQForIndex(ML-DSA-44, 0): %v", err)
	}
	defer p3DerivedPQ.Zeroize()

	p2StakeMLRaw, err := crypto.NewMLDSA44PQKeyPair(deterministicSeedSlice(0x94))
	if err != nil {
		t.Fatalf("NewMLDSA44PQKeyPair(p2Stake): %v", err)
	}
	p3StakeMLRaw, err := crypto.NewMLDSA44PQKeyPair(deterministicSeedSlice(0x95))
	if err != nil {
		t.Fatalf("NewMLDSA44PQKeyPair(p3Stake): %v", err)
	}

	// Publish all 5 RotateKey UserSends in the same momentum batch so their ContractReceives
	// all commit at H_inc = H + 2 (setting PendingEffectiveHeight = H + 3 simultaneously)!
	p1PQSigner := rotateClassicalToPQ(p1ProdKey, p1NewMLRaw)
	p2PQSigner := rotateClassicalToPQ(p2ProdKey, p2NewFNRaw)
	_ = rotateClassicalToPQ(p3ProdKey, p3DerivedPQ.Key)
	_ = rotateClassicalToPQ(p2StakeKey, p2StakeMLRaw)
	_ = rotateClassicalToPQ(p3StakeKey, p3StakeMLRaw)

	produceNext() // H+1: confirms the 5 RotateKey UserSends (still Ed25519 seals)
	produceNext() // H+2 (H_inc): executes AuthRegistry ContractReceives -> PendingEffectiveHeight = H+3!

	// Right after H_inc commits, H_inc + 1 requires the new PQ producer keys!
	// - Verify Node.SetProducerSigner rejects observer/nil/mismatched-address signers fail-closed (R1-M2);
	// - Hot-swap pillar-1 (0x01 ML-DSA-44) & pillar-2 (0x02 FN-DSA-512) live via SetProducerSigner;
	// - Do NOT call SetProducerSigner on pillar-3 first: let pillar-3 produce via automatic
	//   Node.SyncProducerSignerFromChain() from its open encrypted v2 keyfile (R1-L5), and THEN
	//   also cold-restart pillar-3 from disk to verify cold reopen persistence!
	if err := observer.SetProducerSigner(p1PQSigner); err == nil {
		t.Fatal("observer.SetProducerSigner must fail with ErrNodeStopped")
	}
	if err := pillarNodes[0].SetProducerSigner(nil); err == nil {
		t.Fatal("SetProducerSigner(nil) must fail")
	}
	if err := pillarNodes[0].SetProducerSigner(p2PQSigner); err == nil {
		t.Fatal("SetProducerSigner(wrong address) must fail")
	}
	if err := pillarNodes[0].SetProducerSigner(p1PQSigner); err != nil {
		t.Fatalf("pillar-1 SetProducerSigner: %v", err)
	}
	if err := pillarNodes[1].SetProducerSigner(p2PQSigner); err != nil {
		t.Fatalf("pillar-2 SetProducerSigner: %v", err)
	}

	// Produce 1 full epoch (3 slots) so pillar-3 automatically hot-swaps via SyncProducerSignerFromChain()!
	pqSealStartH := observer.MomentumPool().Height() + 1
	produceN(3)

	// Now also test cold stop + reopen of pillar-3 from disk with ProducerConfig (AlgID == nil)!
	if err := pillarNodes[2].Stop(); err != nil {
		t.Fatalf("Stop pillar-3 before v2 keyfile reopen: %v", err)
	}
	reopenedP3, err := NewMockNode(ctx, MockNodeOptions{
		Name:     "pillar-3",
		DataPath: p3DataPath,
		Params:   params, // reopen existing DataPath WITHOUT GenesisConfig!
		ProducerConfig: &ProducerConfig{
			Address:     p3ProdKey.Address.String(),
			Index:       0,
			KeyFilePath: p3KeyFilePath,
			Password:    pillar3KeyPasswd,
		},
		Clock:             clk,
		P2PBackend:        switcher.ModeAuto,
		SporkPollInterval: 25 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("reopen pillar-3 with encrypted v2 PQ keyfile: %v", err)
	}
	pillarNodes[2] = reopenedP3
	pillarByAddr[p3ProdKey.Address] = reopenedP3
	connectMesh(3, false)

	// Align to the start of a fresh 3-slot epoch and measure TWO consecutive PQ epochs:
	//  - Epoch A: hold pillar-2 offline -> {pillar-1: 1, pillar-2: 0, pillar-3: 1}
	//  - Epoch B: hold pillar-2 & pillar-3 offline -> {pillar-1: 1, pillar-2: 0, pillar-3: 0}
	// Cumulative 2-epoch totals are {2, 0, 1} — 3 pairwise-distinct counts across all 3 Pillars
	// so NO permutation of Pillar names can ever pass (R3-L11)!
	for (nextSlotUnix-uint64(genesisTs))%30 != 0 {
		produceNext()
	}
	epAIdx := (nextSlotUnix - uint64(genesisTs)) / 30
	runMeasuredEpoch := func(skipP2, skipP3 bool) map[string]uint64 {
		startSlot := nextSlotUnix
		want := map[string]uint64{"pillar-1": 0, "pillar-2": 0, "pillar-3": 0}
		saved2 := pillarNodes[1]
		saved3 := pillarNodes[2]
		if skipP2 {
			pillarNodes[1] = nil
			pillarByAddr[p2ProdKey.Address] = nil
		}
		if skipP3 {
			pillarNodes[2] = nil
			pillarByAddr[p3ProdKey.Address] = nil
		}
		for nextSlotUnix < startSlot+30 {
			clk.SetUnix(int64(nextSlotUnix))
			electedAddr, rErr := pillarNodes[0].ResolveSlotProducer(nextSlotUnix)
			if rErr != nil {
				t.Fatalf("ResolveSlotProducer(%d): %v", nextSlotUnix, rErr)
			}
			producer := pillarByAddr[electedAddr]
			if producer == nil {
				nextSlotUnix += 10
				continue
			}
			connectMesh(len(allNodes())-1, false)
			res, pErr := producer.ProduceSlotAt(ctx, nextSlotUnix)
			if pErr != nil {
				t.Fatalf("ProduceSlotAt(%s, ts=%d): %v", producer.Config().Name, nextSlotUnix, pErr)
			}
			lastProducer = producer
			lastDetailed = res.Detailed
			nextSlotUnix += 10
			waitHeightAndStateRoot(res.Detailed.Momentum.Height, true)
			want[producer.Config().Name]++
		}
		pillarNodes[1] = saved2
		pillarByAddr[p2ProdKey.Address] = saved2
		pillarNodes[2] = saved3
		pillarByAddr[p3ProdKey.Address] = saved3
		connectMesh(3, false)
		waitHeightAndStateRoot(observer.MomentumPool().Height(), true)
		return want
	}
	wantEpA := runMeasuredEpoch(true, false) // {1, 0, 1}
	wantEpB := runMeasuredEpoch(true, true)  // {1, 0, 0}
	pqSealEndH := observer.MomentumPool().Height()

	sawMLSeal := false
	sawFNSeal := false
	msPQ, relPQ := observer.MomentumPool().GetFrontierMomentumStore()
	for h := pqSealStartH; h <= pqSealEndH; h++ {
		mom, mErr := msPQ.ByHeight(h)
		if mErr != nil || mom == nil || len(mom.PublicKey) == 0 {
			relPQ()
			t.Fatalf("ByHeight(%d): mom=%v err=%v", h, mom, mErr)
		}
		switch mom.PublicKey[0] {
		case crypto.AlgMLDSA44:
			sawMLSeal = true
		case crypto.AlgFNDSA512:
			sawFNSeal = true
		default:
			relPQ()
			t.Fatalf("expected pure-PQ Momentum v3 seal at h=%d, got alg prefix 0x%02x (len=%d)", h, mom.PublicKey[0], len(mom.PublicKey))
		}
	}
	relPQ()
	if !sawMLSeal || !sawFNSeal {
		t.Fatalf("expected both ML-DSA-44 and FN-DSA-512 Momentum v3 seals across 2 epochs: sawML=%v sawFN=%v", sawMLSeal, sawFNSeal)
	}

	pillarsRPC, err := observer.HTTPCall("embedded.pillar.getAll", []any{0, 10})
	if err != nil {
		t.Fatalf("embedded.pillar.getAll: %v", err)
	}
	var pillarListResp struct {
		List []struct {
			Name         string `json:"name"`
			CurrentStats struct {
				ProducedMomentums uint64 `json:"producedMomentums"`
			} `json:"currentStats"`
		} `json:"list"`
	}
	if err := json.Unmarshal(pillarsRPC, &pillarListResp); err != nil {
		t.Fatalf("unmarshal embedded.pillar.getAll: %v", err)
	}
	if len(pillarListResp.List) != 3 {
		t.Fatalf("embedded.pillar.getAll count = %d, want 3", len(pillarListResp.List))
	}
	for _, item := range pillarListResp.List {
		wantCnt := wantEpB[item.Name]
		if item.CurrentStats.ProducedMomentums != wantCnt {
			t.Fatalf("per-Pillar Epoch B RPC attribution mismatch for %s: got producedMomentums=%d, want %d (all=%+v)",
				item.Name, item.CurrentStats.ProducedMomentums, wantCnt, pillarListResp.List)
		}
	}
	// Verify cumulative 2-epoch Consensus.EpochStats totals are pairwise-distinct {2, 0, 1} across all 4 nodes (R3-L11).
	literalWantTotals := map[string]uint64{
		"pillar-1": 2,
		"pillar-2": 0,
		"pillar-3": 1,
	}
	for _, nd := range allNodes() {
		msStats, relStats := nd.MomentumPool().GetFrontierMomentumStore()
		esA, errA := nd.Consensus().EpochStats(msStats, epAIdx)
		esB, errB := nd.Consensus().EpochStats(msStats, epAIdx+1)
		relStats()
		if errA != nil || errB != nil || esA == nil || esB == nil {
			t.Fatalf("%s EpochStats(%d/%d): esA=%v errA=%v esB=%v errB=%v", nd.Config().Name, epAIdx, epAIdx+1, esA, errA, esB, errB)
		}
		for _, pName := range []string{"pillar-1", "pillar-2", "pillar-3"} {
			var gotTotal uint64
			if st := esA.Pillars[pName]; st != nil {
				gotTotal += uint64(st.ProducedBlockNum)
			}
			if st := esB.Pillars[pName]; st != nil {
				gotTotal += uint64(st.ProducedBlockNum)
			}
			wantTotal := wantEpA[pName] + wantEpB[pName]
			if wantTotal != literalWantTotals[pName] || gotTotal != literalWantTotals[pName] {
				t.Fatalf("%s 2-epoch distinct attribution mismatch for %s: got=%d harnessWant=%d literalWant=%d (wantA=%v wantB=%v)",
					nd.Config().Name, pName, gotTotal, wantTotal, literalWantTotals[pName], wantEpA, wantEpB)
			}
		}
	}

	// =========================================================================
	// STAGE 5: AuthRegistry.UpgradeHybridToPureMLDSA44 + Real 32-Bit-Ground
	//          WHIR-SHA3-v1 R_PoKoS STARK Rescue of Unexposed 0x00 Genesis Account
	// =========================================================================
	// 5a. Upgrade 0x81 Hybrid user (hybUser) in-place to its pure 0x01 ML-DSA-44 half!
	hybPureMLRaw, err := hybUser.Key.ExtractPureMLDSA44KeyPair()
	if err != nil {
		t.Fatalf("ExtractPureMLDSA44KeyPair(hybUser): %v", err)
	}
	{
		asHyb, relHyb := observer.AccountPool().GetFrontierAccountStore(hybUser.Address)
		hybHH, _ := asHyb.Identifier()
		relHyb()

		newMLRawBytes := hybPureMLRaw.PublicKeyWire()[1:]
		popUpg := auth_registry.AuthPopInput{
			ChainIdentifier:       chainID,
			GenesisMomentumHash:   genHash,
			OpByte:                auth_registry.AuthPopOpUpgradeHybrid,
			TargetAddress:         hybUser.Address,
			SenderAddress:         hybUser.Address,
			SenderHeight:          hybHH.Height + 1,
			ExpectedRotationNonce: 0,
			PrevActivePubKeyHash:  types.ZeroHash,
			AlgId:                 crypto.AlgMLDSA44,
			NewPublicKeyRaw:       newMLRawBytes,
		}
		popUpgDig := auth_registry.AuthPopDigest(popUpg)
		popUpgSig, sErr := hybPureMLRaw.SignBoundDeterministic(crypto.DomainAuthPopV3, popUpgDig[:])
		if sErr != nil {
			t.Fatalf("SignBoundDeterministic(UpgradeHybrid): %v", sErr)
		}
		upgData, pErr := auth_registry.ABI().PackMethod("UpgradeHybridToPureMLDSA44", uint64(0), popUpgSig)
		if pErr != nil {
			t.Fatalf("PackMethod(UpgradeHybridToPureMLDSA44): %v", pErr)
		}
		upgSend := buildSignedAccountBlockV2(
			t, observer, hybUser,
			nom.BlockTypeUserSend, types.AuthRegistryContract, types.ZeroHash,
			types.ZnnTokenStandard, common.ZeroUint256(), upgData, nil,
		)
		publishV2(upgSend)
		produceN(3) // confirms send -> ContractReceive (H_inc) -> Step-0 promotion at H_inc+1!

		authRaw, aErr := observer.HTTPCall("embedded.auth.getAuthInfo", []any{hybUser.Address.String()})
		if aErr != nil {
			t.Fatalf("embedded.auth.getAuthInfo(hybUser): %v", aErr)
		}
		var authResp struct {
			HasRecord   bool  `json:"hasRecord"`
			ActiveAlgId uint8 `json:"activeAlgId"`
		}
		if err := json.Unmarshal(authRaw, &authResp); err != nil || !authResp.HasRecord || authResp.ActiveAlgId != crypto.AlgMLDSA44 {
			t.Fatalf("upgraded hybUser getAuthInfo = %+v (err=%v), want activeAlgId=1", authResp, err)
		}

		// Spend ZNN from hybUser.Address using its newly promoted pure 0x01 ML-DSA-44 key!
		hybUpgradedSigner, bErr := wallet.NewPQKeyPairForAddress(hybUser.Address, hybPureMLRaw)
		if bErr != nil {
			t.Fatalf("NewPQKeyPairForAddress(hybUser): %v", bErr)
		}
		pureSendFromHybAddr := buildSignedAccountBlockV2(
			t, observer, hybUpgradedSigner,
			nom.BlockTypeUserSend, funderKey.Address, types.ZeroHash,
			types.ZnnTokenStandard, common.FromUint64(5_555), nil, nil,
		)
		publishV2(pureSendFromHybAddr)
		produceNext()
	}

	// 5b. Real 32-bit-ground WHIR-SHA3-v1 R_PoKoS STARK Rescue of unexposedAddr (0x00)!
	{
		expRaw, eErr := observer.HTTPCall("embedded.auth.getExposureStatus", []any{unexposedAddr.String()})
		if eErr != nil {
			t.Fatalf("embedded.auth.getExposureStatus(unexposed): %v", eErr)
		}
		var expResp struct {
			Status              string `json:"status"`
			HasExposedPublicKey bool   `json:"hasExposedPublicKey"`
		}
		if err := json.Unmarshal(expRaw, &expResp); err != nil || expResp.Status != "unexposed" || expResp.HasExposedPublicKey {
			t.Fatalf("unexposedAddr exposure status = %+v (err=%v), want unexposed", expResp, err)
		}

		// rescueSponsor currently has Height == 1 (its ZNN UserReceive in Stage 3), so its
		// RescueWithPoKoS UserSend is ALWAYS at SenderHeight == 2!
		asSponsor, relSp := observer.AccountPool().GetFrontierAccountStore(rescueSponsor.Address)
		spHH, _ := asSponsor.Identifier()
		relSp()
		if spHH.Height != 1 {
			t.Fatalf("expected rescueSponsor height=1 for deterministic PoKoS fixture, got %d", spHH.Height)
		}

		rescuedMLRaw, kErr := crypto.NewMLDSA44PQKeyPair(deterministicSeedSlice(0xb1))
		if kErr != nil {
			t.Fatalf("NewMLDSA44PQKeyPair(rescued): %v", kErr)
		}
		rescuedPubRaw := rescuedMLRaw.PublicKeyWire()[1:]
		popRescue := auth_registry.AuthPopInput{
			ChainIdentifier:       chainID,
			GenesisMomentumHash:   genHash,
			OpByte:                auth_registry.AuthPopOpRescuePoKoS,
			TargetAddress:         unexposedAddr,
			SenderAddress:         rescueSponsor.Address,
			SenderHeight:          2,
			ExpectedRotationNonce: 0,
			PrevActivePubKeyHash:  types.ZeroHash,
			AlgId:                 crypto.AlgMLDSA44,
			NewPublicKeyRaw:       rescuedPubRaw,
		}
		popRescueDig := auth_registry.AuthPopDigest(popRescue)
		popRescueSig, sErr := rescuedMLRaw.SignBoundDeterministic(crypto.DomainAuthPopV3, popRescueDig[:])
		if sErr != nil {
			t.Fatalf("SignBoundDeterministic(RescueWithPoKoS): %v", sErr)
		}

		pi := zkverify.PoKoSPublicInputs{
			GenesisHash:     genHash,
			ChainIdentifier: chainID,
			TargetAddress:   unexposedAddr,
			HasExposedPK:    0,
			ExpectedPubKeyA: [32]byte{},
			PopDigest:       popRescueDig,
		}
		starkProof := loadChain69GoldenPoKoSProof(t, unexposedSeed, pi)

		rescueData, pErr := auth_registry.ABI().PackMethod("RescueWithPoKoS", unexposedAddr, crypto.AlgMLDSA44, rescuedPubRaw, popRescueSig)
		if pErr != nil {
			t.Fatalf("PackMethod(RescueWithPoKoS): %v", pErr)
		}
		rescueSend := buildSignedAccountBlockV2(
			t, observer, rescueSponsor,
			nom.BlockTypeUserSend, types.AuthRegistryContract, types.ZeroHash,
			types.ZnnTokenStandard, common.ZeroUint256(), rescueData, starkProof,
		)
		publishV2(rescueSend)
		produceN(3) // confirms RescueWithPoKoS send -> ContractReceive (H_inc) -> Step-0 promotion at H_inc+1!

		// Verify unexposedAddr now has active ML-DSA-44 in AuthRegistry and spend ZNN from unexposedAddr!
		rescuedSigner, bErr := wallet.NewPQKeyPairForAddress(unexposedAddr, rescuedMLRaw)
		if bErr != nil {
			t.Fatalf("NewPQKeyPairForAddress(unexposedAddr): %v", bErr)
		}
		spendFromRescued := buildSignedAccountBlockV2(
			t, observer, rescuedSigner,
			nom.BlockTypeUserSend, mlUser.Address, types.ZeroHash,
			types.ZnnTokenStandard, common.FromUint64(99_999), []byte("rescued-via-whir-stark"), nil,
		)
		publishV2(spendFromRescued)
		produceNext()

		for _, n := range allNodes() {
			ms, rel := n.MomentumPool().GetFrontierMomentumStore()
			got, gErr := ms.GetAccountBlockByHash(spendFromRescued.Hash)
			rel()
			if gErr != nil || got == nil {
				t.Fatalf("%s missing post-STARK-rescue spend from %s (err=%v)", n.Config().Name, unexposedAddr, gErr)
			}
		}
	}

	// =========================================================================
	// STAGE 6: D-2 Pure-PQ Governance Precondition + Spork #14 (LegacyCryptoSunsetSpork)
	//          + Live P2P Cutover to Pure-PQ /znn/tls-pq/1.0.0 + Classical/Hybrid Rejection
	// =========================================================================
	// 6a. ActivateSpork(LegacyCryptoSunsetSpork) MUST revert while sporkKey (= SporkAddress & BridgeAdmin)
	// is still classical Ed25519 (D-2 pure-PQ governance precondition)!
	actSunsetFail, err := observer.BuildActivateSporkSend(sporkKey, types.LegacyCryptoSunsetSpork, pow.EmbeddedSimplePlasma*2)
	if err != nil {
		t.Fatalf("BuildActivateSporkSend(Sunset pre-gov-rotation): %v", err)
	}
	publishV1(actSunsetFail)
	produceN(4)
	for _, n := range allNodes() {
		ms, rel := n.MomentumPool().GetFrontierMomentumStore()
		active := ms.IsSporkActive(types.LegacyCryptoSunsetSpork)
		rel()
		if active {
			t.Fatalf("%s: LegacyCryptoSunsetSpork activated while SporkAddress was still classical 0x00!", n.Config().Name)
		}
	}

	// 6b. Rotate sporkKey (= SporkAddress & BridgeAdministrator) to pure 0x01 ML-DSA-44,
	// advance to H_inc + 1, then activate Spork #14 signed with sporkKey's new ML-DSA-44 key!
	sporkMLRaw, err := crypto.NewMLDSA44PQKeyPair(deterministicSeedSlice(0xc1))
	if err != nil {
		t.Fatalf("NewMLDSA44PQKeyPair(sporkKey): %v", err)
	}
	sporkPQSigner := rotateClassicalToPQ(sporkKey, sporkMLRaw)
	produceN(3) // promotes sporkKey's ML-DSA-44 AuthRecord!

	sunsetData, err := spork.ABI().PackMethod("ActivateSpork", types.LegacyCryptoSunsetSpork)
	if err != nil {
		t.Fatalf("PackMethod(ActivateSpork #14): %v", err)
	}
	actSunsetOK := buildSignedAccountBlockV2(
		t, observer, sporkPQSigner,
		nom.BlockTypeUserSend, types.SporkContract, types.ZeroHash,
		types.ZnnTokenStandard, common.ZeroUint256(), sunsetData, nil,
	)
	publishV2(actSunsetOK)
	produceN(4) // confirms send -> ContractReceive -> reaches HardForkEnforcementDelay=2!

	for _, n := range allNodes() {
		ms, rel := n.MomentumPool().GetFrontierMomentumStore()
		active := ms.IsSporkActive(types.LegacyCryptoSunsetSpork)
		rel()
		if !active {
			t.Fatalf("%s: LegacyCryptoSunsetSpork (#14) failed to activate after pure-PQ governance rotation!", n.Config().Name)
		}
	}

	// 6c. Wait for live P2P cutover on ALL 4 nodes to Pure-PQ /znn/tls-pq/1.0.0 (IsPQOnlyActive == true)
	// and re-mesh via SelfPQDialAddr() (/p2p/<pqPeerID> bijective ML-DSA-44 identity, D-6)!
	pqCutoverDeadline := time.Now().Add(10 * time.Second)
	for time.Now().Before(pqCutoverDeadline) {
		allPQOnly := true
		for _, n := range allNodes() {
			if n.P2P().ActiveBackend() != switcher.ModeLibp2p || !n.P2P().IsPQOnlyActive() {
				allPQOnly = false
				break
			}
		}
		if allPQOnly {
			break
		}
		time.Sleep(25 * time.Millisecond)
	}
	for _, n := range allNodes() {
		if !n.P2P().IsPQOnlyActive() {
			t.Fatalf("%s failed to cut over to Pure-PQ /znn/tls-pq/1.0.0 after Spork #14!", n.Config().Name)
		}
	}
	usePurePQMesh = true
	connectMesh(3, true)

	// 6d. Post-Spork-#14 classical sunset enforcement:
	//  - Classical v1 Ed25519 user send (funderKey) MUST be rejected!
	//  - Unupgraded 0x81 Hybrid user send MUST be rejected!
	badLegacyV1, err := observer.BuildSignedUserSend(funderKey, mlUser.Address, types.ZnnTokenStandard, common.FromUint64(1), nil, pow.AccountBlockBasePlasma*2)
	if err != nil {
		t.Fatalf("BuildSignedUserSend(post-sunset v1): %v", err)
	}
	if _, lErr := observer.HTTPCall("ledger.publishRawTransaction", []any{badLegacyV1}); lErr == nil || !strings.Contains(lErr.Error(), "legacy") {
		t.Fatalf("post-Spork-#14 classical v1 Ed25519 send err = %v, want legacy crypto disabled rejection", lErr)
	}

	unupgradedHyb := makePQUser(0xd1, crypto.AlgHybridEdMLDSA44)
	badHybV2 := buildSignedAccountBlockV2(
		t, observer, unupgradedHyb,
		nom.BlockTypeUserSend, mlUser.Address, types.ZeroHash,
		types.ZnnTokenStandard, common.ZeroUint256(), nil, nil,
	)
	if _, hErr := observer.HTTPCall("ledger.publishRawTransaction", []any{rpc.ToRPCAccountBlock(badHybV2, nil, params, false)}); hErr == nil || !strings.Contains(hErr.Error(), "legacy") {
		t.Fatalf("post-Spork-#14 0x81 Hybrid normal send err = %v, want legacy crypto disabled rejection", hErr)
	}

	// 6e. Pure-PQ AccountBlock v2 transfers & PQ-sealed Momentum v3 blocks propagate cleanly
	// across the Pure-PQ /znn/tls-pq/1.0.0 mesh with 100% frontier Hash & StateRoot agreement!
	postSunsetSend := buildSignedAccountBlockV2(
		t, observer, fnUser,
		nom.BlockTypeUserSend, mlUser.Address, types.ZeroHash,
		types.ZnnTokenStandard, common.FromUint64(42_069), []byte("post-sunset-pure-pq"), nil,
	)
	publishV2(postSunsetSend)
	produceN(3)

	finalHash, finalRoot := waitHeightAndStateRoot(observer.MomentumPool().Height(), true)
	for _, n := range allNodes() {
		ms, rel := n.MomentumPool().GetFrontierMomentumStore()
		got, gErr := ms.GetAccountBlockByHash(postSunsetSend.Hash)
		rel()
		if gErr != nil || got == nil {
			t.Fatalf("%s missing post-sunset pure-PQ send %s over /znn/tls-pq/1.0.0 (err=%v)", n.Config().Name, postSunsetSend.Hash, gErr)
		}
	}

	secRaw, err := observer.HTTPCall("embedded.auth.getSecurityInfo", []any{})
	if err != nil {
		t.Fatalf("embedded.auth.getSecurityInfo: %v", err)
	}
	var secResp struct {
		StateRootSporkActive          bool `json:"stateRootSporkActive"`
		PQAccountsSporkActive         bool `json:"pqAccountsSporkActive"`
		LegacyCryptoSunsetSporkActive bool `json:"legacyCryptoSunsetSporkActive"`
	}
	if err := json.Unmarshal(secRaw, &secResp); err != nil ||
		!secResp.StateRootSporkActive || !secResp.PQAccountsSporkActive || !secResp.LegacyCryptoSunsetSporkActive {
		t.Fatalf("final embedded.auth.getSecurityInfo = %+v (err=%v), want all 3 PQ sporks active", secResp, err)
	}
	t.Logf("ChainID=69 PQ testnet converged at height=%d hash=%s stateRoot=%s",
		observer.MomentumPool().Height(), finalHash, finalRoot)

	// =========================================================================
	// STAGE 7: Clean Reverse-Topological Teardown & Zero Goroutine Leak Check
	// =========================================================================
	stopAll()

	drainDeadline := time.Now().Add(4 * time.Second)
	for time.Now().Before(drainDeadline) {
		runtime.GC()
		if runtime.NumGoroutine() <= baselineGoroutines+4 {
			break
		}
		time.Sleep(50 * time.Millisecond)
	}
	if finalG := runtime.NumGoroutine(); finalG > baselineGoroutines+6 {
		t.Fatalf("goroutine leak after stopping 4-node PQ testnet: baseline=%d afterStop=%d", baselineGoroutines, finalG)
	}
}

func TestPQ08_MockNodePQOptionsAndOwnedKeyZeroizeOnHotSwap(t *testing.T) {
	ctx := context.Background()
	const (
		chainID   uint64 = 70
		genesisTs int64  = 1_700_000_000
		passwd           = "pq08-opts-secret"
	)

	ks, err := wallet.NewKeyStoreFromEntropy(deterministicSeedSlice(0xe1))
	if err != nil {
		t.Fatalf("NewKeyStoreFromEntropy: %v", err)
	}
	defer ks.Zeroize()
	p1Key, err := ks.DeriveForIndexPath(0)
	if err != nil {
		t.Fatalf("DeriveForIndexPath: %v", err)
	}
	sporkKey := NewDeterministicKeyPair(0xe2)

	pCfg := common.AlphanetParams().Config()
	pCfg.ChainIdentifier = chainID
	pCfg.GenesisTimestampSec = genesisTs
	pCfg.SporkAddress = sporkKey.Address
	params, err := common.NewProtocolParams(pCfg)
	if err != nil {
		t.Fatalf("NewProtocolParams: %v", err)
	}
	genCfg, err := BuildTestGenesis(chainID, genesisTs, []*wallet.KeyPair{p1Key}, sporkKey, nil, params)
	if err != nil {
		t.Fatalf("BuildTestGenesis: %v", err)
	}

	tmpDir := t.TempDir()
	kfPath := filepath.Join(tmpDir, "p1-v2.json")
	kf, err := ks.EncryptV2(passwd, crypto.AlgMLDSA44)
	if err != nil {
		t.Fatalf("EncryptV2: %v", err)
	}
	if err := kf.Write(kfPath); err != nil {
		t.Fatalf("kf.Write: %v", err)
	}

	pqNet1, err := p2p.PQPrivateKeyFromSeed(deterministicSeedSlice(0xe3))
	if err != nil {
		t.Fatalf("PQPrivateKeyFromSeed(1): %v", err)
	}
	defer pqNet1.Zeroize()
	pqNet2, err := p2p.PQPrivateKeyFromSeed(deterministicSeedSlice(0xe4))
	if err != nil {
		t.Fatalf("PQPrivateKeyFromSeed(2): %v", err)
	}
	defer pqNet2.Zeroize()

	// Node 1 starts on libp2p with explicit PQNetKey + UsePQIdentity=true + ProducerConfig (node-owned key).
	n1, err := NewMockNode(ctx, MockNodeOptions{
		Name:          "pq-opt-n1",
		DataPath:      filepath.Join(tmpDir, "n1"),
		GenesisConfig: genCfg,
		Params:        params,
		ProducerConfig: &ProducerConfig{
			Address:     p1Key.Address.String(),
			Index:       0,
			KeyFilePath: kfPath,
			Password:    passwd,
		},
		PQNetKey:      pqNet1,
		UsePQIdentity: true,
		P2PBackend:    switcher.ModeLibp2p,
	})
	if err != nil {
		t.Fatalf("NewMockNode(n1): %v", err)
	}
	defer func() { _ = n1.Stop() }()

	if n1.P2P().SelfID() != pqNet1.NodeID() {
		t.Fatalf("UsePQIdentity=true SelfID = %s, want %s", n1.P2P().SelfID().Hex(), pqNet1.NodeID().Hex())
	}
	n1PQAddr := n1.SelfPQDialAddr()
	if n1PQAddr == "" {
		t.Fatal("expected non-empty SelfPQDialAddr on UsePQIdentity=true libp2p node")
	}

	// Capture internal node-owned producer key reference so we verify SetProducerSigner zeroizes it!
	n1.stateMu.RLock()
	ownedBefore := n1.producerKey
	ownsFlagBefore := n1.ownsProdKey
	n1.stateMu.RUnlock()
	if !ownsFlagBefore || ownedBefore == nil || !ownedBefore.Valid() {
		t.Fatalf("expected valid node-owned initial key from ProducerConfig: owns=%v key=%v", ownsFlagBefore, ownedBefore)
	}

	mlCore, err := crypto.NewMLDSA44PQKeyPair(deterministicSeedSlice(0xe5))
	if err != nil {
		t.Fatalf("NewMLDSA44PQKeyPair: %v", err)
	}
	boundML, err := wallet.NewPQKeyPairForAddress(p1Key.Address, mlCore)
	if err != nil {
		t.Fatalf("NewPQKeyPairForAddress: %v", err)
	}

	// Node 2 starts with ProducerSigner + PQNetKey + UsePQIdentity=true + PQSeeders=[n1PQAddr]!
	n2, err := NewMockNode(ctx, MockNodeOptions{
		Name:           "pq-opt-n2",
		DataPath:       filepath.Join(tmpDir, "n2"),
		GenesisConfig:  genCfg,
		Params:         params,
		ProducerSigner: boundML,
		PQNetKey:       pqNet2,
		UsePQIdentity:  true,
		PQSeeders:      []string{n1PQAddr},
		P2PBackend:     switcher.ModeLibp2p,
	})
	if err != nil {
		t.Fatalf("NewMockNode(n2): %v", err)
	}
	defer func() { _ = n2.Stop() }()

	if got := n2.Config().Net.PQSeeders; len(got) != 1 || got[0] != n1PQAddr {
		t.Fatalf("n2 Config.Net.PQSeeders = %v, want [%s]", got, n1PQAddr)
	}
	if n2.PillarWorker() == nil || n2.PillarWorker().ProducerAddress() != p1Key.Address {
		t.Fatal("ProducerSigner option did not wire PillarWorker")
	}

	// Hot-swap n1's node-owned classical key to boundML: ownedBefore MUST be zeroized and ownsProdKey cleared!
	if err := n1.SetProducerSigner(boundML); err != nil {
		t.Fatalf("n1.SetProducerSigner(boundML): %v", err)
	}
	if ownedBefore.Valid() {
		t.Fatal("SetProducerSigner failed to zeroize previously node-owned ProducerKey!")
	}
	n1.stateMu.RLock()
	ownsAfter := n1.ownsProdKey
	n1.stateMu.RUnlock()
	if ownsAfter {
		t.Fatal("SetProducerSigner must clear ownsProdKey for caller-supplied signer")
	}

	// Test SyncProducerSignerFromChain forward PQ promotion AND 1-block reorg swap-back (R3-L8):
	derivedML, err := ks.DerivePQForIndex(crypto.AlgMLDSA44, 0)
	if err != nil {
		t.Fatalf("ks.DerivePQForIndex: %v", err)
	}
	defer derivedML.Zeroize()
	encRec, err := chain.EncodeAuthRecord(chain.AuthRecord{
		ActiveAlgId:      crypto.AlgMLDSA44,
		ActivePublicKey:  derivedML.PublicKeyWire()[1:],
		ActivePubKeyHash: crypto.SHA3256(derivedML.PublicKeyWire()),
		RotationNonce:    1,
	})
	if err != nil {
		t.Fatalf("EncodeAuthRecord: %v", err)
	}
	fr1, _ := n1.MomentumPool().Frontier()
	kAuth := chain.NomAuthRecordLogicalKey(p1Key.Address)
	patchRot := storage.NewPatch()
	patchRot.Put(kAuth[:], encRec)
	m2 := &nom.Momentum{
		Version:         1,
		ChainIdentifier: chainID,
		PreviousHash:    fr1.Hash,
		Height:          2,
		TimestampUnix:   uint64(genesisTs + 10),
		ChangesHash:     patchRot.PatchHash(),
		PublicKey:       append([]byte(nil), p1Key.Public...),
	}
	m2.Hash = m2.ComputeHash()
	sig2, _ := p1Key.Sign(m2.Hash[:])
	m2.Signature = sig2[:]
	if err := n1.MomentumPool().AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m2},
		Changes:  patchRot,
	}); err != nil {
		t.Fatalf("AddMomentumTransaction(m2): %v", err)
	}
	if err := n1.SyncProducerSignerFromChain(); err != nil {
		t.Fatalf("SyncProducerSignerFromChain(forward): %v", err)
	}
	n1.stateMu.RLock()
	syncedPQ, isPQ := n1.producerSigner.(*wallet.PQKeyPair)
	ownsSyncedPQ := n1.ownsProdKey
	n1.stateMu.RUnlock()
	if !isPQ || syncedPQ == nil || !syncedPQ.Valid() || !ownsSyncedPQ {
		t.Fatalf("expected node-owned active PQKeyPair after forward sync: isPQ=%v owns=%v", isPQ, ownsSyncedPQ)
	}
	if _, sErr := syncedPQ.SignBound(crypto.DomainMomentumV3, m2.Hash[:]); sErr != nil {
		t.Fatalf("expected active syncedPQ to sign before reorg: %v", sErr)
	}

	// Roll back height 2 -> height 1 (simulating a 1-block reorg removing the rotation):
	// SyncProducerSignerFromChain MUST swap back to classical Ed25519 (ownedByNode=true) and zeroize syncedPQ!
	if err := n1.MomentumPool().RollbackTo(fr1.Height); err != nil {
		t.Fatalf("RollbackTo(h=1): %v", err)
	}
	if err := n1.SyncProducerSignerFromChain(); err != nil {
		t.Fatalf("SyncProducerSignerFromChain(reorg swap-back): %v", err)
	}
	if _, sErr := syncedPQ.SignBound(crypto.DomainMomentumV3, m2.Hash[:]); sErr == nil {
		t.Fatal("reorg swap-back failed to zeroize previously node-owned PQKeyPair secret key!")
	}
	n1.stateMu.RLock()
	restoredEd, isEd := n1.producerSigner.(*wallet.KeyPair)
	ownsRestored := n1.ownsProdKey
	n1.stateMu.RUnlock()
	if !isEd || restoredEd == nil || !restoredEd.Valid() || restoredEd.Address != p1Key.Address || !ownsRestored {
		t.Fatalf("expected node-owned restored Ed25519 KeyPair after reorg swap-back: isEd=%v owns=%v", isEd, ownsRestored)
	}
}
