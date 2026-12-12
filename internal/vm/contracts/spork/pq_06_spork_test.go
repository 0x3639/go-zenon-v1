package spork_test

import (
	"errors"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/election"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/bridge"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/spork"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

type pq06EpochProvider struct {
	ticker  election.Ticker
	live    map[string]common.Uint256
	byEpoch map[uint64]*engine.EpochStats
}

func (p *pq06EpochProvider) EpochTicker() election.Ticker { return p.ticker }
func (p *pq06EpochProvider) GetPillarWeights(*chain.MomentumStore) (map[string]common.Uint256, error) {
	return p.live, nil
}
func (p *pq06EpochProvider) EpochStats(_ *chain.MomentumStore, epoch uint64) (*engine.EpochStats, error) {
	return p.byEpoch[epoch], nil
}
func (p *pq06EpochProvider) GetPillarDelegationsByEpoch(*chain.MomentumStore, uint64) (map[string]*engine.PillarDelegationDetail, error) {
	return nil, nil
}

type pq06SporkVmCtx struct {
	*sporkTestCtx
	ms       *chain.MomentumStore
	incH     uint64
	provider engine.EpochStatsProvider
}

func (c *pq06SporkVmCtx) GetMomentumStore() *chain.MomentumStore        { return c.ms }
func (c *pq06SporkVmCtx) InclusionMomentumStore() *chain.MomentumStore  { return c.ms }
func (c *pq06SporkVmCtx) InclusionHeight() uint64                       { return c.incH }
func (c *pq06SporkVmCtx) EpochStatsProvider() engine.EpochStatsProvider { return c.provider }

func pq06PutContractVar(patch *storage.Patch, contract types.Address, key, val []byte) {
	pref := chain.AccountStorePrefix(contract)
	nk := make([]byte, 0, len(pref)+1+len(key))
	nk = append(nk, pref[:]...)
	nk = append(nk, chain.PrefixAccountContractStorage)
	nk = append(nk, key[:]...)
	patch.Put(nk, val)
}

func TestPQ06_ActivateSpork_Bootstrap9_85PctStakeGate10_DeferredFailClosed_AndSunset14Preconditions(t *testing.T) {
	t.Parallel()

	const genesisTs = 1_700_000_000
	sporkAdmin := types.Address{0x00, 0xa1}
	bridgeAdmin := types.Address{0x00, 0xb1}
	params, err := common.AlphanetParams().WithGenesis(genesisTs, sporkAdmin).With(func(c *common.ProtocolParamsConfig) {
		c.InitialBridgeAdministrator = [20]byte(bridgeAdmin)
	})
	if err != nil {
		t.Fatal(err)
	}
	cfg := params.Config()

	eng := storage.NewMemEngine()
	defer eng.Close()
	vs, err := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatal(err)
	}
	defer vs.Close()

	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{NomStore: vs, Params: params})
	if err != nil {
		t.Fatal(err)
	}
	defer mp.Close()

	// Seed 2 active Pillars: PillarMajor (8,500 weight = 85.00%) and PillarMinor (1,500 weight = 15.00%).
	pMajorProd := types.Address{0x00, 0x11}
	pMajorStake := types.Address{0x00, 0x12}
	pMinorProd := types.Address{0x00, 0x21}
	pMinorStake := types.Address{0x00, 0x22}

	seedPatch := storage.NewPatch()
	for _, p := range []pillar.PillarInfo{
		{Name: "PillarMajor", BlockProducingAddress: pMajorProd, RewardWithdrawAddress: pMajorStake, StakeAddress: pMajorStake, Amount: cfg.PillarRegisterZnnAmount, RegistrationTime: genesisTs, PillarType: pillar.PillarTypeNormal},
		{Name: "PillarMinor", BlockProducingAddress: pMinorProd, RewardWithdrawAddress: pMinorStake, StakeAddress: pMinorStake, Amount: cfg.PillarRegisterZnnAmount, RegistrationTime: genesisTs, PillarType: pillar.PillarTypeNormal},
	} {
		raw, err := pillar.ABI().PackVariable("pillarInfo", p.Name, p.BlockProducingAddress, p.RewardWithdrawAddress, p.StakeAddress, p.Amount, p.RegistrationTime, p.RevokeTime, p.GiveBlockRewardPercentage, p.GiveDelegateRewardPercentage, p.PillarType)
		if err != nil {
			t.Fatal(err)
		}
		k := pillar.PillarInfoKey(p.Name)
		pq06PutContractVar(seedPatch, types.PillarContract, k[:], raw)
	}
	// Activate BridgeAndLiquiditySpork so BridgeAdministrator is also checked at Spork #14!
	rawBL, _ := spork.ABI().PackVariable("sporkInfo", types.Hash(cfg.BridgeAndLiquiditySporkID), "BridgeAndLiquiditySpork", "BL", true, uint64(2))
	kBL := spork.SporkInfoKey(types.Hash(cfg.BridgeAndLiquiditySporkID))
	pq06PutContractVar(seedPatch, types.SporkContract, kBL[:], rawBL)

	commitMom := func(h, ts uint64, prev types.Hash, p *storage.Patch) *nom.Momentum {
		t.Helper()
		m := &nom.Momentum{Version: 1, ChainIdentifier: 1, Height: h, TimestampUnix: ts, PreviousHash: prev}
		m.Hash = m.ComputeHash()
		if _, err := mp.AddMomentumTransactionDeferred(&chain.MomentumTransaction{
			Detailed: &nom.DetailedMomentum{Momentum: m},
			Changes:  p,
		}); err != nil {
			t.Fatalf("commit H=%d: %v", h, err)
		}
		return m
	}

	m1 := commitMom(1, genesisTs, types.ZeroHash, seedPatch)
	m2 := commitMom(2, genesisTs+3*86400+100, m1.Hash, storage.NewPatch()) // Epoch 3

	contract := spork.NewContract(params)
	activateM, _ := contract.GetMethod(spork.SelectorActivateSpork)

	mkEpochStats := func(epoch, majorW, minorW uint64) *engine.EpochStats {
		return &engine.EpochStats{
			Epoch:       epoch,
			TotalWeight: common.FromUint64(majorW + minorW),
			Pillars: map[string]*engine.PillarEpochStat{
				"PillarMajor": {Name: "PillarMajor", Weight: common.FromUint64(majorW)},
				"PillarMinor": {Name: "PillarMinor", Weight: common.FromUint64(minorW)},
			},
		}
	}
	provider := &pq06EpochProvider{
		ticker: election.NewTicker(uint64(genesisTs)),
		live: map[string]common.Uint256{
			"PillarMajor": common.FromUint64(8_500),
			"PillarMinor": common.FromUint64(1_500),
		},
		byEpoch: map[uint64]*engine.EpochStats{
			1: mkEpochStats(1, 8_500, 1_500),
			2: mkEpochStats(2, 8_500, 1_500),
			3: mkEpochStats(3, 8_500, 1_500),
			4: mkEpochStats(4, 8_500, 1_500),
		},
	}

	newVmCtx := func(ms *chain.MomentumStore, frontierH, incH, ts uint64) *pq06SporkVmCtx {
		base := newSporkTestCtx(frontierH, params)
		base.frontier.TimestampUnix = ts
		// Copy existing SporkContract records into base.as for GetSporkInfo.
		for _, id := range [][32]byte{
			cfg.StateRootSporkID,
			cfg.PQAccountsSporkID,
			cfg.MomentumMahiPQSporkID,
			cfg.LegacyCryptoSunsetSporkID,
		} {
			_ = spork.SaveSporkInfo(base, &spork.SporkInfo{
				Id:   types.Hash(id),
				Name: "HardForkSpork",
			})
		}
		return &pq06SporkVmCtx{sporkTestCtx: base, ms: ms, incH: incH, provider: provider}
	}

	// 1. Spork #10 BEFORE Spork #9 is enforced -> rejected with ErrSporkReadinessNotMet!
	ms2, rel2 := mp.GetFrontierMomentumStore()
	act10Data, _ := spork.ABI().PackMethod("ActivateSpork", types.Hash(cfg.PQAccountsSporkID))
	ctxPre9 := newVmCtx(ms2, 2, 3, m2.TimestampUnix)
	if _, err := activateM.ReceiveBlock(ctxPre9, &nom.AccountBlock{Address: sporkAdmin, Data: act10Data}); !errors.Is(err, vmerr.ErrSporkReadinessNotMet) {
		t.Fatalf("ActivateSpork(#10 before #9) = %v, want ErrSporkReadinessNotMet", err)
	}

	// 2. Bootstrap Spork #9 (StateRootSpork): succeeds WITHOUT protocol-version gate, using 8,640 delay!
	// Also test delayed ContractReceive (frontier=2, incH=10 => baseHeight=max(2, 9)=9 => EnforcementHeight=9+8640=8649).
	act9Data, _ := spork.ABI().PackMethod("ActivateSpork", types.Hash(cfg.StateRootSporkID))
	ctxAct9 := newVmCtx(ms2, 2, 10, m2.TimestampUnix)
	if _, err := activateM.ReceiveBlock(ctxAct9, &nom.AccountBlock{Address: sporkAdmin, Data: act9Data}); err != nil {
		t.Fatalf("ActivateSpork(#9 bootstrap): %v", err)
	}
	info9, _ := spork.GetSporkInfo(ctxAct9, types.Hash(cfg.StateRootSporkID))
	if !info9.Activated || info9.EnforcementHeight != 9+cfg.HardForkEnforcementDelay {
		t.Fatalf("Spork #9 info = %+v, want EnforcementHeight=%d", info9, 9+cfg.HardForkEnforcementDelay)
	}
	rel2()

	// Commit H=3 with Spork #9 enforced AND PillarMajor signaling MaxVersion=2 at Epoch 2 (only 1 epoch ago at Epoch 3!).
	p3 := storage.NewPatch()
	raw9, _ := spork.ABI().PackVariable("sporkInfo", types.Hash(cfg.StateRootSporkID), "StateRootSpork", "SR", true, uint64(3))
	k9 := spork.SporkInfoKey(types.Hash(cfg.StateRootSporkID))
	pq06PutContractVar(p3, types.SporkContract, k9[:], raw9)

	pvEpoch2, _ := pillar.ABI().PackVariable("pillarProtocolVersion", uint16(2), uint64(2), uint16(0), uint64(0))
	kPVMajor := pillar.PillarProtocolVersionKey("PillarMajor")
	pq06PutContractVar(p3, types.PillarContract, kPVMajor[:], pvEpoch2)
	m3 := commitMom(3, genesisTs+3*86400+200, m2.Hash, p3) // Still Epoch 3 (UpdatedEpoch=2 => 1 epoch elapsed < 2!)

	ms3, rel3 := mp.GetFrontierMomentumStore()
	if _, err := activateM.ReceiveBlock(newVmCtx(ms3, 3, 4, m3.TimestampUnix), &nom.AccountBlock{Address: sporkAdmin, Data: act10Data}); !errors.Is(err, vmerr.ErrSporkReadinessNotMet) {
		t.Fatalf("ActivateSpork(#10 after only 1 epoch) = %v, want ErrSporkReadinessNotMet", err)
	}
	rel3()

	// Advance to H=4 at Epoch 4: UpdatedEpoch=2 only partially covered Epoch 2, so only 1 FULL
	// completed epoch [Epoch 3] has elapsed -> MUST STILL REJECT (M-2: >= 48h 2-full-epoch window)!
	m4Partial := commitMom(4, genesisTs+4*86400+100, m3.Hash, storage.NewPatch())
	ms4Partial, rel4Partial := mp.GetFrontierMomentumStore()
	if _, err := activateM.ReceiveBlock(newVmCtx(ms4Partial, 4, 5, m4Partial.TimestampUnix), &nom.AccountBlock{Address: sporkAdmin, Data: act10Data}); !errors.Is(err, vmerr.ErrSporkReadinessNotMet) {
		t.Fatalf("ActivateSpork(#10 at Epoch 4 after UpdatedEpoch=2) = %v, want ErrSporkReadinessNotMet", err)
	}
	rel4Partial()

	// Advance to H=5 at Epoch 5 (now 2 FULL completed epochs [Epoch 3, Epoch 4] elapsed since UpdatedEpoch=2!).
	m4 := commitMom(5, genesisTs+5*86400+100, m4Partial.Hash, storage.NewPatch())
	ms4, rel4 := mp.GetFrontierMomentumStore()

	// L-3: Nil EpochStats when provider != nil MUST fail closed (never fall back to equal 15k collateral!).
	delete(provider.byEpoch, 3)
	if _, err := activateM.ReceiveBlock(newVmCtx(ms4, 5, 6, m4.TimestampUnix), &nom.AccountBlock{Address: sporkAdmin, Data: act10Data}); !errors.Is(err, vmerr.ErrSporkReadinessNotMet) {
		t.Fatalf("ActivateSpork(#10 with nil EpochStats) = %v, want ErrSporkReadinessNotMet", err)
	}

	// Drop PillarMajor to 8,499 / 10,000 (84.99% < 85.00%) in Epoch 3 -> MUST reject!
	provider.byEpoch[3] = mkEpochStats(3, 8_499, 1_501)
	if _, err := activateM.ReceiveBlock(newVmCtx(ms4, 5, 6, m4.TimestampUnix), &nom.AccountBlock{Address: sporkAdmin, Data: act10Data}); !errors.Is(err, vmerr.ErrSporkReadinessNotMet) {
		t.Fatalf("ActivateSpork(#10 at 84.99%% in epoch 3) = %v, want ErrSporkReadinessNotMet", err)
	}
	provider.byEpoch[3] = mkEpochStats(3, 8_500, 1_500)

	// Drop PillarMajor to 8,499 / 10,000 on LIVE frontier while completed epochs are 85% -> MUST reject!
	provider.live["PillarMajor"] = common.FromUint64(8_499)
	provider.live["PillarMinor"] = common.FromUint64(1_501)
	if _, err := activateM.ReceiveBlock(newVmCtx(ms4, 5, 6, m4.TimestampUnix), &nom.AccountBlock{Address: sporkAdmin, Data: act10Data}); !errors.Is(err, vmerr.ErrSporkReadinessNotMet) {
		t.Fatalf("ActivateSpork(#10 at 84.99%% live frontier) = %v, want ErrSporkReadinessNotMet", err)
	}
	provider.live["PillarMajor"] = common.FromUint64(8_500)
	provider.live["PillarMinor"] = common.FromUint64(1_500)

	// Restore exact 8,500 / 10,000 (85.00%) across Epochs 3 & 4 + live -> MUST SUCCEED with 8,640 delay!
	ctxAct10 := newVmCtx(ms4, 5, 6, m4.TimestampUnix)
	if _, err := activateM.ReceiveBlock(ctxAct10, &nom.AccountBlock{Address: sporkAdmin, Data: act10Data}); err != nil {
		t.Fatalf("ActivateSpork(#10 at 85.00%% x 2 full epochs): %v", err)
	}
	info10, _ := spork.GetSporkInfo(ctxAct10, types.Hash(cfg.PQAccountsSporkID))
	if !info10.Activated || info10.EnforcementHeight != 5+cfg.HardForkEnforcementDelay {
		t.Fatalf("Spork #10 EnforcementHeight = %d, want %d", info10.EnforcementHeight, 5+cfg.HardForkEnforcementDelay)
	}
	rel4()

	// 3. Commit H=6 with Spork #10 enforced + BOTH PillarMajor & PillarMinor signaling
	//    MaxVersion=3 since Epoch 1 (so 100% of stake satisfies version-3 readiness,
	//    isolating the independent >= 85% pure-PQ governance gate on Spork #14!).
	p5 := storage.NewPatch()
	raw10, _ := spork.ABI().PackVariable("sporkInfo", types.Hash(cfg.PQAccountsSporkID), "PQAccountsSpork", "PQ", true, uint64(6))
	k10 := spork.SporkInfoKey(types.Hash(cfg.PQAccountsSporkID))
	pq06PutContractVar(p5, types.SporkContract, k10[:], raw10)
	pvVer3, _ := pillar.ABI().PackVariable("pillarProtocolVersion", uint16(3), uint64(1), uint16(0), uint64(0))
	pq06PutContractVar(p5, types.PillarContract, kPVMajor[:], pvVer3)
	kPVMinor := pillar.PillarProtocolVersionKey("PillarMinor")
	pq06PutContractVar(p5, types.PillarContract, kPVMinor[:], pvVer3)
	m5 := commitMom(6, genesisTs+5*86400+200, m4.Hash, p5)

	ms5, rel5 := mp.GetFrontierMomentumStore()
	// Unimplemented deferred Spork #11 (MomentumMahiPQSpork) fails closed with ErrSporkReadinessNotMet!
	act11Data, _ := spork.ABI().PackMethod("ActivateSpork", types.Hash(cfg.MomentumMahiPQSporkID))
	if _, err := activateM.ReceiveBlock(newVmCtx(ms5, 6, 7, m5.TimestampUnix), &nom.AccountBlock{Address: sporkAdmin, Data: act11Data}); !errors.Is(err, vmerr.ErrSporkReadinessNotMet) {
		t.Fatalf("ActivateSpork(#11 unimplemented) = %v, want ErrSporkReadinessNotMet", err)
	}

	// Spork #14 BEFORE SporkAddress / BridgeAdmin / PillarMajor hold pure-PQ auth -> rejected!
	act14Data, _ := spork.ABI().PackMethod("ActivateSpork", types.Hash(cfg.LegacyCryptoSunsetSporkID))
	if _, err := activateM.ReceiveBlock(newVmCtx(ms5, 6, 7, m5.TimestampUnix), &nom.AccountBlock{Address: sporkAdmin, Data: act14Data}); !errors.Is(err, vmerr.ErrSporkReadinessNotMet) {
		t.Fatalf("ActivateSpork(#14 without PQ governance auth) = %v, want ErrSporkReadinessNotMet", err)
	}
	rel5()

	// 4. Test each Spork #14 pure-PQ governance precondition INDIVIDUALLY (L-9):
	mlKP, _ := crypto.NewMLDSA44PQKeyPair(make([]byte, 32))
	encPure, _ := chain.EncodeAuthRecord(chain.AuthRecord{
		ActiveAlgId:      crypto.AlgMLDSA44,
		ActivePublicKey:  mlKP.PublicKeyWire()[1:],
		ActivePubKeyHash: crypto.SHA3256(mlKP.PublicKeyWire()),
		RotationNonce:    1,
	})
	hybSeedA := make([]byte, 32)
	hybSeedB := make([]byte, 32)
	hybSeedA[0], hybSeedB[0] = 1, 2
	hybKP, _ := crypto.NewHybridEdMLDSA44KeyPair(hybSeedA, hybSeedB)
	encHyb, _ := chain.EncodeAuthRecord(chain.AuthRecord{
		ActiveAlgId:      crypto.AlgHybridEdMLDSA44,
		ActivePublicKey:  hybKP.PublicKeyWire()[1:],
		ActivePubKeyHash: crypto.SHA3256(hybKP.PublicKeyWire()),
		RotationNonce:    1,
	})

	// 4a. SporkAdmin + BridgeAdmin + pMajorProd are pure-PQ, ONLY pMajorStake is still classical -> REJECT!
	p6 := storage.NewPatch()
	for _, a := range []types.Address{sporkAdmin, bridgeAdmin, pMajorProd} {
		ak := chain.NomAuthRecordLogicalKey(a)
		p6.Put(ak[:], encPure)
	}
	m6 := commitMom(7, genesisTs+5*86400+300, m5.Hash, p6)
	ms6, rel6 := mp.GetFrontierMomentumStore()
	if _, err := activateM.ReceiveBlock(newVmCtx(ms6, 7, 8, m6.TimestampUnix), &nom.AccountBlock{Address: sporkAdmin, Data: act14Data}); !errors.Is(err, vmerr.ErrSporkReadinessNotMet) {
		t.Fatalf("ActivateSpork(#14 with classical Pillar StakeAddress) = %v, want ErrSporkReadinessNotMet", err)
	}
	rel6()

	// 4b. Give pMajorStake pure-PQ, downgrade BridgeAdmin to 0x81 HYBRID -> REJECT!
	p6b := storage.NewPatch()
	akMajorStake := chain.NomAuthRecordLogicalKey(pMajorStake)
	p6b.Put(akMajorStake[:], encPure)
	akBridge := chain.NomAuthRecordLogicalKey(bridgeAdmin)
	p6b.Put(akBridge[:], encHyb)
	m6b := commitMom(8, genesisTs+5*86400+350, m6.Hash, p6b)
	ms6b, rel6b := mp.GetFrontierMomentumStore()
	if _, err := activateM.ReceiveBlock(newVmCtx(ms6b, 8, 9, m6b.TimestampUnix), &nom.AccountBlock{Address: sporkAdmin, Data: act14Data}); !errors.Is(err, vmerr.ErrSporkReadinessNotMet) {
		t.Fatalf("ActivateSpork(#14 with 0x81 hybrid BridgeAdmin) = %v, want ErrSporkReadinessNotMet", err)
	}
	rel6b()

	// 4c. Upgrade BridgeAdmin to native 0x02 pure-PQ, test 84.99% PQ stake -> REJECT, then 85.00% -> SUCCEEDS!
	pqBridgeAdmin, _ := types.DerivePQAddressFromWire(mlKP.PublicKeyWire())
	p7 := storage.NewPatch()
	biRaw, _ := bridge.ABI().PackVariable("bridgeInfo", pqBridgeAdmin, "", "", false, false, uint64(0), uint64(10), uint64(0), "{}")
	biKey := bridge.BridgeInfoKey()
	pq06PutContractVar(p7, types.BridgeContract, biKey[:], biRaw)

	prefBA := chain.AccountStorePrefix(pqBridgeAdmin)
	cachedKey := make([]byte, 0, len(prefBA)+1)
	cachedKey = append(cachedKey, prefBA[:]...)
	cachedKey = append(cachedKey, chain.KeyAccountCachedPublicKey)
	p7.Put(cachedKey, mlKP.PublicKeyWire())

	m7 := commitMom(9, genesisTs+5*86400+400, m6b.Hash, p7)
	ms7, rel7 := mp.GetFrontierMomentumStore()
	defer rel7()

	provider.live["PillarMajor"] = common.FromUint64(8_499)
	provider.live["PillarMinor"] = common.FromUint64(1_501)
	if _, err := activateM.ReceiveBlock(newVmCtx(ms7, 9, 10, m7.TimestampUnix), &nom.AccountBlock{Address: sporkAdmin, Data: act14Data}); !errors.Is(err, vmerr.ErrSporkReadinessNotMet) {
		t.Fatalf("ActivateSpork(#14 with 84.99%% PQ stake) = %v, want ErrSporkReadinessNotMet", err)
	}
	provider.live["PillarMajor"] = common.FromUint64(8_500)
	provider.live["PillarMinor"] = common.FromUint64(1_500)

	ctxAct14 := newVmCtx(ms7, 9, 10, m7.TimestampUnix)
	if _, err := activateM.ReceiveBlock(ctxAct14, &nom.AccountBlock{Address: sporkAdmin, Data: act14Data}); err != nil {
		t.Fatalf("ActivateSpork(#14 all preconditions met): %v", err)
	}
	info14, _ := spork.GetSporkInfo(ctxAct14, types.Hash(cfg.LegacyCryptoSunsetSporkID))
	if !info14.Activated || info14.EnforcementHeight != 9+cfg.HardForkEnforcementDelay {
		t.Fatalf("Spork #14 EnforcementHeight = %d, want %d", info14.EnforcementHeight, 9+cfg.HardForkEnforcementDelay)
	}
}
