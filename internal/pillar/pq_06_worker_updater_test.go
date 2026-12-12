package pillar

import (
	"bytes"
	"context"
	"errors"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/election"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/auth_registry"
	pillar_contract "github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
	"github.com/0x3639/go-zenon-v1/internal/vm/supervisor"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
	"github.com/0x3639/go-zenon-v1/internal/wallet"
)

type pq06SimpleEpochProvider struct {
	ticker election.Ticker
}

func (p *pq06SimpleEpochProvider) EpochTicker() election.Ticker { return p.ticker }
func (p *pq06SimpleEpochProvider) GetPillarWeights(*chain.MomentumStore) (map[string]common.Uint256, error) {
	return nil, nil
}
func (p *pq06SimpleEpochProvider) EpochStats(*chain.MomentumStore, uint64) (*engine.EpochStats, error) {
	return &engine.EpochStats{TotalWeight: common.ZeroUint256()}, nil
}
func (p *pq06SimpleEpochProvider) GetPillarDelegationsByEpoch(*chain.MomentumStore, uint64) (map[string]*engine.PillarDelegationDetail, error) {
	return nil, nil
}

func pq06SeedActivePillarPatch(
	t *testing.T,
	p *storage.Patch,
	name string,
	prodAddr, stakeAddr types.Address,
	amount common.Uint256,
	regTime int64,
) {
	t.Helper()
	rawInfo, err := pillar_contract.ABI().PackVariable(
		"pillarInfo",
		name,
		prodAddr,
		stakeAddr,
		stakeAddr,
		amount,
		regTime,
		int64(0),
		uint8(10),
		uint8(50),
		pillar_contract.PillarTypeNormal,
	)
	if err != nil {
		t.Fatal(err)
	}
	kInfo := pillar_contract.PillarInfoKey(name)
	putContractStorage(p, types.PillarContract, kInfo[:], rawInfo)

	rawProd, err := pillar_contract.ABI().PackVariable("producingPillarName", name)
	if err != nil {
		t.Fatal(err)
	}
	kProd := pillar_contract.ProducingPillarNameKey(prodAddr)
	putContractStorage(p, types.PillarContract, kProd[:], rawProd)
}

func pq06NewTestStack(
	t *testing.T,
	params *common.ProtocolParams,
	genesisTs uint64,
	seedFn func(p *storage.Patch),
) (*chain.MomentumPool, *chain.AccountPool, *supervisor.Supervisor, *supervisor.MomentumVM) {
	t.Helper()
	eng := storage.NewMemEngine()
	t.Cleanup(func() { _ = eng.Close() })
	nomStore, err := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatal(err)
	}
	ap := chain.NewAccountPool(nomStore)
	impl := chain.ImplementedSporksMap()
	for _, def := range params.Config().Phase1ASporks {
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

	epochProv := &pq06SimpleEpochProvider{ticker: election.NewTicker(genesisTs)}
	sup := supervisor.NewSupervisor(supervisor.SupervisorConfig{
		Registry:   supervisor.NewFullRegistry(params),
		Params:     params,
		EpochStats: epochProv,
	})
	mvm := supervisor.NewMomentumVM(sup)

	genPatch := storage.NewPatch()
	if seedFn != nil {
		seedFn(genPatch)
	}
	genProducer := testKeyPair(t, 0x05)
	genMom := &nom.Momentum{
		Version:         1,
		ChainIdentifier: params.ChainIdentifier(),
		Height:          1,
		TimestampUnix:   genesisTs,
		ChangesHash:     genPatch.PatchHash(),
		PublicKey:       append([]byte(nil), genProducer.Public...),
	}
	genMom.Hash = genMom.ComputeHash()
	genSig, _ := genProducer.Sign(genMom.Hash[:])
	genMom.Signature = genSig[:]
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: genMom},
		Changes:  genPatch,
	}); err != nil {
		t.Fatal(err)
	}
	return mp, ap, sup, mvm
}

// TestPQ06_UnfusedPillarAutoAttestsMaxProtocolVersionAndPersistsOnChain verifies D-2 & H-1:
// using common.RealClock{}, an active Pillar whose BlockProducingAddress has ZERO
// fused QSR post-Spork #9 NEVER stalls or misses its 3s broadcast cutoff while
// background PoW searches off-slot, submits EXACTLY ONE SetMaxProtocolVersion(3)
// send once background PoW completes (no duplicate send while confirmed-but-unreceived!),
// and persists [0x08] PillarProtocolVersion{MaxVersion: 3} on chain.
func TestPQ06_UnfusedPillarAutoAttestsMaxProtocolVersionAndPersistsOnChain(t *testing.T) {
	t.Parallel()

	nowUnix := uint64(time.Now().UTC().Unix()) - 60
	genesisTs := nowUnix
	sporkOwner := testKeyPair(t, 0x71)
	params := pqPillarParams(t, sporkOwner.Address)
	cfg := params.Config()

	unfusedProd := testKeyPair(t, 0x11)
	stakeOwner := testKeyPair(t, 0x12)

	mp, ap, sup, mvm := pq06NewTestStack(t, params, genesisTs, func(p *storage.Patch) {
		// Deliberately do NOT fuse any QSR to unfusedProd.Address!
		pq06SeedActivePillarPatch(t, p, "UnfusedAlpha", unfusedProd.Address, stakeOwner.Address, cfg.PillarRegisterZnnAmount, int64(genesisTs))
		pqPutSporkPatch(t, p, types.Hash(cfg.DynamicPlasmaSporkID), "dp", 2)
		pqPutSporkPatch(t, p, types.Hash(cfg.StateRootSporkID), "sr", 2)
	})

	worker, err := NewPillarWorker(WorkerConfig{
		MomentumPool: mp,
		AccountPool:  ap,
		MomentumVM:   mvm,
		Supervisor:   sup,
		ProducerKey:  unfusedProd,
		Params:       params,
		Clock:        common.RealClock{},
	})
	if err != nil {
		t.Fatalf("NewPillarWorker: %v", err)
	}
	t.Cleanup(worker.Stop)

	runRealClockSlot := func(slotIdx int) *ProduceResult {
		t.Helper()
		start := time.Now().UTC().Truncate(time.Second)
		t0 := time.Now()
		res, sErr := worker.ProduceSlot(context.Background(), SlotEvent{
			Producer:  unfusedProd.Address,
			StartTime: start,
			EndTime:   start.Add(10 * time.Second),
		})
		elapsed := time.Since(t0)
		if sErr != nil || res == nil || res.Detailed == nil || res.Detailed.Momentum.Version != 3 {
			t.Fatalf("RealClock Slot %d failed after %s: res=%+v err=%v", slotIdx, elapsed, res, sErr)
		}
		if elapsed > 2*time.Second {
			t.Fatalf("H-1 regression: RealClock Slot %d took %s (> 2s; PoW leaked onto slot path!)", slotIdx, elapsed)
		}
		return res
	}

	// Slot 1 (H=2, activates Spork #9 at H_inc=2):
	_ = runRealClockSlot(1)

	// Ensure monotonic slot timestamps (>= prev + 1s).
	time.Sleep(1100 * time.Millisecond)

	// Slot 2 (H=3, frontier H=2 NOW has SporkBitStateRoot):
	// ContractUpdater starts off-slot background PoW and returns immediately without missing the slot!
	res2 := runRealClockSlot(2)

	// Exercise worker.Stop() mid-search to verify StopBackgroundPoW is NOT permanent
	// and subsequent slot runs resume background PoW from the saved counter!
	worker.Stop()
	time.Sleep(1100 * time.Millisecond)
	res2b := runRealClockSlot(20)

	// Wait off-slot for resumed background PoW to solve (simulating inter-slot wall time).
	waitCtx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()
	if err := worker.WaitBackgroundTasks(waitCtx); err != nil {
		t.Fatalf("WaitBackgroundTasks: %v", err)
	}

	time.Sleep(1100 * time.Millisecond)

	// Slot 3 (H=5): consumes pre-mined PoW in 0ms and commits SetMaxProtocolVersion(3) send!
	res3 := runRealClockSlot(3)

	time.Sleep(1100 * time.Millisecond)

	// Slot 4 (H=6): AutoReceiver commits PillarContract's ContractReceive WITHOUT
	// ContractUpdater submitting a duplicate 2nd SetMaxProtocolVersion send!
	res4 := runRealClockSlot(4)

	attestSendCount := 0
	for _, r := range []*ProduceResult{res2, res2b, res3, res4} {
		for _, b := range r.Detailed.AccountBlocks {
			if b.Address == unfusedProd.Address &&
				b.ToAddress == types.PillarContract &&
				b.Difficulty > 0 &&
				len(b.Data) >= 4 &&
				bytes.Equal(b.Data[:4], pillar_contract.SelectorSetMaxProtocolVersion[:]) {
				attestSendCount++
			}
		}
	}
	if attestSendCount != 1 {
		t.Fatalf("expected EXACTLY 1 PoW SetMaxProtocolVersion send across slots 2..4 (no duplicate send!), got %d", attestSendCount)
	}

	msFinal, relFinal := mp.GetFrontierMomentumStore()
	defer relFinal()
	kPV := pillar_contract.PillarProtocolVersionKey("UnfusedAlpha")
	rawPV, ok, err := msFinal.GetAccountStore(types.PillarContract).GetStorage(kPV[:])
	if err != nil || !ok {
		t.Fatalf("[0x08] UnfusedAlpha missing after Slot 4: ok=%v err=%v", ok, err)
	}
	var pv pillar_contract.PillarProtocolVersion
	if err := pillar_contract.ABI().UnpackVariable(&pv, "pillarProtocolVersion", rawPV); err != nil {
		t.Fatalf("UnpackVariable(pillarProtocolVersion): %v", err)
	}
	if pv.MaxVersion != params.EffectiveMaxProtocolVersion() {
		t.Fatalf("persisted MaxVersion = %d, want %d", pv.MaxVersion, params.EffectiveMaxProtocolVersion())
	}
}

// TestPQ06_PQPillarWorker_Native02AndRotated00FNDSA_ChainedAuthRegistryAutoReceive_AndV2Update
// verifies F-02 & F-10.3:
//  1. Post-Spork #10 & post-Spork #14 (H_sunset), a native 0x02 ML-DSA-44 Pillar
//     worker services MULTIPLE chained AuthRegistryContract (#14) ContractReceives
//     in one slot, authors AccountBlock v2 Update() sends (including PublicKey on
//     height 1 and omitting PublicKey on height 2+ once [0x09] is cached), and
//     seals Momentum v3 headers with BoundSigningDigest.
//  2. An in-place AuthRegistry-rotated 0x00 FN-DSA-512 Pillar producer authors
//     AccountBlock v2 Update() sends omitting PublicKey on height 1 (Path A) with
//     exact v4 WitnessPlasma (17 plasma/excess-byte above 96B + FN-DSA surcharge)
//     and seals Momentum v3 post-sunset.
func TestPQ06_PQPillarWorker_Native02AndRotated00FNDSA_ChainedAuthRegistryAutoReceive_AndV2Update(t *testing.T) {
	t.Parallel()

	const genesisTs = 1_700_000_000
	var sporkSeed, mlProdSeed, userSeed [32]byte
	sporkSeed[0], mlProdSeed[0], userSeed[0] = 0x81, 0x82, 0x83

	sporkCore, err := crypto.NewMLDSA44PQKeyPair(sporkSeed[:])
	if err != nil {
		t.Fatal(err)
	}
	sporkPQ, err := wallet.NewPQKeyPair(sporkCore)
	if err != nil {
		t.Fatal(err)
	}
	mlProdCore, err := crypto.NewMLDSA44PQKeyPair(mlProdSeed[:])
	if err != nil {
		t.Fatal(err)
	}
	mlProdSigner, err := wallet.NewPQKeyPair(mlProdCore)
	if err != nil {
		t.Fatal(err)
	}
	userKP, err := crypto.NewMLDSA44PQKeyPair(userSeed[:])
	if err != nil {
		t.Fatal(err)
	}
	userAddr, _ := types.DerivePQAddressFromWire(userKP.PublicKeyWire())

	// In-place rotated 0x00 FN-DSA-512 Pillar producer:
	legacy00 := testKeyPair(t, 0x84)
	fnKeygenSeed := crypto.DeriveFNDSA512KeygenSeed([32]byte{0: 0x85})
	fnCore, err := crypto.NewFNDSA512PQKeyPair(fnKeygenSeed)
	if err != nil {
		t.Fatal(err)
	}
	fnProdSigner, err := wallet.NewPQKeyPairForAddress(legacy00.Address, fnCore)
	if err != nil {
		t.Fatal(err)
	}

	baseParams := pqPillarParams(t, sporkPQ.Address)
	params, err := baseParams.With(func(c *common.ProtocolParamsConfig) {
		c.UpdateMinMomentumHeightDiff = 1
	})
	if err != nil {
		t.Fatal(err)
	}
	cfg := params.Config()

	mp, ap, sup, mvm := pq06NewTestStack(t, params, genesisTs, func(p *storage.Patch) {
		pqFundAndFusePatch(t, p, mlProdSigner.Address, fnProdSigner.Address, userAddr)
		pq06SeedActivePillarPatch(t, p, "NativePQ", mlProdSigner.Address, mlProdSigner.Address, cfg.PillarRegisterZnnAmount, genesisTs)
		pq06SeedActivePillarPatch(t, p, "RotatedFN", fnProdSigner.Address, fnProdSigner.Address, cfg.PillarRegisterZnnAmount, genesisTs)

		// Stage active FN-DSA-512 AuthRecord on legacy00.Address (Path A).
		encRec, rErr := chain.EncodeAuthRecord(chain.AuthRecord{
			ActiveAlgId:      crypto.AlgFNDSA512,
			ActivePublicKey:  fnCore.PublicKeyWire()[1:],
			ActivePubKeyHash: crypto.SHA3256(fnCore.PublicKeyWire()),
			RotationNonce:    1,
		})
		if rErr != nil {
			t.Fatal(rErr)
		}
		kAuth := chain.NomAuthRecordLogicalKey(legacy00.Address)
		p.Put(kAuth[:], encRec)

		// Activate Phase-0 + Sporks #9, #10, and #14 (LegacyCryptoSunset) at H=2!
		pqPutSporkPatch(t, p, types.Hash(cfg.AcceleratorSporkID), "accel", 2)
		pqPutSporkPatch(t, p, types.Hash(cfg.DynamicPlasmaSporkID), "dp", 2)
		pqPutSporkPatch(t, p, types.Hash(cfg.EpochRewardTermsSporkID), "ert", 2)
		pqPutSporkPatch(t, p, types.Hash(cfg.StateRootSporkID), "sr", 2)
		pqPutSporkPatch(t, p, types.Hash(cfg.PQAccountsSporkID), "pq", 2)
		pqPutSporkPatch(t, p, types.Hash(cfg.LegacyCryptoSunsetSporkID), "sunset", 2)

		// Advance Pillar/Stake/Sentinel/Liquidity LastEpoch to 10 so ONLY AcceleratorContract
		// is due for Update() when we cross epoch boundaries (fast, focused Update() test!).
		rawLE, _ := abi_common.CommonABI().PackVariable("lastEpochUpdate", int64(10))
		leKey := [1]byte{abi_common.PrefixLastEpochUpdate}
		for _, c := range []types.Address{types.PillarContract, types.StakeContract, types.SentinelContract, types.LiquidityContract} {
			putContractStorage(p, c, leKey[:], rawLE)
		}
	})

	clk := common.NewMockClock(time.Unix(genesisTs+10, 0).UTC())
	mlWorker, err := NewPillarWorker(WorkerConfig{
		MomentumPool:   mp,
		AccountPool:    ap,
		MomentumVM:     mvm,
		Supervisor:     sup,
		ProducerSigner: mlProdSigner,
		Params:         params,
		Clock:          clk,
	})
	if err != nil {
		t.Fatalf("NewPillarWorker(mlProdSigner): %v", err)
	}
	fnWorker, err := NewPillarWorker(WorkerConfig{
		MomentumPool:   mp,
		AccountPool:    ap,
		MomentumVM:     mvm,
		Supervisor:     sup,
		ProducerSigner: fnProdSigner,
		Params:         params,
		Clock:          clk,
	})
	if err != nil {
		t.Fatalf("NewPillarWorker(fnProdSigner): %v", err)
	}

	// H=2 (post-Spork #9, #10, #14!): mlWorker produces initial Momentum v3!
	s2 := time.Unix(genesisTs+10, 0).UTC()
	clk.Set(s2)
	r2, err := mlWorker.ProduceSlot(context.Background(), SlotEvent{
		Producer:  mlProdSigner.Address,
		StartTime: s2,
		EndTime:   s2.Add(10 * time.Second),
	})
	if err != nil || r2.Detailed == nil || r2.Detailed.Momentum.Version != 3 {
		t.Fatalf("H=2 PQ mlWorker ProduceSlot: res=%+v err=%v", r2, err)
	}

	// Pool 2 chained AuthRegistry.RecordExposedEd25519Key sends from userAddr into H=3!
	{
		ms2, rel2 := mp.GetFrontierMomentumStore()
		ma2, _ := ms2.Identifier()
		vctx3 := verifier.NewStoreContext(ms2, mp, ap, params).WithInclusionHeight(3)
		var prevH types.Hash
		for idx, seedB := range []byte{0x91, 0x92} {
			edK := testKeyPair(t, seedB)
			d, _ := auth_registry.ABI().PackMethod("RecordExposedEd25519Key", edK.Public)
			blk := &nom.AccountBlock{
				Version:              2,
				ChainIdentifier:      params.ChainIdentifier(),
				BlockType:            nom.BlockTypeUserSend,
				PreviousHash:         prevH,
				Height:               uint64(idx + 1),
				MomentumAcknowledged: ma2,
				Address:              userAddr,
				ToAddress:            types.AuthRegistryContract,
				Data:                 d,
				FusedPlasma:          150_000,
			}
			pqSignV2(t, blk, userKP, idx == 0)
			txS, aErr := sup.ApplyBlock(vctx3, blk, supervisor.ApplyOptions{ContractReceiveRules: true, MomentumStore: ms2, InclusionHeight: 3})
			if aErr != nil {
				rel2()
				t.Fatalf("ApplyBlock(RecordExposedEd25519Key #%d): %v", idx, aErr)
			}
			if pErr := ap.AddAccountBlockTransaction(txS, true, pow.MinResourcePrice, pow.MinResourcePrice); pErr != nil {
				rel2()
				t.Fatal(pErr)
			}
			prevH = txS.Block.Hash
		}
		rel2()
	}

	// H=3 (advance into Epoch 1 + grace so AcceleratorContract.Update() AND SetMaxProtocolVersion(3) are due!):
	s3 := time.Unix(genesisTs+86_400+4_000, 0).UTC()
	clk.Set(s3)
	r3, err := mlWorker.ProduceSlot(context.Background(), SlotEvent{
		Producer:  mlProdSigner.Address,
		StartTime: s3,
		EndTime:   s3.Add(10 * time.Second),
	})
	if err != nil || r3.Detailed == nil {
		t.Fatalf("H=3 mlWorker ProduceSlot: res=%+v err=%v", r3, err)
	}
	var mlFirstHeight1 *nom.AccountBlock
	for _, b := range r3.Detailed.AccountBlocks {
		if b.Address == mlProdSigner.Address && b.Height == 1 {
			mlFirstHeight1 = b
		}
	}
	if mlFirstHeight1 == nil || mlFirstHeight1.Version != 2 || !bytes.Equal(mlFirstHeight1.PublicKey, mlProdSigner.PublicKeyWire()) {
		t.Fatalf("expected mlProdSigner height-1 v2 block with PublicKeyWire(), got %+v", mlFirstHeight1)
	}

	// H=4 (still Epoch 1):
	// - AutoReceiver MUST service BOTH chained AuthRegistryContract (#14) receives + Accelerator/Pillar receives!
	s4 := s3.Add(10 * time.Second)
	clk.Set(s4)
	r4, err := mlWorker.ProduceSlot(context.Background(), SlotEvent{
		Producer:  mlProdSigner.Address,
		StartTime: s4,
		EndTime:   s4.Add(10 * time.Second),
	})
	if err != nil || r4.Detailed == nil {
		t.Fatalf("H=4 mlWorker ProduceSlot (AutoReceiver AuthRegistry x2): res=%+v err=%v", r4, err)
	}
	var authRecvCount int
	for _, b := range r4.Detailed.AccountBlocks {
		if b.Address == types.AuthRegistryContract && b.BlockType == nom.BlockTypeContractReceive {
			if b.Version != 2 || !bytes.Equal(b.Data, []byte{0, 0, 0, 0, 0, 0, 0, 1}) {
				t.Fatalf("unexpected AuthRegistry ContractReceive: ver=%d data=%x", b.Version, b.Data)
			}
			authRecvCount++
		}
	}
	if authRecvCount != 2 {
		t.Fatalf("expected AutoReceiver to include 2 chained AuthRegistryContract receives in H=4, got %d", authRecvCount)
	}

	// H=5 (advance into Epoch 2 + grace):
	// - mlProdSigner authors height-3+ AccountBlock v2 Update() OMITTING PublicKey (since [0x09] is cached!).
	s5 := time.Unix(genesisTs+2*86_400+4_000, 0).UTC()
	clk.Set(s5)
	r5, err := mlWorker.ProduceSlot(context.Background(), SlotEvent{
		Producer:  mlProdSigner.Address,
		StartTime: s5,
		EndTime:   s5.Add(10 * time.Second),
	})
	if err != nil || r5.Detailed == nil {
		t.Fatalf("H=5 mlWorker ProduceSlot (height 2+ omit PK): res=%+v err=%v", r5, err)
	}
	var mlOmittedPK bool
	for _, b := range r5.Detailed.AccountBlocks {
		if b.Address == mlProdSigner.Address && b.Height >= 2 {
			if b.Version != 2 || len(b.PublicKey) != 0 {
				t.Fatalf("expected mlProdSigner height-%d v2 block to omit PublicKey, got len=%d", b.Height, len(b.PublicKey))
			}
			mlOmittedPK = true
		}
	}
	if !mlOmittedPK {
		t.Fatalf("expected mlProdSigner height >= 2 block in H=5, got %+v", r5.Detailed.AccountBlocks)
	}

	// H=6 (flush H=5 receives, then advance into Epoch 3 + grace for fnWorker!):
	s6 := s5.Add(10 * time.Second)
	clk.Set(s6)
	if _, err := fnWorker.ProduceSlot(context.Background(), SlotEvent{
		Producer:  fnProdSigner.Address,
		StartTime: s6,
		EndTime:   s6.Add(10 * time.Second),
	}); err != nil {
		t.Fatalf("H=6 fnWorker ProduceSlot: %v", err)
	}

	// H=7 (Epoch 3 + grace): Rotated 0x00 FN-DSA-512 producer authors AccountBlock v2
	// OMITTING PublicKey EVEN ON HEIGHT 1 (Path A AuthRecord!) and seals Momentum v3 post-sunset!
	s7 := time.Unix(genesisTs+3*86_400+4_000, 0).UTC()
	clk.Set(s7)
	r7, err := fnWorker.ProduceSlot(context.Background(), SlotEvent{
		Producer:  fnProdSigner.Address,
		StartTime: s7,
		EndTime:   s7.Add(10 * time.Second),
	})
	if err != nil || r7.Detailed == nil {
		t.Fatalf("H=7 fnWorker ProduceSlot (Path A FN-DSA-512): res=%+v err=%v", r7, err)
	}
	if r7.Detailed.Momentum.Version != 3 ||
		!bytes.Equal(r7.Detailed.Momentum.PublicKey, fnProdSigner.PublicKeyWire()) ||
		r7.Detailed.Momentum.Signature[0] != crypto.AlgFNDSA512 {
		t.Fatalf("unexpected H=7 FN-DSA-512 Momentum v3 seal: ver=%d pkLen=%d sig0=0x%02x",
			r7.Detailed.Momentum.Version, len(r7.Detailed.Momentum.PublicKey), r7.Detailed.Momentum.Signature[0])
	}
	var fnUpdateSawOmittedPK bool
	for _, b := range r7.Detailed.AccountBlocks {
		if b.Address == fnProdSigner.Address {
			if b.Version != 2 || len(b.PublicKey) != 0 || b.Signature[0] != crypto.AlgFNDSA512 {
				t.Fatalf("expected rotated 0x00 FN-DSA-512 block to omit PublicKey on height %d, got pkLen=%d sig0=0x%02x",
					b.Height, len(b.PublicKey), b.Signature[0])
			}
			wantWitness := (uint64(len(b.Signature))-pow.WitnessBaselineFreeBytes)*pow.ABWitnessBytePlasma + pow.SigVerifyPlasmaFNDSA512
			if b.BasePlasma < pow.AccountBlockBasePlasma+wantWitness {
				t.Fatalf("FN-DSA-512 block BasePlasma = %d, want >= %d (witness=%d)",
					b.BasePlasma, pow.AccountBlockBasePlasma+wantWitness, wantWitness)
			}
			fnUpdateSawOmittedPK = true
		}
	}
	if !fnUpdateSawOmittedPK {
		t.Fatalf("expected fnProdSigner coinbase block in H=7, got %+v", r7.Detailed.AccountBlocks)
	}
}

// TestPQ06_SelectorSlot0PoKoSAntiStarvation_SkipsInvalidDecoyAndRescuesAt1xFloor
// verifies Gate ZP-Q17:
//   - 40 ordinary users bid 10x min price (5_000_000 fused for 500_000 base plasma each =
//     20,000,000 base plasma > 16,800,000 MaxUserPlasma).
//   - 1 attacker submits an INVALID 20x-priced RescueWithPoKoS decoy.
//   - 1 genuine rescue sponsor submits a VALID 1.0x-priced RescueWithPoKoS send
//     ( PLUS a 2nd valid 1.0x-priced RescueWithPoKoS send to verify AT MOST 1
//     Slot-0 rescue bypasses the 10x fee flood!).
func TestPQ06_SelectorSlot0PoKoSAntiStarvation_SkipsInvalidDecoyAndRescuesAt1xFloor(t *testing.T) {
	t.Parallel()

	sporkOwner := testKeyPair(t, 0xa1)
	params := pqPillarParams(t, sporkOwner.Address)
	incMask := uint64(pow.SporkBitDynamicPlasma | pow.SporkBitStateRoot | pow.SporkBitPQAccounts)
	vars := pow.DefaultPlasmaVariablesForSporkMask(params, incMask)
	budgets := ComputeBudgets(true, vars, params)

	mkRescueBlock := func(seedByte byte, basePlasma, fusedPlasma uint64, validTag byte) (*nom.AccountBlock, types.Address) {
		var seed [32]byte
		seed[0] = seedByte
		kp, err := crypto.NewMLDSA44PQKeyPair(seed[:])
		if err != nil {
			t.Fatal(err)
		}
		addr, _ := types.DerivePQAddressFromWire(kp.PublicKeyWire())
		pw := make([]byte, 4096)
		pw[0] = crypto.AlgProofWHIRSha3V1
		pw[1] = validTag
		d := make([]byte, 68)
		copy(d[:4], auth_registry.SelectorRescueWithPoKoS[:])
		b := &nom.AccountBlock{
			Version:         2,
			ChainIdentifier: params.ChainIdentifier(),
			BlockType:       nom.BlockTypeUserSend,
			Height:          1,
			Address:         addr,
			ToAddress:       types.AuthRegistryContract,
			Data:            d,
			ProofWitness:    pw,
			FusedPlasma:     fusedPlasma,
		}
		pqSignV2(t, b, kp, true)
		_ = basePlasma
		return b, addr
	}

	const rescueBase = 2_550_000
	decoyBlk, decoyAddr := mkRescueBlock(0xb1, rescueBase, rescueBase*20, 0xee)      // 20x unit price, INVALID proof!
	genuine1Blk, genuine1Addr := mkRescueBlock(0xb2, rescueBase, rescueBase*1, 0x01) // 1.0x unit price, VALID proof!
	genuine2Blk, genuine2Addr := mkRescueBlock(0xb3, rescueBase, rescueBase*1, 0x02) // 1.0x unit price, VALID proof (pushed after Slot 0 -> loses to 10x flood!)

	baseByHash := map[types.Hash]uint64{
		decoyBlk.Hash:    rescueBase,
		genuine1Blk.Hash: rescueBase,
		genuine2Blk.Hash: rescueBase,
	}

	var userQueues []CandidateQueue
	userQueues = append(userQueues,
		CandidateQueue{Address: decoyAddr, Blocks: []*nom.AccountBlock{decoyBlk}},
		CandidateQueue{Address: genuine1Addr, Blocks: []*nom.AccountBlock{genuine1Blk}},
		CandidateQueue{Address: genuine2Addr, Blocks: []*nom.AccountBlock{genuine2Blk}},
	)

	// 40 ordinary users each consuming 500,000 base plasma at 10x unit price (5,000,000 fused):
	// 40 * 500,000 = 20,000,000 > 16,800,000 MaxUserPlasma!
	const floodBase = 500_000
	for i := 0; i < 40; i++ {
		var seed [32]byte
		seed[0] = 0xc0 + byte(i)
		kp, _ := crypto.NewMLDSA44PQKeyPair(seed[:])
		addr, _ := types.DerivePQAddressFromWire(kp.PublicKeyWire())
		fb := &nom.AccountBlock{
			Version:         2,
			ChainIdentifier: params.ChainIdentifier(),
			BlockType:       nom.BlockTypeUserSend,
			Height:          1,
			Address:         addr,
			ToAddress:       sporkOwner.Address,
			FusedPlasma:     floodBase * 10, // 10x unit price!
		}
		pqSignV2(t, fb, kp, true)
		baseByHash[fb.Hash] = floodBase
		userQueues = append(userQueues, CandidateQueue{Address: addr, Blocks: []*nom.AccountBlock{fb}})
	}

	winnerBlk, winnerAddr := genuine1Blk, genuine1Addr
	loserBlk, loserAddr := genuine2Blk, genuine2Addr
	if bytes.Compare(genuine2Blk.Hash[:], genuine1Blk.Hash[:]) > 0 {
		winnerBlk, winnerAddr = genuine2Blk, genuine2Addr
		loserBlk, loserAddr = genuine1Blk, genuine1Addr
	}

	sel := SelectCandidates(context.Background(), SelectionRequest{
		Budgets:     budgets,
		IsDP:        true,
		FusionPrice: pow.MinResourcePrice,
		WorkPrice:   pow.MinResourcePrice,
		UserQueues:  userQueues,
		ResolveBasePlasma: func(b *nom.AccountBlock) (uint64, error) {
			return baseByHash[b.Hash], nil
		},
		ValidateBlock: func(b *nom.AccountBlock) error {
			if b.Hash == decoyBlk.Hash {
				return errors.New("invalid R_PoKoS proof")
			}
			return nil
		},
	})
	if len(sel.Selected) == 0 {
		t.Fatal("expected non-empty selection")
	}
	// Slot 0 MUST be won by winnerBlk (the higher-hash 1.0x valid PoKoS rescue), NOT the 10x flood and NOT the invalid 20x decoy!
	if sel.Selected[0].Hash != winnerBlk.Hash {
		t.Fatalf("Slot 0 winner = %s (addr=%s), want %s (addr=%s)",
			sel.Selected[0].Hash, sel.Selected[0].Address, winnerBlk.Hash, winnerAddr)
	}
	if sel.SkippedAddresses[decoyAddr] != SkipValidation {
		t.Fatalf("decoyAddr skip reason = %q, want %q", sel.SkippedAddresses[decoyAddr], SkipValidation)
	}
	// And loserBlk (the 2nd 1.0x rescue) MUST have been drained into ordinary pq after Slot 0 was granted,
	// losing to the 10x-priced flood once MaxUserPlasma filled up!
	for _, b := range sel.Selected {
		if b.Hash == loserBlk.Hash {
			t.Fatal("at most 1 RescueWithPoKoS send may bypass the fee auction per momentum (Slot-0 cap!)")
		}
	}
	if sel.SkippedAddresses[loserAddr] != SkipUserPlasma {
		t.Fatalf("loserAddr skip reason = %q, want %q", sel.SkippedAddresses[loserAddr], SkipUserPlasma)
	}
}

func TestPQ08_SetCoinbaseSignerAndSetProducerSignerGuardsLockingAndCoinbaseTxSwap(t *testing.T) {
	t.Parallel()

	const genesisTs = 1_700_000_000
	sporkOwner := testKeyPair(t, 0xd1)
	legacyProd := testKeyPair(t, 0xd2)
	otherProd := testKeyPair(t, 0xd3)
	zeroizedKP := testKeyPair(t, 0xd4)
	zeroizedKP.Zeroize()

	var mlSeed [32]byte
	mlSeed[0] = 0xd5
	mlCore, err := crypto.NewMLDSA44PQKeyPair(mlSeed[:])
	if err != nil {
		t.Fatal(err)
	}
	boundML, err := wallet.NewPQKeyPairForAddress(legacyProd.Address, mlCore)
	if err != nil {
		t.Fatal(err)
	}
	wrongAddrML, err := wallet.NewPQKeyPairForAddress(otherProd.Address, mlCore)
	if err != nil {
		t.Fatal(err)
	}

	params, err := pqPillarParams(t, sporkOwner.Address).With(func(c *common.ProtocolParamsConfig) {
		c.UpdateMinMomentumHeightDiff = 1
	})
	if err != nil {
		t.Fatal(err)
	}
	cfg := params.Config()

	mp, ap, sup, mvm := pq06NewTestStack(t, params, uint64(genesisTs), func(p *storage.Patch) {
		pqFundAndFusePatch(t, p, legacyProd.Address)
		pq06SeedActivePillarPatch(t, p, "HotSwapPillar", legacyProd.Address, legacyProd.Address, cfg.PillarRegisterZnnAmount, genesisTs)

		// Stage PendingEffectiveHeight = 3 ML-DSA-44 rotation on legacyProd.Address so
		// H=2 is classical Ed25519 while H=3 requires ML-DSA-44 for BOTH Momentum seal AND coinbase txs!
		encRec, rErr := chain.EncodeAuthRecord(chain.AuthRecord{
			PendingAlgId:           crypto.AlgMLDSA44,
			PendingPublicKey:       mlCore.PublicKeyWire()[1:],
			PendingEffectiveHeight: 3,
			RotationNonce:          1,
		})
		if rErr != nil {
			t.Fatal(rErr)
		}
		kAuth := chain.NomAuthRecordLogicalKey(legacyProd.Address)
		p.Put(kAuth[:], encRec)

		pqPutSporkPatch(t, p, types.Hash(cfg.AcceleratorSporkID), "accel", 2)
		pqPutSporkPatch(t, p, types.Hash(cfg.DynamicPlasmaSporkID), "dp", 2)
		pqPutSporkPatch(t, p, types.Hash(cfg.EpochRewardTermsSporkID), "ert", 2)
		pqPutSporkPatch(t, p, types.Hash(cfg.StateRootSporkID), "sr", 2)
		pqPutSporkPatch(t, p, types.Hash(cfg.PQAccountsSporkID), "pq", 2)
	})

	readyEntered := make(chan struct{})
	readyRelease := make(chan struct{})
	var readyCalls int

	clk := common.NewMockClock(time.Unix(genesisTs+10, 0).UTC())
	worker, err := NewPillarWorker(WorkerConfig{
		MomentumPool: mp,
		AccountPool:  ap,
		MomentumVM:   mvm,
		Supervisor:   sup,
		ProducerKey:  legacyProd,
		Params:       params,
		Clock:        clk,
		ReadyToProduce: func() bool {
			readyCalls++
			if readyCalls == 2 { // 2nd call in ProduceSlot runs WHILE holding w.working!
				close(readyEntered)
				<-readyRelease
			}
			return true
		},
	})
	if err != nil {
		t.Fatalf("NewPillarWorker: %v", err)
	}
	defer worker.Stop()

	// 1. Nil receiver, nil signer, zeroized signer, and mismatched address MUST all fail closed!
	var nilWorker *PillarWorker
	if err := nilWorker.SetProducerSigner(boundML); !errors.Is(err, ErrNilProducerKey) {
		t.Fatalf("nilWorker.SetProducerSigner = %v, want ErrNilProducerKey", err)
	}
	var nilUpdater *ContractUpdater
	if err := nilUpdater.SetCoinbaseSigner(boundML); err != nil {
		t.Fatalf("nilUpdater.SetCoinbaseSigner = %v, want nil", err)
	}
	for _, bad := range []wallet.BlockSigner{nil, zeroizedKP, otherProd, wrongAddrML} {
		if err := worker.SetProducerSigner(bad); err == nil {
			t.Fatalf("SetProducerSigner(%v) unexpectedly succeeded", bad)
		}
		if err := worker.updater.SetCoinbaseSigner(bad); err == nil {
			t.Fatalf("SetCoinbaseSigner(%v) unexpectedly succeeded", bad)
		}
	}

	// 2. H=2 produces with classical Ed25519 while simultaneously proving SetProducerSigner
	//    serializes on w.working (cannot swap mid-slot while ProduceSlot holds w.working!).
	s2 := time.Unix(genesisTs+10, 0).UTC()
	clk.Set(s2)
	slot2ErrCh := make(chan error, 1)
	go func() {
		_, sErr := worker.ProduceSlot(context.Background(), SlotEvent{
			Producer:  legacyProd.Address,
			StartTime: s2,
			EndTime:   s2.Add(10 * time.Second),
		})
		slot2ErrCh <- sErr
	}()
	<-readyEntered

	swapDone := make(chan error, 1)
	go func() {
		swapDone <- worker.SetProducerSigner(boundML)
	}()
	select {
	case sErr := <-swapDone:
		close(readyRelease)
		t.Fatalf("SetProducerSigner returned (%v) while ProduceSlot held w.working!", sErr)
	case <-time.After(40 * time.Millisecond):
		// Expected: blocked on w.working!
	}

	close(readyRelease)
	if sErr := <-slot2ErrCh; sErr != nil {
		t.Fatalf("H=2 ProduceSlot: %v", sErr)
	}
	if sErr := <-swapDone; sErr != nil {
		t.Fatalf("SetProducerSigner(boundML) after slot 2: %v", sErr)
	}
	if worker.producerKey != nil || worker.updater.coinbase != nil {
		t.Fatal("swapping to PQKeyPair must clear legacy producerKey and updater.coinbase")
	}

	// 3. H=3 (advance into Epoch 1 + grace so ContractUpdater schedules coinbase Update()/SetMaxProtocolVersion):
	//    BOTH Momentum v3 seal AND ContractUpdater's coinbase AccountBlock v2 MUST be signed with boundML (0x01)!
	s3 := time.Unix(genesisTs+86_400+4_000, 0).UTC()
	clk.Set(s3)
	res3, err := worker.ProduceSlot(context.Background(), SlotEvent{
		Producer:  legacyProd.Address,
		StartTime: s3,
		EndTime:   s3.Add(10 * time.Second),
	})
	if err != nil || res3 == nil || res3.Detailed == nil {
		t.Fatalf("H=3 ProduceSlot after SetProducerSigner: res=%+v err=%v", res3, err)
	}
	if !bytes.Equal(res3.Detailed.Momentum.PublicKey, boundML.PublicKeyWire()) ||
		len(res3.Detailed.Momentum.Signature) != crypto.WireMLDSA44SigSize ||
		res3.Detailed.Momentum.Signature[0] != crypto.AlgMLDSA44 {
		t.Fatalf("H=3 Momentum not sealed with hot-swapped ML-DSA-44 key: pkLen=%d sigLen=%d",
			len(res3.Detailed.Momentum.PublicKey), len(res3.Detailed.Momentum.Signature))
	}
	sawMLCoinbaseTx := false
	for _, b := range res3.Detailed.AccountBlocks {
		if b.Address == legacyProd.Address {
			if b.Version != 2 || len(b.Signature) != crypto.WireMLDSA44SigSize || b.Signature[0] != crypto.AlgMLDSA44 {
				t.Fatalf("ContractUpdater did not use hot-swapped ML-DSA-44 signer on coinbase tx: ver=%d sigLen=%d",
					b.Version, len(b.Signature))
			}
			sawMLCoinbaseTx = true
		}
	}
	if !sawMLCoinbaseTx {
		t.Fatalf("expected ContractUpdater to emit ML-DSA-44-signed coinbase tx in H=3, got %+v", res3.Detailed.AccountBlocks)
	}

	// 4. Swapping back to a *wallet.KeyPair matching producerAddr restores producerKey & updater.coinbase.
	if err := worker.SetProducerSigner(legacyProd); err != nil {
		t.Fatalf("SetProducerSigner(legacyProd): %v", err)
	}
	if worker.producerKey != legacyProd || worker.updater.coinbase != legacyProd {
		t.Fatal("swapping back to *wallet.KeyPair must restore producerKey and updater.coinbase")
	}
}
