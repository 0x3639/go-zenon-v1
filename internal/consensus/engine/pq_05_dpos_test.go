package engine

import (
	"context"
	"crypto/ed25519"
	"errors"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/election"
	"github.com/0x3639/go-zenon-v1/internal/consensus/points"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

func TestPQ05_VerifyMomentumProducer_Rotated0x00_Native0x02_AndSunset(t *testing.T) {
	t.Parallel()

	const T0 uint64 = 1_700_000_000
	tk := election.Ticker{
		GenesisTs:     T0,
		TickDuration:  300,
		BlockTime:     10,
		NodeCount:     30,
		RandCount:     15,
		EpochDuration: 1200,
	}

	// Pillar A: legacy 0x00 producer that rotates in-place via AuthRegistry.
	var seedA [32]byte
	seedA[0] = 0x11
	privA := ed25519.NewKeyFromSeed(seedA[:])
	pubA := privA.Public().(ed25519.PublicKey)
	addrA := types.PubKeyToAddress(pubA)

	var mlSeedA [32]byte
	mlSeedA[0] = 0xa1
	pqKPA, err := crypto.NewMLDSA44PQKeyPair(mlSeedA[:])
	if err != nil {
		t.Fatal(err)
	}

	// Pillar B: native 0x02 ML-DSA-44 producer address.
	var mlSeedB [32]byte
	mlSeedB[0] = 0xb2
	pqKPB, err := crypto.NewMLDSA44PQKeyPair(mlSeedB[:])
	if err != nil {
		t.Fatal(err)
	}
	addrB, err := types.DerivePQAddressFromWire(pqKPB.PublicKeyWire())
	if err != nil {
		t.Fatal(err)
	}

	var hybEdSeed, hybMLSeed [32]byte
	hybEdSeed[0] = 0xc1
	hybMLSeed[0] = 0xc2
	hybKP, err := crypto.NewHybridEdMLDSA44KeyPair(hybEdSeed[:], hybMLSeed[:])
	if err != nil {
		t.Fatal(err)
	}

	params, err := common.AlphanetParams().With(func(c *common.ProtocolParamsConfig) {
		c.Phase1ASporksEnabled = true
	})
	if err != nil {
		t.Fatal(err)
	}

	nomKV := storage.NewMemEngine()
	defer nomKV.Close()
	vs, err := storage.NewVersionedStore(nomKV, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatal(err)
	}
	defer vs.Close()

	sporkIdx := chain.NewSporkIndexWithImplemented(chain.ImplementedSporksMap())
	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{
		NomStore:   vs,
		SporkIndex: sporkIdx,
	})
	if err != nil {
		t.Fatal(err)
	}
	defer mp.Close()

	// Build H=1 genesis with Pillar A (0x00) and Pillar B (0x02), plus:
	//   - StateRootSpork (#9) active at H=2
	//   - PQAccountsSpork (#10) active at H=3
	//   - LegacyCryptoSunsetSpork (#14) active at H=5
	//   - Pending AuthRecord on Pillar A (addrA -> pqKPA) effective at H=4!
	genPatch := storage.NewPatch()
	addPillarToPatch := func(name string, prodAddr types.Address, backerByte byte) {
		rec := chain.PillarInfoRecord{
			Name:                  name,
			BlockProducingAddress: prodAddr,
			RewardWithdrawAddress: prodAddr,
			StakeAddress:          prodAddr,
			Amount:                common.FromUint64(1_500_000_000_000),
			RegistrationTime:      int64(T0),
		}
		encP, pErr := rec.EncodeABI()
		if pErr != nil {
			t.Fatal(pErr)
		}
		nameHash := crypto.SHA3256([]byte(name))
		pKey := append([]byte{chain.PrefixMomentumAccountStore}, types.PillarContract[:]...)
		pKey = append(pKey, chain.PrefixAccountContractStorage, 0x01)
		pKey = append(pKey, nameHash[:]...)
		genPatch.Put(pKey, encP)

		var backer types.Address
		backer[19] = backerByte
		encD, dErr := chain.EncodeDelegationInfo(name)
		if dErr != nil {
			t.Fatal(dErr)
		}
		dKey := append([]byte{chain.PrefixMomentumAccountStore}, types.PillarContract[:]...)
		dKey = append(dKey, chain.PrefixAccountContractStorage, 0x04)
		dKey = append(dKey, backer[:]...)
		genPatch.Put(dKey, encD)

		zKey := append([]byte{chain.PrefixMomentumZnnBalance}, backer[:]...)
		b32 := common.FromUint64(500).ToBytes32()
		genPatch.Put(zKey, b32[:])
	}
	addPillarToPatch("pillar-0x00", addrA, 1)
	addPillarToPatch("pillar-0x02", addrB, 2)

	addSporkToPatch := func(id types.Hash, name string, enfH uint64) {
		sr := chain.SporkRecord{
			ID:                id,
			Name:              name,
			Description:       name,
			Activated:         true,
			EnforcementHeight: enfH,
		}
		enc, sErr := sr.EncodeABI()
		if sErr != nil {
			t.Fatal(sErr)
		}
		sKey := append([]byte{chain.PrefixMomentumAccountStore}, types.SporkContract[:]...)
		sKey = append(sKey, chain.PrefixAccountContractStorage, 0x01)
		sKey = append(sKey, id[:]...)
		genPatch.Put(sKey, enc)
	}
	cfg := params.Config()
	addSporkToPatch(types.Hash(cfg.StateRootSporkID), "sr", 2)
	addSporkToPatch(types.Hash(cfg.PQAccountsSporkID), "pq", 3)
	addSporkToPatch(types.Hash(cfg.LegacyCryptoSunsetSporkID), "sunset", 5)

	// Stage pending AuthRecord on addrA effective at H=4.
	mlRawA := pqKPA.PublicKeyWire()[1:]
	authRecA := chain.AuthRecord{
		PendingAlgId:           crypto.AlgMLDSA44,
		PendingEffectiveHeight: 4,
		RotationNonce:          1,
		PendingPublicKey:       mlRawA,
	}
	encAuthA, err := chain.EncodeAuthRecord(authRecA)
	if err != nil {
		t.Fatal(err)
	}
	aKey := chain.NomAuthRecordLogicalKey(addrA)
	genPatch.Put(aKey[:], encAuthA)

	genMom := &nom.Momentum{
		Version:         1,
		ChainIdentifier: params.ChainIdentifier(),
		Height:          1,
		TimestampUnix:   T0,
		PublicKey:       pubA,
	}
	genMom.Hash = genMom.ComputeHash()
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: genMom},
		Changes:  genPatch,
	}); err != nil {
		t.Fatal(err)
	}

	consDB := storage.NewMemEngine()
	defer consDB.Close()
	elStore, _ := election.NewElectionStore(consDB, 32)
	ptStore, _ := points.NewPointStore(consDB, elStore, tk, mp.DelegationIndex(), mp, 32)
	dpos, err := NewLegacyDposV1(elStore, ptStore, tk, mp.DelegationIndex(), mp.DelegationIndex(), mp)
	if err != nil {
		t.Fatal(err)
	}
	dpos.SetParams(params)
	if err := dpos.Start(context.Background()); err != nil {
		t.Fatal(err)
	}
	defer func() { _ = dpos.Stop() }()

	ms, rel := mp.GetFrontierMomentumStore()
	defer rel()

	ed, _, err := ptStore.ResolveElection(ms, 0)
	if err != nil {
		t.Fatal(err)
	}
	var slotATs, slotBTs uint64
	for s := 1; s < tk.NodeCount; s++ {
		ts := tk.SlotStart(0, s)
		prod, ok := election.SlotProducerAt(ed, tk, 0, ts)
		if !ok {
			t.Fatalf("SlotProducerAt failed for ts=%d", ts)
		}
		if prod == addrA && slotATs == 0 {
			slotATs = ts
		}
		if prod == addrB && slotBTs == 0 {
			slotBTs = ts
		}
	}
	if slotATs == 0 || slotBTs == 0 {
		t.Fatalf("missing elected slots for addrA (%d) or addrB (%d)", slotATs, slotBTs)
	}

	// 1. At H=3 (PQAccounts active, BEFORE addrA's pending rotation promotes at H=4):
	//    - addrA still verifies with legacy 32B Ed25519 pubA (and rejects pqKPA!).
	//    - addrB (native 0x02) verifies with pqKPB wire key (and rejects pqKPA!).
	if err := dpos.VerifyMomentumProducer(ms, &nom.Momentum{
		Version:       3,
		Height:        3,
		TimestampUnix: slotATs,
		PublicKey:     pubA,
	}); err != nil {
		t.Fatalf("H=3 pre-promotion 0x00 producer rejected: %v", err)
	}
	if err := dpos.VerifyMomentumProducer(ms, &nom.Momentum{
		Version:       3,
		Height:        3,
		TimestampUnix: slotATs,
		PublicKey:     pqKPA.PublicKeyWire(),
	}); !errors.Is(err, ErrMProducerInvalid) {
		t.Fatalf("H=3 pre-promotion premature PQ key err = %v, want ErrMProducerInvalid", err)
	}
	if err := dpos.VerifyMomentumProducer(ms, &nom.Momentum{
		Version:       3,
		Height:        3,
		TimestampUnix: slotBTs,
		PublicKey:     pqKPB.PublicKeyWire(),
	}); err != nil {
		t.Fatalf("H=3 native 0x02 PQ producer rejected: %v", err)
	}
	if err := dpos.VerifyMomentumProducer(ms, &nom.Momentum{
		Version:       3,
		Height:        3,
		TimestampUnix: slotBTs,
		PublicKey:     pqKPA.PublicKeyWire(),
	}); !errors.Is(err, ErrMProducerInvalid) {
		t.Fatalf("H=3 wrong 0x02 PQ producer err = %v, want ErrMProducerInvalid", err)
	}

	// 2. At H=4 (addrA's pending ML-DSA-44 rotation is now EFFECTIVE via EffectiveAuthRecordAt(4)!):
	//    - addrA MUST sign with pqKPA; old 32B Ed25519 pubA is REJECTED!
	if err := dpos.VerifyMomentumProducer(ms, &nom.Momentum{
		Version:       3,
		Height:        4,
		TimestampUnix: slotATs,
		PublicKey:     pqKPA.PublicKeyWire(),
	}); err != nil {
		t.Fatalf("H=4 promoted 0x00->ML-DSA-44 producer rejected: %v", err)
	}
	if err := dpos.VerifyMomentumProducer(ms, &nom.Momentum{
		Version:       3,
		Height:        4,
		TimestampUnix: slotATs,
		PublicKey:     pubA,
	}); !errors.Is(err, ErrMProducerInvalid) {
		t.Fatalf("H=4 old Ed25519 key on rotated 0x00 Pillar err = %v, want ErrMProducerInvalid", err)
	}

	// 3. At H=5 (H_inc == H_sunset!):
	//    - Pure PQ {0x01, 0x02, 0x03} Pillars (addrA rotated to 0x01, addrB native 0x01) SUCCEED.
	//    - Any legacy 32B Ed25519, 33B [0x00||32B], or 0x81 Hybrid producer key is REJECTED with ErrMProducerInvalid!
	if err := dpos.VerifyMomentumProducer(ms, &nom.Momentum{
		Version:       3,
		Height:        5,
		TimestampUnix: slotATs,
		PublicKey:     pqKPA.PublicKeyWire(),
	}); err != nil {
		t.Fatalf("H=5 post-sunset pure-PQ rotated Pillar rejected: %v", err)
	}
	if err := dpos.VerifyMomentumProducer(ms, &nom.Momentum{
		Version:       3,
		Height:        5,
		TimestampUnix: slotBTs,
		PublicKey:     pqKPB.PublicKeyWire(),
	}); err != nil {
		t.Fatalf("H=5 post-sunset pure-PQ 0x02 Pillar rejected: %v", err)
	}
	taggedEdA := append([]byte{crypto.AlgEd25519}, pubA...)
	for _, badPub := range [][]byte{pubA, taggedEdA, hybKP.PublicKeyWire()} {
		if err := dpos.VerifyMomentumProducer(ms, &nom.Momentum{
			Version:       3,
			Height:        5,
			TimestampUnix: slotATs,
			PublicKey:     badPub,
		}); !errors.Is(err, ErrMProducerInvalid) {
			t.Fatalf("H=5 post-sunset non-pure-PQ producer len=%d err = %v, want ErrMProducerInvalid", len(badPub), err)
		}
	}
	// [0x00 || 32B] Ed25519 wire key on a 0x02 producer MUST also be rejected pre-sunset (H=3).
	if err := dpos.VerifyMomentumProducer(ms, &nom.Momentum{
		Version:       3,
		Height:        3,
		TimestampUnix: slotBTs,
		PublicKey:     taggedEdA,
	}); !errors.Is(err, ErrMProducerInvalid) {
		t.Fatalf("H=3 [0x00||32B] on 0x02 producer err = %v, want ErrMProducerInvalid", err)
	}
}

func TestPQ05_VerifyMomentumProducer_UnrotatedSunsetAndCached0x02Mismatch(t *testing.T) {
	t.Parallel()

	const T0 uint64 = 1_700_000_000
	tk := election.Ticker{
		GenesisTs:     T0,
		TickDuration:  300,
		BlockTime:     10,
		NodeCount:     30,
		RandCount:     15,
		EpochDuration: 1200,
	}

	// Pillar C: UNROTATED 0x00 producer (zero AuthRecord!) -> accepted at H=3, rejected at H=4 (H_sunset)!
	var seedC [32]byte
	seedC[0] = 0x33
	privC := ed25519.NewKeyFromSeed(seedC[:])
	pubC := privC.Public().(ed25519.PublicKey)
	addrC := types.PubKeyToAddress(pubC)

	// Pillar D: 0x02 producer with [0x09] cached public key -> rejects wrong cached key!
	var mlSeedD1, mlSeedD2 [32]byte
	mlSeedD1[0] = 0xd1
	mlSeedD2[0] = 0xd2
	pqKPD1, err := crypto.NewMLDSA44PQKeyPair(mlSeedD1[:])
	if err != nil {
		t.Fatal(err)
	}
	pqKPD2, err := crypto.NewMLDSA44PQKeyPair(mlSeedD2[:])
	if err != nil {
		t.Fatal(err)
	}
	addrD, err := types.DerivePQAddressFromWire(pqKPD1.PublicKeyWire())
	if err != nil {
		t.Fatal(err)
	}

	params, err := common.AlphanetParams().With(func(c *common.ProtocolParamsConfig) {
		c.Phase1ASporksEnabled = true
	})
	if err != nil {
		t.Fatal(err)
	}

	nomKV := storage.NewMemEngine()
	defer nomKV.Close()
	vs, err := storage.NewVersionedStore(nomKV, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatal(err)
	}
	defer vs.Close()

	sporkIdx := chain.NewSporkIndexWithImplemented(chain.ImplementedSporksMap())
	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{
		NomStore:   vs,
		SporkIndex: sporkIdx,
	})
	if err != nil {
		t.Fatal(err)
	}
	defer mp.Close()

	genPatch := storage.NewPatch()
	addPillar := func(name string, prodAddr types.Address, backerByte byte) {
		rec := chain.PillarInfoRecord{
			Name:                  name,
			BlockProducingAddress: prodAddr,
			RewardWithdrawAddress: prodAddr,
			StakeAddress:          prodAddr,
			Amount:                common.FromUint64(1_500_000_000_000),
			RegistrationTime:      int64(T0),
		}
		encP, _ := rec.EncodeABI()
		nameHash := crypto.SHA3256([]byte(name))
		pKey := append([]byte{chain.PrefixMomentumAccountStore}, types.PillarContract[:]...)
		pKey = append(pKey, chain.PrefixAccountContractStorage, 0x01)
		pKey = append(pKey, nameHash[:]...)
		genPatch.Put(pKey, encP)

		var backer types.Address
		backer[19] = backerByte
		encD, _ := chain.EncodeDelegationInfo(name)
		dKey := append([]byte{chain.PrefixMomentumAccountStore}, types.PillarContract[:]...)
		dKey = append(dKey, chain.PrefixAccountContractStorage, 0x04)
		dKey = append(dKey, backer[:]...)
		genPatch.Put(dKey, encD)

		zKey := append([]byte{chain.PrefixMomentumZnnBalance}, backer[:]...)
		b32 := common.FromUint64(500).ToBytes32()
		genPatch.Put(zKey, b32[:])
	}
	addPillar("unrot-0x00", addrC, 3)
	addPillar("cached-0x02", addrD, 4)

	// Persist [0x09] cached public key on addrD.
	cachedKeyD := chain.NomCachedPubKeyLogicalKey(addrD)
	genPatch.Put(cachedKeyD[:], pqKPD1.PublicKeyWire())

	cfg := params.Config()
	for _, sp := range []struct {
		id   types.Hash
		name string
		enfH uint64
	}{
		{types.Hash(cfg.StateRootSporkID), "sr", 2},
		{types.Hash(cfg.PQAccountsSporkID), "pq", 3},
		{types.Hash(cfg.LegacyCryptoSunsetSporkID), "sunset", 4},
	} {
		sr := chain.SporkRecord{ID: sp.id, Name: sp.name, Description: sp.name, Activated: true, EnforcementHeight: sp.enfH}
		enc, _ := sr.EncodeABI()
		sKey := append([]byte{chain.PrefixMomentumAccountStore}, types.SporkContract[:]...)
		sKey = append(sKey, chain.PrefixAccountContractStorage, 0x01)
		sKey = append(sKey, sp.id[:]...)
		genPatch.Put(sKey, enc)
	}

	genMom := &nom.Momentum{
		Version:         1,
		ChainIdentifier: params.ChainIdentifier(),
		Height:          1,
		TimestampUnix:   T0,
		PublicKey:       pubC,
	}
	genMom.Hash = genMom.ComputeHash()
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: genMom},
		Changes:  genPatch,
	}); err != nil {
		t.Fatal(err)
	}

	consDB := storage.NewMemEngine()
	defer consDB.Close()
	elStore, _ := election.NewElectionStore(consDB, 32)
	ptStore, _ := points.NewPointStore(consDB, elStore, tk, mp.DelegationIndex(), mp, 32)
	dpos, err := NewLegacyDposV1(elStore, ptStore, tk, mp.DelegationIndex(), mp.DelegationIndex(), mp)
	if err != nil {
		t.Fatal(err)
	}
	dpos.SetParams(params)

	ms, rel := mp.GetFrontierMomentumStore()
	defer rel()
	ed, _, err := ptStore.ResolveElection(ms, 0)
	if err != nil {
		t.Fatal(err)
	}
	var slotCTs, slotDTs uint64
	for s := 1; s < tk.NodeCount; s++ {
		ts := tk.SlotStart(0, s)
		prod, ok := election.SlotProducerAt(ed, tk, 0, ts)
		if !ok {
			t.Fatal("SlotProducerAt failed")
		}
		if prod == addrC && slotCTs == 0 {
			slotCTs = ts
		}
		if prod == addrD && slotDTs == 0 {
			slotDTs = ts
		}
	}

	// Pre-sunset (H=3): unrotated 0x00 addrC succeeds; [0x09]-cached addrD succeeds with pqKPD1 and rejects pqKPD2!
	if err := dpos.VerifyMomentumProducer(ms, &nom.Momentum{Version: 3, Height: 3, TimestampUnix: slotCTs, PublicKey: pubC}); err != nil {
		t.Fatalf("H=3 unrotated 0x00 rejected: %v", err)
	}
	if err := dpos.VerifyMomentumProducer(ms, &nom.Momentum{Version: 3, Height: 3, TimestampUnix: slotDTs, PublicKey: pqKPD1.PublicKeyWire()}); err != nil {
		t.Fatalf("H=3 cached 0x02 pqKPD1 rejected: %v", err)
	}
	if err := dpos.VerifyMomentumProducer(ms, &nom.Momentum{Version: 3, Height: 3, TimestampUnix: slotDTs, PublicKey: pqKPD2.PublicKeyWire()}); !errors.Is(err, ErrMProducerInvalid) {
		t.Fatalf("H=3 cached 0x02 wrong key err = %v, want ErrMProducerInvalid", err)
	}

	// At sunset (H=4): unrotated 0x00 addrC (NO AuthRecord!) is REJECTED by the sunset check!
	if err := dpos.VerifyMomentumProducer(ms, &nom.Momentum{Version: 3, Height: 4, TimestampUnix: slotCTs, PublicKey: pubC}); !errors.Is(err, ErrMProducerInvalid) {
		t.Fatalf("H=4 post-sunset unrotated 0x00 err = %v, want ErrMProducerInvalid", err)
	}
	if err := dpos.VerifyMomentumProducer(ms, &nom.Momentum{Version: 3, Height: 4, TimestampUnix: slotCTs, PublicKey: append([]byte{crypto.AlgEd25519}, pubC...)}); !errors.Is(err, ErrMProducerInvalid) {
		t.Fatalf("H=4 post-sunset unrotated [0x00||32B] err = %v, want ErrMProducerInvalid", err)
	}

	// L-2: Custom ProtocolParams overriding LegacyCryptoSunsetSporkID to an inactive ID
	// MUST be honored by dpos.SetParams (allowing unrotated 0x00 addrC at H=4 under customSunsetParams)!
	customSunsetParams, err := params.With(func(c *common.ProtocolParamsConfig) {
		c.LegacyCryptoSunsetSporkID = [32]byte{31: 0xfe}
		c.Phase1ASporks[2].ID = [32]byte{31: 0xfe}
	})
	if err != nil {
		t.Fatal(err)
	}
	dpos.SetParams(customSunsetParams)
	if err := dpos.VerifyMomentumProducer(ms, &nom.Momentum{Version: 3, Height: 4, TimestampUnix: slotCTs, PublicKey: pubC}); err != nil {
		t.Fatalf("L-2 SetParams custom sunset spork ID ignored: %v", err)
	}
}
