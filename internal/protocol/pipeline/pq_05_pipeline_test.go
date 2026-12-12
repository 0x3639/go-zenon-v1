package pipeline_test

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"slices"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/protocol/pipeline"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/storage/smt"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/auth_registry"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/spork"
	"github.com/0x3639/go-zenon-v1/internal/vm/supervisor"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
)

func newPQPipelineNode(t *testing.T, pqAddrs []types.Address, legacyKeys []testKey) *testNode {
	t.Helper()

	prod := makeKey(10)
	sporkK := makeKey(11)
	baseParams := common.AlphanetParams().WithGenesis(int64(testGenesisTs), sporkK.addr)
	params, err := baseParams.With(func(c *common.ProtocolParamsConfig) {
		c.Phase1ASporksEnabled = true
	})
	if err != nil {
		t.Fatal(err)
	}

	nomEng := storage.NewMemEngine()
	cacheEng := storage.NewMemEngine()
	hot := storage.NewHotStateCache(4 << 20)
	opts := storage.DefaultVersionedOptions()
	opts.HotCache = hot
	nomStore, err := storage.NewVersionedStore(nomEng, opts)
	if err != nil {
		t.Fatal(err)
	}
	cc, err := cache.NewChainCache(cacheEng)
	if err != nil {
		t.Fatal(err)
	}
	ap := chain.NewAccountPool(nomStore)
	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{
		NomStore:    nomStore,
		ChainCache:  cc,
		AccountPool: ap,
		Params:      params,
	})
	if err != nil {
		t.Fatal(err)
	}

	reg := supervisor.NewFullRegistry(params)
	sup := supervisor.NewSupervisor(supervisor.SupervisorConfig{
		Registry:   reg,
		Params:     params,
		ChainCache: cc,
	})
	mvm := supervisor.NewMomentumVM(sup)

	genPatch := storage.NewPatch()
	plasmaPref := chain.AccountStorePrefix(types.PlasmaContract)
	fundOne := func(addr types.Address) {
		pref := chain.AccountStorePrefix(addr)
		balKey := make([]byte, len(pref)+1+types.ZTSSize)
		copy(balKey, pref[:])
		balKey[len(pref)] = chain.PrefixAccountBalance
		copy(balKey[len(pref)+1:], types.ZnnTokenStandard[:])
		bal32 := common.FromUint64(1_000_000_000_000).ToBytes32()
		genPatch.Put(balKey, bal32[:])

		zKey := chain.NomZnnBalanceKey(addr)
		genPatch.Put(zKey[:], bal32[:])

		fusedKey := make([]byte, len(plasmaPref)+2+types.AddressSize)
		copy(fusedKey, plasmaPref[:])
		fusedKey[len(plasmaPref)] = chain.PrefixAccountContractStorage
		fusedKey[len(plasmaPref)+1] = 0x02
		copy(fusedKey[len(plasmaPref)+2:], addr[:])
		genPatch.Put(fusedKey, bal32[:])
	}
	for _, k := range legacyKeys {
		fundOne(k.addr)
	}
	for _, a := range pqAddrs {
		fundOne(a)
	}

	cfg := params.Config()
	putSpork := func(id [32]byte, name string, enfH uint64) {
		raw, sErr := spork.ABI().PackVariable("sporkInfo", types.Hash(id), name, name, true, enfH)
		if sErr != nil {
			t.Fatal(sErr)
		}
		sporkPref := chain.AccountStorePrefix(types.SporkContract)
		k := make([]byte, len(sporkPref)+2+types.HashSize)
		copy(k, sporkPref[:])
		k[len(sporkPref)] = chain.PrefixAccountContractStorage
		k[len(sporkPref)+1] = 0x01
		copy(k[len(sporkPref)+2:], id[:])
		genPatch.Put(k, raw)
	}
	// Phase-0 DP at H=2, StateRoot (#9) at H=4, PQAccounts (#10) at H=6!
	putSpork(cfg.DynamicPlasmaSporkID, "dp", 2)
	putSpork(cfg.EmbeddedRefundSporkID, "refund", 2)
	putSpork(cfg.StateRootSporkID, "stateroot", 4)
	putSpork(cfg.PQAccountsSporkID, "pqaccounts", 6)

	genMom := &nom.Momentum{
		Version:         1,
		ChainIdentifier: params.ChainIdentifier(),
		Height:          1,
		TimestampUnix:   testGenesisTs,
		ChangesHash:     genPatch.PatchHash(),
		PublicKey:       append([]byte(nil), prod.pub...),
	}
	genMom.Hash = genMom.ComputeHash()
	genMom.Signature = ed25519.Sign(prod.priv, genMom.Hash[:])

	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: genMom},
		Changes:  genPatch,
	}); err != nil {
		t.Fatal(err)
	}

	clk := common.NewMockClock(time.Unix(int64(testGenesisTs)+10_000, 0).UTC())
	return &testNode{
		nomEng:   nomEng,
		nomStore: nomStore,
		hotCache: hot,
		cacheEng: cacheEng,
		cc:       cc,
		ap:       ap,
		mp:       mp,
		sup:      sup,
		mvm:      mvm,
		params:   params,
		clock:    clk,
		genesis:  genMom,
		producer: prod,
		sporkKey: sporkK,
	}
}

func TestPQ05_PipelineImportBatchEqualsImportSerialAcrossSpork9AndSpork10(t *testing.T) {
	t.Parallel()

	alice := makeKey(21)
	bob := makeKey(22)
	var aliceSeed [32]byte
	aliceSeed[0] = 0x42
	aliceSeed[31] = 21
	aliceEdPQ, err := crypto.NewEd25519PQKeyPair(aliceSeed[:])
	if err != nil {
		t.Fatal(err)
	}

	var mlSeed1, mlSeed2 [32]byte
	mlSeed1[0] = 0x51
	mlSeed2[0] = 0x52
	pqUserKP, err := crypto.NewMLDSA44PQKeyPair(mlSeed1[:])
	if err != nil {
		t.Fatal(err)
	}
	pqUserAddr, err := types.DerivePQAddressFromWire(pqUserKP.PublicKeyWire())
	if err != nil {
		t.Fatal(err)
	}
	aliceNewPQ, err := crypto.NewFNDSA512PQKeyPair(crypto.DeriveFNDSA512KeygenSeed(mlSeed2))
	if err != nil {
		t.Fatal(err)
	}

	legacyKeys := []testKey{alice, bob}
	pqAddrs := []types.Address{pqUserAddr}

	builder := newPQPipelineNode(t, pqAddrs, legacyKeys)
	defer builder.close()

	// Build a 10-momentum chain (H=2..11) crossing:
	// - H=2..3: Momentum v2 (classical v1 user transactions)
	// - H=4..5: Spork #9 -> Momentum v3 + smt-v1 StateRoot
	// - H=6..11: Spork #10 -> Step-0 [0x03] seeding, 0x02 ML-DSA-44 Path C + Path B [0x09] cached spends,
	//   AuthRegistry.RotateKey -> FN-DSA-512 promotion at H_confirm+1, and Momentum v3 PQ producer seal!
	var rotSendHash types.Hash
	var prodPQ *crypto.PQKeyPair
	{
		var pSeed [32]byte
		pSeed[0] = 0x99
		prodPQ, err = crypto.NewMLDSA44PQKeyPair(pSeed[:])
		if err != nil {
			t.Fatal(err)
		}
	}

	chainBatch := make([]*nom.DetailedMomentum, 0, 10)
	for step := 0; step < 10; step++ {
		ms, rel := builder.mp.GetFrontierMomentumStore()
		prevM, fErr := ms.FrontierHeader()
		if fErr != nil || prevM == nil {
			rel()
			t.Fatalf("FrontierHeader: %v", fErr)
		}
		nextH := prevM.Height + 1
		ts := prevM.TimestampUnix + 10
		incMask, _ := ms.SporkMaskAtHeight(nextH, builder.params)
		isSR := (incMask & uint64(pow.SporkBitStateRoot)) != 0
		isPQ := (incMask & uint64(pow.SporkBitPQAccounts)) != 0
		prevHH := prevM.Identifier()
		vctx := verifier.NewStoreContext(ms, builder.mp, nil, builder.params).WithInclusionHeight(nextH)

		var blocks []*nom.AccountBlock
		switch nextH {
		case 2, 3, 4, 5:
			// Classical v1 user send from bob -> alice.
			bobPrev, _ := ms.GetAccountStore(bob.addr).Identifier()
			blk := &nom.AccountBlock{
				Version:              1,
				ChainIdentifier:      builder.params.ChainIdentifier(),
				BlockType:            nom.BlockTypeUserSend,
				PreviousHash:         bobPrev.Hash,
				Height:               bobPrev.Height + 1,
				MomentumAcknowledged: prevHH,
				Address:              bob.addr,
				ToAddress:            alice.addr,
				Amount:               common.FromUint64(100),
				TokenStandard:        types.ZnnTokenStandard,
				FusedPlasma:          21_000,
			}
			signUserBlock(t, bob, blk)
			tx, aErr := builder.sup.ApplyBlock(vctx, blk, supervisor.ApplyOptions{
				StrictPoW:            false,
				ContractReceiveRules: true,
				InclusionHeight:      nextH,
			})
			if aErr != nil {
				rel()
				t.Fatalf("H=%d bob v1 send: %v", nextH, aErr)
			}
			blocks = append(blocks, tx.Block)

		case 6:
			// H_spork10! Step-0 [0x03] seeding + 0x02 ML-DSA-44 first reveal (Path C)!
			pqBlk1 := &nom.AccountBlock{
				Version:              2,
				ChainIdentifier:      builder.params.ChainIdentifier(),
				BlockType:            nom.BlockTypeUserSend,
				Height:               1,
				MomentumAcknowledged: prevHH,
				Address:              pqUserAddr,
				ToAddress:            bob.addr,
				Amount:               common.FromUint64(250),
				TokenStandard:        types.ZnnTokenStandard,
				FusedPlasma:          210_000,
				PublicKey:            pqUserKP.PublicKeyWire(),
			}
			pqBlk1.Hash = pqBlk1.ComputeHash()
			pqSig1, _ := pqUserKP.SignBoundDeterministic(crypto.DomainAccountBlockV2, pqBlk1.Hash[:])
			pqBlk1.Signature = pqSig1
			tx1, aErr := builder.sup.ApplyBlock(vctx, pqBlk1, supervisor.ApplyOptions{
				StrictPoW:            false,
				ContractReceiveRules: true,
				InclusionHeight:      nextH,
			})
			if aErr != nil {
				rel()
				t.Fatalf("H=6 pqBlk1: %v", aErr)
			}
			blocks = append(blocks, tx1.Block)

		case 7:
			// Acknowledges H=6 (SporkBitPQAccounts active in MA!):
			// Alice RotateKey UserSend + 0x02 Path B cached-PK repeat spend!
			genHash := auth_registry.ResolveGenesisHash(ms, builder.params)
			pop := auth_registry.AuthPopInput{
				ChainIdentifier:       builder.params.ChainIdentifier(),
				GenesisMomentumHash:   genHash,
				OpByte:                auth_registry.AuthPopOpRotateKey,
				TargetAddress:         alice.addr,
				SenderAddress:         alice.addr,
				SenderHeight:          1,
				ExpectedRotationNonce: 0,
				PrevActivePubKeyHash:  types.ZeroHash,
				AlgId:                 crypto.AlgFNDSA512,
				NewPublicKeyRaw:       aliceNewPQ.PublicKeyWire()[1:],
			}
			dPop := auth_registry.AuthPopDigest(pop)
			popSig, _ := aliceNewPQ.SignBoundDeterministic(crypto.DomainAuthPopV3, dPop[:])
			rotData, _ := auth_registry.ABI().PackMethod("RotateKey", crypto.AlgFNDSA512, uint64(0), aliceNewPQ.PublicKeyWire()[1:], popSig)
			aliceRotSend := &nom.AccountBlock{
				Version:              2,
				ChainIdentifier:      builder.params.ChainIdentifier(),
				BlockType:            nom.BlockTypeUserSend,
				Height:               1,
				MomentumAcknowledged: prevHH,
				Address:              alice.addr,
				ToAddress:            types.AuthRegistryContract,
				Data:                 rotData,
				FusedPlasma:          350_000,
				PublicKey:            aliceEdPQ.PublicKeyWire(),
			}
			aliceRotSend.Hash = aliceRotSend.ComputeHash()
			aSig, _ := aliceEdPQ.SignBoundDeterministic(crypto.DomainAccountBlockV2, aliceRotSend.Hash[:])
			aliceRotSend.Signature = aSig
			rotTx, aErr := builder.sup.ApplyBlock(vctx, aliceRotSend, supervisor.ApplyOptions{
				StrictPoW:            false,
				ContractReceiveRules: true,
				InclusionHeight:      nextH,
			})
			if aErr != nil {
				rel()
				t.Fatalf("H=7 aliceRotSend: %v", aErr)
			}
			rotSendHash = rotTx.Block.Hash

			pqPrev, _ := ms.GetAccountStore(pqUserAddr).Identifier()
			pqBlk2 := &nom.AccountBlock{
				Version:              2,
				ChainIdentifier:      builder.params.ChainIdentifier(),
				BlockType:            nom.BlockTypeUserSend,
				PreviousHash:         pqPrev.Hash,
				Height:               2,
				MomentumAcknowledged: prevHH,
				Address:              pqUserAddr,
				ToAddress:            bob.addr,
				Amount:               common.FromUint64(250),
				TokenStandard:        types.ZnnTokenStandard,
				FusedPlasma:          120_000,
			}
			pqBlk2.Hash = pqBlk2.ComputeHash()
			pqSig2, _ := pqUserKP.SignBoundDeterministic(crypto.DomainAccountBlockV2, pqBlk2.Hash[:])
			pqBlk2.Signature = pqSig2
			tx2, aErr := builder.sup.ApplyBlock(vctx, pqBlk2, supervisor.ApplyOptions{
				StrictPoW:            false,
				ContractReceiveRules: true,
				InclusionHeight:      nextH,
			})
			if aErr != nil {
				rel()
				t.Fatalf("H=7 pqBlk2: %v", aErr)
			}

			blocks = append(blocks, rotTx.Block, tx2.Block)

		case 8:
			// AuthRegistry ContractReceive(rotSendHash) -> promotes at H=9 Step 0!
			recvTx, rb, gErr := builder.sup.GenerateContractReceive(vctx, types.AuthRegistryContract, rotSendHash, prevHH, builder.mp.GetMomentumStoreAt)
			if gErr != nil || rb != nil {
				rel()
				t.Fatalf("H=8 GenerateContractReceive: err=%v rb=%v", gErr, rb)
			}
			blocks = append(blocks, recvTx.Block)

		default:
			// H=9..11: Alice spends using her Step-0 promoted FN-DSA-512 key (Path A, PublicKey omitted!),
			// and pqUserAddr spends using Path B [0x09] cached ML-DSA-44 key!
			if isPQ {
				aPrev, _ := ms.GetAccountStore(alice.addr).Identifier()
				aBlk := &nom.AccountBlock{
					Version:              2,
					ChainIdentifier:      builder.params.ChainIdentifier(),
					BlockType:            nom.BlockTypeUserSend,
					PreviousHash:         aPrev.Hash,
					Height:               aPrev.Height + 1,
					MomentumAcknowledged: prevHH,
					Address:              alice.addr,
					ToAddress:            pqUserAddr,
					Amount:               common.FromUint64(50),
					TokenStandard:        types.ZnnTokenStandard,
					FusedPlasma:          120_000,
				}
				aBlk.Hash = aBlk.ComputeHash()
				aSig, _ := aliceNewPQ.SignBoundDeterministic(crypto.DomainAccountBlockV2, aBlk.Hash[:])
				aBlk.Signature = aSig
				aTx, aErr := builder.sup.ApplyBlock(vctx, aBlk, supervisor.ApplyOptions{
					StrictPoW:            false,
					ContractReceiveRules: true,
					InclusionHeight:      nextH,
				})
				if aErr != nil {
					rel()
					t.Fatalf("H=%d aBlk: %v", nextH, aErr)
				}

				pqPrev, _ := ms.GetAccountStore(pqUserAddr).Identifier()
				pBlk := &nom.AccountBlock{
					Version:              2,
					ChainIdentifier:      builder.params.ChainIdentifier(),
					BlockType:            nom.BlockTypeUserSend,
					PreviousHash:         pqPrev.Hash,
					Height:               pqPrev.Height + 1,
					MomentumAcknowledged: prevHH,
					Address:              pqUserAddr,
					ToAddress:            alice.addr,
					Amount:               common.FromUint64(25),
					TokenStandard:        types.ZnnTokenStandard,
					FusedPlasma:          120_000,
				}
				pBlk.Hash = pBlk.ComputeHash()
				pSig, _ := pqUserKP.SignBoundDeterministic(crypto.DomainAccountBlockV2, pBlk.Hash[:])
				pBlk.Signature = pSig
				pTx, pErr := builder.sup.ApplyBlock(vctx, pBlk, supervisor.ApplyOptions{
					StrictPoW:            false,
					ContractReceiveRules: true,
					InclusionHeight:      nextH,
				})
				if pErr != nil {
					rel()
					t.Fatalf("H=%d pBlk: %v", nextH, pErr)
				}
				blocks = append(blocks, aTx.Block, pTx.Block)
			}
		}

		slices.SortFunc(blocks, func(a, b *nom.AccountBlock) int {
			return a.Header().Cmp(b.Header())
		})
		content := make(nom.MomentumContent, len(blocks))
		pF, pW := pow.ActivePrices(prevM.Version, prevM.NextFusionPrice, prevM.NextWorkPrice)
		vars := pow.DefaultPlasmaVariablesForSporkMask(builder.params, incMask)
		var usedFused, usedWork uint64
		for i, b := range blocks {
			content[i] = b.Header()
			if !types.IsEmbeddedAddress(b.Address) {
				bMask, _ := ms.SporkMaskAtHeight(b.MomentumAcknowledged.Height, builder.params)
				cb, cErr := pow.GetBasePlasmaForAccountBlock(b, bMask)
				if cErr != nil {
					rel()
					t.Fatalf("H=%d GetBasePlasma: %v", nextH, cErr)
				}
				bf, bw := pow.ComputeBasePlasma(false, b.FusedPlasma, b.Difficulty, cb, pF, pW, true)
				usedFused += bf
				usedWork += bw
			}
		}

		isDPAtParent := prevM.Height > 1 && ms.IsSporkActive(types.Hash(builder.params.Config().DynamicPlasmaSporkID))
		ver := uint64(1)
		if isSR {
			ver = 3
		} else if isDPAtParent {
			ver = 2
		}
		var nextF, nextW uint64
		if ver >= 2 {
			nextF = pow.NextResourcePrice(pF, usedFused, vars.FusedPlasmaTarget, vars)
			nextW = pow.NextResourcePrice(pW, usedWork, vars.PowPlasmaTarget, vars)
		}
		cand := &nom.Momentum{
			Version:         ver,
			ChainIdentifier: builder.params.ChainIdentifier(),
			PreviousHash:    prevM.Hash,
			Height:          nextH,
			TimestampUnix:   ts,
			Content:         content,
			NextFusionPrice: nextF,
			NextWorkPrice:   nextW,
		}
		tx, mErr := builder.mvm.ApplyMomentum(ms, &nom.DetailedMomentum{
			Momentum:      cand,
			AccountBlocks: blocks,
		}, supervisor.ApplyMomentumOptions{
			NowUnix:          ts,
			StoreLoader:      builder.mp.GetMomentumStoreAt,
			BuildChangesHash: true,
		})
		rel()
		if mErr != nil {
			t.Fatalf("builder H=%d ApplyMomentum: %v", nextH, mErr)
		}

		outMom := tx.Detailed.Momentum
		outMom.Hash = outMom.ComputeHash()
		if nextH >= 9 {
			// Exercise Momentum v3 wire-tagged ML-DSA-44 producer seal in Stage-2 PreverifyMomentumWithCache!
			outMom.PublicKey = prodPQ.PublicKeyWire()
			mSig, sErr := prodPQ.SignBoundDeterministic(crypto.DomainMomentumV3, outMom.Hash[:])
			if sErr != nil {
				t.Fatal(sErr)
			}
			outMom.Signature = mSig
		} else {
			outMom.PublicKey = append([]byte(nil), builder.producer.pub...)
			outMom.Signature = ed25519.Sign(builder.producer.priv, outMom.Hash[:])
		}

		if err := builder.mp.AddMomentumTransaction(tx); err != nil {
			t.Fatalf("builder H=%d commit: %v", nextH, err)
		}
		chainBatch = append(chainBatch, tx.Detailed)
	}

	// Import into Node A via 4-stage parallel + coalesced ImportBatch, and into
	// Node B via strictly sequential ImportSerial!
	nodeBatch := newPQPipelineNode(t, pqAddrs, legacyKeys)
	defer nodeBatch.close()
	nodeSerial := newPQPipelineNode(t, pqAddrs, legacyKeys)
	defer nodeSerial.close()

	pipeBatch, err := pipeline.New(pipeline.Config{
		MomentumPool:                           nodeBatch.mp,
		NomStore:                               nodeBatch.nomStore,
		HotCache:                               nodeBatch.hotCache,
		MomentumVM:                             nodeBatch.mvm,
		InsecureSkipSealVerificationForTesting: true,
		Params:                                 nodeBatch.params,
		Clock:                                  nodeBatch.clock,
		PreverifyWorkers:                       4,
		PrefetchWorkers:                        4,
	})
	if err != nil {
		t.Fatal(err)
	}
	pipeSerial, err := pipeline.New(pipeline.Config{
		MomentumPool:                           nodeSerial.mp,
		NomStore:                               nodeSerial.nomStore,
		HotCache:                               nodeSerial.hotCache,
		MomentumVM:                             nodeSerial.mvm,
		InsecureSkipSealVerificationForTesting: true,
		Params:                                 nodeSerial.params,
		Clock:                                  nodeSerial.clock,
	})
	if err != nil {
		t.Fatal(err)
	}

	nowUnix := testGenesisTs + 5_000
	resBatch, err := pipeBatch.ImportBatch(context.Background(), chainBatch, pipeline.ImportOptions{NowUnix: nowUnix})
	if err != nil {
		t.Fatalf("ImportBatch failed (idx=%d): %v", resBatch.FirstFailedIndex, err)
	}
	resSerial, err := pipeSerial.ImportSerial(context.Background(), chainBatch, pipeline.ImportOptions{NowUnix: nowUnix})
	if err != nil {
		t.Fatalf("ImportSerial failed (idx=%d): %v", resSerial.FirstFailedIndex, err)
	}

	if resBatch.Imported != len(chainBatch) || resSerial.Imported != len(chainBatch) {
		t.Fatalf("imported counts: batch=%d serial=%d want=%d", resBatch.Imported, resSerial.Imported, len(chainBatch))
	}
	if resBatch.LastHeight != 11 || resBatch.LastHash != resSerial.LastHash {
		t.Fatalf("tip mismatch: batch=(%d,%s) serial=(%d,%s)",
			resBatch.LastHeight, resBatch.LastHash, resSerial.LastHeight, resSerial.LastHash)
	}

	tipBatch, _ := nodeBatch.mp.Frontier()
	tipSerial, _ := nodeSerial.mp.Frontier()
	if tipBatch.StateRoot == types.ZeroHash || tipBatch.StateRoot != tipSerial.StateRoot {
		t.Fatalf("StateRoot mismatch: batch=%s serial=%s", tipBatch.StateRoot, tipSerial.StateRoot)
	}
	if nodeBatch.mp.StateTree().Root() != tipBatch.StateRoot || nodeSerial.mp.StateTree().Root() != tipSerial.StateRoot {
		t.Fatalf("StateTree root mismatch: batchTree=%s serialTree=%s tip=%s",
			nodeBatch.mp.StateTree().Root(), nodeSerial.mp.StateTree().Root(), tipBatch.StateRoot)
	}

	viewBatch := nodeBatch.nomStore.AcquireView()
	ephemRoot, err := smt.ComputeEphemeralStateRoot(viewBatch, nil)
	viewBatch.Release()
	if err != nil || ephemRoot != tipBatch.StateRoot {
		t.Fatalf("ephemeral smt-v1 verification failed: ephem=%s tip=%s err=%v", ephemRoot, tipBatch.StateRoot, err)
	}

	// Verify ActiveKeyCache was populated by Stage-2 parallel preverification on nodeBatch!
	if nodeBatch.mp.ActiveKeyCache().Stats().Entries == 0 {
		t.Fatal("expected Stage-2 Preverify to populate ActiveKeyCache on nodeBatch")
	}

	// Verify AuthRegistry[0x03] producer reveal and Alice's FN-DSA-512 AuthRecord match across Batch and Serial!
	msBatch, relB := nodeBatch.mp.GetFrontierMomentumStore()
	defer relB()
	msSerial, relS := nodeSerial.mp.GetFrontierMomentumStore()
	defer relS()

	recB, okB, _ := msBatch.GetAuthRecord(alice.addr)
	recS, okS, _ := msSerial.GetAuthRecord(alice.addr)
	if !okB || !okS || recB.ActiveAlgId != crypto.AlgFNDSA512 || !bytes.Equal(recB.ActivePublicKey, recS.ActivePublicKey) {
		t.Fatalf("Alice AuthRecord mismatch: batch=(%v,%+v) serial=(%v,%+v)", okB, recB, okS, recS)
	}
	revB, okRevB, _ := msBatch.GetExternalEd25519Reveal(nodeBatch.producer.addr)
	revS, okRevS, _ := msSerial.GetExternalEd25519Reveal(nodeSerial.producer.addr)
	if !okRevB || !okRevS || revB != revS {
		t.Fatalf("Producer [0x03] reveal mismatch: batch=(%v,%x) serial=(%v,%x)", okRevB, revB, okRevS, revS)
	}
}
