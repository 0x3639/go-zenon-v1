package protocol_test

import (
	"context"
	"crypto/ed25519"
	"errors"
	"sync/atomic"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/storage/smt"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/spork"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

func buildV3EmptyForkChain(
	t *testing.T,
	producer pKey,
	chainID uint64,
	stateRoot types.Hash,
	forkParent *nom.Momentum,
	count int,
	tsStep uint64,
) []*nom.DetailedMomentum {
	t.Helper()
	out := make([]*nom.DetailedMomentum, 0, count)
	prevHash := forkParent.Hash
	prevH := forkParent.Height
	prevTs := forkParent.TimestampUnix
	emptyChangesHash := storage.NewPatch().PatchHash()

	for i := 0; i < count; i++ {
		m := &nom.Momentum{
			Version:         3,
			ChainIdentifier: chainID,
			PreviousHash:    prevHash,
			Height:          prevH + 1,
			TimestampUnix:   prevTs + tsStep,
			ChangesHash:     emptyChangesHash,
			PublicKey:       append([]byte(nil), producer.pub...),
			NextFusionPrice: pow.MinResourcePrice,
			NextWorkPrice:   pow.MinResourcePrice,
			StateRoot:       stateRoot,
		}
		m.Hash = m.ComputeHash()
		m.Signature = ed25519.Sign(producer.priv, m.Hash[:])
		out = append(out, &nom.DetailedMomentum{Momentum: m})
		prevHash = m.Hash
		prevH = m.Height
		prevTs = m.TimestampUnix
	}
	return out
}

// TestPQ06_SunsetAnchorCheckpoint_DownloaderHeaderReject_ReorgAttribution_AndRollbackPinning
// covers DEEZ-B11, R4-09, Gate ZP-Q25, and LUP-184 attribution:
//  1. Downloader.DeliverHashes immediately drops & quarantines a sync peer whose
//     header reply lists a mismatched hash at SunsetAnchorCheckpoint.Height,
//     before fetching or importing any momentum body.
//  2. ReorgManager.ApplyAttributedBatch rejects mismatched MomentumHash
//     (ErrSunsetAnchorMismatch, blacklisting authentic hashes and blaming Session,
//     while blaming a lying Deliverer if ComputeHash() != Hash!) and rejects
//     mismatched StateRoot (ErrMStateRootMismatch).
//  3. Once canonical chain reaches ourHeight >= SunsetAnchorCheckpoint.Height:
//     - EffectiveMaxReorgDepth clamps at SunsetAnchorCheckpoint.Height.
//     - Any side-chain forking at forkHeight < SunsetAnchorCheckpoint.Height is
//     rejected with ErrSunsetAnchorRollback (quarantining culprit and leaving
//     canonical state untouched), even when longer and within 30 blocks.
//     - A valid longer side-chain forking AT forkHeight == SunsetAnchorCheckpoint.Height
//     (preserving the pinned sunset anchor!) succeeds cleanly.
func TestPQ06_SunsetAnchorCheckpoint_DownloaderHeaderReject_ReorgAttribution_AndRollbackPinning(t *testing.T) {
	t.Parallel()

	defaultCfg := common.AlphanetParams().Config()
	env := newProtoTestEnvWith(t, nil, protoTestEnvOptions{
		extraGenesis: func(p *storage.Patch) {
			for _, item := range []struct {
				id   [32]byte
				name string
			}{
				{defaultCfg.DynamicPlasmaSporkID, "dp"},
				{defaultCfg.StateRootSporkID, "stateroot"},
			} {
				raw, err := spork.ABI().PackVariable("sporkInfo", types.Hash(item.id), item.name, item.name, true, uint64(2))
				if err != nil {
					t.Fatal(err)
				}
				k := spork.SporkInfoKey(types.Hash(item.id))
				pref := chain.AccountStorePrefix(types.SporkContract)
				full := make([]byte, 0, len(pref)+1+len(k))
				full = append(full, pref[:]...)
				full = append(full, chain.PrefixAccountContractStorage)
				full = append(full, k[:]...)
				p.Put(full, raw)
			}
		},
	})
	defer env.close()

	view1 := env.nomStore.AcquireView()
	genStateRoot, err := smt.ComputeEphemeralStateRoot(view1, nil)
	view1.Release()
	if err != nil || genStateRoot == types.ZeroHash {
		t.Fatalf("ComputeEphemeralStateRoot: root=%s err=%v", genStateRoot, err)
	}

	// Build canonical Momentum v3 chain H=2..6 (length 5 above genesis H=1) and pin H=4 as SunsetAnchorCheckpoint!
	canonical := buildV3EmptyForkChain(t, env.producer, env.params.ChainIdentifier(), genStateRoot, env.genesis, 5, 10)
	anchorMom := canonical[2].Momentum // Height == 4
	if anchorMom.Height != 4 {
		t.Fatalf("anchorMom.Height = %d, want 4", anchorMom.Height)
	}
	var committeeHash [32]byte
	committeeHash[0] = 0xc1

	paramsWithAnchor, err := env.params.With(func(c *common.ProtocolParamsConfig) {
		c.SunsetAnchor = common.SunsetAnchorCheckpoint{
			Enabled:       true,
			Height:        anchorMom.Height,
			MomentumHash:  [32]byte(anchorMom.Hash),
			StateRoot:     [32]byte(anchorMom.StateRoot),
			CommitteeHash: committeeHash,
		}
	})
	if err != nil {
		t.Fatal(err)
	}

	seal := &staticAndProducerSealVerifier{expectedPub: env.producer.pub}
	rm, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: env.mp,
		NomStore:     env.nomStore,
		AccountPool:  env.ap,
		MomentumVM:   env.mvm,
		SealVerifier: seal,
		Params:       paramsWithAnchor,
		Clock:        env.clock,
	})
	if err != nil {
		t.Fatalf("NewReorgManager: %v", err)
	}

	// -------------------------------------------------------------------------
	// 1. Downloader.DeliverHashes rejects a peer serving a wrong header hash at H=4
	//    BEFORE any momentum body is imported!
	// -------------------------------------------------------------------------
	altChainFromGen := buildV3EmptyForkChain(t, env.producer, env.params.ChainIdentifier(), genStateRoot, env.genesis, 5, 13)
	badHashesByNum := make(map[uint64]types.Hash, len(altChainFromGen))
	badBlocksByHash := make(map[types.Hash]*nom.DetailedMomentum, len(altChainFromGen))
	for _, dm := range altChainFromGen {
		badHashesByNum[dm.Momentum.Height] = dm.Momentum.Hash
		badBlocksByHash[dm.Momentum.Hash] = dm
	}
	badTip := altChainFromGen[len(altChainFromGen)-1].Momentum

	var droppedCount, importCalls atomic.Int32
	dl := protocol.NewDownloader(protocol.DownloaderConfig{
		CurrentHead: func() (types.Hash, uint64) { return env.mp.Hash(), env.mp.Height() },
		HasMomentum: func(h types.Hash) bool {
			ms, rel := env.mp.GetFrontierMomentumStore()
			if ms == nil {
				return false
			}
			defer rel()
			m, err := ms.ByHash(h)
			return err == nil && m != nil
		},
		ImportBatch: func(ctx context.Context, attr protocol.BatchAttribution, batch []*nom.DetailedMomentum) (protocol.ReorgOutcome, error) {
			importCalls.Add(1)
			return rm.ApplyAttributedBatch(ctx, attr, batch)
		},
		Quarantine: rm.Quarantine(),
		OnDropPeer: func(p2p.NodeID, p2p.DiscReason) { droppedCount.Add(1) },
		Params:     paramsWithAnchor,
		Clock:      env.clock,
	})

	badOrigin := &mockSyncPeer{
		id:           makeNodeID(601),
		headHash:     badTip.Hash,
		headHeight:   badTip.Height,
		hashesByNum:  badHashesByNum,
		blocksByHash: badBlocksByHash,
		dl:           dl,
	}
	dl.RegisterPeer(badOrigin)

	syncErr := dl.SynchroniseWith(context.Background(), badOrigin)
	if !errors.Is(syncErr, protocol.ErrSyncOriginRejected) {
		t.Fatalf("Downloader.SynchroniseWith(bad anchor hash) = %v, want ErrSyncOriginRejected", syncErr)
	}
	if importCalls.Load() != 0 {
		t.Fatalf("ImportBatch called %d times, want 0 (header reply must fail closed before body fetch!)", importCalls.Load())
	}
	if !rm.Quarantine().IsQuarantined(badOrigin.id) || droppedCount.Load() == 0 {
		t.Fatalf("expected badOrigin quarantined (%v) and dropped (%d)", rm.Quarantine().IsQuarantined(badOrigin.id), droppedCount.Load())
	}

	// -------------------------------------------------------------------------
	// 2. ReorgManager.ApplyAttributedBatch MomentumHash & StateRoot mismatch + LUP-184 attribution:
	//    - Authentic wrong-anchor batch (ComputeHash() == Hash) blames Session (NOT innocent helper Deliverer!)
	//      and blacklists the authentic wrong H=4 hash in rm.Rejected().
	//    - Corrupted delivery (ComputeHash() != Hash at H=4) blames the lying Deliverer (NOT Session!).
	// -------------------------------------------------------------------------
	sessionPeer := makeNodeID(602)
	innocentHelper := makeNodeID(603)
	attrAuthenticBad := protocol.BatchAttribution{
		Session:    sessionPeer,
		Deliverers: []p2p.NodeID{innocentHelper, innocentHelper, innocentHelper},
	}
	_, err = rm.ApplyAttributedBatch(context.Background(), attrAuthenticBad, altChainFromGen[:3]) // H=2..4
	if !errors.Is(err, protocol.ErrSunsetAnchorMismatch) {
		t.Fatalf("ApplyAttributedBatch(authentic wrong H=4) = %v, want ErrSunsetAnchorMismatch", err)
	}
	if !rm.Quarantine().IsQuarantined(sessionPeer) {
		t.Fatal("expected sessionPeer (who listed wrong H=4 hash) to be quarantined")
	}
	if rm.Quarantine().IsQuarantined(innocentHelper) {
		t.Fatal("LUP-184 regression: innocentHelper (who delivered authentic requested block) must NOT be quarantined!")
	}
	if !rm.Rejected().Contains(altChainFromGen[2].Momentum.Hash) {
		t.Fatal("expected authentic wrong-anchor MomentumHash at H=4 to be blacklisted in rm.Rejected()")
	}

	// Corrupted delivery (ComputeHash() != Hash at H=4) -> blames lyingHelper, NOT honestSession!
	honestSession := makeNodeID(604)
	lyingHelper := makeNodeID(605)
	corruptedAt4 := []*nom.DetailedMomentum{
		canonical[0],
		canonical[1],
		{
			Momentum: func() *nom.Momentum {
				c := canonical[2].Momentum.Copy()
				c.Hash[0] ^= 0xff // Hash no longer matches ComputeHash()!
				return c
			}(),
		},
	}
	_, err = rm.ApplyAttributedBatch(context.Background(), protocol.BatchAttribution{
		Session:    honestSession,
		Deliverers: []p2p.NodeID{honestSession, honestSession, lyingHelper},
	}, corruptedAt4)
	if !errors.Is(err, protocol.ErrSunsetAnchorMismatch) {
		t.Fatalf("ApplyAttributedBatch(corrupted H=4) = %v, want ErrSunsetAnchorMismatch", err)
	}
	if !rm.Quarantine().IsQuarantined(lyingHelper) || rm.Quarantine().IsQuarantined(honestSession) {
		t.Fatalf("expected lyingHelper quarantined (%v) and honestSession unquarantined (%v)",
			rm.Quarantine().IsQuarantined(lyingHelper), rm.Quarantine().IsQuarantined(honestSession))
	}

	// L-8: Inconsistent local SunsetAnchor.StateRoot vs authentic anchorMom matching SunsetAnchor.MomentumHash
	// MUST fail closed as ErrInvalidSunsetAnchorConfig WITHOUT quarantining honest peers or blacklisting anchorMom.Hash!
	var mismatchedRoot [32]byte
	copy(mismatchedRoot[:], anchorMom.StateRoot[:])
	mismatchedRoot[0] ^= 0xff
	paramsBadRoot, err := paramsWithAnchor.With(func(c *common.ProtocolParamsConfig) {
		c.SunsetAnchor.StateRoot = mismatchedRoot
	})
	if err != nil {
		t.Fatal(err)
	}
	rmBadRoot, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: env.mp,
		NomStore:     env.nomStore,
		AccountPool:  env.ap,
		MomentumVM:   env.mvm,
		SealVerifier: seal,
		Params:       paramsBadRoot,
		Clock:        env.clock,
	})
	if err != nil {
		t.Fatal(err)
	}
	badRootPeer := makeNodeID(606)
	_, err = rmBadRoot.ApplyBatch(context.Background(), badRootPeer, canonical[:3])
	if !errors.Is(err, protocol.ErrInvalidSunsetAnchorConfig) {
		t.Fatalf("ApplyBatch(inconsistent local SunsetAnchor StateRoot) = %v, want ErrInvalidSunsetAnchorConfig", err)
	}
	if rmBadRoot.Quarantine().IsQuarantined(badRootPeer) || rmBadRoot.Rejected().Contains(anchorMom.Hash) {
		t.Fatal("L-8 regression: inconsistent local SunsetAnchor config must NOT quarantine honest peer or blacklist true anchor hash!")
	}
	// Conversely, if a lying deliverer tampers StateRoot without updating Hash (ComputeHash() != Hash),
	// ReorgManager rejects with ErrMHashInvalid and quarantines the lying deliverer!
	tamperedRootBatch := []*nom.DetailedMomentum{
		canonical[0],
		canonical[1],
		{
			Momentum: func() *nom.Momentum {
				c := canonical[2].Momentum.Copy()
				c.StateRoot[0] ^= 0xff
				return c
			}(),
		},
	}
	tamperPeer := makeNodeID(613)
	if _, tErr := rm.ApplyBatch(context.Background(), tamperPeer, tamperedRootBatch); !errors.Is(tErr, vmerr.ErrMHashInvalid) || !rm.Quarantine().IsQuarantined(tamperPeer) {
		t.Fatalf("tampered StateRoot with pinned Hash = %v (quarantined=%v), want ErrMHashInvalid & quarantined",
			tErr, rm.Quarantine().IsQuarantined(tamperPeer))
	}

	// M-1 Part A: Far-anchor initial sync probe (anchor.Height = 600 > MaxHashFetch = 512):
	// Downloader MUST probe anchor.Height upfront and reject a hostile origin BEFORE importing H=2..513!
	farHostile := buildV3EmptyForkChain(t, env.producer, env.params.ChainIdentifier(), genStateRoot, env.genesis, 605, 11)
	farHashes := make(map[uint64]types.Hash, len(farHostile))
	farBlocks := make(map[types.Hash]*nom.DetailedMomentum, len(farHostile))
	for _, dm := range farHostile {
		farHashes[dm.Momentum.Height] = dm.Momentum.Hash
		farBlocks[dm.Momentum.Hash] = dm
	}
	var trueFarHash [32]byte
	trueFarHash[0] = 0xfe
	paramsFarAnchor, err := env.params.With(func(c *common.ProtocolParamsConfig) {
		c.SunsetAnchor = common.SunsetAnchorCheckpoint{
			Enabled:       true,
			Height:        600,
			MomentumHash:  trueFarHash,
			StateRoot:     [32]byte(genStateRoot),
			CommitteeHash: committeeHash,
		}
	})
	if err != nil {
		t.Fatal(err)
	}
	var farImports atomic.Int32
	dlFar := protocol.NewDownloader(protocol.DownloaderConfig{
		CurrentHead: func() (types.Hash, uint64) { return env.mp.Hash(), env.mp.Height() },
		HasMomentum: func(types.Hash) bool { return false },
		ImportBatch: func(ctx context.Context, attr protocol.BatchAttribution, batch []*nom.DetailedMomentum) (protocol.ReorgOutcome, error) {
			farImports.Add(1)
			return rm.ApplyAttributedBatch(ctx, attr, batch)
		},
		Quarantine: rm.Quarantine(),
		Params:     paramsFarAnchor,
		Clock:      env.clock,
	})
	farOrigin := &mockSyncPeer{
		id:           makeNodeID(611),
		headHash:     farHostile[len(farHostile)-1].Momentum.Hash,
		headHeight:   farHostile[len(farHostile)-1].Momentum.Height,
		hashesByNum:  farHashes,
		blocksByHash: farBlocks,
		dl:           dlFar,
	}
	dlFar.RegisterPeer(farOrigin)
	if err := dlFar.SynchroniseWith(context.Background(), farOrigin); !errors.Is(err, protocol.ErrSyncOriginRejected) {
		t.Fatalf("SynchroniseWith(far hostile origin, anchor=600) = %v, want ErrSyncOriginRejected", err)
	}
	if farImports.Load() != 0 || env.mp.Height() != 1 || !rm.Quarantine().IsQuarantined(farOrigin.id) {
		t.Fatalf("M-1 regression: far hostile origin imported=%d height=%d quarantined=%v",
			farImports.Load(), env.mp.Height(), rm.Quarantine().IsQuarantined(farOrigin.id))
	}

	// M-1 Part B: NewReorgManager MUST fail closed at startup if local canonical chain already
	// passed anchor.Height on a non-pinned branch!
	{
		envWrongLocal := newProtoTestEnvWith(t, nil, protoTestEnvOptions{
			extraGenesis: func(p *storage.Patch) {
				for _, item := range []struct {
					id   [32]byte
					name string
				}{
					{defaultCfg.DynamicPlasmaSporkID, "dp"},
					{defaultCfg.StateRootSporkID, "stateroot"},
				} {
					raw, _ := spork.ABI().PackVariable("sporkInfo", types.Hash(item.id), item.name, item.name, true, uint64(2))
					k := spork.SporkInfoKey(types.Hash(item.id))
					pref := chain.AccountStorePrefix(types.SporkContract)
					full := make([]byte, 0, len(pref)+1+len(k))
					full = append(full, pref[:]...)
					full = append(full, chain.PrefixAccountContractStorage)
					full = append(full, k[:]...)
					p.Put(full, raw)
				}
			},
		})
		defer envWrongLocal.close()
		rmUnpinned, uErr := protocol.NewReorgManager(protocol.ReorgConfig{
			MomentumPool: envWrongLocal.mp,
			NomStore:     envWrongLocal.nomStore,
			AccountPool:  envWrongLocal.ap,
			MomentumVM:   envWrongLocal.mvm,
			SealVerifier: seal,
			Params:       envWrongLocal.params,
			Clock:        envWrongLocal.clock,
		})
		if uErr != nil {
			t.Fatal(uErr)
		}
		if _, impErr := rmUnpinned.ApplyBatch(context.Background(), makeNodeID(612), altChainFromGen[:4]); impErr != nil {
			t.Fatalf("seed non-pinned local chain H=2..5: %v", impErr)
		}
		if _, startupErr := protocol.NewReorgManager(protocol.ReorgConfig{
			MomentumPool: envWrongLocal.mp,
			NomStore:     envWrongLocal.nomStore,
			AccountPool:  envWrongLocal.ap,
			MomentumVM:   envWrongLocal.mvm,
			SealVerifier: seal,
			Params:       paramsWithAnchor,
			Clock:        envWrongLocal.clock,
		}); !errors.Is(startupErr, protocol.ErrSunsetAnchorMismatch) {
			t.Fatalf("NewReorgManager on wrong local anchor chain = %v, want ErrSunsetAnchorMismatch", startupErr)
		}
	}

	// -------------------------------------------------------------------------
	// 3. Import canonical H=2..5 (so ourHeight == 5 > anchor.Height == 4), then:
	//    - EffectiveMaxReorgDepth(5, 0) MUST clamp to 1 (5 - 4 = 1)!
	//    - Longer side-chain forking at forkHeight = 2 < 4 MUST fail with ErrSunsetAnchorRollback!
	//    - Longer side-chain forking at forkHeight = 4 == anchor.Height MUST SUCCEED!
	// -------------------------------------------------------------------------
	honestPeer := makeNodeID(607)
	out, err := rm.ApplyBatch(context.Background(), honestPeer, canonical[:4]) // H=2..5
	if err != nil || out.NewHeight != 5 {
		t.Fatalf("import canonical H=2..5: out=%+v err=%v", out, err)
	}
	if gotDepth := rm.EffectiveMaxReorgDepth(5, 0); gotDepth != 1 {
		t.Fatalf("EffectiveMaxReorgDepth(5, 0) = %d, want 1 (clamped at SunsetAnchor Height=4)", gotDepth)
	}

	// Build a side-chain (H=3'..6', forking at H=2 < anchor H=4):
	// - Sending H=3' alone (omitting H=4' to evade the pre-L1 Height==4 hash check!)
	//   MUST fail inside applyLocked with ErrSunsetAnchorRollback and quarantine the peer!
	// - Sending H=3'..6' (spanning H=4') fails closed pre-L1 with ErrSunsetAnchorMismatch!
	preAnchorFork := buildV3EmptyForkChain(t, env.producer, env.params.ChainIdentifier(), genStateRoot, canonical[0].Momentum, 4, 17)
	rollbackAttacker := makeNodeID(608)
	_, err = rm.ApplyBatch(context.Background(), rollbackAttacker, preAnchorFork[:1])
	if !errors.Is(err, protocol.ErrSunsetAnchorRollback) {
		t.Fatalf("reorg below SunsetAnchor (H=3' at forkHeight=2 < 4) = %v, want ErrSunsetAnchorRollback", err)
	}
	if !rm.Quarantine().IsQuarantined(rollbackAttacker) {
		t.Fatal("expected rollbackAttacker to be quarantined")
	}
	spanningAttacker := makeNodeID(610)
	_, err = rm.ApplyBatch(context.Background(), spanningAttacker, preAnchorFork)
	if !errors.Is(err, protocol.ErrSunsetAnchorMismatch) {
		t.Fatalf("reorg spanning SunsetAnchor (H=3'..6') = %v, want ErrSunsetAnchorMismatch", err)
	}
	if !rm.Quarantine().IsQuarantined(spanningAttacker) {
		t.Fatal("expected spanningAttacker to be quarantined")
	}
	if env.mp.Height() != 5 || env.mp.Hash() != canonical[3].Momentum.Hash {
		t.Fatalf("canonical tip mutated after rejected pre-anchor reorg: h=%d hash=%s", env.mp.Height(), env.mp.Hash())
	}

	// Build a valid LONGER side-chain (H=5'..6', tip=6 > ourHeight=5) forking AT H=4 (== anchor.Height):
	// preserves H=4 SunsetAnchorCheckpoint -> MUST SUCCEED!
	postAnchorFork := buildV3EmptyForkChain(t, env.producer, env.params.ChainIdentifier(), genStateRoot, anchorMom, 2, 19)
	reorgPeer := makeNodeID(609)
	outReorg, err := rm.ApplyBatch(context.Background(), reorgPeer, postAnchorFork)
	if err != nil {
		t.Fatalf("valid post-anchor reorg at forkHeight=4 failed: %v", err)
	}
	if !outReorg.Reorged || outReorg.RolledBack != 1 || outReorg.NewHeight != 6 || env.mp.Hash() != postAnchorFork[1].Momentum.Hash {
		t.Fatalf("unexpected post-anchor reorg outcome: %+v", outReorg)
	}
}

// TestPQ06_SunsetAnchor_EchoingPin_SubAnchorPeerRefusal_AndDeepPreAnchorRecovery
// reproduces Round-2 M-1 (residual) end-to-end (anchor at Height = 40, forged prefix 2..39):
//  1. Sub-anchor peer advertising headHeight = 39 (< anchor 40) while local height is 1
//     is skipped by SelectSyncPeer and refused by SynchroniseWith (ErrSyncNoPeers, 0 imports).
//  2. Adaptive hostile origin echoing the true pinned hash at Height = 40 while serving
//     forged blocks 2'..39' + pinned 40 fails contiguity BEFORE committing 2'..39',
//     quarantines the hostile origin, and leaves local height at 1.
//  3. Even if local DB already holds a 38-block forged pre-anchor prefix (H=2'..39',
//     deeper than the 30-block live reorg bound!), syncing from an honest peer serving
//     the genuine anchored chain H=2..42 rewinds back to H=2 and recovers cleanly to H=42.
func TestPQ06_SunsetAnchor_EchoingPin_SubAnchorPeerRefusal_AndDeepPreAnchorRecovery(t *testing.T) {
	t.Parallel()

	defaultCfg := common.AlphanetParams().Config()
	newV3Env := func() (*protoTestEnv, types.Hash) {
		e := newProtoTestEnvWith(t, nil, protoTestEnvOptions{
			extraGenesis: func(p *storage.Patch) {
				for _, item := range []struct {
					id   [32]byte
					name string
				}{
					{defaultCfg.DynamicPlasmaSporkID, "dp"},
					{defaultCfg.StateRootSporkID, "stateroot"},
				} {
					raw, _ := spork.ABI().PackVariable("sporkInfo", types.Hash(item.id), item.name, item.name, true, uint64(2))
					k := spork.SporkInfoKey(types.Hash(item.id))
					pref := chain.AccountStorePrefix(types.SporkContract)
					full := make([]byte, 0, len(pref)+1+len(k))
					full = append(full, pref[:]...)
					full = append(full, chain.PrefixAccountContractStorage)
					full = append(full, k[:]...)
					p.Put(full, raw)
				}
			},
		})
		v := e.nomStore.AcquireView()
		sr, err := smt.ComputeEphemeralStateRoot(v, nil)
		v.Release()
		if err != nil {
			t.Fatal(err)
		}
		return e, sr
	}

	env, genStateRoot := newV3Env()
	defer env.close()

	honestChain := buildV3EmptyForkChain(t, env.producer, env.params.ChainIdentifier(), genStateRoot, env.genesis, 41, 10) // H=2..42
	forgedChain := buildV3EmptyForkChain(t, env.producer, env.params.ChainIdentifier(), genStateRoot, env.genesis, 38, 13) // H=2'..39'
	anchorMom := honestChain[38].Momentum                                                                                  // Height == 40
	if anchorMom.Height != 40 {
		t.Fatalf("anchorMom.Height = %d, want 40", anchorMom.Height)
	}

	var committeeHash [32]byte
	committeeHash[0] = 0xd2
	paramsAnchor40, err := env.params.With(func(c *common.ProtocolParamsConfig) {
		c.SunsetAnchor = common.SunsetAnchorCheckpoint{
			Enabled:       true,
			Height:        40,
			MomentumHash:  [32]byte(anchorMom.Hash),
			StateRoot:     [32]byte(anchorMom.StateRoot),
			CommitteeHash: committeeHash,
		}
	})
	if err != nil {
		t.Fatal(err)
	}

	seal := &staticAndProducerSealVerifier{expectedPub: env.producer.pub}
	rm, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: env.mp,
		NomStore:     env.nomStore,
		AccountPool:  env.ap,
		MomentumVM:   env.mvm,
		SealVerifier: seal,
		Params:       paramsAnchor40,
		Clock:        env.clock,
	})
	if err != nil {
		t.Fatal(err)
	}

	dl := protocol.NewDownloader(protocol.DownloaderConfig{
		CurrentHead: func() (types.Hash, uint64) { return env.mp.Hash(), env.mp.Height() },
		HasMomentum: func(h types.Hash) bool {
			ms, rel := env.mp.GetFrontierMomentumStore()
			if ms == nil {
				return false
			}
			defer rel()
			m, err := ms.ByHash(h)
			return err == nil && m != nil
		},
		ImportBatch: rm.ApplyAttributedBatch,
		Quarantine:  rm.Quarantine(),
		Params:      paramsAnchor40,
		Clock:       env.clock,
	})

	// 1. Sub-anchor peer advertising headHeight = 39 (< 40) is refused!
	subHashes := make(map[uint64]types.Hash, len(forgedChain))
	subBlocks := make(map[types.Hash]*nom.DetailedMomentum, len(forgedChain))
	for _, dm := range forgedChain {
		subHashes[dm.Momentum.Height] = dm.Momentum.Hash
		subBlocks[dm.Momentum.Hash] = dm
	}
	subAnchorPeer := &mockSyncPeer{
		id:           makeNodeID(701),
		headHash:     forgedChain[len(forgedChain)-1].Momentum.Hash,
		headHeight:   39,
		hashesByNum:  subHashes,
		blocksByHash: subBlocks,
		dl:           dl,
	}
	dl.RegisterPeer(subAnchorPeer)
	if _, _, ok := dl.SelectSyncPeer(); ok {
		t.Fatal("SelectSyncPeer must skip peer advertising headHeight < SunsetAnchor.Height while local chain is pre-anchor")
	}
	if err := dl.SynchroniseWith(context.Background(), subAnchorPeer); !errors.Is(err, protocol.ErrSyncNoPeers) {
		t.Fatalf("SynchroniseWith(subAnchorPeer H=39) = %v, want ErrSyncNoPeers", err)
	}
	if env.mp.Height() != 1 {
		t.Fatalf("height after sub-anchor refusal = %d, want 1", env.mp.Height())
	}

	// 2. Adaptive hostile peer echoes pinned H=40 hash while serving forged 2'..39' + true 40:
	//    staged until H=40, rejected for non-contiguity at H=40, hostile peer quarantined, local height stays 1!
	echoHashes := make(map[uint64]types.Hash, 40)
	echoBlocks := make(map[types.Hash]*nom.DetailedMomentum, 40)
	for _, dm := range forgedChain {
		echoHashes[dm.Momentum.Height] = dm.Momentum.Hash
		echoBlocks[dm.Momentum.Hash] = dm
	}
	echoHashes[40] = anchorMom.Hash
	echoBlocks[anchorMom.Hash] = honestChain[38]

	echoOrigin := &mockSyncPeer{
		id:           makeNodeID(702),
		headHash:     anchorMom.Hash,
		headHeight:   40,
		hashesByNum:  echoHashes,
		blocksByHash: echoBlocks,
		dl:           dl,
	}
	dl.RegisterPeer(echoOrigin)
	if err := dl.SynchroniseWith(context.Background(), echoOrigin); !errors.Is(err, protocol.ErrSyncOriginRejected) {
		t.Fatalf("SynchroniseWith(echoOrigin) = %v, want ErrSyncOriginRejected", err)
	}
	if env.mp.Height() != 1 || !rm.Quarantine().IsQuarantined(echoOrigin.id) {
		t.Fatalf("after echoOrigin attack: height=%d (want 1) quarantined=%v (want true)",
			env.mp.Height(), rm.Quarantine().IsQuarantined(echoOrigin.id))
	}

	// 3. Deep pre-anchor recovery: seed forged H=2'..39' (38 > 30 blocks!) into a node's DB
	//    prior to enabling SunsetAnchorCheckpoint at H=40, then enable SunsetAnchorCheckpoint
	//    and sync with an honest peer serving H=2..42 -> MUST rewind & reorg cleanly to H=42!
	envStuck, stuckRoot := newV3Env()
	defer envStuck.close()
	forgedStuck := buildV3EmptyForkChain(t, envStuck.producer, envStuck.params.ChainIdentifier(), stuckRoot, envStuck.genesis, 38, 13) // H=2'..39'
	honestStuck := buildV3EmptyForkChain(t, envStuck.producer, envStuck.params.ChainIdentifier(), stuckRoot, envStuck.genesis, 41, 10) // H=2..42
	stuckAnchor := honestStuck[38].Momentum                                                                                            // Height == 40

	rmPrePin, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: envStuck.mp,
		NomStore:     envStuck.nomStore,
		AccountPool:  envStuck.ap,
		MomentumVM:   envStuck.mvm,
		SealVerifier: &staticAndProducerSealVerifier{expectedPub: envStuck.producer.pub},
		Params:       envStuck.params,
		Clock:        envStuck.clock,
	})
	if err != nil {
		t.Fatal(err)
	}
	if _, err := rmPrePin.ApplyBatch(context.Background(), makeNodeID(703), forgedStuck); err != nil || envStuck.mp.Height() != 39 {
		t.Fatalf("seed 38-block forged prefix: h=%d err=%v", envStuck.mp.Height(), err)
	}

	paramsStuck40, err := envStuck.params.With(func(c *common.ProtocolParamsConfig) {
		c.SunsetAnchor = common.SunsetAnchorCheckpoint{
			Enabled:       true,
			Height:        40,
			MomentumHash:  [32]byte(stuckAnchor.Hash),
			StateRoot:     [32]byte(stuckAnchor.StateRoot),
			CommitteeHash: committeeHash,
		}
	})
	if err != nil {
		t.Fatal(err)
	}
	rmPinned, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: envStuck.mp,
		NomStore:     envStuck.nomStore,
		AccountPool:  envStuck.ap,
		MomentumVM:   envStuck.mvm,
		SealVerifier: &staticAndProducerSealVerifier{expectedPub: envStuck.producer.pub},
		Params:       paramsStuck40,
		Clock:        envStuck.clock,
	})
	if err != nil {
		t.Fatal(err)
	}
	dlRecover := protocol.NewDownloader(protocol.DownloaderConfig{
		CurrentHead: func() (types.Hash, uint64) { return envStuck.mp.Hash(), envStuck.mp.Height() },
		HasMomentum: func(h types.Hash) bool {
			ms, rel := envStuck.mp.GetFrontierMomentumStore()
			if ms == nil {
				return false
			}
			defer rel()
			m, err := ms.ByHash(h)
			return err == nil && m != nil
		},
		ImportBatch: rmPinned.ApplyAttributedBatch,
		Quarantine:  rmPinned.Quarantine(),
		Params:      paramsStuck40,
		Clock:       envStuck.clock,
	})
	honestHashes := make(map[uint64]types.Hash, len(honestStuck))
	honestBlocks := make(map[types.Hash]*nom.DetailedMomentum, len(honestStuck))
	for _, dm := range honestStuck {
		honestHashes[dm.Momentum.Height] = dm.Momentum.Hash
		honestBlocks[dm.Momentum.Hash] = dm
	}
	honestOrigin := &mockSyncPeer{
		id:           makeNodeID(704),
		headHash:     honestStuck[len(honestStuck)-1].Momentum.Hash,
		headHeight:   42,
		hashesByNum:  honestHashes,
		blocksByHash: honestBlocks,
		dl:           dlRecover,
	}
	dlRecover.RegisterPeer(honestOrigin)
	if err := dlRecover.SynchroniseWith(context.Background(), honestOrigin); err != nil {
		t.Fatalf("SynchroniseWith(honestOrigin recovery from 38-block forged prefix): %v", err)
	}
	if envStuck.mp.Height() != 42 || envStuck.mp.Hash() != honestStuck[len(honestStuck)-1].Momentum.Hash {
		t.Fatalf("recovered chain = (h=%d, hash=%s), want (42, %s)",
			envStuck.mp.Height(), envStuck.mp.Hash(), honestStuck[len(honestStuck)-1].Momentum.Hash)
	}
	if rmPinned.Quarantine().IsQuarantined(honestOrigin.id) {
		t.Fatal("honestOrigin must NOT be quarantined during deep pre-anchor recovery")
	}
}

// TestPQ06_SunsetAnchor_LargeScaleSync_ShortHeaderReply_PreAnchorFetcherRefusal_AndDeepFinalityRecovery
// verifies all Round-4 regression & M-1 scale invariants:
//  1. Honest fresh sync through anchor.Height = 600 (> MaxBlockProcess=256 and > MaxHashFetch=512)
//     up to H = 605 completes cleanly without stalling at 256 staged blocks.
//  2. Far-anchor adaptive echo attack (anchor.Height = 600: echoes pinned hash at 600 on probe,
//     then serves forged 2'..599' + pinned 600) is caught before committing a single block (height stays 1).
//  3. Short header reply omitting anchor.Height (origin advertises head=40, passes probe at 40,
//     then replies to [2..40] with only 38 hashes [2..39]) is dropped immediately with 0 blocks imported.
//  4. Pre-anchor Fetcher gossip & Downloader SyncInfo/ReadyToProduce gate: while curH < anchor.Height,
//     Fetcher.Enqueue rejects direct children of head (ErrFetcherNotSynced), Fetcher.Notify returns 0,
//     SyncInfo().State stays SyncStateSyncing, and ReadyToProduce() is false.
//  5. Large-scale deep forged-prefix recovery (anchor.Height = 750, 520 forged blocks 2'..521' > 360
//     finality rollback window and > 256 batch size, with 360-block FinalityHook wired on MomentumPool):
//     RecoverPreAnchorChain streams <= 256-block chunks, rolls back 521 -> 1, and recovers cleanly to 755.
func TestPQ06_SunsetAnchor_LargeScaleSync_ShortHeaderReply_PreAnchorFetcherRefusal_AndDeepFinalityRecovery(t *testing.T) {
	t.Parallel()

	defaultCfg := common.AlphanetParams().Config()
	var committeeHash [32]byte
	committeeHash[0] = 0xe7

	newV3EnvWithParams := func(customParams *common.ProtocolParams) (*protoTestEnv, types.Hash) {
		e := newProtoTestEnvWith(t, nil, protoTestEnvOptions{
			params: customParams,
			extraGenesis: func(p *storage.Patch) {
				for _, item := range []struct {
					id   [32]byte
					name string
				}{
					{defaultCfg.DynamicPlasmaSporkID, "dp"},
					{defaultCfg.StateRootSporkID, "stateroot"},
				} {
					raw, _ := spork.ABI().PackVariable("sporkInfo", types.Hash(item.id), item.name, item.name, true, uint64(2))
					k := spork.SporkInfoKey(types.Hash(item.id))
					pref := chain.AccountStorePrefix(types.SporkContract)
					full := make([]byte, 0, len(pref)+1+len(k))
					full = append(full, pref[:]...)
					full = append(full, chain.PrefixAccountContractStorage)
					full = append(full, k[:]...)
					p.Put(full, raw)
				}
			},
		})
		v := e.nomStore.AcquireView()
		sr, err := smt.ComputeEphemeralStateRoot(v, nil)
		v.Release()
		if err != nil {
			t.Fatal(err)
		}
		return e, sr
	}

	// -------------------------------------------------------------------------
	// 1, 2, & 4. Fresh node at anchor.Height = 600 (> 256 and > 512):
	//    - Pre-anchor Fetcher gossip refused, SyncInfo != SyncDone, ReadyToProduce == false.
	//    - Far-anchor echoOrigin (2'..599' + 600) rejected with 0 blocks committed.
	//    - Honest sync through H = 605 succeeds with 0 stalls!
	// -------------------------------------------------------------------------
	env600, root600 := newV3EnvWithParams(nil)
	defer env600.close()

	honest605 := buildV3EmptyForkChain(t, env600.producer, env600.params.ChainIdentifier(), root600, env600.genesis, 604, 10) // H=2..605
	forged599 := buildV3EmptyForkChain(t, env600.producer, env600.params.ChainIdentifier(), root600, env600.genesis, 598, 13) // H=2'..599'
	anchor600 := honest605[598].Momentum                                                                                      // Height == 600
	if anchor600.Height != 600 {
		t.Fatalf("anchor600.Height = %d, want 600", anchor600.Height)
	}

	params600, err := env600.params.With(func(c *common.ProtocolParamsConfig) {
		c.SunsetAnchor = common.SunsetAnchorCheckpoint{
			Enabled:       true,
			Height:        600,
			MomentumHash:  [32]byte(anchor600.Hash),
			StateRoot:     [32]byte(anchor600.StateRoot),
			CommitteeHash: committeeHash,
		}
	})
	if err != nil {
		t.Fatal(err)
	}

	rm600, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: env600.mp,
		NomStore:     env600.nomStore,
		AccountPool:  env600.ap,
		MomentumVM:   env600.mvm,
		SealVerifier: &staticAndProducerSealVerifier{expectedPub: env600.producer.pub},
		Params:       params600,
		Clock:        env600.clock,
	})
	if err != nil {
		t.Fatal(err)
	}

	hasMom600 := func(h types.Hash) bool {
		ms, rel := env600.mp.GetFrontierMomentumStore()
		if ms == nil {
			return false
		}
		defer rel()
		m, err := ms.ByHash(h)
		return err == nil && m != nil
	}
	dl600 := protocol.NewDownloader(protocol.DownloaderConfig{
		CurrentHead:      func() (types.Hash, uint64) { return env600.mp.Hash(), env600.mp.Height() },
		HasMomentum:      hasMom600,
		ImportBatch:      rm600.ApplyAttributedBatch,
		RecoverPreAnchor: rm600.RecoverPreAnchorChain,
		Quarantine:       rm600.Quarantine(),
		Params:           params600,
		Clock:            env600.clock,
	})

	// (4) Pre-anchor SyncInfo, ReadyToProduce, and Fetcher gossip refusal:
	if info := dl600.SyncInfo(); info.State == protocol.SyncStateSyncDone || info.TargetHeight < 600 {
		t.Fatalf("pre-anchor SyncInfo = %+v, want State != SyncDone and TargetHeight >= 600", info)
	}
	if dl600.ReadyToProduce() {
		t.Fatal("ReadyToProduce() must be false while local height < SunsetAnchor.Height")
	}
	// Advance clock well past ProducerStallWindow (60s): ReadyToProduce() MUST STILL stay false below anchor!
	env600.clock.Advance(2 * protocol.ProducerStallWindow)
	if dl600.ReadyToProduce() {
		t.Fatal("ReadyToProduce() 60s stall fallback must still return false while local height < SunsetAnchor.Height")
	}
	var fetcherImports atomic.Int32
	ft600 := protocol.NewFetcher(protocol.FetcherConfig{
		IsSynced:    func() bool { return dl600.SyncInfo().State == protocol.SyncStateSyncDone },
		CurrentHead: func() (types.Hash, uint64) { return env600.mp.Hash(), env600.mp.Height() },
		HasMomentum: hasMom600,
		RequestBlocks: func(p2p.NodeID, []types.Hash) error {
			fetcherImports.Add(1)
			return nil
		},
		ImportBlock: func(ctx context.Context, origin p2p.NodeID, dm *nom.DetailedMomentum) error {
			fetcherImports.Add(1)
			_, err := rm600.ApplyBatch(ctx, origin, []*nom.DetailedMomentum{dm})
			return err
		},
		Params: params600,
		Clock:  env600.clock,
	})
	if ok, gErr := ft600.Enqueue(makeNodeID(801), forged599[0]); ok || !errors.Is(gErr, protocol.ErrFetcherNotSynced) {
		t.Fatalf("pre-anchor Fetcher.Enqueue(direct child H=2') = (%v, %v), want (false, ErrFetcherNotSynced)", ok, gErr)
	}
	if gotN := ft600.Notify(makeNodeID(801), []types.Hash{forged599[0].Momentum.Hash}); gotN != 0 || fetcherImports.Load() != 0 {
		t.Fatalf("pre-anchor Fetcher.Notify = %d (requests=%d), want 0", gotN, fetcherImports.Load())
	}

	// (2) Far-anchor adaptive echoOrigin (echoes pinned H=600 hash on probe, serves forged 2'..599' + 600):
	echo600Hashes := make(map[uint64]types.Hash, 600)
	echo600Blocks := make(map[types.Hash]*nom.DetailedMomentum, 600)
	for _, dm := range forged599 {
		echo600Hashes[dm.Momentum.Height] = dm.Momentum.Hash
		echo600Blocks[dm.Momentum.Hash] = dm
	}
	echo600Hashes[600] = anchor600.Hash
	echo600Blocks[anchor600.Hash] = honest605[598]
	echo600Peer := &mockSyncPeer{
		id:           makeNodeID(802),
		headHash:     anchor600.Hash,
		headHeight:   600,
		hashesByNum:  echo600Hashes,
		blocksByHash: echo600Blocks,
		dl:           dl600,
	}
	dl600.RegisterPeer(echo600Peer)
	if err := dl600.SynchroniseWith(context.Background(), echo600Peer); !errors.Is(err, protocol.ErrSyncOriginRejected) {
		t.Fatalf("SynchroniseWith(echo600Peer) = %v, want ErrSyncOriginRejected", err)
	}
	if env600.mp.Height() != 1 || !rm600.Quarantine().IsQuarantined(echo600Peer.id) {
		t.Fatalf("after echo600Peer attack: height=%d (want 1, 0 forged blocks committed!) quarantined=%v",
			env600.mp.Height(), rm600.Quarantine().IsQuarantined(echo600Peer.id))
	}

	// (3) Short header reply omitting anchor.Height (echoes probe at 600, then omits 600 on [514..600]):
	short600Peer := &mockSyncPeer{
		id:         makeNodeID(803),
		headHash:   anchor600.Hash,
		headHeight: 600,
		onReqHashesNum: func(from, count uint64) {
			if from == 600 && count == 1 {
				dl600.DeliverHashes(makeNodeID(803), []types.Hash{anchor600.Hash})
				return
			}
			// Truncate any range spanning 600 so height 600 is omitted!
			end := from + count - 1
			if end >= 600 {
				end = 599
			}
			var out []types.Hash
			for h := end; h >= from; h-- {
				out = append(out, forged599[h-2].Momentum.Hash)
				if h == from {
					break
				}
			}
			dl600.DeliverHashes(makeNodeID(803), out)
		},
		blocksByHash: echo600Blocks,
		dl:           dl600,
	}
	dl600.RegisterPeer(short600Peer)
	if err := dl600.SynchroniseWith(context.Background(), short600Peer); !errors.Is(err, protocol.ErrSyncOriginRejected) {
		t.Fatalf("SynchroniseWith(short600Peer omitting anchor height) = %v, want ErrSyncOriginRejected", err)
	}
	if env600.mp.Height() != 1 {
		t.Fatalf("height after short600Peer attack = %d, want 1", env600.mp.Height())
	}

	// (1) Honest fresh sync through anchor.Height = 600 up to H = 605 (> 256, > 512):
	honest605Hashes := make(map[uint64]types.Hash, len(honest605))
	honest605Blocks := make(map[types.Hash]*nom.DetailedMomentum, len(honest605))
	for _, dm := range honest605 {
		honest605Hashes[dm.Momentum.Height] = dm.Momentum.Hash
		honest605Blocks[dm.Momentum.Hash] = dm
	}
	honest605Peer := &mockSyncPeer{
		id:           makeNodeID(804),
		headHash:     honest605[len(honest605)-1].Momentum.Hash,
		headHeight:   605,
		hashesByNum:  honest605Hashes,
		blocksByHash: honest605Blocks,
		dl:           dl600,
	}
	dl600.RegisterPeer(honest605Peer)
	if err := dl600.SynchroniseWith(context.Background(), honest605Peer); err != nil {
		t.Fatalf("honest fresh sync through anchor=600 to H=605 failed: %v", err)
	}
	if env600.mp.Height() != 605 || env600.mp.Hash() != honest605[len(honest605)-1].Momentum.Hash {
		t.Fatalf("after honest 605 sync: got (h=%d, hash=%s), want 605", env600.mp.Height(), env600.mp.Hash())
	}
	if !dl600.ReadyToProduce() {
		t.Fatal("ReadyToProduce() must be true once synced past SunsetAnchor.Height")
	}

	// -------------------------------------------------------------------------
	// 5. Large-scale deep forged-prefix recovery (anchor.Height = 750, 520 forged
	//    blocks 2'..521' > 360 finality rollback window and > 256 batch size,
	//    with a 360-block FinalityHook installed on MomentumPool!):
	// -------------------------------------------------------------------------
	envDeepSeed, rootDeep := newV3EnvWithParams(nil)
	defer envDeepSeed.close()

	honest755 := buildV3EmptyForkChain(t, envDeepSeed.producer, envDeepSeed.params.ChainIdentifier(), rootDeep, envDeepSeed.genesis, 754, 10) // H=2..755
	forged520 := buildV3EmptyForkChain(t, envDeepSeed.producer, envDeepSeed.params.ChainIdentifier(), rootDeep, envDeepSeed.genesis, 520, 13) // H=2'..521'
	anchor750 := honest755[748].Momentum                                                                                                      // Height == 750
	if anchor750.Height != 750 {
		t.Fatalf("anchor750.Height = %d, want 750", anchor750.Height)
	}

	params750, err := envDeepSeed.params.With(func(c *common.ProtocolParamsConfig) {
		c.SunsetAnchor = common.SunsetAnchorCheckpoint{
			Enabled:       true,
			Height:        750,
			MomentumHash:  [32]byte(anchor750.Hash),
			StateRoot:     [32]byte(anchor750.StateRoot),
			CommitteeHash: committeeHash,
		}
	})
	if err != nil {
		t.Fatal(err)
	}

	// Build a node configured with params750 AND a live 360-block FinalityHook from the start,
	// seed 520 forged blocks 2'..521' (simulating unanchored pre-anchor state), and verify:
	//  (a) MomentumPool withholds FinalityWatermark advancement while curH (521) < anchor (750),
	//  (b) Downloader + RecoverPreAnchorChain streams <= 256-block chunks, rolls back 521 -> 1,
	//      and recovers cleanly onto honest755 (H = 755), advancing FinalizedHeight to 755 - 360 = 395!
	envDeep, rootDeep2 := newV3EnvWithParams(params750)
	defer envDeep.close()
	if rootDeep2 != rootDeep {
		t.Fatalf("root mismatch: %s vs %s", rootDeep2, rootDeep)
	}
	envDeep.mp.SetFinalityHook(func(frontierHeight uint64) uint64 {
		if frontierHeight <= 360 {
			return 0
		}
		return frontierHeight - 360
	})

	rmSeed, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: envDeep.mp,
		NomStore:     envDeep.nomStore,
		AccountPool:  envDeep.ap,
		MomentumVM:   envDeep.mvm,
		SealVerifier: &staticAndProducerSealVerifier{expectedPub: envDeep.producer.pub},
		Params:       envDeepSeed.params, // unpinned seed writer
		Clock:        envDeep.clock,
	})
	if err != nil {
		t.Fatal(err)
	}
	if _, err := rmSeed.ApplyBatch(context.Background(), makeNodeID(805), forged520); err != nil || envDeep.mp.Height() != 521 {
		t.Fatalf("seed 520-block forged prefix: h=%d err=%v", envDeep.mp.Height(), err)
	}
	if gotFin := envDeep.mp.FinalizedHeight(); gotFin != 0 {
		t.Fatalf("pre-anchor FinalizedHeight at h=521 (< anchor 750) = %d, want 0 (must not lock unanchored branch!)", gotFin)
	}

	rmDeep, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: envDeep.mp,
		NomStore:     envDeep.nomStore,
		AccountPool:  envDeep.ap,
		MomentumVM:   envDeep.mvm,
		SealVerifier: &staticAndProducerSealVerifier{expectedPub: envDeep.producer.pub},
		Params:       params750,
		Clock:        envDeep.clock,
	})
	if err != nil {
		t.Fatal(err)
	}

	var (
		streamedChunks    atomic.Int32
		insertedEvents    atomic.Int32
		deletedEvents     atomic.Int32
		notifiedMidStream atomic.Bool
	)
	envDeep.mp.RegisterListener(&countingChainListener{
		onInsert: func(*nom.Momentum) { insertedEvents.Add(1) },
		onDelete: func(*nom.Momentum) { deletedEvents.Add(1) },
	})
	dlDeep := protocol.NewDownloader(protocol.DownloaderConfig{
		CurrentHead: func() (types.Hash, uint64) { return envDeep.mp.Hash(), envDeep.mp.Height() },
		HasMomentum: func(h types.Hash) bool {
			ms, rel := envDeep.mp.GetFrontierMomentumStore()
			if ms == nil {
				return false
			}
			defer rel()
			m, err := ms.ByHash(h)
			return err == nil && m != nil
		},
		ImportBatch: rmDeep.ApplyAttributedBatch,
		RecoverPreAnchor: func(ctx context.Context, session p2p.NodeID, forkHH types.HashHeight, anchorMom *nom.Momentum, nextChunk func() ([]protocol.AttributedMomentum, error)) (protocol.ReorgOutcome, error) {
			return rmDeep.RecoverPreAnchorChain(ctx, session, forkHH, anchorMom, func() ([]protocol.AttributedMomentum, error) {
				if streamedChunks.Load() >= 1 && insertedEvents.Load() > 0 && deletedEvents.Load() == 520 {
					notifiedMidStream.Store(true)
				}
				items, cErr := nextChunk()
				if len(items) > 0 {
					streamedChunks.Add(1)
					if len(items) > protocol.MaxBlockProcess {
						t.Errorf("streamed chunk size %d exceeds MaxBlockProcess (%d)", len(items), protocol.MaxBlockProcess)
					}
				}
				return items, cErr
			})
		},
		Quarantine: rmDeep.Quarantine(),
		Params:     params750,
		Clock:      envDeep.clock,
	})

	honest755Hashes := make(map[uint64]types.Hash, len(honest755))
	honest755Blocks := make(map[types.Hash]*nom.DetailedMomentum, len(honest755))
	for _, dm := range honest755 {
		honest755Hashes[dm.Momentum.Height] = dm.Momentum.Hash
		honest755Blocks[dm.Momentum.Hash] = dm
	}
	honest755Peer := &mockSyncPeer{
		id:           makeNodeID(806),
		headHash:     honest755[len(honest755)-1].Momentum.Hash,
		headHeight:   755,
		hashesByNum:  honest755Hashes,
		blocksByHash: honest755Blocks,
		dl:           dlDeep,
	}
	dlDeep.RegisterPeer(honest755Peer)
	if err := dlDeep.SynchroniseWith(context.Background(), honest755Peer); err != nil {
		t.Fatalf("deep pre-anchor recovery from 520-block forged prefix (anchor=750) failed: %v", err)
	}
	if envDeep.mp.Height() != 755 || envDeep.mp.Hash() != honest755[len(honest755)-1].Momentum.Hash {
		t.Fatalf("recovered chain = (h=%d, hash=%s), want (755, %s)",
			envDeep.mp.Height(), envDeep.mp.Hash(), honest755[len(honest755)-1].Momentum.Hash)
	}
	if streamedChunks.Load() < 3 {
		t.Fatalf("expected >= 3 streamed 256-block chunks for 749 pre-anchor blocks, got %d", streamedChunks.Load())
	}
	if !notifiedMidStream.Load() {
		t.Fatalf("expected per-chunk InsertMomentum/DeleteMomentum notifications before final chunk (inserted=%d deleted=%d)",
			insertedEvents.Load(), deletedEvents.Load())
	}
	if gotFin := envDeep.mp.FinalizedHeight(); gotFin != 755-360 {
		t.Fatalf("post-anchor FinalizedHeight at h=755 = %d, want %d", gotFin, 755-360)
	}
	// Once ourHeight >= anchor.Height (755 >= 750), RecoverPreAnchorChain MUST refuse any fork below 750!
	if _, postErr := rmDeep.RecoverPreAnchorChain(
		context.Background(),
		makeNodeID(807),
		envDeep.genesis.Identifier(),
		anchor750,
		func() ([]protocol.AttributedMomentum, error) { return nil, nil },
	); !errors.Is(postErr, protocol.ErrSunsetAnchorRollback) {
		t.Fatalf("post-anchor RecoverPreAnchorChain(fork=1 < 750) = %v, want ErrSunsetAnchorRollback", postErr)
	}
}

type countingChainListener struct {
	onInsert func(*nom.Momentum)
	onDelete func(*nom.Momentum)
}

func (l *countingChainListener) InsertMomentum(m *nom.Momentum) {
	if l.onInsert != nil {
		l.onInsert(m)
	}
}

func (l *countingChainListener) DeleteMomentum(m *nom.Momentum) {
	if l.onDelete != nil {
		l.onDelete(m)
	}
}
