package node

import (
	"context"
	"encoding/binary"
	"errors"
	"os"
	"path/filepath"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/election"
	"github.com/0x3639/go-zenon-v1/internal/consensus/points"
	"github.com/0x3639/go-zenon-v1/internal/genesis"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/storage/pebble"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/wallet"
)

type rollbackTestFixture struct {
	dataDir   string
	genCfg    *genesis.GenesisConfig
	pillar    *wallet.KeyPair
	spork     *wallet.KeyPair
	alice     *wallet.KeyPair
	bob       *wallet.KeyPair
	genesisTs int64
	hashes    map[uint64]types.Hash
	balances  map[uint64]common.Uint256 // alice ZNN balance after each height
	lastSlot  uint64
}

func newRollbackTestFixture(t *testing.T, targetHeight uint64, sendAtHeights map[uint64]uint64) *rollbackTestFixture {
	t.Helper()

	dir := t.TempDir()
	pillarKP := NewDeterministicKeyPair(0x11)
	sporkKP := NewDeterministicKeyPair(0x22)
	aliceKP := NewDeterministicKeyPair(0x33)
	bobKP := NewDeterministicKeyPair(0x44)
	genesisTs := int64(1_700_000_000)

	genCfg, err := BuildTestGenesis(777, genesisTs, []*wallet.KeyPair{pillarKP}, sporkKP, []*wallet.KeyPair{aliceKP, bobKP}, nil)
	if err != nil {
		t.Fatalf("BuildTestGenesis: %v", err)
	}

	clk := common.NewMockClock(time.Unix(genesisTs, 0).UTC())
	mn, err := NewMockNode(context.Background(), MockNodeOptions{
		Name:          "rollback-fixture",
		DataPath:      dir,
		GenesisConfig: genCfg,
		ProducerKey:   pillarKP,
		Clock:         clk,
		DisableP2P:    true,
		EnableRPC:     false,
	})
	if err != nil {
		t.Fatalf("NewMockNode: %v", err)
	}

	fx := &rollbackTestFixture{
		dataDir:   dir,
		genCfg:    genCfg,
		pillar:    pillarKP,
		spork:     sporkKP,
		alice:     aliceKP,
		bob:       bobKP,
		genesisTs: genesisTs,
		hashes:    make(map[uint64]types.Hash, targetHeight),
		balances:  make(map[uint64]common.Uint256, targetHeight),
	}

	readAliceZNN := func(n *Node) common.Uint256 {
		as, rel := n.AccountPool().GetFrontierAccountStore(aliceKP.Address)
		defer rel()
		bal, bErr := as.GetBalance(types.ZnnTokenStandard)
		if bErr != nil {
			t.Fatalf("GetBalance: %v", bErr)
		}
		return bal
	}

	fx.hashes[1] = mn.MomentumPool().Hash()
	fx.balances[1] = readAliceZNN(mn.Node)

	ctx := context.Background()
	slotTs := uint64(genesisTs)
	for h := uint64(2); h <= targetHeight; h++ {
		if amt, ok := sendAtHeights[h]; ok {
			blk, err := mn.BuildSignedUserSend(aliceKP, bobKP.Address, types.ZnnTokenStandard, common.FromUint64(amt), nil, 21000)
			if err != nil {
				t.Fatalf("BuildSignedUserSend at h=%d: %v", h, err)
			}
			if err := mn.submitExternalTx(ctx, blk); err != nil {
				t.Fatalf("submitExternalTx at h=%d: %v", h, err)
			}
		}

		slotTs += election.DefaultBlockTimeSec
		clk.Set(time.Unix(int64(slotTs)+1, 0).UTC())
		res, err := mn.ProduceSlotAt(ctx, slotTs)
		if err != nil {
			t.Fatalf("ProduceSlotAt(h=%d ts=%d): %v", h, slotTs, err)
		}
		if res == nil || res.Detailed == nil || res.Detailed.Momentum == nil || res.Detailed.Momentum.Height != h {
			t.Fatalf("ProduceSlotAt(h=%d): unexpected result %+v", h, res)
		}
		fx.hashes[h] = res.Detailed.Momentum.Hash
		fx.balances[h] = readAliceZNN(mn.Node)
		fx.lastSlot = slotTs
	}

	// Materialize period points & elections into consensusDB for completed ticks.
	ms, rel := mn.MomentumPool().GetFrontierMomentumStore()
	if ms != nil {
		ticker := mn.Consensus().EpochTicker()
		if lastTick, err := ticker.ToTick(fx.lastSlot); err == nil {
			for tick := uint64(0); tick <= lastTick; tick++ {
				if _, err := mn.PointStore().GetPeriodPoint(ms, tick); err != nil {
					rel()
					t.Fatalf("GetPeriodPoint(%d): %v", tick, err)
				}
			}
		}
		rel()
	}

	if err := mn.Stop(); err != nil {
		t.Fatalf("Stop fixture node: %v", err)
	}
	return fx
}

func testRollbackConfig(dataDir string) *Config {
	cfg := DefaultConfig()
	cfg.DataPath = dataDir
	cfg.SharedCacheBytes = 4 << 20
	return cfg
}

func TestRollbackEndToEndStateBalancesConsensusAndRestart(t *testing.T) {
	// Produce 35 momentums (crosses tick 0 -> tick 1 at 300s = 30 slots),
	// with user sends at heights 5, 10, 20, 30 so balances mutate across heights.
	fx := newRollbackTestFixture(t, 35, map[uint64]uint64{
		5:  1_000,
		10: 2_000,
		20: 4_000,
		30: 8_000,
	})

	// 1. Dry-run to height 12 must validate everything and mutate nothing.
	dryRes, err := Rollback(context.Background(), testRollbackConfig(fx.dataDir), RollbackOptions{
		TargetHeight: 12,
		DryRun:       true,
	})
	if err != nil {
		t.Fatalf("Rollback dry-run: %v", err)
	}
	if !dryRes.DryRun || dryRes.NoOp || dryRes.FromHeight != 35 || dryRes.TargetHeight != 12 ||
		dryRes.CurrentHeight != 35 || dryRes.RolledBack != 0 || dryRes.TargetHash != fx.hashes[12] ||
		dryRes.CacheAction != CacheActionPopped || dryRes.ConsensusAction != ConsensusActionPruned {
		t.Fatalf("unexpected dry-run result: %+v", dryRes)
	}

	// 2. Real rollback using --blocks 23 (35 -> 12) with small chunk size (5) and compaction.
	var progressSteps []RollbackProgress
	res, err := Rollback(context.Background(), testRollbackConfig(fx.dataDir), RollbackOptions{
		Blocks:    23,
		ChunkSize: 5,
		Compact:   true,
		OnProgress: func(p RollbackProgress) {
			progressSteps = append(progressSteps, p)
		},
	})
	if err != nil {
		t.Fatalf("Rollback(blocks=23): %v", err)
	}
	if res.FromHeight != 35 || res.TargetHeight != 12 || res.CurrentHeight != 12 ||
		res.CurrentHash != fx.hashes[12] || res.RolledBack != 23 || res.ChunksCompleted != 5 ||
		res.CacheAction != CacheActionPopped || res.CacheFromHeight != 35 || res.CacheToHeight != 12 ||
		res.ConsensusAction != ConsensusActionPruned || !res.Compacted {
		t.Fatalf("unexpected rollback result: %+v", res)
	}
	if len(progressSteps) != 5 || progressSteps[len(progressSteps)-1].CurrentHeight != 12 {
		t.Fatalf("unexpected progress callbacks: %+v", progressSteps)
	}

	// Verify consensus DB pruned tick 0 (unfinished at height 12, ts = T0 + 110s < T0 + 300s),
	// while keeping hash-keyed ElectionStore entries intact.
	consDB, err := pebble.Open(filepath.Join(fx.dataDir, "consensus"), pebble.Config{ReadOnly: true})
	if err != nil {
		t.Fatalf("open consensus DB: %v", err)
	}
	pk0 := points.PeriodPointKey(0)
	if _, closer, err := consDB.Get(pk0[:]); !errors.Is(err, pebble.ErrNotFound) {
		if closer != nil {
			_ = closer.Close()
		}
		t.Fatalf("period point tick 0 still present after rollback to height 12: err=%v", err)
	}
	_ = consDB.Close()

	// 3. Re-running rollback to height 12 is a clean no-op.
	noopRes, err := Rollback(context.Background(), testRollbackConfig(fx.dataDir), RollbackOptions{
		TargetHeight: 12,
	})
	if err != nil {
		t.Fatalf("no-op Rollback(12): %v", err)
	}
	if !noopRes.NoOp || noopRes.RolledBack != 0 || noopRes.CurrentHeight != 12 {
		t.Fatalf("unexpected no-op result: %+v", noopRes)
	}

	// 4. Restart a real MockNode WITHOUT GenesisFile, verify exact height 12,
	//    exact Alice balance at height 12, ChainCache at height 12, AND produce
	//    a brand new momentum 13' on a diverging branch!
	clk := common.NewMockClock(time.Unix(fx.genesisTs+120, 0).UTC())
	reopened, err := NewMockNode(context.Background(), MockNodeOptions{
		Name:        "reopened",
		DataPath:    fx.dataDir,
		ProducerKey: fx.pillar,
		Clock:       clk,
		DisableP2P:  true,
		EnableRPC:   false,
	})
	if err != nil {
		t.Fatalf("restart MockNode after rollback: %v", err)
	}
	defer func() { _ = reopened.Stop() }()

	if reopened.MomentumPool().Height() != 12 || reopened.MomentumPool().Hash() != fx.hashes[12] {
		t.Fatalf("reopened frontier = (%d, %s), want (12, %s)",
			reopened.MomentumPool().Height(), reopened.MomentumPool().Hash(), fx.hashes[12])
	}
	if reopened.ChainCache().Height() != 12 || reopened.ChainCache().Hash() != fx.hashes[12] {
		t.Fatalf("reopened ChainCache = (%d, %s), want (12, %s)",
			reopened.ChainCache().Height(), reopened.ChainCache().Hash(), fx.hashes[12])
	}
	as, rel := reopened.AccountPool().GetFrontierAccountStore(fx.alice.Address)
	gotBal, err := as.GetBalance(types.ZnnTokenStandard)
	rel()
	if err != nil {
		t.Fatalf("GetBalance after rollback: %v", err)
	}
	if gotBal != fx.balances[12] {
		t.Fatalf("alice ZNN balance at height 12 = %s, want %s", gotBal, fx.balances[12])
	}

	// Produce height 13 on a new slot timestamp (diverging from original height 13).
	newSlot := uint64(fx.genesisTs) + 20*election.DefaultBlockTimeSec
	clk.Set(time.Unix(int64(newSlot)+1, 0).UTC())
	prod, err := reopened.ProduceSlotAt(context.Background(), newSlot)
	if err != nil {
		t.Fatalf("ProduceSlotAt new height 13: %v", err)
	}
	if prod == nil || prod.Detailed == nil || prod.Detailed.Momentum == nil ||
		prod.Detailed.Momentum.Height != 13 || prod.Detailed.Momentum.Hash == fx.hashes[13] {
		t.Fatalf("expected new diverging height 13 momentum, got %+v", prod)
	}
}

func TestRollbackDeepExceedingCacheWindowResetAndRebuild(t *testing.T) {
	// Produce 115 momentums (> cache.RollbackCacheSize = 100).
	fx := newRollbackTestFixture(t, 115, map[uint64]uint64{
		3:   500,
		110: 9_000,
	})

	// 1. Dry-run to height 5 (110 blocks > 100 cache window) plans CacheActionReset.
	dryReset, err := Rollback(context.Background(), testRollbackConfig(fx.dataDir), RollbackOptions{
		TargetHeight: 5,
		DryRun:       true,
	})
	if err != nil {
		t.Fatalf("dry-run reset: %v", err)
	}
	if dryReset.CacheAction != CacheActionReset || dryReset.CacheFromHeight != 115 || dryReset.CacheToHeight != 0 {
		t.Fatalf("dry-run cache plan = (%s, %d -> %d), want (reset, 115 -> 0)",
			dryReset.CacheAction, dryReset.CacheFromHeight, dryReset.CacheToHeight)
	}

	// Dry-run with RebuildCache=true plans CacheActionRebuilt.
	dryRebuild, err := Rollback(context.Background(), testRollbackConfig(fx.dataDir), RollbackOptions{
		TargetHeight: 5,
		DryRun:       true,
		RebuildCache: true,
	})
	if err != nil {
		t.Fatalf("dry-run rebuild: %v", err)
	}
	if dryRebuild.CacheAction != CacheActionRebuilt || dryRebuild.CacheToHeight != 5 {
		t.Fatalf("dry-run rebuild plan = (%s, to %d), want (rebuilt, 5)",
			dryRebuild.CacheAction, dryRebuild.CacheToHeight)
	}

	// 2. Roll back 115 -> 5 without RebuildCache: cache resets to 0 and next Node.Start rebuilds automatically.
	res, err := Rollback(context.Background(), testRollbackConfig(fx.dataDir), RollbackOptions{
		TargetHeight: 5,
		ChunkSize:    17,
	})
	if err != nil {
		t.Fatalf("Rollback(115 -> 5): %v", err)
	}
	if res.CurrentHeight != 5 || res.CurrentHash != fx.hashes[5] ||
		res.CacheAction != CacheActionReset || res.CacheToHeight != 0 {
		t.Fatalf("unexpected deep rollback result: %+v", res)
	}

	// Starting MockNode automatically rebuilds ChainCache to height 5!
	mn, err := NewMockNode(context.Background(), MockNodeOptions{
		Name:       "post-deep-rollback",
		DataPath:   fx.dataDir,
		DisableP2P: true,
	})
	if err != nil {
		t.Fatalf("NewMockNode after deep rollback: %v", err)
	}
	if mn.MomentumPool().Height() != 5 || mn.ChainCache().Height() != 5 || mn.ChainCache().Hash() != fx.hashes[5] {
		_ = mn.Stop()
		t.Fatalf("after auto-rebuild: mp=%d cache=(%d,%s) want 5/%s",
			mn.MomentumPool().Height(), mn.ChainCache().Height(), mn.ChainCache().Hash(), fx.hashes[5])
	}
	if err := mn.Stop(); err != nil {
		t.Fatalf("Stop: %v", err)
	}

	// 3. Roll all the way back to height 1 (genesis) with RebuildCache=true and restart!
	// First reset cache artificially so we exercise RebuildCache=true from empty cache too.
	cacheDB, err := pebble.Open(filepath.Join(fx.dataDir, "cache"), pebble.DefaultConfig(nil))
	if err != nil {
		t.Fatalf("open cache DB: %v", err)
	}
	cc, err := cache.NewChainCache(cacheDB.AsKVEngine())
	if err != nil {
		_ = cacheDB.Close()
		t.Fatalf("NewChainCache: %v", err)
	}
	if err := cc.Reset(); err != nil {
		t.Fatalf("cc.Reset: %v", err)
	}
	_ = cc.Close()
	_ = cacheDB.Close()

	resGen, err := Rollback(context.Background(), testRollbackConfig(fx.dataDir), RollbackOptions{
		TargetHeight: 1,
		RebuildCache: true,
	})
	if err != nil {
		t.Fatalf("Rollback(5 -> 1): %v", err)
	}
	if resGen.CurrentHeight != 1 || resGen.CurrentHash != fx.hashes[1] ||
		resGen.CacheAction != CacheActionRebuilt || resGen.CacheToHeight != 1 {
		t.Fatalf("unexpected genesis rollback result: %+v", resGen)
	}

	// Restart at height 1 with explicit GenesisConfig to confirm genesis binding & invariants pass!
	mnGen, err := NewMockNode(context.Background(), MockNodeOptions{
		Name:          "at-genesis",
		DataPath:      fx.dataDir,
		GenesisConfig: fx.genCfg,
		DisableP2P:    true,
	})
	if err != nil {
		t.Fatalf("restart at genesis height 1: %v", err)
	}
	defer func() { _ = mnGen.Stop() }()
	if mnGen.MomentumPool().Height() != 1 || mnGen.MomentumPool().Hash() != fx.hashes[1] {
		t.Fatalf("genesis frontier = (%d, %s), want (1, %s)",
			mnGen.MomentumPool().Height(), mnGen.MomentumPool().Hash(), fx.hashes[1])
	}
}

func TestRollbackCachePrefixPreservedAndDivergedReset(t *testing.T) {
	fx := newRollbackTestFixture(t, 12, nil)

	// Pop cache ahead of time to height 4 (a valid prefix of target height 8).
	cacheDB, err := pebble.Open(filepath.Join(fx.dataDir, "cache"), pebble.DefaultConfig(nil))
	if err != nil {
		t.Fatalf("open cache DB: %v", err)
	}
	cc, err := cache.NewChainCache(cacheDB.AsKVEngine())
	if err != nil {
		_ = cacheDB.Close()
		t.Fatalf("NewChainCache: %v", err)
	}
	if err := cc.PopTo(4); err != nil {
		t.Fatalf("cache PopTo(4): %v", err)
	}
	_ = cc.Close()
	_ = cacheDB.Close()

	res, err := Rollback(context.Background(), testRollbackConfig(fx.dataDir), RollbackOptions{
		TargetHeight: 8,
	})
	if err != nil {
		t.Fatalf("Rollback(12 -> 8): %v", err)
	}
	if res.CacheAction != CacheActionKeptPrefix || res.CacheFromHeight != 4 || res.CacheToHeight != 4 {
		t.Fatalf("expected kept-prefix at height 4, got (%s, %d -> %d)",
			res.CacheAction, res.CacheFromHeight, res.CacheToHeight)
	}

	// Now corrupt cache by adding a diverging height 5 with wrong hash, and roll back 8 -> 6.
	cacheDB, err = pebble.Open(filepath.Join(fx.dataDir, "cache"), pebble.DefaultConfig(nil))
	if err != nil {
		t.Fatalf("reopen cache DB: %v", err)
	}
	cc, err = cache.NewChainCache(cacheDB.AsKVEngine())
	if err != nil {
		_ = cacheDB.Close()
		t.Fatalf("NewChainCache: %v", err)
	}
	var badHash types.Hash
	badHash[0] = 0xde
	badHash[1] = 0xad
	if err := cc.Add(5, badHash, storage.NewPatch()); err != nil {
		t.Fatalf("cache Add diverging height 5: %v", err)
	}
	_ = cc.Close()
	_ = cacheDB.Close()

	resDiv, err := Rollback(context.Background(), testRollbackConfig(fx.dataDir), RollbackOptions{
		TargetHeight: 6,
	})
	if err != nil {
		t.Fatalf("Rollback(8 -> 6) with diverged cache: %v", err)
	}
	if resDiv.CacheAction != CacheActionReset || resDiv.CacheToHeight != 0 {
		t.Fatalf("expected diverged cache reset, got (%s, to %d)", resDiv.CacheAction, resDiv.CacheToHeight)
	}
}

func TestRollbackCancellationResumesCleanly(t *testing.T) {
	fx := newRollbackTestFixture(t, 20, nil)

	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	// Cancel right after the first chunk (20 -> 16).
	partialRes, err := Rollback(ctx, testRollbackConfig(fx.dataDir), RollbackOptions{
		TargetHeight: 4,
		ChunkSize:    4,
		OnProgress: func(p RollbackProgress) {
			if p.ChunksCompleted == 1 {
				cancel()
			}
		},
	})
	if !errors.Is(err, context.Canceled) {
		t.Fatalf("expected context.Canceled, got %v", err)
	}
	if partialRes == nil || partialRes.CurrentHeight != 16 || partialRes.CurrentHash != fx.hashes[16] ||
		partialRes.RolledBack != 4 || partialRes.ChunksCompleted != 1 {
		t.Fatalf("unexpected partial result on cancel: %+v", partialRes)
	}

	// Re-run with same target height 4 -> resumes cleanly from 16 -> 4.
	resumed, err := Rollback(context.Background(), testRollbackConfig(fx.dataDir), RollbackOptions{
		TargetHeight: 4,
		ChunkSize:    4,
	})
	if err != nil {
		t.Fatalf("resumed Rollback(16 -> 4): %v", err)
	}
	if resumed.FromHeight != 16 || resumed.CurrentHeight != 4 || resumed.CurrentHash != fx.hashes[4] ||
		resumed.RolledBack != 12 || resumed.ChunksCompleted != 3 || resumed.CacheAction != CacheActionPopped {
		t.Fatalf("unexpected resumed result: %+v", resumed)
	}
}

func TestRollbackSafetyGuardsAndErrors(t *testing.T) {
	t.Run("missing_data_dir_not_created", func(t *testing.T) {
		missing := filepath.Join(t.TempDir(), "does-not-exist")
		_, err := Rollback(context.Background(), testRollbackConfig(missing), RollbackOptions{TargetHeight: 1})
		if !errors.Is(err, ErrNoChainData) {
			t.Fatalf("missing dir err = %v, want ErrNoChainData", err)
		}
		if _, statErr := os.Stat(missing); !errors.Is(statErr, os.ErrNotExist) {
			t.Fatalf("Rollback created missing directory %q!", missing)
		}
	})

	t.Run("missing_nom_subdir", func(t *testing.T) {
		dir := t.TempDir()
		_, err := Rollback(context.Background(), testRollbackConfig(dir), RollbackOptions{TargetHeight: 1})
		if !errors.Is(err, ErrNoChainData) {
			t.Fatalf("missing nom dir err = %v, want ErrNoChainData", err)
		}
		if _, statErr := os.Stat(filepath.Join(dir, LockFilename)); !errors.Is(statErr, os.ErrNotExist) {
			t.Fatalf("Rollback created .lock in directory without nom DB!")
		}
	})

	t.Run("empty_nom_db", func(t *testing.T) {
		dir := t.TempDir()
		nomDB, err := pebble.Open(filepath.Join(dir, "nom"), pebble.DefaultConfig(nil))
		if err != nil {
			t.Fatalf("open empty nom DB: %v", err)
		}
		_ = nomDB.Close()

		_, err = Rollback(context.Background(), testRollbackConfig(dir), RollbackOptions{TargetHeight: 1})
		if !errors.Is(err, ErrEmptyChain) {
			t.Fatalf("empty nom err = %v, want ErrEmptyChain", err)
		}
	})

	t.Run("refuses_while_node_running", func(t *testing.T) {
		dir := t.TempDir()
		p1 := NewDeterministicKeyPair(0x61)
		sporkKP := NewDeterministicKeyPair(0x62)
		genCfg, err := BuildTestGenesis(888, 1_700_000_000, []*wallet.KeyPair{p1}, sporkKP, nil, nil)
		if err != nil {
			t.Fatalf("BuildTestGenesis: %v", err)
		}
		mn, err := NewMockNode(context.Background(), MockNodeOptions{
			Name:          "locked-node",
			DataPath:      dir,
			GenesisConfig: genCfg,
			DisableP2P:    true,
		})
		if err != nil {
			t.Fatalf("NewMockNode: %v", err)
		}
		defer func() { _ = mn.Stop() }()

		for _, dry := range []bool{false, true} {
			_, err := Rollback(context.Background(), testRollbackConfig(dir), RollbackOptions{
				TargetHeight: 1,
				DryRun:       dry,
			})
			if !errors.Is(err, ErrDataDirLocked) {
				t.Fatalf("dry=%v locked node err = %v, want ErrDataDirLocked", dry, err)
			}
		}
	})

	t.Run("option_and_bound_validation", func(t *testing.T) {
		fx := newRollbackTestFixture(t, 5, nil)
		cfg := testRollbackConfig(fx.dataDir)

		if _, err := Rollback(context.Background(), nil, RollbackOptions{TargetHeight: 1}); !errors.Is(err, ErrInvalidConfig) {
			t.Fatalf("nil cfg err = %v, want ErrInvalidConfig", err)
		}
		if _, err := Rollback(context.Background(), cfg, RollbackOptions{}); !errors.Is(err, ErrInvalidRollbackTarget) {
			t.Fatalf("empty opts err = %v, want ErrInvalidRollbackTarget", err)
		}
		if _, err := Rollback(context.Background(), cfg, RollbackOptions{TargetHeight: 2, Blocks: 1}); !errors.Is(err, ErrInvalidRollbackTarget) {
			t.Fatalf("both target and blocks err = %v, want ErrInvalidRollbackTarget", err)
		}
		if _, err := Rollback(context.Background(), cfg, RollbackOptions{TargetHeight: 2, ChunkSize: MaxRollbackChunkSize + 1}); !errors.Is(err, ErrInvalidRollbackTarget) {
			t.Fatalf("oversized chunk err = %v, want ErrInvalidRollbackTarget", err)
		}
		if _, err := Rollback(context.Background(), cfg, RollbackOptions{Blocks: 5}); !errors.Is(err, ErrInvalidRollbackTarget) {
			t.Fatalf("blocks == height err = %v, want ErrInvalidRollbackTarget", err)
		}
		if _, err := Rollback(context.Background(), cfg, RollbackOptions{TargetHeight: 6}); !errors.Is(err, ErrRollbackTargetAboveFrontier) {
			t.Fatalf("target > height err = %v, want ErrRollbackTargetAboveFrontier", err)
		}
	})

	t.Run("preflight_corrupt_patch_leaves_nom_unmodified", func(t *testing.T) {
		fx := newRollbackTestFixture(t, 8, nil)

		// Delete rollback patch [0x77] for height 5 in nom DB.
		nomDB, err := pebble.Open(filepath.Join(fx.dataDir, "nom"), pebble.DefaultConfig(nil))
		if err != nil {
			t.Fatalf("open nom DB: %v", err)
		}
		var rk [9]byte
		rk[0] = storage.PrefixRollback
		binary.BigEndian.PutUint64(rk[1:9], 5)
		b := nomDB.NewBatch()
		if err := b.Delete(rk[:]); err != nil {
			t.Fatalf("Delete rollback patch 5: %v", err)
		}
		if err := b.Commit(true); err != nil {
			t.Fatalf("Commit: %v", err)
		}
		_ = b.Close()
		_ = nomDB.Close()

		// Attempting rollback to height 2 (chunkSize 2) MUST fail in pre-flight BEFORE popping 8->6!
		if _, err := Rollback(context.Background(), testRollbackConfig(fx.dataDir), RollbackOptions{
			TargetHeight: 2,
			ChunkSize:    2,
		}); !errors.Is(err, storage.ErrNotFound) {
			t.Fatalf("missing patch preflight err = %v, want ErrNotFound", err)
		}

		// Confirm frontier is still untouched at height 8!
		nomDB, err = pebble.Open(filepath.Join(fx.dataDir, "nom"), pebble.Config{ReadOnly: true})
		if err != nil {
			t.Fatalf("reopen nom DB: %v", err)
		}
		vs, err := storage.NewVersionedStore(nomDB.AsKVEngine(), nomVersionedOptions(nil))
		if err != nil {
			_ = nomDB.Close()
			t.Fatalf("NewVersionedStore: %v", err)
		}
		if vs.Height() != 8 || vs.Frontier().Hash != fx.hashes[8] {
			t.Fatalf("frontier mutated on preflight failure: (%d, %s), want (8, %s)",
				vs.Height(), vs.Frontier().Hash, fx.hashes[8])
		}
		_ = vs.Close()
		_ = nomDB.Close()
	})
}
