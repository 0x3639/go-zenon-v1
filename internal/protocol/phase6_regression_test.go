package protocol_test

import (
	"context"
	"errors"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
	"github.com/0x3639/go-zenon-v1/internal/protocol/pipeline"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

func TestPhase6_P6_01_02_03_CapacityReservationNoOrphansAndHoLNoDeadlock(t *testing.T) {
	clk := common.NewMockClock(time.Unix(int64(protoTestGenesisTs+5000), 0).UTC())
	const totalNew = 2400 // exceeds BlockThrottleThreshold (2048)

	genHash := makeHash(1)
	hashesByNum := make(map[uint64]types.Hash, totalNew)
	blocksByHash := make(map[types.Hash]*nom.DetailedMomentum, totalNew)
	prev := genHash
	for h := uint64(2); h <= 1+totalNew; h++ {
		mh := makeHash(100_000 + h)
		dm := &nom.DetailedMomentum{
			Momentum: &nom.Momentum{
				Height:       h,
				PreviousHash: prev,
				Hash:         mh,
			},
		}
		hashesByNum[h] = mh
		blocksByHash[mh] = dm
		prev = mh
	}

	var (
		headMu sync.Mutex
		curH   uint64 = 1
		curHsh        = genHash
		canon         = map[types.Hash]bool{genHash: true}
	)

	var dl *protocol.Downloader
	dl = protocol.NewDownloader(protocol.DownloaderConfig{
		CurrentHead: func() (types.Hash, uint64) {
			headMu.Lock()
			defer headMu.Unlock()
			return curHsh, curH
		},
		HasMomentum: func(h types.Hash) bool {
			headMu.Lock()
			defer headMu.Unlock()
			return canon[h]
		},
		ImportBatch: func(_ context.Context, _ p2p.NodeID, batch []*nom.DetailedMomentum) (protocol.ReorgOutcome, error) {
			headMu.Lock()
			defer headMu.Unlock()
			for _, dm := range batch {
				if dm.Momentum.Height != curH+1 || dm.Momentum.PreviousHash != curHsh {
					return protocol.ReorgOutcome{}, protocol.ErrBatchNonContiguous
				}
				curH = dm.Momentum.Height
				curHsh = dm.Momentum.Hash
				canon[curHsh] = true
			}
			return protocol.ReorgOutcome{
				Imported:  len(batch),
				NewHeight: curH,
				NewHash:   curHsh,
			}, nil
		},
		Clock: clk,
	})

	// Delay height 130 (right after origin verification chunk 2..129) on first request
	// so helpers fill blockCache >= BlockThrottleThreshold (2,048), proving P6-03 HoL
	// priority still re-dispatches height 130 without deadlocking, and P6-01/P6-02
	// never orphan blocks or exceed per-peer in-flight caps!
	var dropped130Once atomic.Bool
	var maxInflightOrigin atomic.Int32
	var inflightOrigin atomic.Int32

	serveHashes := func(peerID p2p.NodeID) func(from, count uint64) error {
		return func(from, count uint64) error {
			out := make([]types.Hash, 0, count)
			for i := uint64(0); i < count; i++ {
				if h, ok := hashesByNum[from+i]; ok {
					out = append(out, h)
				}
			}
			for i, j := 0, len(out)-1; i < j; i, j = i+1, j-1 {
				out[i], out[j] = out[j], out[i]
			}
			dl.DeliverHashes(peerID, out)
			return nil
		}
	}

	serveBlocks := func(peerID p2p.NodeID, trackOrigin bool) func([]types.Hash) error {
		return func(hs []types.Hash) error {
			if trackOrigin {
				cur := inflightOrigin.Add(1)
				for {
					prev := maxInflightOrigin.Load()
					if cur <= prev || maxInflightOrigin.CompareAndSwap(prev, cur) {
						break
					}
				}
				defer inflightOrigin.Add(-1)
			}
			out := make([]*nom.DetailedMomentum, 0, len(hs))
			for _, h := range hs {
				if h == hashesByNum[130] && dropped130Once.CompareAndSwap(false, true) {
					// Simulate SoftResponseLimit omitting height 130 on first attempt.
					continue
				}
				if dm, ok := blocksByHash[h]; ok {
					out = append(out, dm)
				}
			}
			dl.DeliverBlocks(peerID, out)
			return nil
		}
	}

	tipHash := hashesByNum[1+totalNew]
	origin := &trackingSyncPeer{id: makeNodeID(7001), headHash: tipHash, headHeight: 1 + totalNew}
	origin.onReqHashes = serveHashes(origin.id)
	origin.onReqBlocks = serveBlocks(origin.id, true)

	helper1 := &trackingSyncPeer{id: makeNodeID(7002), headHash: tipHash, headHeight: 1 + totalNew}
	helper1.onReqBlocks = serveBlocks(helper1.id, false)
	helper2 := &trackingSyncPeer{id: makeNodeID(7003), headHash: tipHash, headHeight: 1 + totalNew}
	helper2.onReqBlocks = serveBlocks(helper2.id, false)

	dl.RegisterPeer(origin)
	dl.RegisterPeer(helper1)
	dl.RegisterPeer(helper2)

	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	if err := dl.SynchroniseWith(ctx, origin); err != nil {
		t.Fatalf("SynchroniseWith failed (HoL deadlock or orphan drop): %v", err)
	}
	if curH != 1+totalNew {
		t.Fatalf("synced height = %d, want %d", curH, 1+totalNew)
	}
	if got := maxInflightOrigin.Load(); got > protocol.MaxPeerMaxInflight {
		t.Fatalf("origin concurrent in-flight exceeded cap: got %d, max %d", got, protocol.MaxPeerMaxInflight)
	}
}

func TestPhase6_P6_04_PartialBlocksReplyImmediateTailRequeueAndSoftTTLAllHashes(t *testing.T) {
	t.Run("partial-reply-immediate-tail-requeue-no-peer-ban", func(t *testing.T) {
		clk := common.NewMockClock(time.Unix(int64(protoTestGenesisTs+6000), 0).UTC())
		const totalNew = 300
		genHash := makeHash(1)
		hashesByNum := make(map[uint64]types.Hash, totalNew)
		blocksByHash := make(map[types.Hash]*nom.DetailedMomentum, totalNew)
		prev := genHash
		for h := uint64(2); h <= 1+totalNew; h++ {
			mh := makeHash(200_000 + h)
			dm := &nom.DetailedMomentum{Momentum: &nom.Momentum{Height: h, PreviousHash: prev, Hash: mh}}
			hashesByNum[h] = mh
			blocksByHash[mh] = dm
			prev = mh
		}

		var headMu sync.Mutex
		curH := uint64(1)
		curHsh := genHash
		canon := map[types.Hash]bool{genHash: true}

		var dl *protocol.Downloader
		dl = protocol.NewDownloader(protocol.DownloaderConfig{
			CurrentHead: func() (types.Hash, uint64) {
				headMu.Lock()
				defer headMu.Unlock()
				return curHsh, curH
			},
			HasMomentum: func(h types.Hash) bool {
				headMu.Lock()
				defer headMu.Unlock()
				return canon[h]
			},
			ImportBatch: func(_ context.Context, _ p2p.NodeID, batch []*nom.DetailedMomentum) (protocol.ReorgOutcome, error) {
				headMu.Lock()
				defer headMu.Unlock()
				for _, dm := range batch {
					curH = dm.Momentum.Height
					curHsh = dm.Momentum.Hash
					canon[curHsh] = true
				}
				return protocol.ReorgOutcome{Imported: len(batch), NewHeight: curH, NewHash: curHsh}, nil
			},
			Clock: clk,
		})

		tipHash := hashesByNum[1+totalNew]
		origin := &trackingSyncPeer{id: makeNodeID(7101), headHash: tipHash, headHeight: 1 + totalNew}
		origin.onReqHashes = func(from, count uint64) error {
			out := make([]types.Hash, 0, count)
			for i := uint64(0); i < count; i++ {
				if h, ok := hashesByNum[from+i]; ok {
					out = append(out, h)
				}
			}
			for i, j := 0, len(out)-1; i < j; i, j = i+1, j-1 {
				out[i], out[j] = out[j], out[i]
			}
			dl.DeliverHashes(origin.id, out)
			return nil
		}
		// Peer returns at most 32 blocks per BlocksMsg (simulating SoftResponseLimit 2 MiB truncation).
		// MockClock NEVER advances past 0s — proves tail is re-queued IMMEDIATELY without 3s/9s TTL!
		origin.onReqBlocks = func(hs []types.Hash) error {
			limit := min(len(hs), 32)
			out := make([]*nom.DetailedMomentum, 0, limit)
			for _, h := range hs[:limit] {
				if dm, ok := blocksByHash[h]; ok {
					out = append(out, dm)
				}
			}
			dl.DeliverBlocks(origin.id, out)
			return nil
		}
		dl.RegisterPeer(origin)

		ctx, cancel := context.WithTimeout(context.Background(), 3*time.Second)
		defer cancel()
		if err := dl.SynchroniseWith(ctx, origin); err != nil {
			t.Fatalf("SynchroniseWith partial-reply peer failed: %v", err)
		}
		if curH != 1+totalNew {
			t.Fatalf("synced height = %d, want %d", curH, 1+totalNew)
		}
		if dl.IsUnproductive(origin.id) {
			t.Fatalf("healthy peer returning partial SoftResponseLimit replies MUST NOT be marked unproductive")
		}
	})

	t.Run("soft-ttl-hedges-all-missing-hashes-excluding-slow-peer", func(t *testing.T) {
		clk := common.NewMockClock(time.Unix(int64(protoTestGenesisTs+7000), 0).UTC())
		const totalNew = 256
		genHash := makeHash(1)
		hashesByNum := make(map[uint64]types.Hash, totalNew)
		blocksByHash := make(map[types.Hash]*nom.DetailedMomentum, totalNew)
		prev := genHash
		for h := uint64(2); h <= 1+totalNew; h++ {
			mh := makeHash(250_000 + h)
			dm := &nom.DetailedMomentum{Momentum: &nom.Momentum{Height: h, PreviousHash: prev, Hash: mh}}
			hashesByNum[h] = mh
			blocksByHash[mh] = dm
			prev = mh
		}

		var headMu sync.Mutex
		curH := uint64(1)
		curHsh := genHash
		canon := map[types.Hash]bool{genHash: true}

		var dl *protocol.Downloader
		dl = protocol.NewDownloader(protocol.DownloaderConfig{
			CurrentHead: func() (types.Hash, uint64) {
				headMu.Lock()
				defer headMu.Unlock()
				return curHsh, curH
			},
			HasMomentum: func(h types.Hash) bool {
				headMu.Lock()
				defer headMu.Unlock()
				return canon[h]
			},
			ImportBatch: func(_ context.Context, _ p2p.NodeID, batch []*nom.DetailedMomentum) (protocol.ReorgOutcome, error) {
				headMu.Lock()
				defer headMu.Unlock()
				for _, dm := range batch {
					curH = dm.Momentum.Height
					curHsh = dm.Momentum.Hash
					canon[curHsh] = true
				}
				return protocol.ReorgOutcome{Imported: len(batch), NewHeight: curH, NewHash: curHsh}, nil
			},
			Clock: clk,
		})

		tipHash := hashesByNum[1+totalNew]
		origin := &trackingSyncPeer{id: makeNodeID(7201), headHash: tipHash, headHeight: 1 + totalNew}
		origin.onReqHashes = func(from, count uint64) error {
			out := make([]types.Hash, 0, count)
			for i := uint64(0); i < count; i++ {
				if h, ok := hashesByNum[from+i]; ok {
					out = append(out, h)
				}
			}
			for i, j := 0, len(out)-1; i < j; i, j = i+1, j-1 {
				out[i], out[j] = out[j], out[i]
			}
			dl.DeliverHashes(origin.id, out)
			return nil
		}
		origin.onReqBlocks = func(hs []types.Hash) error {
			out := make([]*nom.DetailedMomentum, 0, len(hs))
			for _, h := range hs {
				if dm, ok := blocksByHash[h]; ok {
					out = append(out, dm)
				}
			}
			dl.DeliverBlocks(origin.id, out)
			return nil
		}

		// slowHelper accepts the 2nd chunk (128 hashes) and NEVER replies -> SoftTTL (3s) MUST hedge ALL 128 hashes
		// to origin (excluding slowHelper!) well BEFORE BlockHardTTL (9s)!
		var slowGotReq atomic.Bool
		slowHelper := &trackingSyncPeer{id: makeNodeID(7202), headHash: tipHash, headHeight: 1 + totalNew}
		slowHelper.onReqBlocks = func(_ []types.Hash) error {
			slowGotReq.Store(true)
			return nil
		}

		dl.RegisterPeer(origin)
		dl.RegisterPeer(slowHelper)

		errCh := make(chan error, 1)
		go func() {
			errCh <- dl.SynchroniseWith(context.Background(), origin)
		}()

		deadline := time.Now().Add(3 * time.Second)
		advancedSoft := false
		for time.Now().Before(deadline) {
			select {
			case err := <-errCh:
				if err != nil {
					t.Fatalf("SynchroniseWith after SoftTTL hedge failed: %v", err)
				}
				if curH != 1+totalNew {
					t.Fatalf("synced height = %d, want %d", curH, 1+totalNew)
				}
				return
			default:
				if slowGotReq.Load() && !advancedSoft {
					// Advance strictly past BlockSoftTTL (3s) but STRICTLY BEFORE BlockHardTTL (9s)!
					clk.Advance(4 * time.Second)
					advancedSoft = true
				}
				time.Sleep(15 * time.Millisecond)
			}
		}
		t.Fatalf("timed out waiting for SoftTTL to hedge ALL 128 missing hashes before BlockHardTTL (curH=%d)", curH)
	})
}

func TestPhase6_P6_05_DuplicateHashesDoNotDropHonestOrigin(t *testing.T) {
	clk := common.NewMockClock(time.Unix(int64(protoTestGenesisTs+8000), 0).UTC())
	const totalNew = 600 // spans 2 header slots (512 + 88)
	genHash := makeHash(1)
	hashesByNum := make(map[uint64]types.Hash, totalNew)
	blocksByHash := make(map[types.Hash]*nom.DetailedMomentum, totalNew)
	prev := genHash
	for h := uint64(2); h <= 1+totalNew; h++ {
		mh := makeHash(300_000 + h)
		dm := &nom.DetailedMomentum{Momentum: &nom.Momentum{Height: h, PreviousHash: prev, Hash: mh}}
		hashesByNum[h] = mh
		blocksByHash[mh] = dm
		prev = mh
	}

	var headMu sync.Mutex
	curH := uint64(1)
	curHsh := genHash
	canon := map[types.Hash]bool{genHash: true}

	var dl *protocol.Downloader
	dl = protocol.NewDownloader(protocol.DownloaderConfig{
		CurrentHead: func() (types.Hash, uint64) {
			headMu.Lock()
			defer headMu.Unlock()
			return curHsh, curH
		},
		HasMomentum: func(h types.Hash) bool {
			headMu.Lock()
			defer headMu.Unlock()
			return canon[h]
		},
		ImportBatch: func(_ context.Context, _ p2p.NodeID, batch []*nom.DetailedMomentum) (protocol.ReorgOutcome, error) {
			headMu.Lock()
			defer headMu.Unlock()
			for _, dm := range batch {
				curH = dm.Momentum.Height
				curHsh = dm.Momentum.Hash
				canon[curHsh] = true
			}
			return protocol.ReorgOutcome{Imported: len(batch), NewHeight: curH, NewHash: curHsh}, nil
		},
		Clock: clk,
	})

	tipHash := hashesByNum[1+totalNew]
	origin := &trackingSyncPeer{id: makeNodeID(7301), headHash: tipHash, headHeight: 1 + totalNew}
	var sentDupOnce atomic.Bool
	origin.onReqHashes = func(from, count uint64) error {
		// On the 2nd header slot (from=514 > localHeight), first test delivering a duplicate
		// reply containing already-queued hashes from slot 1 — must NOT drop origin!
		if from > 2 && sentDupOnce.CompareAndSwap(false, true) {
			dupReply := make([]types.Hash, 0, count)
			for i := uint64(0); i < count; i++ {
				if h, ok := hashesByNum[2+i]; ok {
					dupReply = append(dupReply, h)
				}
			}
			for i, j := 0, len(dupReply)-1; i < j; i, j = i+1, j-1 {
				dupReply[i], dupReply[j] = dupReply[j], dupReply[i]
			}
			dl.DeliverHashes(origin.id, dupReply)
			return nil
		}
		out := make([]types.Hash, 0, count)
		for i := uint64(0); i < count; i++ {
			if h, ok := hashesByNum[from+i]; ok {
				out = append(out, h)
			}
		}
		for i, j := 0, len(out)-1; i < j; i, j = i+1, j-1 {
			out[i], out[j] = out[j], out[i]
		}
		dl.DeliverHashes(origin.id, out)
		return nil
	}
	origin.onReqBlocks = func(hs []types.Hash) error {
		out := make([]*nom.DetailedMomentum, 0, len(hs))
		for _, h := range hs {
			if dm, ok := blocksByHash[h]; ok {
				out = append(out, dm)
			}
		}
		dl.DeliverBlocks(origin.id, out)
		return nil
	}
	dl.RegisterPeer(origin)

	ctx, cancel := context.WithTimeout(context.Background(), 200*time.Millisecond)
	defer cancel()
	err := dl.SynchroniseWith(ctx, origin)
	if errors.Is(err, protocol.ErrSyncOriginRejected) {
		t.Fatalf("duplicate queued hashes falsely rejected/dropped honest origin: %v", err)
	}
	if disc, _ := origin.isDisconnected(); disc {
		t.Fatalf("honest origin MUST NOT be disconnected on duplicate queued hashes")
	}
}

func TestPhase6_P6_07_RequestBudgetPacingBeforeStoreWork(t *testing.T) {
	rb := protocol.NewRequestBudget(protocol.BudgetConfig{
		LookupRatePerSec: 10_000,
		LookupBurst:      1_000,
		LookupMaxDebt:    1_000,
		MaxPaceWait:      500 * time.Millisecond,
	})
	ctx := context.Background()
	// Drain full burst cleanly.
	if err := rb.AdmitOrPace(ctx, 1_000, 0); err != nil {
		t.Fatalf("initial burst admit failed: %v", err)
	}
	// Affordable follow-up (200 lookups = 20ms refill at 10,000/s) MUST pace and succeed without ErrRequestBudgetExceeded!
	start := time.Now()
	if err := rb.AdmitOrPace(ctx, 200, 0); err != nil {
		t.Fatalf("affordable paced AdmitOrPace failed: %v", err)
	}
	if elapsed := time.Since(start); elapsed < 10*time.Millisecond {
		t.Fatalf("expected pacing delay >= 10ms, got %v", elapsed)
	}
	// Unaffordable single charge (> burst) MUST fail immediately with ErrRequestBudgetExceeded!
	if err := rb.AdmitOrPace(ctx, 5_000, 0); !errors.Is(err, protocol.ErrRequestBudgetExceeded) {
		t.Fatalf("oversized single charge err = %v, want ErrRequestBudgetExceeded", err)
	}
}

func TestPhase6_P6_08_AsyncPipelineOverlapOutsideInsertLock(t *testing.T) {
	env := newProtoTestEnv(t, nil)
	defer env.close()

	validChain := buildForkChain(t, env.producer, env.params.ChainIdentifier(), env.genesis, 320, 10)
	hashesByNum := make(map[uint64]types.Hash, len(validChain))
	blocksByHash := make(map[types.Hash]*nom.DetailedMomentum, len(validChain))
	for _, dm := range validChain {
		hashesByNum[dm.Momentum.Height] = dm.Momentum.Hash
		blocksByHash[dm.Momentum.Hash] = dm
	}
	tipHash := validChain[len(validChain)-1].Momentum.Hash

	pipe, err := pipeline.New(pipeline.Config{
		MomentumPool: env.mp,
		NomStore:     env.nomStore,
		HotCache:     env.hotCache,
		MomentumVM:   env.mvm,
		Params:       env.params,
		Clock:        env.clock,
	})
	if err != nil {
		t.Fatalf("pipeline.New: %v", err)
	}
	rm, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: env.mp,
		NomStore:     env.nomStore,
		MomentumVM:   env.mvm,
		Pipeline:     pipe,
		Params:       env.params,
		Clock:        env.clock,
	})
	if err != nil {
		t.Fatalf("NewReorgManager: %v", err)
	}

	var preverifyCalls atomic.Int32
	var importPreCalls atomic.Int32

	var dl *protocol.Downloader
	dl = protocol.NewDownloader(protocol.DownloaderConfig{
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
		ImportBatch: rm.ApplyBatch,
		PreverifyBatch: func(ctx context.Context, batch []*nom.DetailedMomentum) ([]*pipeline.PreverifiedDetailed, error) {
			preverifyCalls.Add(1)
			return pipe.Preverify(ctx, batch)
		},
		ImportPreverified: func(ctx context.Context, origin p2p.NodeID, pre []*pipeline.PreverifiedDetailed) (protocol.ReorgOutcome, error) {
			importPreCalls.Add(1)
			return rm.ApplyBatchPreverified(ctx, origin, pre)
		},
		Quarantine: rm.Quarantine(),
		Clock:      env.clock,
	})

	origin := &trackingSyncPeer{id: makeNodeID(7401), headHash: tipHash, headHeight: 321}
	origin.onReqHashes = func(from, count uint64) error {
		out := make([]types.Hash, 0, count)
		for i := uint64(0); i < count; i++ {
			if h, ok := hashesByNum[from+i]; ok {
				out = append(out, h)
			}
		}
		for i, j := 0, len(out)-1; i < j; i, j = i+1, j-1 {
			out[i], out[j] = out[j], out[i]
		}
		dl.DeliverHashes(origin.id, out)
		return nil
	}
	origin.onReqBlocks = func(hs []types.Hash) error {
		out := make([]*nom.DetailedMomentum, 0, len(hs))
		for _, h := range hs {
			if dm, ok := blocksByHash[h]; ok {
				out = append(out, dm)
			}
		}
		dl.DeliverBlocks(origin.id, out)
		return nil
	}
	dl.RegisterPeer(origin)

	if err := dl.SynchroniseWith(context.Background(), origin); err != nil {
		t.Fatalf("async overlapped SynchroniseWith failed: %v", err)
	}
	if env.mp.Height() != 321 {
		t.Fatalf("synced height = %d, want 321", env.mp.Height())
	}
	if preverifyCalls.Load() < 2 || importPreCalls.Load() < 2 {
		t.Fatalf("expected async Stage-2/Stage-4 chunk execution (>=2 chunks), got pre=%d imp=%d",
			preverifyCalls.Load(), importPreCalls.Load())
	}
}

func TestPhase6_P6_11_SinglePeerStallNo60sBackoff(t *testing.T) {
	clk := common.NewMockClock(time.Unix(int64(protoTestGenesisTs+9000), 0).UTC())
	genHash := makeHash(1)
	dl := protocol.NewDownloader(protocol.DownloaderConfig{
		CurrentHead: func() (types.Hash, uint64) { return genHash, 1 },
		HasMomentum: func(h types.Hash) bool { return h == genHash },
		Clock:       clk,
	})

	lonePeer := &trackingSyncPeer{id: makeNodeID(7501), headHash: makeHash(50), headHeight: 50}
	dl.RegisterPeer(lonePeer)

	errCh := make(chan error, 1)
	go func() {
		errCh <- dl.SynchroniseWith(context.Background(), lonePeer)
	}()

	deadline := time.Now().Add(3 * time.Second)
	for time.Now().Before(deadline) {
		select {
		case err := <-errCh:
			if !errors.Is(err, protocol.ErrSyncStalled) {
				t.Fatalf("lone peer stall err = %v, want ErrSyncStalled", err)
			}
			if dl.IsUnproductive(lonePeer.id) {
				t.Fatalf("P6-11: single connected peer MUST NOT be placed on 60s unproductive backoff")
			}
			return
		default:
			clk.Advance(5 * time.Second)
			time.Sleep(15 * time.Millisecond)
		}
	}
	t.Fatalf("timed out waiting for lone peer stall")
}

func TestPhase6_P4_04_NonVerdictBodyMismatchDoesNotBlacklistCanonicalHash(t *testing.T) {
	env := newProtoTestEnv(t, nil)
	defer env.close()

	valid := buildForkChain(t, env.producer, env.params.ChainIdentifier(), env.genesis, 1, 10)[0]

	rm, err := protocol.NewReorgManager(protocol.ReorgConfig{
		MomentumPool: env.mp,
		NomStore:     env.nomStore,
		MomentumVM:   env.mvm,
		Params:       env.params,
		Clock:        env.clock,
	})
	if err != nil {
		t.Fatalf("NewReorgManager: %v", err)
	}

	// Peer delivers the valid canonical momentum header paired with a bogus extra AccountBlock
	// (body/content length mismatch -> non-verdict error, NOT a consensus verdict against Momentum.Hash!).
	mismatched := &nom.DetailedMomentum{
		Momentum:      valid.Momentum.Copy(),
		AccountBlocks: []*nom.AccountBlock{{Hash: makeHash(8888)}},
	}
	badPeer := makeNodeID(7601)
	if _, err := rm.ApplyBatch(context.Background(), badPeer, []*nom.DetailedMomentum{mismatched}); err == nil {
		t.Fatalf("expected error on body/content mismatch")
	}
	if rm.Rejected().Contains(valid.Momentum.Hash) {
		t.Fatalf("P4-04: non-verdict body/content mismatch MUST NOT blacklist canonical momentum hash %s", valid.Momentum.Hash)
	}

	// Honest peer delivering the exact same canonical momentum with matching AccountBlocks MUST succeed!
	goodPeer := makeNodeID(7602)
	outcome, err := rm.ApplyBatch(context.Background(), goodPeer, []*nom.DetailedMomentum{valid})
	if err != nil {
		t.Fatalf("honest re-delivery of canonical momentum failed after body mismatch: %v", err)
	}
	if outcome.Imported != 1 || env.mp.Height() != 2 {
		t.Fatalf("unexpected outcome=%+v height=%d", outcome, env.mp.Height())
	}
}
