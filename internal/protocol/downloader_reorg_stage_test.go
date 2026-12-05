package protocol_test

import (
	"context"
	"errors"
	"os"
	"slices"
	"sync"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
	"github.com/0x3639/go-zenon-v1/internal/protocol/pipeline"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// LUP-185 regression: a valid longer fork whose blocks below the local tip do
// not fit in the block cache together. The downloader used to submit the part
// that fit, which the real ReorgManager rejects with ErrBatchInconclusive
// because its tail does not surpass the local tip, and then dropped the
// honest origin.
const (
	stageLocalTip    = 20             // local chain: heights 1..20
	stageForkParent  = 11             // fork: heights 12..21, rolling back 9 blocks
	stageForkLen     = 10             // its tail, 21, surpasses the local tip
	stageBlockBytes  = int64(7 << 20) // 10 x 7 MiB = 70 MiB > the 64 MiB cache; 9 fit
	stageTestTimeout = 20 * time.Second
)

// forkPeer serves a chain that shares the local chain up to stageForkParent
// and forks after it. It answers synchronously from inside the sync loop.
type forkPeer struct {
	id     p2p.NodeID
	dl     *protocol.Downloader
	byH    map[uint64]types.Hash
	blocks map[types.Hash]*nom.DetailedMomentum
	tip    types.Hash

	hashTip  func() uint64             // highest height listed in hash replies; nil lists up to the tip
	serve    func(types.Hash) bool     // whether a requested block is served; nil serves all
	perReply int                       // blocks per BlocksMsg; 0 sends every served block in one reply
	onBlocks func(hashes []types.Hash) // runs on each GetBlocksMsg before the reply
	after    func()                    // runs after each reply

	mu     sync.Mutex
	discon bool
}

func (p *forkPeer) ID() p2p.NodeID                         { return p.id }
func (p *forkPeer) Head() (types.Hash, uint64)             { return p.tip, stageForkParent + stageForkLen }
func (p *forkPeer) RequestHashes(types.Hash, uint64) error { return nil }
func (p *forkPeer) RequestHashesFromNumber(from, count uint64) error {
	top := uint64(stageForkParent + stageForkLen)
	if p.hashTip != nil {
		top = p.hashTip()
	}
	var out []types.Hash
	for h := from; h < from+count && h <= top; h++ {
		out = append(out, p.byH[h])
	}
	slices.Reverse(out)
	p.dl.DeliverHashes(p.id, out)
	return nil
}
func (p *forkPeer) RequestBlocks(hashes []types.Hash) error {
	if p.onBlocks != nil {
		p.onBlocks(hashes)
	}
	var out []*nom.DetailedMomentum
	for _, h := range hashes {
		if p.serve != nil && !p.serve(h) {
			continue
		}
		out = append(out, p.blocks[h])
		if p.perReply > 0 && len(out) == p.perReply {
			break
		}
	}
	if len(out) == 0 {
		return nil // no reply: the request stays in flight
	}
	p.dl.DeliverBlocks(p.id, out)
	if p.after != nil {
		p.after()
	}
	return nil
}
func (p *forkPeer) Disconnect(p2p.DiscReason) {
	p.mu.Lock()
	p.discon = true
	p.mu.Unlock()
}
func (p *forkPeer) disconnected() bool {
	p.mu.Lock()
	defer p.mu.Unlock()
	return p.discon
}

type stageSyncFixture struct {
	env   *protoTestEnv
	rm    *protocol.ReorgManager
	local []*nom.Momentum         // local[i] is at height i+1
	fork  []*nom.DetailedMomentum // fork[i] is at height stageForkParent+1+i
	dl    *protocol.Downloader
	peer  *forkPeer
	spill string

	mu      sync.Mutex
	dropped []p2p.NodeID
}

func newStageSyncFixture(t *testing.T) *stageSyncFixture {
	t.Helper()
	env := newProtoTestEnv(t, nil)
	t.Cleanup(env.close)
	local := []*nom.Momentum{env.genesis}
	for len(local) < stageLocalTip {
		local = append(local, env.appendEmptyMomentum(t, 10).Momentum)
	}
	fork := buildForkChain(t, env.producer, env.params.ChainIdentifier(), local[stageForkParent-1], stageForkLen, 11)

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
		AccountPool:  env.ap,
		MomentumVM:   env.mvm,
		Pipeline:     pipe,
		SealVerifier: &staticAndProducerSealVerifier{expectedPub: env.producer.pub},
		Params:       env.params,
		Clock:        env.clock,
	})
	if err != nil {
		t.Fatalf("NewReorgManager: %v", err)
	}

	f := &stageSyncFixture{env: env, rm: rm, local: local, fork: fork, spill: t.TempDir()}
	f.dl = protocol.NewDownloader(protocol.DownloaderConfig{
		CurrentHead: func() (types.Hash, uint64) { return env.mp.Hash(), env.mp.Height() },
		HasMomentum: func(h types.Hash) bool {
			ms, release := env.mp.GetFrontierMomentumStore()
			if ms == nil {
				return false
			}
			defer release()
			m, err := ms.ByHash(h)
			return err == nil && m != nil
		},
		ImportBatch:       rm.ApplyBatch,
		PreverifyBatch:    pipe.Preverify,
		ImportPreverified: rm.ApplyBatchPreverified,
		Quarantine:        rm.Quarantine(),
		OnDropPeer: func(id p2p.NodeID, _ p2p.DiscReason) {
			f.mu.Lock()
			f.dropped = append(f.dropped, id)
			f.mu.Unlock()
		},
		Clock:    env.clock,
		SpillDir: f.spill,
	})
	protocol.SetBlockBytesForTest(f.dl, func(*nom.DetailedMomentum) int64 { return stageBlockBytes })

	f.peer = &forkPeer{
		id:     makeNodeID(185),
		dl:     f.dl,
		byH:    make(map[uint64]types.Hash),
		blocks: make(map[types.Hash]*nom.DetailedMomentum),
		tip:    fork[len(fork)-1].Momentum.Hash,
	}
	for _, m := range local[:stageForkParent] {
		f.peer.byH[m.Height] = m.Hash
	}
	for _, dm := range fork {
		f.peer.byH[dm.Momentum.Height] = dm.Momentum.Hash
		f.peer.blocks[dm.Momentum.Hash] = dm
	}
	f.dl.RegisterPeer(f.peer)
	return f
}

func (f *stageSyncFixture) droppedPeers() []p2p.NodeID {
	f.mu.Lock()
	defer f.mu.Unlock()
	return slices.Clone(f.dropped)
}

func (f *stageSyncFixture) stageFiles(t *testing.T) []string {
	t.Helper()
	entries, err := os.ReadDir(f.spill)
	if err != nil {
		t.Fatalf("ReadDir: %v", err)
	}
	var names []string
	for _, e := range entries {
		names = append(names, e.Name())
	}
	return names
}

func (f *stageSyncFixture) wantLocalChainUnchanged(t *testing.T) {
	t.Helper()
	if h, want := f.env.mp.Height(), uint64(stageLocalTip); h != want {
		t.Fatalf("local height = %d, want %d", h, want)
	}
	if got, want := f.env.mp.Hash(), f.local[stageLocalTip-1].Hash; got != want {
		t.Fatalf("local tip = %s, want the original tip %s", got, want)
	}
}

func TestDownloaderReorgsOntoForkLargerThanBlockCache(t *testing.T) {
	for _, tc := range []struct {
		name     string
		perReply int
	}{
		{"bulk replies", 0},
		{"one block per reply", 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			f := newStageSyncFixture(t)
			f.peer.perReply = tc.perReply
			var (
				peak      int64
				sawSpill  bool
				tipHeight = uint64(stageForkParent + stageForkLen)
			)
			f.peer.after = func() {
				peak = max(peak, protocol.BlockCacheBytesForTest(f.dl))
			}
			f.peer.onBlocks = func(hashes []types.Hash) {
				// The fork tip is requested while the blocks below it wait,
				// spilled, in the stage.
				if slices.Contains(hashes, f.peer.tip) && len(f.stageFiles(t)) == 1 {
					sawSpill = true
				}
			}

			ctx, cancel := context.WithTimeout(context.Background(), stageTestTimeout)
			defer cancel()
			if err := f.dl.SynchroniseWith(ctx, f.peer); err != nil {
				t.Fatalf("SynchroniseWith: %v", err)
			}

			if h := f.env.mp.Height(); h != tipHeight {
				t.Fatalf("local height = %d, want the fork tip %d", h, tipHeight)
			}
			if got := f.env.mp.Hash(); got != f.peer.tip {
				t.Fatalf("local tip = %s, want the fork tip %s", got, f.peer.tip)
			}
			if f.peer.disconnected() || len(f.droppedPeers()) != 0 {
				t.Fatalf("honest origin was dropped (disconnected=%v dropped=%v)", f.peer.disconnected(), f.droppedPeers())
			}
			if f.rm.Quarantine().IsQuarantined(f.peer.id) {
				t.Fatal("honest origin was quarantined")
			}
			if peak <= 0 || peak > protocol.BlockCacheMaxBytes {
				t.Fatalf("blockCacheBytes peaked at %d, cap %d", peak, protocol.BlockCacheMaxBytes)
			}
			if !sawSpill {
				t.Fatal("the reorg candidate was never spilled to disk while the fork tip was fetched")
			}
			if names := f.stageFiles(t); len(names) != 0 {
				t.Fatalf("stage files left behind: %v", names)
			}
		})
	}
}

// A candidate that never surpasses the local tip is still submitted once the
// session has nothing more to fetch, and fails as before: ErrBatchInconclusive
// drops the origin, and the spill file is removed.
func TestDownloaderSubmitsInconclusiveReorgCandidateWhenHashesRunOut(t *testing.T) {
	f := newStageSyncFixture(t)
	f.peer.perReply = 1
	hashReplies := 0
	f.peer.hashTip = func() uint64 {
		// The first reply lists the fork tip, so the downloader backs up to look
		// for the fork point. After that the peer lists nothing above our tip.
		hashReplies++
		if hashReplies == 1 {
			return stageForkParent + stageForkLen
		}
		return stageLocalTip
	}
	sawSpill := false
	f.peer.onBlocks = func([]types.Hash) {
		if len(f.stageFiles(t)) == 1 {
			sawSpill = true
		}
	}

	ctx, cancel := context.WithTimeout(context.Background(), stageTestTimeout)
	defer cancel()
	err := f.dl.SynchroniseWith(ctx, f.peer)
	if !errors.Is(err, protocol.ErrSyncOriginRejected) || !errors.Is(err, protocol.ErrBatchInconclusive) {
		t.Fatalf("SynchroniseWith = %v, want ErrSyncOriginRejected wrapping ErrBatchInconclusive", err)
	}
	if !f.peer.disconnected() {
		t.Fatal("origin whose candidate never surpassed the local tip was not dropped")
	}
	f.wantLocalChainUnchanged(t)
	if !sawSpill {
		t.Fatal("the candidate was never spilled to disk")
	}
	if names := f.stageFiles(t); len(names) != 0 {
		t.Fatalf("stage files left behind: %v", names)
	}
}

// Stopping the downloader while a spilled candidate waits for its tail
// removes the spill file.
func TestDownloaderStopRemovesStagedReorgSpill(t *testing.T) {
	f := newStageSyncFixture(t)
	tipServed := 0
	f.peer.serve = func(h types.Hash) bool {
		if h != f.peer.tip {
			return true
		}
		// Serve the tip once, so the downloader backs up to the fork point,
		// then withhold it.
		tipServed++
		return tipServed == 1
	}
	tipRequested := make(chan struct{})
	var once sync.Once
	f.peer.onBlocks = func(hashes []types.Hash) {
		if tipServed > 0 && slices.Equal(hashes, []types.Hash{f.peer.tip}) {
			once.Do(func() { close(tipRequested) })
		}
	}

	f.dl.Start(context.Background())
	deadline := time.After(stageTestTimeout)
	select {
	case <-tipRequested:
	case <-deadline:
		f.dl.Stop()
		t.Fatal("the withheld fork tip was never requested after backing up")
	}
	// The blocks below the tip are staged right after that request goes out.
	for len(f.stageFiles(t)) != 1 {
		select {
		case <-deadline:
			f.dl.Stop()
			t.Fatal("the candidate below the withheld tip was never spilled")
		case <-time.After(time.Millisecond):
		}
	}
	f.dl.Stop()

	if names := f.stageFiles(t); len(names) != 0 {
		t.Fatalf("Stop left stage files behind: %v", names)
	}
	f.wantLocalChainUnchanged(t)
	if f.peer.disconnected() {
		t.Fatal("Stop dropped the origin")
	}
}
