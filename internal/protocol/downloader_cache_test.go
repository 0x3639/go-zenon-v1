package protocol

import (
	"context"
	"encoding/binary"
	"fmt"
	"math/rand/v2"
	"slices"
	"sync"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// Regression tests for LUP-185 (issue #48): the block cache byte cap must hold
// for every block at any cache size, eviction must loop until the block fits,
// the next block to import must never stall or be evicted, and blockCacheBytes
// must stay exact.

const mib = int64(1 << 20)

// cacheTestData backs the Data of every test block, so multi-MiB blocks share
// one lazily committed allocation.
var cacheTestData = sync.OnceValue(func() []byte {
	return make([]byte, BlockCacheMaxBytes+16*mib)
})

func cacheTestHash(i uint64) types.Hash {
	var h types.Hash
	h[0] = 0xcc
	binary.BigEndian.PutUint64(h[24:32], i)
	return h
}

func cacheTestNodeID(n byte) p2p.NodeID {
	var id p2p.NodeID
	id[0] = 0xdd
	id[63] = n
	return id
}

// cacheTestBlock returns a block for hash h that claims height and whose cache
// size estimate is exactly size bytes.
func cacheTestBlock(t testing.TB, h types.Hash, height uint64, size int64) *nom.DetailedMomentum {
	t.Helper()
	dm := &nom.DetailedMomentum{Momentum: &nom.Momentum{
		Hash:   h,
		Height: height,
		Data:   cacheTestData()[:size-512],
	}}
	if got := estimateDetailedMomentumBytes(dm); got != size {
		t.Fatalf("estimate = %d, want %d", got, size)
	}
	return dm
}

// cacheHarness drives a Downloader's cache directly. Position i of the queue
// holds hashes[i] at height base+i.
type cacheHarness struct {
	t      *testing.T
	d      *Downloader
	peer   p2p.NodeID
	base   uint64
	hashes []types.Hash
	pos    map[types.Hash]int
}

func newCacheHarness(t *testing.T, n int) *cacheHarness {
	t.Helper()
	c := &cacheHarness{
		t:    t,
		d:    NewDownloader(DownloaderConfig{Clock: common.NewMockClock(time.Unix(1_700_000_000, 0).UTC())}),
		peer: cacheTestNodeID(1),
		base: 1_000,
		pos:  make(map[types.Hash]int, n),
	}
	for i := 0; i < n; i++ {
		h := cacheTestHash(uint64(i))
		c.hashes = append(c.hashes, h)
		c.pos[h] = i
	}
	c.d.mu.Lock()
	c.d.syncing = true
	c.d.sessionOrigin = c.peer
	c.d.mu.Unlock()
	c.queueHashes(c.base, c.hashes)
	c.check()
	return c
}

// queueHashes delivers hashes (ascending from height from) the way a peer
// answers GetBlockHashesFromNumber: newest first, to an open header slot.
func (c *cacheHarness) queueHashes(from uint64, hashes []types.Hash) int {
	c.t.Helper()
	c.d.mu.Lock()
	c.d.headerQueue = append(c.d.headerQueue, &headerSlot{
		fromHeight: from,
		count:      uint64(len(hashes)),
		peerID:     c.peer,
		sentAt:     c.d.clock.Now(),
	})
	c.d.mu.Unlock()
	newestFirst := slices.Clone(hashes)
	slices.Reverse(newestFirst)
	return c.d.DeliverHashes(c.peer, newestFirst)
}

// deliver hands the block at queue position pos to DeliverBlocks, with a body
// that claims height claimed, and checks the cache invariants afterwards.
func (c *cacheHarness) deliverClaiming(pos int, claimed uint64, size int64) {
	c.t.Helper()
	dm := cacheTestBlock(c.t, c.hashes[pos], claimed, size)
	c.d.DeliverBlocks(c.peer, []*nom.DetailedMomentum{dm})
	c.check()
}

func (c *cacheHarness) deliver(pos int, size int64) {
	c.t.Helper()
	c.deliverClaiming(pos, c.base+uint64(pos), size)
}

func (c *cacheHarness) cachedPositions() []int {
	c.d.mu.Lock()
	defer c.d.mu.Unlock()
	var out []int
	for h := range c.d.blockCache {
		out = append(out, c.pos[h])
	}
	slices.Sort(out)
	return out
}

func (c *cacheHarness) cacheBytes() int64 {
	c.d.mu.Lock()
	defer c.d.mu.Unlock()
	return c.d.blockCacheBytes
}

func (c *cacheHarness) deferredPositions() []int {
	c.d.mu.Lock()
	defer c.d.mu.Unlock()
	var out []int
	for h := range c.d.deferredFetchesLocked(len(c.d.blockOrder)) {
		out = append(out, c.pos[h])
	}
	slices.Sort(out)
	return out
}

func (c *cacheHarness) pop(limit int) []types.Hash {
	c.t.Helper()
	c.d.mu.Lock()
	_, hashes := c.d.takeReadyPrefixLocked(limit)
	c.d.mu.Unlock()
	c.check()
	return hashes
}

func (c *cacheHarness) check() {
	c.t.Helper()
	c.d.mu.Lock()
	defer c.d.mu.Unlock()
	if err := cacheInvariantErrLocked(c.d); err != nil {
		c.t.Fatal(err)
	}
}

// cacheInvariantErrLocked checks the cache accounting and admission
// invariants. The caller holds d.mu.
func cacheInvariantErrLocked(d *Downloader) error {
	var sum int64
	for h, cb := range d.blockCache {
		sum += cb.bytes
		if want := estimateDetailedMomentumBytes(cb.dm); cb.bytes != want {
			return fmt.Errorf("cached %x charged %d bytes, estimate is %d", h[:4], cb.bytes, want)
		}
		if qh, ok := d.hashQueueSet[h]; !ok || qh != cb.height {
			return fmt.Errorf("cached %x at height %d is not queued at that height (queued=%v %d)", h[:4], cb.height, ok, qh)
		}
	}
	if sum != d.blockCacheBytes {
		return fmt.Errorf("blockCacheBytes = %d, sum of cached entries = %d", d.blockCacheBytes, sum)
	}
	if len(d.hashQueueSet) != len(d.blockOrder) {
		return fmt.Errorf("hashQueueSet has %d hashes, blockOrder has %d", len(d.hashQueueSet), len(d.blockOrder))
	}
	for _, qh := range d.blockOrder {
		if got, ok := d.hashQueueSet[qh.hash]; !ok || got != qh.height {
			return fmt.Errorf("blockOrder hash %x at %d missing from hashQueueSet (%v %d)", qh.hash[:4], qh.height, ok, got)
		}
	}
	for h := range d.uncachedSize {
		if _, ok := d.hashQueueSet[h]; !ok {
			return fmt.Errorf("uncachedSize holds unqueued hash %x", h[:4])
		}
		if _, ok := d.blockCache[h]; ok {
			return fmt.Errorf("uncachedSize holds cached hash %x", h[:4])
		}
	}
	if len(d.blockCache) > BlockCacheLimit {
		return fmt.Errorf("blockCache holds %d blocks, limit %d", len(d.blockCache), BlockCacheLimit)
	}
	if d.blockCacheBytes > BlockCacheMaxBytes {
		// Only the next block to import may exceed the cap, and only alone.
		if len(d.blockCache) != 1 || len(d.blockOrder) == 0 {
			return fmt.Errorf("blockCacheBytes %d > cap %d with %d cached blocks", d.blockCacheBytes, BlockCacheMaxBytes, len(d.blockCache))
		}
		if _, ok := d.blockCache[d.blockOrder[0].hash]; !ok {
			return fmt.Errorf("blockCacheBytes %d > cap %d held by a block other than the head of line", d.blockCacheBytes, BlockCacheMaxBytes)
		}
	}
	return nil
}

func posRange(lo, hi int) []int {
	var out []int
	for i := lo; i <= hi; i++ {
		out = append(out, i)
	}
	return out
}

func wantPositions(t *testing.T, what string, got, want []int) {
	t.Helper()
	if !slices.Equal(got, want) {
		t.Fatalf("%s = %v, want %v", what, got, want)
	}
}

// Before the fix the byte cap was skipped while the cache held fewer than
// HeadOfLinePrioritySlots (512) blocks, so a few hundred large out-of-order
// blocks could retain gigabytes.
func TestBlockCacheByteCapHoldsBelowHeadOfLineSlotCount(t *testing.T) {
	const n = 300 // all deliveries stay well under HeadOfLinePrioritySlots
	const size = 8 * mib

	t.Run("ascending", func(t *testing.T) {
		c := newCacheHarness(t, n)
		for pos := 1; pos < n; pos++ { // position 0 never arrives: all out of order
			c.deliver(pos, size)
		}
		// 8 x 8 MiB is exactly the cap; nothing above position 8 can evict room.
		wantPositions(t, "cached", c.cachedPositions(), posRange(1, 8))
		if got := c.cacheBytes(); got != BlockCacheMaxBytes {
			t.Fatalf("blockCacheBytes = %d, want %d", got, BlockCacheMaxBytes)
		}
		// Refused blocks are not requested again until they could fit.
		wantPositions(t, "deferred", c.deferredPositions(), posRange(9, n-1))
	})

	t.Run("descending", func(t *testing.T) {
		c := newCacheHarness(t, n)
		for pos := n - 1; pos >= 1; pos-- {
			c.deliver(pos, size)
		}
		// Each lower block displaces the highest cached one.
		wantPositions(t, "cached", c.cachedPositions(), posRange(1, 8))
		if got := c.cacheBytes(); got != BlockCacheMaxBytes {
			t.Fatalf("blockCacheBytes = %d, want %d", got, BlockCacheMaxBytes)
		}
		// Evicted blocks are not requested again until they could fit.
		wantPositions(t, "deferred", c.deferredPositions(), posRange(9, n-1))
	})
}

// Before the fix one over-cap delivery evicted at most one block.
func TestBlockCacheEvictsInLoopUntilBlockFits(t *testing.T) {
	c := newCacheHarness(t, 200)
	for pos := 100; pos < 164; pos++ {
		c.deliver(pos, 1*mib)
	}
	wantPositions(t, "cached", c.cachedPositions(), posRange(100, 163))
	if got := c.cacheBytes(); got != BlockCacheMaxBytes {
		t.Fatalf("blockCacheBytes = %d, want %d", got, BlockCacheMaxBytes)
	}

	// 64 MiB - k MiB + (20 MiB + 1) <= 64 MiB needs k = 21 evictions, highest first.
	c.deliver(5, 20*mib+1)
	wantPositions(t, "cached", c.cachedPositions(), append([]int{5}, posRange(100, 142)...))
	if got, want := c.cacheBytes(), 43*mib+20*mib+1; got != want {
		t.Fatalf("blockCacheBytes = %d, want %d", got, want)
	}
	// 63 MiB + 1 is cached below each evicted 1 MiB block, so none can fit yet.
	wantPositions(t, "deferred", c.deferredPositions(), posRange(143, 163))
}

func TestBlockCacheRefusesWithoutEvictingWhenRoomCannotBeMade(t *testing.T) {
	c := newCacheHarness(t, 100)
	var even []int
	for pos := 10; pos <= 28; pos += 2 {
		c.deliver(pos, 6*mib)
		even = append(even, pos)
	}
	wantPositions(t, "cached", c.cachedPositions(), even)

	// Evicting 22..28 frees 24 MiB: 60 - 24 + 40 > 64, so nothing may be evicted.
	c.deliver(21, 40*mib)
	wantPositions(t, "cached after refusal", c.cachedPositions(), even)
	if got := c.cacheBytes(); got != 60*mib {
		t.Fatalf("blockCacheBytes = %d, want %d", got, 60*mib)
	}
	wantPositions(t, "deferred", c.deferredPositions(), []int{21})

	// Evicting only 28 frees enough for 9 MiB at 27: 60 - 6 + 9 <= 64.
	c.deliver(27, 9*mib)
	wantPositions(t, "cached after admission", c.cachedPositions(), []int{10, 12, 14, 16, 18, 20, 22, 24, 26, 27})
	if got := c.cacheBytes(); got != 63*mib {
		t.Fatalf("blockCacheBytes = %d, want %d", got, 63*mib)
	}
}

func TestBlockCacheHeadOfLineLiveness(t *testing.T) {
	t.Run("large next block evicts above it and imports", func(t *testing.T) {
		c := newCacheHarness(t, 100)
		for pos := 1; pos <= 60; pos++ {
			c.deliver(pos, 1*mib)
		}
		// A 10 MiB block at position 1 would be refused: only 2..60 are above it
		// and 4 MiB is free, but the refusal must not stall the next block.
		c.deliver(0, 10*mib)
		wantPositions(t, "cached", c.cachedPositions(), posRange(0, 54))
		if got := c.cacheBytes(); got != BlockCacheMaxBytes {
			t.Fatalf("blockCacheBytes = %d, want %d", got, BlockCacheMaxBytes)
		}
		popped := c.pop(MaxBlockProcess)
		if want := c.hashes[:55]; !slices.Equal(popped, want) {
			t.Fatalf("popped %d hashes, want positions 0..54 in order", len(popped))
		}
		if got := c.cacheBytes(); got != 0 {
			t.Fatalf("blockCacheBytes after pop = %d, want 0", got)
		}
	})

	t.Run("next block larger than the whole cap is admitted alone", func(t *testing.T) {
		c := newCacheHarness(t, 20)
		for pos := 1; pos <= 10; pos++ {
			c.deliver(pos, 1*mib)
		}
		huge := BlockCacheMaxBytes + 1*mib
		c.deliver(0, huge)
		wantPositions(t, "cached", c.cachedPositions(), []int{0})
		if got := c.cacheBytes(); got != huge {
			t.Fatalf("blockCacheBytes = %d, want %d", got, huge)
		}

		// Nothing else fits beside it, and it is never evicted. Refused 1 and
		// evicted 2..10 all wait for it to drain.
		c.deliver(1, 1*mib)
		wantPositions(t, "cached", c.cachedPositions(), []int{0})
		wantPositions(t, "deferred", c.deferredPositions(), posRange(1, 10))

		if popped := c.pop(MaxBlockProcess); !slices.Equal(popped, c.hashes[:1]) {
			t.Fatalf("popped %d hashes, want only position 0", len(popped))
		}
		// Position 1 is now next in line: no longer deferred, and admitted.
		wantPositions(t, "deferred after pop", c.deferredPositions(), nil)
		c.deliver(1, 1*mib)
		wantPositions(t, "cached after pop", c.cachedPositions(), []int{1})
	})

	t.Run("peer-claimed height cannot evict the next block", func(t *testing.T) {
		c := newCacheHarness(t, 100)
		c.deliver(0, 30*mib)
		below := c.base - 1 // claims to sit below the next needed block

		c.deliverClaiming(50, below, 40*mib)
		wantPositions(t, "cached", c.cachedPositions(), []int{0})

		c.deliverClaiming(40, below, 10*mib)
		wantPositions(t, "cached", c.cachedPositions(), []int{0, 40})
		c.d.mu.Lock()
		got := c.d.blockCache[c.hashes[40]].height
		c.d.mu.Unlock()
		if want := c.base + 40; got != want {
			t.Fatalf("cached height = %d, want queued height %d", got, want)
		}

		// A real lower block still displaces it.
		c.deliver(1, 30*mib)
		wantPositions(t, "cached", c.cachedPositions(), []int{0, 1})
	})
}

func TestBlockCacheBytesExactAcrossInsertEvictPopReset(t *testing.T) {
	const n = 400
	c := newCacheHarness(t, n)
	rng := rand.New(rand.NewPCG(48, 185))
	popped := 0
	for step := 0; step < 3_000 && popped < n; step++ {
		switch r := rng.IntN(100); {
		case r < 8:
			got := c.pop(1 + rng.IntN(MaxBlockProcess))
			if want := c.hashes[popped : popped+len(got)]; !slices.Equal(got, want) {
				t.Fatalf("step %d: pop returned a non-contiguous prefix", step)
			}
			popped += len(got)
			c.d.mu.Lock()
			for _, h := range got {
				if _, ok := c.d.inFlightImportSet[h]; !ok {
					c.d.mu.Unlock()
					t.Fatalf("step %d: popped hash not marked in flight", step)
				}
			}
			c.d.mu.Unlock()
		case r < 12 && popped < n:
			// Head of line, sometimes far larger than the cap.
			c.deliver(popped, 512+rng.Int64N(BlockCacheMaxBytes+8*mib))
		default:
			if popped >= n {
				continue
			}
			pos := popped + rng.IntN(n-popped)
			before := c.cacheBytes()
			wasCached := slices.Contains(c.cachedPositions(), pos)
			c.deliver(pos, 512+rng.Int64N(12*mib))
			if wasCached && c.cacheBytes() != before {
				t.Fatalf("step %d: duplicate delivery changed blockCacheBytes %d -> %d", step, before, c.cacheBytes())
			}
		}
	}

	// Overwrite refunds the replaced entry.
	c.d.mu.Lock()
	if len(c.d.blockOrder) > 0 {
		h := c.d.blockOrder[len(c.d.blockOrder)-1].hash
		qh := c.d.hashQueueSet[h]
		for _, size := range []int64{3 * mib, 512, 7*mib + 3} {
			before := c.d.blockCacheBytes
			old := c.d.blockCache[h].bytes
			c.d.cacheInsertLocked(h, cachedBlock{dm: cacheTestBlock(t, h, qh, size), height: qh, bytes: size})
			if got, want := c.d.blockCacheBytes, before-old+size; got != want {
				c.d.mu.Unlock()
				t.Fatalf("overwrite: blockCacheBytes = %d, want %d", got, want)
			}
		}
		c.d.cacheRemoveLocked(h)
	}
	c.d.mu.Unlock()
	c.check()

	c.d.mu.Lock()
	c.d.resetSessionLocked()
	empty := c.d.blockCacheBytes == 0 && len(c.d.blockCache) == 0 && len(c.d.uncachedSize) == 0 &&
		len(c.d.hashQueueSet) == 0 && len(c.d.blockOrder) == 0
	c.d.mu.Unlock()
	if !empty {
		t.Fatal("session reset left cache state behind")
	}
}

// A hash for an already-queued height used to enter hashQueueSet without a
// blockOrder slot. Once cached it was never popped, pinning its bytes.
func TestBlockCacheIgnoresHashesWithoutQueueSlot(t *testing.T) {
	c := newCacheHarness(t, 16)
	var rivals []types.Hash
	for i := 0; i < 16; i++ {
		rivals = append(rivals, cacheTestHash(10_000+uint64(i)))
	}
	c.queueHashes(c.base, rivals)
	c.check()

	c.d.DeliverBlocks(c.peer, []*nom.DetailedMomentum{cacheTestBlock(t, rivals[3], c.base+3, 4*mib)})
	c.check()
	if got := c.cacheBytes(); got != 0 {
		t.Fatalf("blockCacheBytes = %d after delivering an unqueued hash, want 0", got)
	}
}

// cacheTestPeer serves a fixed chain synchronously from inside the sync loop.
type cacheTestPeer struct {
	id     p2p.NodeID
	d      *Downloader
	chain  []*nom.DetailedMomentum // chain[i] has height firstHeight+i
	first  uint64
	onReq  func(hashes []types.Hash)
	byHash map[types.Hash]*nom.DetailedMomentum
}

func (p *cacheTestPeer) ID() p2p.NodeID { return p.id }
func (p *cacheTestPeer) Head() (types.Hash, uint64) {
	tip := p.chain[len(p.chain)-1].Momentum
	return tip.Hash, tip.Height
}
func (p *cacheTestPeer) RequestHashes(types.Hash, uint64) error { return nil }
func (p *cacheTestPeer) RequestHashesFromNumber(from, count uint64) error {
	var out []types.Hash
	for h := from; h < from+count; h++ {
		if h >= p.first && h-p.first < uint64(len(p.chain)) {
			out = append(out, p.chain[h-p.first].Momentum.Hash)
		}
	}
	slices.Reverse(out)
	p.d.DeliverHashes(p.id, out)
	return nil
}
func (p *cacheTestPeer) RequestBlocks(hashes []types.Hash) error {
	p.onReq(hashes)
	var out []*nom.DetailedMomentum
	for _, h := range hashes {
		out = append(out, p.byHash[h])
	}
	p.d.DeliverBlocks(p.id, out)
	return nil
}
func (p *cacheTestPeer) Disconnect(p2p.DiscReason) {}

// End to end: a chain of blocks that only fit a few at a time syncs without
// stalling, the cache stays within its cap, and refused blocks are not
// requested again before they could fit.
func TestDownloaderSyncsLargeBlocksWithinByteCap(t *testing.T) {
	const (
		n        = 64
		size     = 9 * mib // 7 fit in 64 MiB
		genesisH = uint64(1)
	)
	genesis := cacheTestHash(1 << 40)
	var (
		headMu  sync.Mutex
		curH    = genesisH
		curHash = genesis
	)

	var dl *Downloader
	dl = NewDownloader(DownloaderConfig{
		Clock: common.NewMockClock(time.Unix(1_700_000_000, 0).UTC()),
		CurrentHead: func() (types.Hash, uint64) {
			headMu.Lock()
			defer headMu.Unlock()
			return curHash, curH
		},
		ImportBatch: func(_ context.Context, _ p2p.NodeID, batch []*nom.DetailedMomentum) (ReorgOutcome, error) {
			headMu.Lock()
			defer headMu.Unlock()
			for _, dm := range batch {
				if dm.Momentum.Height != curH+1 || dm.Momentum.PreviousHash != curHash {
					return ReorgOutcome{}, ErrBatchNonContiguous
				}
				curH, curHash = dm.Momentum.Height, dm.Momentum.Hash
			}
			return ReorgOutcome{Imported: len(batch), NewHeight: curH, NewHash: curHash}, nil
		},
	})

	peer := &cacheTestPeer{id: cacheTestNodeID(2), d: dl, first: genesisH + 1, byHash: map[types.Hash]*nom.DetailedMomentum{}}
	prev := genesis
	for i := 0; i < n; i++ {
		h := cacheTestHash(uint64(i))
		dm := cacheTestBlock(t, h, genesisH+1+uint64(i), size)
		dm.Momentum.PreviousHash = prev
		peer.chain = append(peer.chain, dm)
		peer.byHash[h] = dm
		prev = h
	}

	var (
		requested    int
		deferredReqs int
		firstErr     error
		maxBytes     int64
	)
	peer.onReq = func(hashes []types.Hash) {
		requested += len(hashes)
		dl.mu.Lock()
		defer dl.mu.Unlock()
		// Independently of deferredFetchesLocked: a hash whose last refused size
		// cannot fit beside the blocks cached below it will be refused again.
		want := make(map[types.Hash]bool, len(hashes))
		for _, h := range hashes {
			want[h] = true
		}
		var cachedBelow int64
		for i, qh := range dl.blockOrder {
			if cb, ok := dl.blockCache[qh.hash]; ok {
				cachedBelow += cb.bytes
				continue
			}
			if size, ok := dl.uncachedSize[qh.hash]; ok && want[qh.hash] && i > 0 && cachedBelow+size > BlockCacheMaxBytes {
				deferredReqs++
			}
		}
	}
	// Check the invariants after every delivery the sync loop triggers.
	checker := &invariantCheckingPeer{cacheTestPeer: peer, after: func() {
		dl.mu.Lock()
		defer dl.mu.Unlock()
		if err := cacheInvariantErrLocked(dl); err != nil && firstErr == nil {
			firstErr = err
		}
		maxBytes = max(maxBytes, dl.blockCacheBytes)
	}}
	dl.RegisterPeer(checker)

	ctx, cancel := context.WithTimeout(context.Background(), 20*time.Second)
	defer cancel()
	if err := dl.SynchroniseWith(ctx, checker); err != nil {
		t.Fatalf("SynchroniseWith: %v (imported to height %d of %d)", err, curH, genesisH+n)
	}
	if curH != genesisH+n {
		t.Fatalf("synced to height %d, want %d", curH, genesisH+n)
	}
	if firstErr != nil {
		t.Fatalf("cache invariant violated during sync: %v", firstErr)
	}
	if maxBytes > BlockCacheMaxBytes {
		t.Fatalf("blockCacheBytes peaked at %d, cap %d", maxBytes, BlockCacheMaxBytes)
	}
	if deferredReqs != 0 {
		t.Fatalf("requested %d blocks that the byte cap was certain to refuse", deferredReqs)
	}
	t.Logf("synced %d x %d MiB blocks; %d hashes requested; peak cache %d MiB", n, size/mib, requested, maxBytes/mib)
}

// invariantCheckingPeer runs after once each BlocksMsg has been delivered.
type invariantCheckingPeer struct {
	*cacheTestPeer
	after func()
}

func (p *invariantCheckingPeer) RequestBlocks(hashes []types.Hash) error {
	err := p.cacheTestPeer.RequestBlocks(hashes)
	p.after()
	return err
}
