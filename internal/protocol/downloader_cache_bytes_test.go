package protocol

// Regression tests for #52 / LUP-189: blockCache byte accounting must charge
// the PublicKey and Signature payloads of the momentum, every AccountBlock and
// every DescendantBlock at any depth, walk descendants without recursion, and
// never wrap on overflow.

import (
	"context"
	"encoding/binary"
	"fmt"
	"math"
	"os"
	"os/exec"
	"runtime/debug"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"
	"unsafe"

	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

func lup189Hash(n uint64) types.Hash {
	var h types.Hash
	h[0] = 0x52
	binary.BigEndian.PutUint64(h[24:32], n)
	return h
}

func lup189NodeID(n uint64) p2p.NodeID {
	var id p2p.NodeID
	id[0] = 0x52
	binary.BigEndian.PutUint64(id[56:64], n)
	return id
}

// lup189PayloadBytes independently sums len(Data)+len(PublicKey)+len(Signature)
// over the momentum and every account block at any depth (breadth-first,
// saturating).
func lup189PayloadBytes(dm *nom.DetailedMomentum) int64 {
	var total int64
	add := func(b ...[]byte) {
		for _, p := range b {
			total = addCacheBytes(total, int64(len(p)))
		}
	}
	if m := dm.Momentum; m != nil {
		add(m.Data, m.PublicKey, m.Signature)
	}
	queue := append([]*nom.AccountBlock(nil), dm.AccountBlocks...)
	for len(queue) > 0 {
		blk := queue[0]
		queue = queue[1:]
		if blk == nil {
			continue
		}
		add(blk.Data, blk.PublicKey, blk.Signature)
		queue = append(queue, blk.DescendantBlocks...)
	}
	return total
}

// lup189AssertCacheAccounting checks that blockCacheBytes equals the
// (saturating) sum of per-entry charges and that every charge equals the
// estimate of the cached momentum and covers all of its payload bytes.
func lup189AssertCacheAccounting(t *testing.T, d *Downloader) {
	t.Helper()
	d.mu.Lock()
	defer d.mu.Unlock()
	if err := lup189CacheAccountingErrLocked(d); err != nil {
		t.Fatal(err)
	}
}

func lup189CacheAccountingErrLocked(d *Downloader) error {
	var sum int64
	for h, cb := range d.blockCache {
		if cb.dm == nil || cb.dm.Momentum == nil || cb.dm.Momentum.Hash != h {
			return fmt.Errorf("blockCache[%x] holds a mismatched momentum", h[:4])
		}
		if est := estimateDetailedMomentumBytes(cb.dm); cb.bytes != est {
			return fmt.Errorf("height %d charged %d bytes, estimate is %d", cb.height, cb.bytes, est)
		}
		if payload := lup189PayloadBytes(cb.dm); cb.bytes < payload {
			return fmt.Errorf("height %d charged %d bytes < %d payload bytes", cb.height, cb.bytes, payload)
		}
		sum = addCacheBytes(sum, cb.bytes)
	}
	if d.blockCacheBytes != sum {
		return fmt.Errorf("blockCacheBytes = %d, sum of %d cached charges = %d", d.blockCacheBytes, len(d.blockCache), sum)
	}
	return nil
}

// lup189Momentums builds n momentums at heights 1..n. Every momentum, its one
// account block and that block's one descendant carry the same sig/pk slices
// (shared backing, so large payloads cost no extra test memory).
func lup189Momentums(n int, sig, pk []byte) []*nom.DetailedMomentum {
	out := make([]*nom.DetailedMomentum, n)
	for i := range out {
		height := uint64(i + 1)
		out[i] = &nom.DetailedMomentum{
			Momentum: &nom.Momentum{
				Height:    height,
				Hash:      lup189Hash(height),
				PublicKey: pk,
				Signature: sig,
			},
			AccountBlocks: []*nom.AccountBlock{{
				PublicKey: pk,
				Signature: sig,
				DescendantBlocks: []*nom.AccountBlock{{
					PublicKey: pk,
					Signature: sig,
				}},
			}},
		}
	}
	return out
}

// lup189SyncingDownloader returns a Downloader in an active session whose
// queue wants every momentum in dms.
func lup189SyncingDownloader(dms []*nom.DetailedMomentum) *Downloader {
	d := NewDownloader(DownloaderConfig{})
	d.mu.Lock()
	d.syncing = true
	for _, dm := range dms {
		h := dm.Momentum.Hash
		d.hashQueueSet[h] = struct{}{}
		d.insertOrderedHashLocked(h, dm.Momentum.Height)
	}
	d.mu.Unlock()
	return d
}

// lup189FakeLen returns a slice whose len and cap are n but which is backed by
// a single element. The estimator only reads len(), so this exercises
// saturation without allocating n elements. Never index past [0].
func lup189FakeLen[T any](n int) []T {
	type sliceHeader struct {
		data     unsafe.Pointer
		len, cap int
	}
	s := make([]T, 1)
	hdr := (*sliceHeader)(unsafe.Pointer(&s))
	hdr.len = n
	hdr.cap = n
	return s
}

func TestLUP189_CacheByteOverheadsCoverStructSizes(t *testing.T) {
	perMomentum := unsafe.Sizeof(nom.DetailedMomentum{}) + unsafe.Sizeof(nom.Momentum{}) +
		unsafe.Sizeof(types.Hash{}) + unsafe.Sizeof(cachedBlock{})
	if int64(perMomentum) > detailedMomentumOverheadBytes {
		t.Fatalf("DetailedMomentum+Momentum+map key+cachedBlock = %d bytes > detailedMomentumOverheadBytes %d",
			perMomentum, detailedMomentumOverheadBytes)
	}
	if sz := unsafe.Sizeof(nom.AccountBlock{}); int64(sz) > accountBlockOverheadBytes {
		t.Fatalf("AccountBlock = %d bytes > accountBlockOverheadBytes %d", sz, accountBlockOverheadBytes)
	}
	if sz := unsafe.Sizeof((*nom.AccountBlock)(nil)); int64(sz) > blockPointerSlotBytes {
		t.Fatalf("*AccountBlock = %d bytes > blockPointerSlotBytes %d", sz, blockPointerSlotBytes)
	}
	if sz := unsafe.Sizeof(types.AccountHeader{}); int64(sz) > momentumContentEntryBytes {
		t.Fatalf("AccountHeader = %d bytes > momentumContentEntryBytes %d", sz, momentumContentEntryBytes)
	}
}

func TestLUP189_EstimateNilAndEmptyBlocks(t *testing.T) {
	const (
		base = detailedMomentumOverheadBytes
		slot = blockPointerSlotBytes
		ab   = accountBlockOverheadBytes
	)
	var fixed nom.AccountBlock
	fixed.Hash = lup189Hash(1)
	fixed.PreviousHash = lup189Hash(2)
	fixed.ChangesHash = lup189Hash(3)
	fixed.FromBlockHash = lup189Hash(4)
	fixed.Amount[0] = math.MaxUint64
	fixed.Height = 9

	cases := []struct {
		name string
		dm   *nom.DetailedMomentum
		want int64
	}{
		{"nil", nil, 0},
		{"zero value", &nom.DetailedMomentum{}, base},
		{"empty momentum", &nom.DetailedMomentum{Momentum: &nom.Momentum{}}, base},
		{"empty non-nil slices", &nom.DetailedMomentum{
			Momentum: &nom.Momentum{
				Data:      []byte{},
				Content:   nom.MomentumContent{},
				PublicKey: []byte{},
				Signature: []byte{},
			},
			AccountBlocks: []*nom.AccountBlock{},
		}, base},
		{"fixed-size momentum fields are struct overhead", &nom.DetailedMomentum{Momentum: &nom.Momentum{
			Hash:            lup189Hash(1),
			PreviousHash:    lup189Hash(2),
			ChangesHash:     lup189Hash(3),
			Height:          7,
			NextFusionPrice: 1,
		}}, base},
		{"nil account blocks charge their slots", &nom.DetailedMomentum{
			AccountBlocks: []*nom.AccountBlock{nil, nil, nil},
		}, base + 3*slot},
		{"empty account block", &nom.DetailedMomentum{
			AccountBlocks: []*nom.AccountBlock{{}},
		}, base + slot + ab},
		{"fixed-size block fields are struct overhead", &nom.DetailedMomentum{
			AccountBlocks: []*nom.AccountBlock{&fixed},
		}, base + slot + ab},
		{"nil and empty descendants", &nom.DetailedMomentum{
			AccountBlocks: []*nom.AccountBlock{{
				DescendantBlocks: []*nom.AccountBlock{nil, {}, {DescendantBlocks: []*nom.AccountBlock{}}},
			}},
		}, base + slot + ab + 3*slot + 2*ab},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := estimateDetailedMomentumBytes(tc.dm); got != tc.want {
				t.Fatalf("estimate = %d, want %d", got, tc.want)
			}
		})
	}
}

func TestLUP189_EstimateCountsMomentumSignatureAndPublicKey(t *testing.T) {
	const (
		sigLen     = 4 << 20
		pkLen      = 1 << 20
		dataLen    = 3
		contentLen = 2
	)
	m := &nom.Momentum{Data: make([]byte, dataLen), Content: make(nom.MomentumContent, contentLen)}
	dm := &nom.DetailedMomentum{Momentum: m}

	before := estimateDetailedMomentumBytes(dm)
	if want := detailedMomentumOverheadBytes + contentLen*momentumContentEntryBytes + dataLen; before != want {
		t.Fatalf("estimate without sig/pk = %d, want %d", before, want)
	}
	m.Signature = make([]byte, sigLen)
	if got := estimateDetailedMomentumBytes(dm); got-before != sigLen {
		t.Fatalf("4 MiB momentum Signature raised estimate by %d, want %d", got-before, sigLen)
	}
	m.PublicKey = make([]byte, pkLen)
	if got := estimateDetailedMomentumBytes(dm); got-before != sigLen+pkLen {
		t.Fatalf("Signature+PublicKey raised estimate by %d, want %d", got-before, sigLen+pkLen)
	}
}

// lup189Chain builds a single-path descendant chain of depth nodes. Node i
// carries Data/PublicKey/Signature of lengths i%7, i%5 and i%11 sliced from one
// shared buffer. It returns the root and the exact bytes the chain should cost,
// computed independently of the estimator.
func lup189Chain(depth int) (*nom.AccountBlock, int64) {
	pad := make([]byte, 16)
	nodes := make([]nom.AccountBlock, depth)
	var want int64
	for i := range nodes {
		n := &nodes[i]
		n.Data = pad[:i%7]
		n.PublicKey = pad[:i%5]
		n.Signature = pad[:i%11]
		want += blockPointerSlotBytes + accountBlockOverheadBytes + int64(i%7+i%5+i%11)
		if i > 0 {
			nodes[i-1].DescendantBlocks = []*nom.AccountBlock{n}
		}
	}
	return &nodes[0], want
}

func TestLUP189_EstimateCountsPayloadsAtEveryDescendantDepth(t *testing.T) {
	const (
		depth  = 4
		sigLen = 2 << 20
		pkLen  = 512 << 10
		data   = 1 << 10
	)
	for level := 0; level < depth; level++ {
		t.Run(fmt.Sprintf("level%d", level), func(t *testing.T) {
			nodes := make([]*nom.AccountBlock, depth)
			for i := range nodes {
				nodes[i] = &nom.AccountBlock{}
				if i > 0 {
					nodes[i-1].DescendantBlocks = []*nom.AccountBlock{nodes[i]}
				}
			}
			// A payload-free sibling at level 1 must not mask the deeper path.
			nodes[0].DescendantBlocks = append(nodes[0].DescendantBlocks, &nom.AccountBlock{})
			dm := &nom.DetailedMomentum{Momentum: &nom.Momentum{}, AccountBlocks: []*nom.AccountBlock{nodes[0]}}

			before := estimateDetailedMomentumBytes(dm)
			if want := detailedMomentumOverheadBytes + (depth+1)*(blockPointerSlotBytes+accountBlockOverheadBytes); before != want {
				t.Fatalf("payload-free estimate = %d, want %d", before, want)
			}
			nodes[level].Signature = make([]byte, sigLen)
			nodes[level].PublicKey = make([]byte, pkLen)
			nodes[level].Data = make([]byte, data)
			if got := estimateDetailedMomentumBytes(dm); got-before != sigLen+pkLen+data {
				t.Fatalf("payload at depth %d raised estimate by %d, want %d", level, got-before, sigLen+pkLen+data)
			}
		})
	}
}

func TestLUP189_EstimateDeepAndWideDescendantTreesExactly(t *testing.T) {
	for _, depth := range []int{nom.MaxDescendantDepth, 5 * nom.MaxDescendantDepth} {
		t.Run(fmt.Sprintf("chain%d", depth), func(t *testing.T) {
			root, chainBytes := lup189Chain(depth)
			dm := &nom.DetailedMomentum{Momentum: &nom.Momentum{}, AccountBlocks: []*nom.AccountBlock{root}}
			if got, want := estimateDetailedMomentumBytes(dm), detailedMomentumOverheadBytes+chainBytes; got != want {
				t.Fatalf("depth-%d chain estimate = %d, want %d", depth, got, want)
			}
		})
	}

	t.Run("wide", func(t *testing.T) {
		const (
			roots    = 3
			fanOut   = 3
			maxLevel = 6
		)
		pad := make([]byte, 32)
		want := detailedMomentumOverheadBytes
		nodes := 0
		newNode := func() *nom.AccountBlock {
			nodes++
			n := &nom.AccountBlock{
				Data:      pad[:nodes%13],
				PublicKey: pad[:nodes%32],
				Signature: pad[:nodes%29],
			}
			want += blockPointerSlotBytes + accountBlockOverheadBytes + int64(nodes%13+nodes%32+nodes%29)
			return n
		}
		type item struct {
			blk   *nom.AccountBlock
			level int
		}
		dm := &nom.DetailedMomentum{Momentum: &nom.Momentum{}}
		var queue []item
		for i := 0; i < roots; i++ {
			blk := newNode()
			dm.AccountBlocks = append(dm.AccountBlocks, blk)
			queue = append(queue, item{blk, 0})
		}
		for len(queue) > 0 {
			it := queue[0]
			queue = queue[1:]
			if it.level == maxLevel {
				continue
			}
			for c := 0; c < fanOut; c++ {
				child := newNode()
				it.blk.DescendantBlocks = append(it.blk.DescendantBlocks, child)
				queue = append(queue, item{child, it.level + 1})
			}
		}
		if wantNodes := roots * (1093); nodes != wantNodes { // 1093 = sum 3^0..3^6
			t.Fatalf("built %d nodes, want %d", nodes, wantNodes)
		}
		if got := estimateDetailedMomentumBytes(dm); got != want {
			t.Fatalf("wide tree estimate = %d, want %d", got, want)
		}
	})
}

const (
	lup189StackChildEnv = "LUP189_STACK_CHILD"
	lup189StackLimit    = 256 << 10
	lup189StackDepth    = 4 * nom.MaxDescendantDepth
)

// lup189RecursiveBlockBytes is the recursive walker the fix must not be. It is
// only the control that proves the stack-limit harness detects recursion.
func lup189RecursiveBlockBytes(blk *nom.AccountBlock) int64 {
	if blk == nil {
		return blockPointerSlotBytes
	}
	n := blockPointerSlotBytes + accountBlockOverheadBytes + int64(len(blk.Data)+len(blk.PublicKey)+len(blk.Signature))
	for _, c := range blk.DescendantBlocks {
		n += lup189RecursiveBlockBytes(c)
	}
	return n
}

// TestLUP189_EstimateIsIterativeUnderTinyStackLimit re-runs itself in a child
// process with debug.SetMaxStack(256 KiB) and walks a 40,000-deep descendant
// chain. A recursive walker needs megabytes of stack there and the runtime
// aborts it (verified by the control); the iterative estimator must return the
// exact total.
func TestLUP189_EstimateIsIterativeUnderTinyStackLimit(t *testing.T) {
	if mode := os.Getenv(lup189StackChildEnv); mode != "" {
		root, chainBytes := lup189Chain(lup189StackDepth)
		dm := &nom.DetailedMomentum{Momentum: &nom.Momentum{}, AccountBlocks: []*nom.AccountBlock{root}}
		want := detailedMomentumOverheadBytes + chainBytes
		debug.SetMaxStack(lup189StackLimit)
		var got int64
		switch mode {
		case "iterative":
			got = estimateDetailedMomentumBytes(dm)
		case "recursive":
			got = detailedMomentumOverheadBytes + lup189RecursiveBlockBytes(root)
		default:
			t.Fatalf("unknown %s mode %q", lup189StackChildEnv, mode)
		}
		if got != want {
			t.Fatalf("%s estimate = %d, want %d", mode, got, want)
		}
		return
	}

	run := func(mode string) (string, error) {
		cmd := exec.Command(os.Args[0], "-test.run=^TestLUP189_EstimateIsIterativeUnderTinyStackLimit$", "-test.count=1")
		cmd.Env = append(os.Environ(), lup189StackChildEnv+"="+mode)
		out, err := cmd.CombinedOutput()
		return string(out), err
	}

	out, err := run("recursive")
	if err == nil || !strings.Contains(out, "stack exceeds") {
		t.Fatalf("control: recursive walk of a %d-deep chain did not overflow a %d-byte stack (err=%v); harness cannot detect recursion:\n%s",
			lup189StackDepth, lup189StackLimit, err, out)
	}
	out, err = run("iterative")
	if err != nil {
		t.Fatalf("estimateDetailedMomentumBytes failed on a %d-deep chain under a %d-byte stack limit: %v\n%s",
			lup189StackDepth, lup189StackLimit, err, out)
	}
}

func TestLUP189_SaturatingArithmetic(t *testing.T) {
	addCases := []struct{ a, b, want int64 }{
		{7, 0, 7},
		{7, -3, 7},
		{7, 5, 12},
		{math.MaxInt64 - 5, 5, math.MaxInt64},
		{math.MaxInt64 - 5, 6, math.MaxInt64},
		{math.MaxInt64, math.MaxInt64, math.MaxInt64},
	}
	for _, c := range addCases {
		if got := addCacheBytes(c.a, c.b); got != c.want {
			t.Errorf("addCacheBytes(%d, %d) = %d, want %d", c.a, c.b, got, c.want)
		}
	}
	mulCases := []struct {
		n    int
		unit int64
		want int64
	}{
		{0, 64, 0},
		{-1, 64, 0},
		{3, 0, 0},
		{3, 64, 192},
		{math.MaxInt32, 2, 2 * math.MaxInt32},
	}
	if strconv.IntSize == 64 {
		mulCases = append(mulCases,
			struct {
				n    int
				unit int64
				want int64
			}{math.MaxInt64 / 64, 64, (math.MaxInt64 / 64) * 64},
			struct {
				n    int
				unit int64
				want int64
			}{math.MaxInt64/64 + 1, 64, math.MaxInt64},
			struct {
				n    int
				unit int64
				want int64
			}{math.MaxInt, math.MaxInt64, math.MaxInt64},
		)
	}
	for _, c := range mulCases {
		if got := mulCacheBytes(c.n, c.unit); got != c.want {
			t.Errorf("mulCacheBytes(%d, %d) = %d, want %d", c.n, c.unit, got, c.want)
		}
	}
}

func TestLUP189_EstimateSaturatesInsteadOfWrapping(t *testing.T) {
	if strconv.IntSize < 64 {
		t.Skip("needs 64-bit int lengths to exceed math.MaxInt64 in total")
	}
	huge := lup189FakeLen[byte](math.MaxInt / 2)
	cases := []struct {
		name string
		dm   *nom.DetailedMomentum
	}{
		{"momentum payloads", &nom.DetailedMomentum{Momentum: &nom.Momentum{
			Data: huge, PublicKey: huge, Signature: huge,
		}}},
		{"momentum content", &nom.DetailedMomentum{Momentum: &nom.Momentum{
			Content: lup189FakeLen[types.AccountHeader](math.MaxInt/int(momentumContentEntryBytes) + 1),
		}}},
		{"block and descendant payloads", &nom.DetailedMomentum{
			Momentum: &nom.Momentum{},
			AccountBlocks: []*nom.AccountBlock{{
				Signature:        huge,
				DescendantBlocks: []*nom.AccountBlock{{PublicKey: huge, Signature: huge}},
			}},
		}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := estimateDetailedMomentumBytes(tc.dm); got != math.MaxInt64 {
				t.Fatalf("estimate = %d, want saturation at math.MaxInt64", got)
			}
		})
	}
}

// TestLUP189_SaturatedEstimateCannotWrapAdmission fills the cache to the
// head-of-line slot count, then delivers a momentum whose estimate saturates.
// The pre-fix comparison (cached+size > cap) wrapped negative and admitted it
// without eviction; the fix must evict the highest height and keep
// blockCacheBytes equal to the saturating sum of the charges.
func TestLUP189_SaturatedEstimateCannotWrapAdmission(t *testing.T) {
	if strconv.IntSize < 64 {
		t.Skip("needs 64-bit int lengths to exceed math.MaxInt64 in total")
	}
	huge := lup189FakeLen[byte](math.MaxInt / 2)
	filler := make([]*nom.DetailedMomentum, HeadOfLinePrioritySlots)
	for i := range filler {
		height := uint64(1_000 + i)
		filler[i] = &nom.DetailedMomentum{Momentum: &nom.Momentum{Height: height, Hash: lup189Hash(height)}}
	}
	giant := &nom.DetailedMomentum{Momentum: &nom.Momentum{
		Height: 10, Hash: lup189Hash(10), Data: huge, PublicKey: huge, Signature: huge,
	}}
	small := &nom.DetailedMomentum{Momentum: &nom.Momentum{Height: 11, Hash: lup189Hash(11)}}
	if est := estimateDetailedMomentumBytes(giant); est != math.MaxInt64 {
		t.Fatalf("precondition: giant estimate = %d, want math.MaxInt64", est)
	}

	d := lup189SyncingDownloader(append([]*nom.DetailedMomentum{giant, small}, filler...))
	peer := lup189NodeID(1)
	if added := d.DeliverBlocks(peer, filler); added != len(filler) {
		t.Fatalf("filler admitted %d of %d", added, len(filler))
	}
	lup189AssertCacheAccounting(t, d)

	if added := d.DeliverBlocks(peer, []*nom.DetailedMomentum{giant}); added != 1 {
		t.Fatalf("giant head-of-line momentum admitted %d, want 1 (after evicting a higher height)", added)
	}
	d.mu.Lock()
	_, highestKept := d.blockCache[filler[len(filler)-1].Momentum.Hash]
	gotBytes, gotLen := d.blockCacheBytes, len(d.blockCache)
	d.mu.Unlock()
	if highestKept {
		t.Fatal("saturated estimate skipped eviction: highest cached height was not evicted (overflow wrapped the cap check)")
	}
	if gotBytes != math.MaxInt64 || gotLen != HeadOfLinePrioritySlots {
		t.Fatalf("after giant: blockCacheBytes=%d len=%d, want MaxInt64 and %d", gotBytes, gotLen, HeadOfLinePrioritySlots)
	}
	lup189AssertCacheAccounting(t, d)

	// The cap is still binding while saturated: the next lower height evicts again.
	if added := d.DeliverBlocks(peer, []*nom.DetailedMomentum{small}); added != 1 {
		t.Fatalf("small momentum admitted %d, want 1", added)
	}
	lup189AssertCacheAccounting(t, d)

	// Releasing the saturated entry restores the exact total of the survivors.
	d.mu.Lock()
	if !d.uncacheBlockLocked(giant.Momentum.Hash) {
		d.mu.Unlock()
		t.Fatal("giant momentum missing from cache")
	}
	want := d.cachedBytesLocked()
	got := d.blockCacheBytes
	d.mu.Unlock()
	if got != want || got <= 0 || got == math.MaxInt64 {
		t.Fatalf("after releasing saturated entry blockCacheBytes = %d, want exact survivor total %d", got, want)
	}
	lup189AssertCacheAccounting(t, d)
}

func TestLUP189_DeliverBlocksChargesSignaturePayloadsAgainstByteCap(t *testing.T) {
	const n = 1_024
	peer := lup189NodeID(1)
	deliverAscending := func(t *testing.T, d *Downloader, dms []*nom.DetailedMomentum) {
		t.Helper()
		for i := 0; i < len(dms); i += 64 {
			d.DeliverBlocks(peer, dms[i:i+64])
			lup189AssertCacheAccounting(t, d)
		}
	}

	t.Run("control: small signatures all fit", func(t *testing.T) {
		dms := lup189Momentums(n, make([]byte, 64), make([]byte, 32))
		d := lup189SyncingDownloader(dms)
		deliverAscending(t, d, dms)
		d.mu.Lock()
		defer d.mu.Unlock()
		if len(d.blockCache) != n {
			t.Fatalf("cached %d of %d small momentums, want all", len(d.blockCache), n)
		}
	})

	t.Run("32 KiB signatures at three depths engage the cap", func(t *testing.T) {
		sig, pk := make([]byte, 32<<10), make([]byte, 32)
		dms := lup189Momentums(n, sig, pk)
		var total int64
		for _, dm := range dms {
			total += estimateDetailedMomentumBytes(dm)
		}
		if total <= BlockCacheMaxBytes {
			t.Fatalf("precondition: %d momentums cost %d bytes, need > %d", n, total, BlockCacheMaxBytes)
		}
		d := lup189SyncingDownloader(dms)
		deliverAscending(t, d, dms)

		d.mu.Lock()
		defer d.mu.Unlock()
		if len(d.blockCache) >= n {
			t.Fatalf("all %d momentums cached with blockCacheBytes=%d: signature/public-key bytes were not charged",
				n, d.blockCacheBytes)
		}
		if len(d.blockOrder) != n {
			t.Fatalf("blockOrder len = %d, want %d (rejected momentums must stay queued)", len(d.blockOrder), n)
		}
		for _, dm := range dms {
			h := dm.Momentum.Hash
			if _, cached := d.blockCache[h]; cached {
				continue
			}
			if _, queued := d.hashQueueSet[h]; !queued {
				t.Fatalf("height %d rejected by the byte cap and dropped from hashQueueSet", dm.Momentum.Height)
			}
			if _, pending := d.pendingBlocks[h]; pending {
				t.Fatalf("height %d rejected by the byte cap but left pending (would not re-fetch)", dm.Momentum.Height)
			}
		}
	})
}

func TestLUP189_EvictAndPopReleaseExactChargedBytes(t *testing.T) {
	const n = 1_024
	sig, pk := make([]byte, 32<<10), make([]byte, 32)
	dms := lup189Momentums(n, sig, pk)
	d := lup189SyncingDownloader(dms)
	peer := lup189NodeID(1)

	// Deliver newest-first so every arrival is lower than everything cached and
	// the byte cap must evict the highest cached height to admit it.
	for hi := n; hi > 0; hi -= 64 {
		chunk := make([]*nom.DetailedMomentum, 0, 64)
		for i := hi - 1; i >= hi-64; i-- {
			chunk = append(chunk, dms[i])
		}
		d.DeliverBlocks(peer, chunk)
		lup189AssertCacheAccounting(t, d)
	}

	d.mu.Lock()
	defer d.mu.Unlock()
	cached := len(d.blockCache)
	if cached == 0 || cached >= n {
		t.Fatalf("cached %d of %d momentums; the byte cap should have forced evictions", cached, n)
	}
	for i, dm := range dms {
		_, ok := d.blockCache[dm.Momentum.Hash]
		if ok != (i < cached) {
			t.Fatalf("height %d cached=%v; eviction must keep exactly the lowest %d heights", dm.Momentum.Height, ok, cached)
		}
	}

	// Pop in import order, as the scheduler does: each release must return
	// exactly the bytes charged at admission, ending at zero.
	for i := 0; i < cached; i++ {
		h := dms[i].Momentum.Hash
		charged := d.blockCache[h].bytes
		before := d.blockCacheBytes
		if !d.uncacheBlockLocked(h) {
			t.Fatalf("height %d missing at pop", i+1)
		}
		if released := before - d.blockCacheBytes; released != charged {
			t.Fatalf("pop of height %d released %d bytes, charged %d", i+1, released, charged)
		}
		if err := lup189CacheAccountingErrLocked(d); err != nil {
			t.Fatal(err)
		}
	}
	if d.blockCacheBytes != 0 || len(d.blockCache) != 0 {
		t.Fatalf("after popping everything blockCacheBytes=%d len=%d, want 0/0", d.blockCacheBytes, len(d.blockCache))
	}
	if d.uncacheBlockLocked(dms[0].Momentum.Hash) {
		t.Fatal("second release of the same hash succeeded")
	}
}

type lup189Peer struct {
	id       p2p.NodeID
	head     types.Hash
	height   uint64
	onHashes func(from, count uint64)
	onBlocks func(hashes []types.Hash)
}

func (p *lup189Peer) ID() p2p.NodeID                          { return p.id }
func (p *lup189Peer) Head() (types.Hash, uint64)              { return p.head, p.height }
func (p *lup189Peer) RequestHashes(types.Hash, uint64) error  { return nil }
func (p *lup189Peer) Disconnect(p2p.DiscReason)               {}
func (p *lup189Peer) RequestBlocks(hashes []types.Hash) error { p.onBlocks(hashes); return nil }
func (p *lup189Peer) RequestHashesFromNumber(from, count uint64) error {
	p.onHashes(from, count)
	return nil
}

// TestLUP189_SyncSessionKeepsCacheBytesExactAcrossInsertEvictPop runs a real
// sync session over momentums carrying 32 KiB signatures at three depths. The
// first import is held until the byte cap binds, so the scheduler's own
// admission, eviction and drop paths run; every delivery and every popped
// import batch must leave blockCacheBytes equal to the sum of exact charges.
func TestLUP189_SyncSessionKeepsCacheBytesExactAcrossInsertEvictPop(t *testing.T) {
	const total = 2_048
	sig, pk := make([]byte, 32<<10), make([]byte, 32)

	genesis := lup189Hash(1 << 32)
	byHeight := make(map[uint64]*nom.DetailedMomentum, total)
	byHash := make(map[types.Hash]*nom.DetailedMomentum, total)
	prev := genesis
	var perMomentum int64
	for i, dm := range lup189Momentums(total, sig, pk) {
		height := uint64(i + 2)
		dm.Momentum.Height = height
		dm.Momentum.Hash = lup189Hash(height)
		dm.Momentum.PreviousHash = prev
		prev = dm.Momentum.Hash
		byHeight[height] = dm
		byHash[dm.Momentum.Hash] = dm
		perMomentum = estimateDetailedMomentumBytes(dm)
	}
	tip := prev

	var (
		headMu  sync.Mutex
		curH    uint64 = 1
		curHash        = genesis
		canon          = map[types.Hash]bool{genesis: true}

		checkMu    sync.Mutex
		firstErr   error
		capReached bool
		imports    int
	)
	recordErr := func(err error) {
		checkMu.Lock()
		if firstErr == nil {
			firstErr = err
		}
		checkMu.Unlock()
	}

	var d *Downloader
	d = NewDownloader(DownloaderConfig{
		CurrentHead: func() (types.Hash, uint64) {
			headMu.Lock()
			defer headMu.Unlock()
			return curHash, curH
		},
		HasMomentum: func(h types.Hash) bool {
			headMu.Lock()
			defer headMu.Unlock()
			return canon[h]
		},
		ImportBatch: func(ctx context.Context, _ p2p.NodeID, batch []*nom.DetailedMomentum) (ReorgOutcome, error) {
			checkMu.Lock()
			imports++
			first := imports == 1
			checkMu.Unlock()
			if first {
				// Hold the first import until the next momentum no longer fits
				// under the byte cap. Without signature accounting the cache
				// never gets there.
				deadline := time.Now().Add(15 * time.Second)
				for {
					d.mu.Lock()
					binding := d.blockCacheBytes+perMomentum > BlockCacheMaxBytes
					d.mu.Unlock()
					if binding {
						checkMu.Lock()
						capReached = true
						checkMu.Unlock()
						break
					}
					if time.Now().After(deadline) || ctx.Err() != nil {
						break
					}
					time.Sleep(time.Millisecond)
				}
			}

			d.mu.Lock()
			err := lup189CacheAccountingErrLocked(d)
			for _, dm := range batch {
				if _, still := d.blockCache[dm.Momentum.Hash]; still && err == nil {
					err = fmt.Errorf("height %d handed to import but still cached", dm.Momentum.Height)
				}
			}
			d.mu.Unlock()
			if err != nil {
				recordErr(fmt.Errorf("at import: %w", err))
			}

			headMu.Lock()
			defer headMu.Unlock()
			for _, dm := range batch {
				if dm.Momentum.Height != curH+1 || dm.Momentum.PreviousHash != curHash {
					return ReorgOutcome{}, ErrBatchNonContiguous
				}
				curH = dm.Momentum.Height
				curHash = dm.Momentum.Hash
				canon[curHash] = true
			}
			return ReorgOutcome{Imported: len(batch), NewHeight: curH, NewHash: curHash}, nil
		},
	})

	origin := &lup189Peer{id: lup189NodeID(52), head: tip, height: total + 1}
	origin.onHashes = func(from, count uint64) {
		out := make([]types.Hash, 0, count)
		for i := uint64(0); i < count; i++ {
			if dm, ok := byHeight[from+i]; ok {
				out = append(out, dm.Momentum.Hash)
			}
		}
		for i, j := 0, len(out)-1; i < j; i, j = i+1, j-1 {
			out[i], out[j] = out[j], out[i]
		}
		d.DeliverHashes(origin.id, out)
	}
	origin.onBlocks = func(hashes []types.Hash) {
		out := make([]*nom.DetailedMomentum, 0, len(hashes))
		for _, h := range hashes {
			if dm, ok := byHash[h]; ok {
				out = append(out, dm)
			}
		}
		d.DeliverBlocks(origin.id, out)
		d.mu.Lock()
		err := lup189CacheAccountingErrLocked(d)
		d.mu.Unlock()
		if err != nil {
			recordErr(fmt.Errorf("after delivery: %w", err))
		}
	}
	d.RegisterPeer(origin)

	ctx, cancel := context.WithTimeout(context.Background(), 60*time.Second)
	defer cancel()
	if err := d.SynchroniseWith(ctx, origin); err != nil {
		t.Fatalf("SynchroniseWith: %v", err)
	}

	checkMu.Lock()
	defer checkMu.Unlock()
	if firstErr != nil {
		t.Fatal(firstErr)
	}
	if !capReached {
		t.Fatalf("blockCache never approached the %d-byte cap while import was held: signature bytes not charged", BlockCacheMaxBytes)
	}
	headMu.Lock()
	defer headMu.Unlock()
	if curH != total+1 {
		t.Fatalf("synced to height %d, want %d", curH, total+1)
	}
}
