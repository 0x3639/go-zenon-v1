package nom

import (
	"bytes"
	"encoding/hex"
	"errors"
	"math/rand"
	"runtime"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/codec/rlp"
	"github.com/0x3639/go-zenon-v1/internal/common"
)

// Regression tests for #32 / LUP-166: DescendantBlocks are decoded lazily,
// one child at a time, so a descendant list of N malformed children costs
// O(1) memory instead of O(N), while every valid block decodes exactly as
// before and as go-zenon decodes it.

// descBombChildren fills a TxMsg up to the 10 MiB p2p message cap with
// one-byte empty lists (0xc0), each of which is a malformed AccountBlock. The
// pre-#32 decoder allocated about 3.6 GiB for this input before rejecting it.
const descBombChildren = 10_000_000

// descTestBlock builds a block whose fields are all derived from tag.
func descTestBlock(tag byte, height uint64, children ...*AccountBlock) *AccountBlock {
	fill := func(b []byte, v byte) {
		for i := range b {
			b[i] = v
		}
	}
	ab := &AccountBlock{
		Version:          1,
		ChainIdentifier:  3,
		BlockType:        2 + uint64(tag%4),
		Height:           height,
		Amount:           common.FromUint64(uint64(tag) * 1_000_000),
		Data:             []byte{tag, tag + 1, tag + 2},
		FusedPlasma:      21000,
		Difficulty:       uint64(tag) * 7,
		BasePlasma:       21000,
		TotalPlasma:      21000 + uint64(tag),
		DescendantBlocks: children,
	}
	fill(ab.Hash[:], tag)
	fill(ab.PreviousHash[:], tag+0x10)
	fill(ab.MomentumAcknowledged.Hash[:], tag+0x20)
	ab.MomentumAcknowledged.Height = 100 + uint64(tag)
	fill(ab.Address[:], tag+0x30)
	fill(ab.ToAddress[:], tag+0x40)
	fill(ab.TokenStandard[:], tag+0x50)
	fill(ab.FromBlockHash[:], tag+0x60)
	fill(ab.Nonce.Data[:], tag+0x70)
	fill(ab.ChangesHash[:], tag+0x80)
	return ab
}

// descTestTree is root(1) -> [c1(2) -> [g1(3)], c2(4)], in wire order.
func descTestTree() *AccountBlock {
	g1 := descTestBlock(0x03, 3)
	c1 := descTestBlock(0x02, 2, g1)
	c2 := descTestBlock(0x04, 4)
	return descTestBlock(0x01, 1, c1, c2)
}

// goZenonDescTestTreeRLP is descTestTree() encoded by go-zenon (commit
// 175f305) with geth's reflect encoder: rlp.EncodeToBytes(*nom.AccountBlock)
// on an identical chain/nom.AccountBlock tree.
const goZenonDescTestTreeRLP = "" +
	"f90407010303a00101010101010101010101010101010101010101010101010101010101010101a01111111111111111" +
	"11111111111111111111111111111111111111111111111101e2a0212121212121212121212121212121212121212121" +
	"212121212121212121212165943131313131313131313131313131313131313131944141414141414141414141414141" +
	"414141414141830f42408a51515151515151515151a06161616161616161616161616161616161616161616161616161" +
	"616161616161f90306f90202010304a00202020202020202020202020202020202020202020202020202020202020202" +
	"a0121212121212121212121212121212121212121212121212121212121212121202e2a0222222222222222222222222" +
	"222222222222222222222222222222222222222266943232323232323232323232323232323232323232944242424242" +
	"424242424242424242424242424242831e84808a52525252525252525252a06262626262626262626262626262626262" +
	"626262626262626262626262626262f90101f8ff010305a0030303030303030303030303030303030303030303030303" +
	"0303030303030303a0131313131313131313131313131313131313131313131313131313131313131303e2a023232323" +
	"232323232323232323232323232323232323232323232323232323236794333333333333333333333333333333333333" +
	"3333944343434343434343434343434343434343434343832dc6c08a53535353535353535353a0636363636363636363" +
	"6363636363636363636363636363636363636363636363c08303040582520815c988737373737373737382520882520b" +
	"a083838383838383838383838383838383838383838383838383838383838383838080830203048252080ec988727272" +
	"727272727282520882520aa082828282828282828282828282828282828282828282828282828282828282828080f8ff" +
	"010302a00404040404040404040404040404040404040404040404040404040404040404a01414141414141414141414" +
	"14141414141414141414141414141414141414141404e2a0242424242424242424242424242424242424242424242424" +
	"242424242424242468943434343434343434343434343434343434343434944444444444444444444444444444444444" +
	"444444833d09008a54545454545454545454a06464646464646464646464646464646464646464646464646464646464" +
	"646464c0830405068252081cc988747474747474747482520882520ca084848484848484848484848484848484848484" +
	"8484848484848484848484848480808301020382520807c9887171717171717171825208825209a08181818181818181" +
	"8181818181818181818181818181818181818181818181818080"

// rlpWithDescendantPayload returns ab's RLP encoding with the payload of its
// DescendantBlocks list (element 12) replaced by payload, verbatim.
func rlpWithDescendantPayload(t testing.TB, ab *AccountBlock, payload []byte) []byte {
	t.Helper()
	enc, err := ab.EncodeRLP()
	if err != nil {
		t.Fatalf("EncodeRLP: %v", err)
	}
	inner, _, err := rlp.SplitList(enc)
	if err != nil {
		t.Fatalf("SplitList: %v", err)
	}
	rem := inner
	for i := 0; i < 12; i++ {
		if _, _, rem, err = rlp.Split(rem); err != nil {
			t.Fatalf("Split field %d: %v", i, err)
		}
	}
	head := inner[:len(inner)-len(rem)]
	_, _, tail, err := rlp.Split(rem) // drop the original descendant list
	if err != nil {
		t.Fatalf("Split descendant list: %v", err)
	}
	body := make([]byte, 0, len(head)+rlp.HeaderSize(uint64(len(payload)))+len(payload)+len(tail))
	body = append(body, head...)
	body = rlp.AppendList(body, payload)
	body = append(body, tail...)
	return rlp.AppendList(nil, body)
}

func mustEncodeRLP(t testing.TB, ab *AccountBlock) []byte {
	t.Helper()
	enc, err := ab.EncodeRLP()
	if err != nil {
		t.Fatalf("EncodeRLP: %v", err)
	}
	return enc
}

// assertSameTree checks got against want node by node in wire (depth-first)
// order: field bytes, child count and order, and that a block without
// descendants decodes to a nil DescendantBlocks slice, as before #32.
func assertSameTree(t *testing.T, got, want *AccountBlock) {
	t.Helper()
	if !got.EqualBytes(want) {
		t.Fatalf("decoded tree differs from source tree")
	}
	type pair struct{ g, w *AccountBlock }
	stack := []pair{{got, want}}
	for n := 0; len(stack) > 0; n++ {
		p := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if p.g.Hash != p.w.Hash || p.g.Height != p.w.Height {
			t.Fatalf("node %d: got hash/height %x/%d, want %x/%d", n, p.g.Hash, p.g.Height, p.w.Hash, p.w.Height)
		}
		if len(p.g.DescendantBlocks) != len(p.w.DescendantBlocks) {
			t.Fatalf("node %d: %d descendants, want %d", n, len(p.g.DescendantBlocks), len(p.w.DescendantBlocks))
		}
		if len(p.w.DescendantBlocks) == 0 && p.g.DescendantBlocks != nil {
			t.Fatalf("node %d: leaf decoded with non-nil DescendantBlocks", n)
		}
		for i := len(p.w.DescendantBlocks) - 1; i >= 0; i-- {
			stack = append(stack, pair{p.g.DescendantBlocks[i], p.w.DescendantBlocks[i]})
		}
	}
}

func TestDecodeAccountBlockRLPNestedDescendantsMatchGoZenon(t *testing.T) {
	t.Parallel()

	golden, err := hex.DecodeString(goZenonDescTestTreeRLP)
	if err != nil {
		t.Fatal(err)
	}
	want := descTestTree()

	if enc := mustEncodeRLP(t, want); !bytes.Equal(enc, golden) {
		t.Fatalf("EncodeRLP differs from go-zenon:\n got %x\nwant %x", enc, golden)
	}

	got, err := DecodeAccountBlockRLP(golden)
	if err != nil {
		t.Fatalf("DecodeAccountBlockRLP(go-zenon bytes): %v", err)
	}
	assertSameTree(t, got, want)
	if re := mustEncodeRLP(t, got); !bytes.Equal(re, golden) {
		t.Fatalf("re-encoded go-zenon bytes differ")
	}

	// The stream decoder (used for DetailedMomentum block lists) stops exactly
	// at the end of the tree; the standalone decoder rejects trailing bytes.
	trailer := []byte{0xc0, 0x80}
	streamed, rest, err := decodeAccountBlockRLPStream(append(append([]byte(nil), golden...), trailer...))
	if err != nil || !bytes.Equal(rest, trailer) {
		t.Fatalf("stream decode = rest %x, err %v; want rest %x", rest, err, trailer)
	}
	assertSameTree(t, streamed, want)
	if _, err := DecodeAccountBlockRLP(append(append([]byte(nil), golden...), 0x00)); !errors.Is(err, rlp.ErrTrailingBytes) {
		t.Fatalf("trailing byte err = %v, want ErrTrailingBytes", err)
	}
}

func TestDecodeAccountBlockRLPNestedDescendantsRoundTrip(t *testing.T) {
	t.Parallel()

	r := rand.New(rand.NewSource(32166))
	tag := byte(0)
	var gen func(depth int) *AccountBlock
	gen = func(depth int) *AccountBlock {
		tag++
		ab := descTestBlock(tag, uint64(tag))
		r.Read(ab.Hash[:]) // unique per node, so order mistakes are caught
		ab.Data = make([]byte, []int{0, 1, 55, 56, 300}[r.Intn(5)])
		r.Read(ab.Data)
		if depth > 0 {
			n := r.Intn(4)
			if r.Intn(20) == 0 {
				n = 50 + r.Intn(150) // wide sibling list
			}
			for i := 0; i < n; i++ {
				ab.DescendantBlocks = append(ab.DescendantBlocks, gen(depth-1))
			}
		}
		return ab
	}

	trees := []*AccountBlock{descTestTree()}
	wide := descTestBlock(0xee, 1)
	for i := 0; i < 5000; i++ {
		c := descTestBlock(byte(i), uint64(i))
		c.Hash[0], c.Hash[1] = byte(i>>8), byte(i)
		wide.DescendantBlocks = append(wide.DescendantBlocks, c)
	}
	trees = append(trees, wide)
	for i := 0; i < 300; i++ {
		trees = append(trees, gen(r.Intn(6)))
	}

	for i, want := range trees {
		enc := mustEncodeRLP(t, want)
		got, err := DecodeAccountBlockRLP(enc)
		if err != nil {
			t.Fatalf("tree %d: DecodeAccountBlockRLP: %v", i, err)
		}
		assertSameTree(t, got, want)
		if re := mustEncodeRLP(t, got); !bytes.Equal(re, enc) {
			t.Fatalf("tree %d: re-encoding differs", i)
		}
	}

	// Several descendant-carrying blocks back to back inside a DetailedMomentum.
	dm := &DetailedMomentum{
		Momentum:      &Momentum{Version: 1, ChainIdentifier: 3, Height: 7},
		AccountBlocks: []*AccountBlock{trees[0], trees[2], trees[3], trees[4]},
	}
	dmEnc, err := dm.EncodeRLP()
	if err != nil {
		t.Fatalf("DetailedMomentum.EncodeRLP: %v", err)
	}
	gotDM, err := DecodeDetailedMomentumRLP(dmEnc)
	if err != nil {
		t.Fatalf("DecodeDetailedMomentumRLP: %v", err)
	}
	if len(gotDM.AccountBlocks) != len(dm.AccountBlocks) {
		t.Fatalf("DetailedMomentum: %d blocks, want %d", len(gotDM.AccountBlocks), len(dm.AccountBlocks))
	}
	for i := range dm.AccountBlocks {
		assertSameTree(t, gotDM.AccountBlocks[i], dm.AccountBlocks[i])
	}
}

func TestDecodeAccountBlockRLPRejectsMalformedDescendants(t *testing.T) {
	t.Parallel()

	root := descTestBlock(0x01, 1)
	leafEnc := mustEncodeRLP(t, descTestBlock(0x05, 5))
	parentEnc := mustEncodeRLP(t, descTestBlock(0x06, 6, descTestBlock(0x07, 7)))
	cat := func(parts ...[]byte) []byte { return bytes.Join(parts, nil) }

	extraField := func() []byte { // valid child list with a 23rd element
		inner, _, err := rlp.SplitList(leafEnc)
		if err != nil {
			t.Fatal(err)
		}
		return rlp.AppendList(nil, cat(inner, []byte{0x80}))
	}()

	cases := []struct {
		name    string
		payload []byte
		want    error
	}{
		{"empty child", []byte{0xc0}, rlp.ErrTruncated},
		{"empty child after valid siblings", cat(leafEnc, parentEnc, []byte{0xc0}), rlp.ErrTruncated},
		{"string where child list expected", cat(leafEnc, []byte{0x80}), rlp.ErrExpectedList},
		{"last child truncated", cat(leafEnc, parentEnc[:len(parentEnc)-1]), rlp.ErrTruncated},
		{"child with extra element", cat(leafEnc, extraField), ErrInvalidAccountBlockRLP},
		{"non-canonical child list header", cat(leafEnc, []byte{0xf8, 0x01, 0x80}), rlp.ErrNonCanonicalSize},
		{"empty grandchild", rlpWithDescendantPayload(t, descTestBlock(0x08, 8), []byte{0xc0}), rlp.ErrTruncated},
		{"empty great-grandchild after valid siblings", cat(parentEnc, rlpWithDescendantPayload(t,
			descTestBlock(0x09, 9), rlpWithDescendantPayload(t, descTestBlock(0x0a, 10), cat(leafEnc, []byte{0xc0})))), rlp.ErrTruncated},
	}
	for _, tc := range cases {
		blk, err := DecodeAccountBlockRLP(rlpWithDescendantPayload(t, root, tc.payload))
		if !errors.Is(err, tc.want) || blk != nil {
			t.Errorf("%s: got (%v, %v), want (nil, %v)", tc.name, blk, err, tc.want)
		}
	}

	// Sanity: the same helper with a well-formed payload decodes.
	if _, err := DecodeAccountBlockRLP(rlpWithDescendantPayload(t, root, cat(leafEnc, parentEnc))); err != nil {
		t.Fatalf("well-formed spliced payload rejected: %v", err)
	}
}

// Not parallel: it measures heap allocation.
func TestDecodeAccountBlockRLPDescendantBombBoundedAllocation(t *testing.T) {
	root := descTestBlock(0x01, 1)
	valid := mustEncodeRLP(t, descTestBlock(0x05, 5))
	bombTail := bytes.Repeat([]byte{0xc0}, descBombChildren)

	cases := []struct {
		name    string
		payload []byte
	}{
		{"root list", bombTail},
		{"after three valid siblings", bytes.Join([][]byte{valid, valid, valid, bombTail}, nil)},
		{"grandchild list", rlpWithDescendantPayload(t, descTestBlock(0x02, 2), bombTail)},
	}
	for _, tc := range cases {
		in := rlpWithDescendantPayload(t, root, tc.payload)

		runtime.GC()
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		blk, err := DecodeAccountBlockRLP(in)
		runtime.ReadMemStats(&after)

		if !errors.Is(err, rlp.ErrTruncated) || blk != nil {
			t.Fatalf("%s: got (%v, %v), want (nil, ErrTruncated)", tc.name, blk, err)
		}
		// Measured: about 1-3 KiB, independent of the child count.
		const limit = 64 << 10
		if alloc := after.TotalAlloc - before.TotalAlloc; alloc > limit {
			t.Fatalf("%s: decoding %d-byte input allocated %d bytes, want <= %d", tc.name, len(in), alloc, limit)
		}
	}

	// The allocation count must not depend on the number of children.
	small := rlpWithDescendantPayload(t, root, []byte{0xc0})
	large := rlpWithDescendantPayload(t, root, bombTail)
	decode := func(b []byte) func() {
		return func() {
			if _, err := DecodeAccountBlockRLP(b); err == nil {
				t.Fatal("bomb accepted")
			}
		}
	}
	if s, l := testing.AllocsPerRun(100, decode(small)), testing.AllocsPerRun(100, decode(large)); l != s {
		t.Fatalf("allocs per decode: %v with 1 child, %v with %d children", s, l, descBombChildren)
	}

	// Later siblings are never split: the first child's error is reported even
	// when what follows it is not a list at all. (The pre-#32 decoder split
	// every sibling first and reported ErrExpectedList here.)
	notLists := append([]byte{0xc0}, bytes.Repeat([]byte{0x80}, descBombChildren)...)
	if _, err := DecodeAccountBlockRLP(rlpWithDescendantPayload(t, root, notLists)); !errors.Is(err, rlp.ErrTruncated) {
		t.Fatalf("err = %v, want ErrTruncated from the first child", err)
	}
}
