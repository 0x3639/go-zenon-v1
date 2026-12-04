package abi

import (
	"errors"
	"fmt"
	"math"
	"runtime"
	"strings"
	"testing"
)

// maxArr is the largest N NewType accepts for T[N]: its own head, N*32 bytes,
// is math.MaxInt-31 on every platform, so one more 32-byte word overflows int.
const maxArr = math.MaxInt / 32

// LUP-143 (#11): every case below previously either panicked in Pack
// (makeslice: cap out of range) or was silently accepted by ParseJSON with a
// head size that wrapped negative or back to a plausible positive value.

func mustNotPanic(t *testing.T, name string, f func()) {
	t.Helper()
	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("%s panicked: %v", name, r)
		}
	}()
	f()
}

func mustType(t *testing.T, s string) Type {
	t.Helper()
	typ, err := NewType(s)
	if err != nil {
		t.Fatalf("NewType(%q): %v", s, err)
	}
	return typ
}

func argsOf(t *testing.T, typeNames ...string) Arguments {
	t.Helper()
	args := make(Arguments, len(typeNames))
	for i, s := range typeNames {
		args[i] = Argument{Name: fmt.Sprintf("a%d", i), Type: mustType(t, s)}
	}
	return args
}

func entryJSON(kind, name string, typeNames ...string) string {
	inputs := make([]string, len(typeNames))
	for i, s := range typeNames {
		inputs[i] = fmt.Sprintf(`{"name":"a%d","type":%q}`, i, s)
	}
	return fmt.Sprintf(`{"type":%q,"name":%q,"inputs":[%s]}`, kind, name, strings.Join(inputs, ","))
}

func requireHeadOverflow(t *testing.T, name string, err error) {
	t.Helper()
	if err == nil {
		t.Fatalf("%s: expected head size overflow error, got nil", name)
	}
	if !errors.Is(err, ErrHeadSizeOverflow) {
		t.Fatalf("%s: expected ErrHeadSizeOverflow, got %v", name, err)
	}
	if !errors.Is(err, ErrInvalidType) {
		t.Fatalf("%s: ErrHeadSizeOverflow must wrap ErrInvalidType, got %v", name, err)
	}
}

var (
	u8Max     = fmt.Sprintf("uint8[%d]", maxArr)
	u8MaxLess = func(k int) string { return fmt.Sprintf("uint8[%d]", maxArr-k) }
	// 3*u8Third*32 > math.MaxInt while 2*u8Third*32 still fits, so only the
	// third addition overflows.
	u8Third = fmt.Sprintf("uint8[%d]", maxArr/3+1)
)

// overflowingHeads are argument lists whose aggregate head exceeds math.MaxInt
// although NewType accepts every element type individually.
var overflowingHeads = []struct {
	name  string
	types []string
}{
	{"2x uint8[max]", []string{u8Max, u8Max}},
	{"3x uint8[max] wraps back positive", []string{u8Max, u8Max, u8Max}},
	{"uint8[max] then address", []string{u8Max, "address"}},
	{"address then uint8[max]", []string{"address", u8Max}},
	{"string then uint8[max]", []string{"string", u8Max}},
	{"uint8[max] then bytes[]", []string{u8Max, "bytes[]"}},
	{"3x uint8[max/3+1]", []string{u8Third, u8Third, u8Third}},
	{"string[max] then bytes[max]", []string{fmt.Sprintf("string[%d]", maxArr), fmt.Sprintf("bytes[%d]", maxArr)}},
	{"hash[max-1] then two words", []string{fmt.Sprintf("hash[%d]", maxArr-1), "bool", "uint256"}},
}

func TestABIHeadSizeOverflowParseJSONRejected(t *testing.T) {
	t.Parallel()

	valid := entryJSON("function", "Ok", "address", "uint256")
	for _, kind := range []string{"function", "variable"} {
		for _, tc := range overflowingHeads {
			name := kind + "/" + tc.name
			bad := entryJSON(kind, "Bad", tc.types...)
			for _, schema := range []string{
				"[" + bad + "]",
				"[" + valid + "," + bad + "]",
				"[" + bad + "," + valid + "]",
			} {
				var err error
				mustNotPanic(t, name, func() { _, err = ParseJSON([]byte(schema)) })
				requireHeadOverflow(t, name, err)
				if !strings.Contains(err.Error(), `"Bad"`) {
					t.Fatalf("%s: error should name the entry: %v", name, err)
				}
			}
		}
	}
}

func TestABIHeadSizeBoundaryAccepted(t *testing.T) {
	t.Parallel()

	maxHead := maxArr * 32 // math.MaxInt-31
	cases := []struct {
		name  string
		kind  string
		types []string
		head  int
	}{
		{"single uint8[max]", "function", []string{u8Max}, maxHead},
		{"uint8[max-1] then address", "function", []string{u8MaxLess(1), "address"}, maxHead},
		{"address then uint8[max-1]", "variable", []string{"address", u8MaxLess(1)}, maxHead},
		{"2x uint8[max/3+1]", "variable", []string{u8Third, u8Third}, 2 * (maxArr/3 + 1) * 32},
	}
	for _, tc := range cases {
		schema := "[" + entryJSON(tc.kind, "Edge", tc.types...) + "]"
		parsed, err := ParseJSON([]byte(schema))
		if err != nil {
			t.Fatalf("%s: ParseJSON rejected an in-range head: %v", tc.name, err)
		}
		var inputs Arguments
		if tc.kind == "function" {
			inputs = parsed.Methods["Edge"].Inputs
		} else {
			inputs = parsed.Variables["Edge"].Inputs
		}
		got, err := inputs.headSize()
		if err != nil || got != tc.head {
			t.Fatalf("%s: headSize = %d, %v; want %d", tc.name, got, err, tc.head)
		}

		// Such a schema can never be satisfied by a real value, but Pack and
		// UnpackValues must fail cleanly rather than pre-allocate the head.
		vals := make([]any, len(inputs))
		for i := range vals {
			vals[i] = [1]uint8{}
		}
		mustNotPanic(t, tc.name+" Pack", func() { _, err = inputs.Pack(vals...) })
		if err == nil {
			t.Fatalf("%s: Pack accepted a value that cannot fill the fixed array", tc.name)
		}
		if errors.Is(err, ErrHeadSizeOverflow) {
			t.Fatalf("%s: in-range head misreported as overflow: %v", tc.name, err)
		}
		mustNotPanic(t, tc.name+" UnpackValues", func() { _, err = inputs.UnpackValues(make([]byte, 256)) })
		if err == nil || errors.Is(err, ErrHeadSizeOverflow) {
			t.Fatalf("%s: UnpackValues = %v; want a short-data error", tc.name, err)
		}
	}
}

func TestABIHeadSizeOverflowPackRejected(t *testing.T) {
	t.Parallel()

	for _, tc := range overflowingHeads {
		args := argsOf(t, tc.types...)
		vals := make([]any, len(args))
		for i := range vals {
			vals[i] = [1]uint8{}
		}
		var err error
		mustNotPanic(t, tc.name, func() { _, err = args.Pack(vals...) })
		requireHeadOverflow(t, tc.name, err)

		// Through the ABI entry points too (bypassing ParseJSON's own check).
		a := ABI{
			Methods:   map[string]Method{"M": {Name: "M", Inputs: args}},
			Variables: map[string]Variable{"V": {Name: "V", Inputs: args}},
		}
		mustNotPanic(t, tc.name+" PackMethod", func() { _, err = a.PackMethod("M", vals...) })
		requireHeadOverflow(t, tc.name+" PackMethod", err)
		mustNotPanic(t, tc.name+" PackVariable", func() { _, err = a.PackVariable("V", vals...) })
		requireHeadOverflow(t, tc.name+" PackVariable", err)
	}
}

// TestABIPackDynamicOffsetOverflowRejected checks the headSize+len(tail)
// offset for length-prefixed arguments: an empty string packs to one 32-byte
// length word, so with headSize == math.MaxInt-31 the first offset is exactly
// headSize and the second is math.MaxInt+1.
func TestABIPackDynamicOffsetOverflowRejected(t *testing.T) {
	t.Parallel()

	args := argsOf(t, "string", "string", u8MaxLess(2))
	if hs, err := args.headSize(); err != nil || hs != math.MaxInt-31 {
		t.Fatalf("headSize = %d, %v; want %d", hs, err, math.MaxInt-31)
	}

	var err error
	mustNotPanic(t, "offset overflow", func() { _, err = args.Pack("", "", [1]uint8{}) })
	requireHeadOverflow(t, "offset overflow", err)
	if !strings.Contains(err.Error(), "packing arg 1") {
		t.Fatalf("overflow must be caught at the second string's offset: %v", err)
	}

	// One string only: its offset is exactly headSize, which still fits, so
	// packing proceeds and fails on the unsatisfiable array instead.
	args = argsOf(t, "string", u8MaxLess(1))
	mustNotPanic(t, "offset at boundary", func() { _, err = args.Pack("", [1]uint8{}) })
	if err == nil || errors.Is(err, ErrHeadSizeOverflow) {
		t.Fatalf("offset == headSize must not be reported as overflow: %v", err)
	}
	if !strings.Contains(err.Error(), "packing arg 1") || !strings.Contains(err.Error(), "length mismatch") {
		t.Fatalf("want array length mismatch at arg 1, got %v", err)
	}
}

func TestABIHeadSizeOverflowUnpackRejected(t *testing.T) {
	t.Parallel()

	for _, tc := range overflowingHeads {
		args := argsOf(t, tc.types...)
		for _, n := range []int{0, 32, 64, 96, 4096} {
			name := fmt.Sprintf("%s/%dB", tc.name, n)
			data := make([]byte, n)
			var err error
			mustNotPanic(t, name, func() { _, err = args.UnpackValues(data) })
			requireHeadOverflow(t, name, err)

			var dst []any
			mustNotPanic(t, name+" Unpack", func() { err = args.Unpack(&dst, data) })
			requireHeadOverflow(t, name+" Unpack", err)
		}

		// Method/variable entry points built without ParseJSON.
		m := Method{Name: "M", Inputs: args}
		a := ABI{
			Methods:   map[string]Method{"M": m},
			Variables: map[string]Variable{"V": {Name: "V", Inputs: args}},
		}
		call := make([]byte, 4+96) // zero selector matches the zero m.id
		var err error
		var dst []any
		mustNotPanic(t, tc.name+" UnpackMethod", func() { err = a.UnpackMethod(&dst, "M", call) })
		requireHeadOverflow(t, tc.name+" UnpackMethod", err)
		mustNotPanic(t, tc.name+" UnpackVariable", func() { err = a.UnpackVariable(&dst, "V", call[4:]) })
		requireHeadOverflow(t, tc.name+" UnpackVariable", err)
		mustNotPanic(t, tc.name+" HasTrailingBytes", func() { _, err = HasTrailingBytes(&m, call) })
		requireHeadOverflow(t, tc.name+" HasTrailingBytes", err)
	}
}

// TestABIProgrammaticArrayHeadBytesChecked covers Type values built from the
// exported fields, bypassing NewType's per-array bound: t.Size*32 itself must
// not wrap.
func TestABIProgrammaticArrayHeadBytesChecked(t *testing.T) {
	t.Parallel()

	u8 := mustType(t, "uint8")
	cases := []struct {
		name     string
		size     int
		overflow bool
	}{
		{"MaxInt", math.MaxInt, true},
		{"max+1", maxArr + 1, true},
		{"negative", -1, false},
		{"MinInt", math.MinInt, false},
	}
	for _, tc := range cases {
		arr := Type{T: ArrayTy, Size: tc.size, Elem: &u8, stringKind: "uint8[?]"}
		_, hbErr := arr.headBytes()
		args := Arguments{{Name: "x", Type: arr}}
		var packErr, unpackErr error
		mustNotPanic(t, tc.name+" Pack", func() { _, packErr = args.Pack([1]uint8{}) })
		mustNotPanic(t, tc.name+" UnpackValues", func() { _, unpackErr = args.UnpackValues(make([]byte, 64)) })
		for what, err := range map[string]error{"headBytes": hbErr, "Pack": packErr, "UnpackValues": unpackErr} {
			if !errors.Is(err, ErrInvalidType) {
				t.Fatalf("%s %s: want ErrInvalidType, got %v", tc.name, what, err)
			}
			if errors.Is(err, ErrHeadSizeOverflow) != tc.overflow {
				t.Fatalf("%s %s: ErrHeadSizeOverflow = %v, want %v (%v)", tc.name, what, !tc.overflow, tc.overflow, err)
			}
		}
	}

	// In range: identical to the previous unchecked t.Size*32.
	for _, size := range []int{1, 2, 7, 1 << 20, maxArr} {
		arr := Type{T: ArrayTy, Size: size, Elem: &u8}
		if hb, err := arr.headBytes(); err != nil || hb != size*32 {
			t.Fatalf("headBytes(size %d) = %d, %v; want %d", size, hb, err, size*32)
		}
	}
	for _, s := range []string{"bool", "uint8", "int256", "address", "tokenStandard", "hash", "bytes32", "string", "bytes", "uint64[]"} {
		if hb, err := mustType(t, s).headBytes(); err != nil || hb != 32 {
			t.Fatalf("headBytes(%s) = %d, %v; want 32", s, hb, err)
		}
	}
}

// TestABIMultiDimensionalArraysStillRejected pins that nested fixed arrays
// (whose head would be the product of their sizes) cannot reach headSize.
func TestABIMultiDimensionalArraysStillRejected(t *testing.T) {
	t.Parallel()

	for _, s := range []string{
		"uint8[2][3]",
		fmt.Sprintf("uint8[%d][%d]", maxArr, maxArr),
		"uint8[][2]",
		"uint8[2][]",
	} {
		if _, err := NewType(s); !errors.Is(err, ErrUnsupportedDimension) {
			t.Fatalf("NewType(%q) = %v; want ErrUnsupportedDimension", s, err)
		}
	}
}

// TestABIPackLargeFixedArrayDoesNotPreallocateHead guards the capped capacity
// hint: a schema with an in-range but enormous head must not allocate it
// before packValue rejects the value. Not parallel, so MemStats is ours.
func TestABIPackLargeFixedArrayDoesNotPreallocateHead(t *testing.T) {
	n := min(1<<30, maxArr) // 32 GiB head on 64-bit platforms
	args := argsOf(t, fmt.Sprintf("uint8[%d]", n), "string")

	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	_, err := args.Pack([1]uint8{}, "x")
	runtime.ReadMemStats(&after)

	if err == nil || !strings.Contains(err.Error(), "length mismatch") {
		t.Fatalf("Pack = %v; want array length mismatch", err)
	}
	if grew := after.TotalAlloc - before.TotalAlloc; grew > 1<<20 {
		t.Fatalf("Pack allocated %d bytes for a value it rejected", grew)
	}
}

// TestABIHeadSizeSmallSchemasUnchanged pins headSize to the previous
// unchecked sum for ordinary argument lists, including small fixed arrays.
func TestABIHeadSizeSmallSchemasUnchanged(t *testing.T) {
	t.Parallel()

	cases := []struct {
		types []string
		want  int
	}{
		{nil, 0},
		{[]string{"address"}, 32},
		{[]string{"string", "bytes", "uint256[]"}, 96},
		{[]string{"uint8[3]", "address", "string[2]"}, 3*32 + 32 + 2*32},
		{[]string{"hash[1]", "bytes32[4]", "bool"}, 32 + 4*32 + 32},
	}
	for _, tc := range cases {
		args := argsOf(t, tc.types...)
		got, err := args.headSize()
		if err != nil || got != tc.want {
			t.Fatalf("headSize(%v) = %d, %v; want %d", tc.types, got, err, tc.want)
		}
	}

	// Round trip with a fixed array between dynamic arguments: offsets still
	// use the full array head.
	args := argsOf(t, "string", "uint64[3]", "bytes")
	packed, err := args.Pack("hi", [3]uint64{1, 2, 3}, []byte{0xaa})
	if err != nil {
		t.Fatalf("Pack: %v", err)
	}
	// head = 32 + 96 + 32 = 160; "hi" tail is 64 bytes, so bytes sits at 224.
	if got, _ := readOffsetOrLen(packed[0:32]); got != 160 {
		t.Fatalf("string offset = %d; want 160", got)
	}
	if got, _ := readOffsetOrLen(packed[128:160]); got != 224 {
		t.Fatalf("bytes offset = %d; want 224", got)
	}
	vals, err := args.UnpackValues(packed)
	if err != nil {
		t.Fatalf("UnpackValues: %v", err)
	}
	if vals[0] != "hi" || vals[1] != [3]uint64{1, 2, 3} || string(vals[2].([]byte)) != "\xaa" {
		t.Fatalf("round trip mismatch: %#v", vals)
	}
}
