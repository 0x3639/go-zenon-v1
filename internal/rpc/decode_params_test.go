package rpc

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"reflect"
	"runtime"
	"strings"
	"testing"
	"time"
)

// LUP-202 (#65): decodeParams must reject an oversized params array without
// materializing every element, and must keep returning exactly what the
// original decode-everything implementation returned.

// legacyDecodeParams is decodeParams as it was before LUP-202, kept verbatim as
// the reference for the differential tests.
func legacyDecodeParams(raw json.RawMessage, minCount, maxCount int) ([]json.RawMessage, error) {
	if isJSONNull(raw) {
		if minCount > 0 {
			return nil, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("too few arguments, want at least %d", minCount)}
		}
		return nil, nil
	}
	var params []json.RawMessage
	if err := json.Unmarshal(raw, &params); err != nil {
		return nil, &RPCError{Code: ErrCodeInvalidParams, Message: "invalid params: expected JSON array"}
	}
	if len(params) < minCount {
		return nil, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("too few arguments, want at least %d", minCount)}
	}
	if maxCount >= 0 && len(params) > maxCount {
		return nil, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("too many arguments, want at most %d", maxCount)}
	}
	return params, nil
}

// decodeParamsBounds lists every (minCount, maxCount) pair the RPC handlers
// pass, plus an unbounded maximum and an inverted pair, which no handler uses
// but which must still behave as before.
var decodeParamsBounds = [][2]int{
	{0, 0}, {0, 1}, {1, 1}, {1, 2}, {2, 2}, {3, 3}, {5, 5},
	{0, -1}, {2, -1}, {3, 1},
}

// zeroArray returns a JSON array of n zeros.
func zeroArray(n int) []byte {
	if n == 0 {
		return []byte("[]")
	}
	return []byte("[" + strings.Repeat("0,", n-1) + "0]")
}

// oversizedZeroArray returns the largest `[0,0,…,0]` that fits in size bytes.
func oversizedZeroArray(size int) []byte {
	return zeroArray((size - 1) / 2)
}

func nested(depth int) string {
	return strings.Repeat("[", depth) + strings.Repeat("]", depth)
}

// decodeParamsCorpus covers null and empty params, non-arrays, malformed JSON,
// trailing tokens, element boundaries hidden in strings and nesting, the
// encoding/json depth limit, and malformed content after the count bound,
// where only a full syntax check keeps the legacy error message.
var decodeParamsCorpus = []string{
	"", " ", "\t\r\n", "null", " null\n", "nul", "nulll", "null x", "null null", "\vnull",
	"{}", `{"a":1}`, `"str"`, `""`, "0", "-1.5e3", "true", "false", `"[1]"`,
	"[", "]", "[]", " [ ] ", "[[]]", "[{}]", "[null]", "[null,null]", "[ null , 1 ]",
	"[1,]", "[,1]", "[1 2]", "[1,,2]", "[1:2]", "[1}", "{1]",
	"[1]x", "[1] [2]", "[1],", "[1]]", "[[1]", "[1]\x00", "\xef\xbb\xbf[1]", "[1]\v", "\v[1]",
	"[01]", "[1.]", "[.5]", "[-]", "[+1]", "[1e]", "[0x10]", "[NaN]", "[Infinity]", "[tru]", "[True]",
	`["a,]\"\\", {"k":"]","[":[1,{"x":"}"}]}, [[["]"]]], -0.0e+1]`,
	"\n[ 1 ,\t\"two\" , [3] ,{\"4\":4} ]\r\n",
	"[\"\xff\xfe\"]", "[\"a\x01b\"]", `["é😀"]`, `["\u12"]`, `["\x"]`,
	"[1e400]", "[123456789012345678901234567890]",
	"[0,0,0,0,0,0,0,0,x]", "[0,0,0,0,0,0,0,0", "[0,0,0,0,0,0,0,0] garbage", "[0,0,0,0,0,0,0,0]]",
	`[0,0,0,0,0,0,0,0,"unterminated]`, "[0,0,0,0,0,0,0,0,{]",
	"[" + nested(9999) + "]", "[" + nested(10000) + "]",
	"[0," + nested(9999) + "]", "[0,0,0,0,0,0," + nested(10000) + "]",
}

func init() {
	for n := 0; n <= 8; n++ {
		decodeParamsCorpus = append(decodeParamsCorpus,
			string(zeroArray(n)),
			strings.ReplaceAll(string(zeroArray(n)), "0", ` "0" `),
			strings.ReplaceAll(string(zeroArray(n)), "0", `{"a":[0,"]"]}`))
	}
}

// checkDecodeParamsParity fails if decodeParams and legacyDecodeParams differ
// on raw for any bound pair: params (contents and nil-ness), error code or
// error message.
func checkDecodeParamsParity(t *testing.T, raw []byte) {
	t.Helper()
	for _, b := range decodeParamsBounds {
		gotP, gotErr := decodeParams(raw, b[0], b[1])
		wantP, wantErr := legacyDecodeParams(raw, b[0], b[1])
		if !reflect.DeepEqual(gotErr, wantErr) {
			t.Fatalf("decodeParams(%.80q, %d, %d) error = %v, legacy = %v", raw, b[0], b[1], gotErr, wantErr)
		}
		if !reflect.DeepEqual(gotP, wantP) {
			t.Fatalf("decodeParams(%.80q, %d, %d) = %q, legacy = %q", raw, b[0], b[1], gotP, wantP)
		}
	}
}

func TestDecodeParamsMatchesLegacyOnCorpus(t *testing.T) {
	for _, raw := range decodeParamsCorpus {
		checkDecodeParamsParity(t, []byte(raw))
	}
	checkDecodeParamsParity(t, nil)
}

// The returned params must not alias the caller's buffer, as before.
func TestDecodeParamsCopiesElements(t *testing.T) {
	raw := []byte(`[ "abc" , {"k":[1,2]} ]`)
	params, err := decodeParams(raw, 2, 2)
	if err != nil {
		t.Fatalf("decodeParams: %v", err)
	}
	want := []json.RawMessage{json.RawMessage(`"abc"`), json.RawMessage(`{"k":[1,2]}`)}
	if !reflect.DeepEqual(params, want) {
		t.Fatalf("decodeParams = %q, want %q", params, want)
	}
	for i := range raw {
		raw[i] = 'X'
	}
	if !reflect.DeepEqual(params, want) {
		t.Fatalf("params changed with the request buffer: %q", params)
	}
}

func TestDecodeParamsCountBoundaries(t *testing.T) {
	tooFew := func(n int) string { return fmt.Sprintf("too few arguments, want at least %d", n) }
	tooMany := func(n int) string { return fmt.Sprintf("too many arguments, want at most %d", n) }
	for _, b := range decodeParamsBounds {
		minCount, maxCount := b[0], b[1]
		if maxCount >= 0 && minCount > maxCount {
			continue // inverted pair: covered by the legacy differential
		}
		top := max(minCount, maxCount) + 2
		for n := 0; n <= top; n++ {
			params, err := decodeParams(zeroArray(n), minCount, maxCount)
			var want string
			switch {
			case n < minCount:
				want = tooFew(minCount)
			case maxCount >= 0 && n > maxCount:
				want = tooMany(maxCount)
			}
			if want == "" {
				if err != nil || len(params) != n {
					t.Fatalf("(%d,%d) with %d args: params=%q err=%v, want %d args", minCount, maxCount, n, params, err, n)
				}
				continue
			}
			rpcErr, ok := err.(*RPCError)
			if !ok || rpcErr.Code != ErrCodeInvalidParams || rpcErr.Message != want || params != nil {
				t.Fatalf("(%d,%d) with %d args: params=%q err=%v, want -32602 %q", minCount, maxCount, n, params, err, want)
			}
		}
	}
}

func TestDecodeParamsNullEmptyNonArrayMalformedTrailing(t *testing.T) {
	const notArray = "invalid params: expected JSON array"
	cases := []struct {
		raw      string
		min, max int
		want     string // "" = success with no params
	}{
		{"", 0, 1, ""},
		{"null", 0, 1, ""},
		{" null ", 0, 0, ""},
		{"null", 1, 1, "too few arguments, want at least 1"},
		{"", 2, 2, "too few arguments, want at least 2"},
		{"[]", 0, 1, ""},
		{"[]", 1, 1, "too few arguments, want at least 1"},
		{"{}", 0, 1, notArray},
		{`"x"`, 1, 1, notArray},
		{"7", 1, 1, notArray},
		{"true", 1, 1, notArray},
		{"[1,", 1, 1, notArray},
		{"[1 2]", 2, 2, notArray},
		{"[1]x", 1, 1, notArray},
		{"[1] [2]", 1, 1, notArray},
		{"null x", 0, 1, notArray},
		// Malformed or trailing content after the count bound still reports
		// the syntax error, as the full decode did, not "too many".
		{"[0,0,0,x]", 0, 1, notArray},
		{"[0,0,0] x", 0, 1, notArray},
		{"[0,0,0", 0, 1, notArray},
		{"[0,0,0," + nested(10001) + "]", 0, 1, notArray},
	}
	for _, tc := range cases {
		params, err := decodeParams(json.RawMessage(tc.raw), tc.min, tc.max)
		if tc.want == "" {
			if err != nil || len(params) != 0 {
				t.Fatalf("decodeParams(%q, %d, %d) = %q, %v; want no params", tc.raw, tc.min, tc.max, params, err)
			}
			continue
		}
		rpcErr, ok := err.(*RPCError)
		if !ok || rpcErr.Code != ErrCodeInvalidParams || rpcErr.Message != tc.want || params != nil {
			t.Fatalf("decodeParams(%q, %d, %d) = %q, %v; want -32602 %q", tc.raw, tc.min, tc.max, params, err, tc.want)
		}
	}
}

// Before LUP-202 a 15 MiB `[0,0,…]` (the WebSocket frame cap) allocated about
// 976 MiB, one RawMessage per element, before returning "too many arguments".
func TestDecodeParamsOversizedArrayBoundedAlloc(t *testing.T) {
	raw := oversizedZeroArray(MaxWSFrameSize)
	const want = "too many arguments, want at most 1"
	check := func(err error) {
		if rpcErr, ok := err.(*RPCError); !ok || rpcErr.Code != ErrCodeInvalidParams || rpcErr.Message != want {
			t.Fatalf("decodeParams(15 MiB array, 0, 1) = %v, want -32602 %q", err, want)
		}
	}

	// A single measured call first, so a regression fails fast instead of
	// running the benchmark loop over ~1 GiB per iteration.
	runtime.GC()
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	_, err := decodeParams(raw, 0, 1)
	runtime.ReadMemStats(&after)
	check(err)
	const maxBytes = 64 << 10
	if delta := after.TotalAlloc - before.TotalAlloc; delta > maxBytes {
		t.Fatalf("decodeParams(%d-byte array, 0, 1) allocated %d bytes, want <= %d", len(raw), delta, maxBytes)
	}

	res := testing.Benchmark(func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			_, err := decodeParams(raw, 0, 1)
			check(err)
		}
	})
	if res.N == 0 {
		t.Fatal("testing.Benchmark ran no iterations")
	}
	if got := res.AllocedBytesPerOp(); got > maxBytes {
		t.Fatalf("decodeParams(%d-byte array, 0, 1): %d B/op, want <= %d (legacy: ~976 MiB/op)", len(raw), got, maxBytes)
	}
	t.Logf("15 MiB oversized params: %d B/op, %d allocs/op, %v/op", res.AllocedBytesPerOp(), res.AllocsPerOp(), res.T/time.Duration(res.N))
}

// A large argument that is within bounds costs one copy of itself, and a large
// argument followed by one too many costs no copy at all.
func TestDecodeParamsLargeArgumentAlloc(t *testing.T) {
	big := `"` + strings.Repeat("a", 8<<20) + `"`
	measure := func(raw []byte, minCount, maxCount int) (uint64, error) {
		runtime.GC()
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		_, err := decodeParams(raw, minCount, maxCount)
		runtime.ReadMemStats(&after)
		return after.TotalAlloc - before.TotalAlloc, err
	}

	inBounds := []byte("[" + big + "]")
	delta, err := measure(inBounds, 1, 1)
	if err != nil {
		t.Fatalf("decodeParams([8 MiB string], 1, 1): %v", err)
	}
	if limit := uint64(len(big)) + 64<<10; delta > limit {
		t.Fatalf("decodeParams([8 MiB string], 1, 1) allocated %d bytes, want <= %d (one copy)", delta, limit)
	}

	overBound := []byte("[" + big + ",0]")
	delta, err = measure(overBound, 1, 1)
	if rpcErr, ok := err.(*RPCError); !ok || rpcErr.Message != "too many arguments, want at most 1" {
		t.Fatalf("decodeParams([8 MiB string, 0], 1, 1) = %v, want too many arguments", err)
	}
	if delta > 64<<10 {
		t.Fatalf("decodeParams([8 MiB string, 0], 1, 1) allocated %d bytes, want <= %d (no copy)", delta, 64<<10)
	}
}

// The full request path, as a WebSocket frame would take it: the envelope
// decode keeps its own copy of params, and decodeParams must add almost
// nothing on top of that.
func TestHandlePayloadOversizedParamsBoundedAlloc(t *testing.T) {
	d := NewDispatcher(MaxBatchCalls, MaxBatchResponseBytes)
	d.RegisterMethod("test.oneArg", func(_ context.Context, raw json.RawMessage) (any, error) {
		if _, err := decodeParams(raw, 0, 1); err != nil {
			return nil, err
		}
		return "ok", nil
	})
	prefix := []byte(`{"jsonrpc":"2.0","id":1,"method":"test.oneArg","params":`)
	params := oversizedZeroArray(MaxWSFrameSize - len(prefix) - 1)
	payload := append(append(append([]byte(nil), prefix...), params...), '}')

	runtime.GC()
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	resp, ok := d.HandlePayload(context.Background(), payload)
	runtime.ReadMemStats(&after)

	want := `{"jsonrpc":"2.0","id":1,"error":{"code":-32602,"message":"too many arguments, want at most 1"}}`
	if !ok || !bytes.Equal(resp, []byte(want)) {
		t.Fatalf("HandlePayload(15 MiB params) = %s, want %s", resp, want)
	}
	delta := after.TotalAlloc - before.TotalAlloc
	if limit := uint64(len(payload)) + 1<<20; delta > limit {
		t.Fatalf("HandlePayload(%d-byte request) allocated %d bytes, want <= %d (legacy: ~976 MiB)", len(payload), delta, limit)
	}
	t.Logf("15 MiB request with oversized params: %d bytes allocated", delta)
}

func FuzzDecodeParamsMatchesLegacy(f *testing.F) {
	for _, raw := range decodeParamsCorpus {
		if len(raw) < 4096 {
			f.Add([]byte(raw))
		}
	}
	f.Fuzz(func(t *testing.T, raw []byte) {
		checkDecodeParamsParity(t, raw)
	})
}
