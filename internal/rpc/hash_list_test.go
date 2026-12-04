package rpc

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"runtime"
	"strings"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/types"
)

// legacyDecodePillarVoteHashes is the embedded.accelerator.getPillarVotes
// hash-list decoding that decodeHashListArg replaced, kept verbatim as a parity
// oracle. It decodes every element into a json.RawMessage before checking the
// cap, which is the LUP-203 (#66) allocation bug.
func legacyDecodePillarVoteHashes(params []json.RawMessage) ([]types.Hash, error) {
	rawHashes, err := decodeArg[[]json.RawMessage](params, 1)
	if err != nil {
		return nil, err
	}
	if len(rawHashes) > MaxPillarVoteHashes {
		return nil, &RPCError{Code: ErrCodeDefault, Message: fmt.Sprintf("hashes count %d exceeds max %d", len(rawHashes), MaxPillarVoteHashes)}
	}
	hashes := make([]types.Hash, len(rawHashes))
	for i, rh := range rawHashes {
		if isJSONNull(rh) {
			hashes[i] = types.ZeroHash
			continue
		}
		var hs string
		if err := json.Unmarshal(rh, &hs); err != nil {
			return nil, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 1: %s", sanitizeJSONErr(err))}
		}
		h, err := types.HexToHash(hs)
		if err != nil {
			return nil, &RPCError{Code: ErrCodeInvalidParams, Message: fmt.Sprintf("invalid argument 1: invalid hash at index %d: %v", i, err)}
		}
		hashes[i] = h
	}
	return hashes, nil
}

func hashListTestHash(i int) types.Hash {
	var h types.Hash
	h[0] = 0xab
	h[28], h[29], h[30], h[31] = byte(i>>24), byte(i>>16), byte(i>>8), byte(i)
	return h
}

// hashListJSON builds a JSON array of n entries, entry i rendered by elem(i).
func hashListJSON(n int, elem func(i int) string) string {
	var b strings.Builder
	b.WriteByte('[')
	for i := 0; i < n; i++ {
		if i > 0 {
			b.WriteByte(',')
		}
		b.WriteString(elem(i))
	}
	b.WriteByte(']')
	return b.String()
}

func quotedTestHash(i int) string { return `"` + hashListTestHash(i).String() + `"` }

// repeatedArrayJSON returns a JSON array of n copies of elem, sized to just
// under target bytes.
func repeatedArrayJSON(target int, elem string) (arr []byte, n int) {
	var b bytes.Buffer
	b.Grow(target)
	b.WriteByte('[')
	b.WriteString(elem)
	n = 1
	for b.Len()+len(elem)+2 <= target {
		b.WriteByte(',')
		b.WriteString(elem)
		n++
	}
	b.WriteByte(']')
	return b.Bytes(), n
}

func hashListParams(arg string) []json.RawMessage {
	return []json.RawMessage{json.RawMessage(`"Alpha"`), json.RawMessage(arg)}
}

func rpcErrorOf(t *testing.T, err error) *RPCError {
	t.Helper()
	if err == nil {
		return nil
	}
	var rpcErr *RPCError
	if !errors.As(err, &rpcErr) {
		t.Fatalf("error %T %v is not an *RPCError", err, err)
	}
	return rpcErr
}

func assertSameHashListResult(t *testing.T, name string, got []types.Hash, gotErr error, want []types.Hash, wantErr error) {
	t.Helper()
	g, w := rpcErrorOf(t, gotErr), rpcErrorOf(t, wantErr)
	switch {
	case g == nil && w == nil:
	case g == nil || w == nil:
		t.Fatalf("%s: error = %v, legacy error = %v", name, gotErr, wantErr)
	case g.Code != w.Code || g.Message != w.Message:
		t.Fatalf("%s: error = (%d, %q), legacy = (%d, %q)", name, g.Code, g.Message, w.Code, w.Message)
	}
	if len(got) != len(want) {
		t.Fatalf("%s: decoded %d hashes, legacy decoded %d", name, len(got), len(want))
	}
	for i := range got {
		if got[i] != want[i] {
			t.Fatalf("%s: hash %d = %s, legacy = %s", name, i, got[i], want[i])
		}
	}
}

// hashListParityCases covers boundaries, null and [] handling, element errors,
// non-arrays, malformed JSON, trailing tokens, nesting depth and precedence
// between those errors.
func hashListParityCases() []struct{ name, arg string } {
	nested := func(depth int) string { return strings.Repeat("[", depth) + strings.Repeat("]", depth) }
	over := hashListJSON(MaxPillarVoteHashes+1, quotedTestHash)
	return []struct{ name, arg string }{
		{"empty raw", ``},
		{"whitespace raw", " \t\n"},
		{"null", `null`},
		{"padded null", " null\n"},
		{"empty array", `[]`},
		{"padded empty array", " [ \n ] "},
		{"one null", `[null]`},
		{"one hash", `[` + quotedTestHash(1) + `]`},
		{"uppercase hash", `["` + strings.ToUpper(hashListTestHash(2).String()) + `"]`},
		{"unicode-escaped hash", `["0` + strings.Repeat("0", 63) + `"]`},
		{"mixed with whitespace", "\n[ " + quotedTestHash(1) + " ,\tnull , " + quotedTestHash(2) + " ]\r\n"},
		{"0 elements built", hashListJSON(0, quotedTestHash)},
		{"1 element built", hashListJSON(1, quotedTestHash)},
		{"1023 elements", hashListJSON(MaxPillarVoteHashes-1, quotedTestHash)},
		{"1024 elements", hashListJSON(MaxPillarVoteHashes, quotedTestHash)},
		{"1024 nulls", hashListJSON(MaxPillarVoteHashes, func(int) string { return "null" })},
		{"1025 elements", over},
		{"1025 numbers", hashListJSON(MaxPillarVoteHashes+1, func(int) string { return "0" })},
		{"2000 nested arrays", hashListJSON(2000, func(int) string { return "[[]]" })},
		{"1025 with bad first entry", hashListJSON(MaxPillarVoteHashes+1, func(i int) string {
			if i == 0 {
				return `"nothex"`
			}
			return quotedTestHash(i)
		})},
		{"1024 with bad last entry", hashListJSON(MaxPillarVoteHashes, func(i int) string {
			if i == MaxPillarVoteHashes-1 {
				return `"nothex"`
			}
			return quotedTestHash(i)
		})},
		{"1025 then trailing token", over + ` x`},
		{"syntax error past the cap", strings.TrimSuffix(hashListJSON(2000, quotedTestHash), "]") + ",]"},
		{"string with brackets and escapes", `["a,b]\"[,{"]`},
		{"1100 strings with escaped quotes", hashListJSON(1100, func(int) string { return `"\",[{\\"` })},
		{"invalid hash short", `["abcd"]`},
		{"invalid hash 0x prefix", `["0x` + hashListTestHash(3).String() + `"]`},
		{"invalid hash non-hex", `["` + strings.Repeat("g", 64) + `"]`},
		{"invalid hash at index 2", `[` + quotedTestHash(0) + `,null,"zz",7]`},
		{"invalid utf-8 in entry", "[\"\xff" + strings.Repeat("0", 63) + "\"]"},
		{"number entry", `[1]`},
		{"bool entry", `[true]`},
		{"object entry", `[{}]`},
		{"array entry", `[[]]`},
		{"number entry after valid", `[` + quotedTestHash(0) + `,null,5]`},
		{"non-array string", `"abc"`},
		{"non-array hash string", quotedTestHash(4)},
		{"non-array number", `5`},
		{"non-array bool", `false`},
		{"non-array object", `{"a":[1,2]}`},
		{"malformed open", `[`},
		{"malformed trailing comma", `[1,]`},
		{"malformed leading comma", `[,1]`},
		{"malformed missing comma", `[1 2]`},
		{"malformed unterminated string", `["abc`},
		{"malformed literal", `[nul]`},
		{"malformed object", `{`},
		{"bad escape", `["\x"]`},
		{"control char in string", "[\"a\x01\"]"},
		{"trailing array", `[] []`},
		{"trailing garbage", `[]x`},
		{"trailing number", `[` + quotedTestHash(0) + `] 1`},
		{"double null", `null null`},
		{"depth 10000 entry", `[` + nested(9999) + `]`},
		{"depth 10001", `[` + nested(10000) + `]`},
	}
}

func TestDecodeHashListArgMatchesLegacy(t *testing.T) {
	for _, tc := range hashListParityCases() {
		params := hashListParams(tc.arg)
		got, gotErr := decodeHashListArg(params, 1, MaxPillarVoteHashes)
		want, wantErr := legacyDecodePillarVoteHashes(params)
		assertSameHashListResult(t, tc.name, got, gotErr, want, wantErr)
	}

	// An absent argument decodes like null in both.
	got, gotErr := decodeHashListArg([]json.RawMessage{json.RawMessage(`"Alpha"`)}, 1, MaxPillarVoteHashes)
	want, wantErr := legacyDecodePillarVoteHashes([]json.RawMessage{json.RawMessage(`"Alpha"`)})
	assertSameHashListResult(t, "absent", got, gotErr, want, wantErr)
}

// TestDecodeHashListArgExactResults pins the codes, messages and values on
// their own, so they do not rest only on the legacy oracle.
func TestDecodeHashListArgExactResults(t *testing.T) {
	invalidHex := types.ErrInvalidHashHex.Error()
	cases := []struct {
		name    string
		arg     string
		wantLen int
		wantNil bool
		code    int
		msg     string
	}{
		{name: "null", arg: `null`, wantNil: true},
		{name: "empty array", arg: `[]`, wantLen: 0},
		{name: "0 elements", arg: hashListJSON(0, quotedTestHash), wantLen: 0},
		{name: "1 element", arg: hashListJSON(1, quotedTestHash), wantLen: 1},
		{name: "1024 elements", arg: hashListJSON(MaxPillarVoteHashes, quotedTestHash), wantLen: MaxPillarVoteHashes},
		{name: "1025 elements", arg: hashListJSON(MaxPillarVoteHashes+1, quotedTestHash),
			code: ErrCodeDefault, msg: "hashes count 1025 exceeds max 1024"},
		{name: "4096 nested entries", arg: hashListJSON(4096, func(int) string { return `[{"a":[",]"]}]` }),
			code: ErrCodeDefault, msg: "hashes count 4096 exceeds max 1024"},
		{name: "1025 with bad first entry", arg: hashListJSON(MaxPillarVoteHashes+1, func(int) string { return `"nothex"` }),
			code: ErrCodeDefault, msg: "hashes count 1025 exceeds max 1024"},
		{name: "invalid hash at index 2", arg: `[` + quotedTestHash(0) + `,null,"zz"]`,
			code: ErrCodeInvalidParams, msg: "invalid argument 1: invalid hash at index 2: " + invalidHex},
		{name: "number entry", arg: `[null,7]`,
			code: ErrCodeInvalidParams, msg: "invalid argument 1: cannot unmarshal number into expected type"},
		{name: "non-array string", arg: `"abc"`,
			code: ErrCodeInvalidParams, msg: "invalid argument 1: cannot unmarshal string into expected type"},
		{name: "non-array object", arg: `{}`,
			code: ErrCodeInvalidParams, msg: "invalid argument 1: cannot unmarshal object into expected type"},
		{name: "malformed", arg: `[1,]`,
			code: ErrCodeInvalidParams, msg: "invalid argument 1: invalid JSON syntax"},
		{name: "trailing garbage", arg: `[] []`,
			code: ErrCodeInvalidParams, msg: "invalid argument 1: invalid JSON syntax"},
		{name: "trailing garbage after 1025", arg: hashListJSON(MaxPillarVoteHashes+1, quotedTestHash) + `}`,
			code: ErrCodeInvalidParams, msg: "invalid argument 1: invalid JSON syntax"},
	}
	for _, tc := range cases {
		got, err := decodeHashListArg(hashListParams(tc.arg), 1, MaxPillarVoteHashes)
		if tc.msg != "" {
			rpcErr := rpcErrorOf(t, err)
			if rpcErr == nil || rpcErr.Code != tc.code || rpcErr.Message != tc.msg {
				t.Fatalf("%s: error = %v, want (%d, %q)", tc.name, err, tc.code, tc.msg)
			}
			if got != nil {
				t.Fatalf("%s: got %d hashes alongside an error", tc.name, len(got))
			}
			continue
		}
		if err != nil {
			t.Fatalf("%s: unexpected error %v", tc.name, err)
		}
		if tc.wantNil != (got == nil) || len(got) != tc.wantLen {
			t.Fatalf("%s: got nil=%v len=%d, want nil=%v len=%d", tc.name, got == nil, len(got), tc.wantNil, tc.wantLen)
		}
		for i, h := range got {
			if h != hashListTestHash(i) {
				t.Fatalf("%s: hash %d = %s, want %s", tc.name, i, h, hashListTestHash(i))
			}
		}
	}

	// A null entry decodes to ZeroHash in place.
	got, err := decodeHashListArg(hashListParams(`[`+quotedTestHash(5)+`,null]`), 1, MaxPillarVoteHashes)
	if err != nil || len(got) != 2 || got[0] != hashListTestHash(5) || got[1] != types.ZeroHash {
		t.Fatalf("[hash,null] = (%v, %v), want [hash, ZeroHash]", got, err)
	}

	// Other caps: 0 admits only an empty list, and a negative cap is unbounded.
	if got, err := decodeHashListArg(hashListParams(`[]`), 1, 0); err != nil || got == nil || len(got) != 0 {
		t.Fatalf("cap 0, [] = (%v, %v), want empty", got, err)
	}
	if _, err := decodeHashListArg(hashListParams(`[null]`), 1, 0); rpcErrorOf(t, err) == nil || rpcErrorOf(t, err).Message != "hashes count 1 exceeds max 0" {
		t.Fatalf("cap 0, [null] = %v, want hashes count 1 exceeds max 0", err)
	}
	if got, err := decodeHashListArg(hashListParams(hashListJSON(3000, quotedTestHash)), 1, -1); err != nil || len(got) != 3000 {
		t.Fatalf("cap -1, 3000 entries = (len %d, %v), want 3000 hashes", len(got), err)
	}
}

func TestCountValidJSONArrayElems(t *testing.T) {
	cases := map[string]int{
		`[]`:                        0,
		" [ \n\t ] ":                0,
		`[0]`:                       1,
		`[ null ]`:                  1,
		`[[]]`:                      1,
		`[{}, []]`:                  2,
		`[1,2,3]`:                   3,
		`["a,b", "c]", "\"[,"]`:     3,
		`["\\", "\\\"", ","]`:       3,
		`[[1,2],[3,[4,5]],{"a":1}]`: 3,
		`[{"a":[1,2],"b":{"c":3}}]`: 1,
		"[\n0\n,\n1\n]":             2,
		`["\"", 1]`:                 2,
		`["a\"b,c", 2, 3]`:          3,
	}
	for in, want := range cases {
		if !json.Valid([]byte(in)) {
			t.Fatalf("test input %q is not valid JSON", in)
		}
		if got := countValidJSONArrayElems([]byte(in)); got != want {
			t.Fatalf("countValidJSONArrayElems(%q) = %d, want %d", in, got, want)
		}
		var elems []json.RawMessage
		if err := json.Unmarshal([]byte(in), &elems); err != nil || len(elems) != want {
			t.Fatalf("encoding/json disagrees on %q: %d elements, %v", in, len(elems), err)
		}
	}
}

// TestDecodeHashListArgBoundedAllocations is the LUP-203 (#66) regression: a
// multi-megabyte oversized hash list must cost O(MaxPillarVoteHashes) memory.
// The legacy decoder allocated about 976 MiB and 7.86M objects for the 15 MiB
// `[0,0,...]` case (BenchmarkLegacyDecodePillarVoteHashes15MiB).
func TestDecodeHashListArgBoundedAllocations(t *testing.T) {
	const maxBytesPerOp = 256 << 10 // 256 KiB, against about 976 MiB before the fix
	cases := []struct {
		name      string
		elem      string
		maxAllocs int64
	}{
		{"zeros", "0", 64}, // against 7.86M allocs/op before the fix
		{"hash strings", quotedTestHash(9), 64},
		// jsonx allocates a small depth stack per nested element it scans, so
		// nested elements cost one allocation each, but only for the at most
		// MaxPillarVoteHashes+1 elements scanned before the hard stop, never
		// for the millions after it.
		{"empty arrays", "[]", 64 + MaxPillarVoteHashes + 1},
	}
	for _, tc := range cases {
		arg, wantCount := repeatedArrayJSON(MaxWSFrameSize-64, tc.elem)
		params := []json.RawMessage{json.RawMessage(`"Alpha"`), json.RawMessage(arg)}
		wantMsg := fmt.Sprintf("hashes count %d exceeds max %d", wantCount, MaxPillarVoteHashes)

		var lastErr error
		res := testing.Benchmark(func(b *testing.B) {
			b.ReportAllocs()
			for i := 0; i < b.N; i++ {
				_, lastErr = decodeHashListArg(params, 1, MaxPillarVoteHashes)
			}
		})
		if res.N == 0 {
			t.Fatalf("%s: benchmark did not run", tc.name)
		}
		rpcErr := rpcErrorOf(t, lastErr)
		if rpcErr == nil || rpcErr.Code != ErrCodeDefault || rpcErr.Message != wantMsg {
			t.Fatalf("%s: error = %v, want (-32000, %q)", tc.name, lastErr, wantMsg)
		}
		t.Logf("%s: %d B argument, %d elements: %d B/op, %d allocs/op (N=%d)",
			tc.name, len(arg), wantCount, res.AllocedBytesPerOp(), res.AllocsPerOp(), res.N)
		if res.AllocedBytesPerOp() > maxBytesPerOp || res.AllocsPerOp() > tc.maxAllocs {
			t.Fatalf("%s: %d B/op and %d allocs/op on a %d B argument, want <= %d B/op and <= %d allocs/op",
				tc.name, res.AllocedBytesPerOp(), res.AllocsPerOp(), len(arg), maxBytesPerOp, tc.maxAllocs)
		}
	}
}

// TestGetPillarVotesOversizedHashListBoundedEndToEnd sends a 15 MiB hash list
// through the dispatcher. The request is rejected before any chain access, so
// a bare Backend suffices. What remains allocated is the request envelope and
// the outer params array, both linear in the payload size.
func TestGetPillarVotesOversizedHashListBoundedEndToEnd(t *testing.T) {
	d := NewDispatcher(MaxBatchCalls, MaxBatchResponseBytes)
	registerEmbeddedAcceleratorAPI(d, &Backend{})

	var req bytes.Buffer
	req.WriteString(`{"jsonrpc":"2.0","id":1,"method":"embedded.accelerator.getPillarVotes","params":["Alpha",`)
	arg, n := repeatedArrayJSON(MaxWSFrameSize-256, "0")
	req.Write(arg)
	req.WriteString(`]}`)
	payload := req.Bytes()

	runtime.GC()
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)
	out, ok := d.HandlePayload(context.Background(), payload)
	runtime.ReadMemStats(&after)

	want := fmt.Sprintf(`{"jsonrpc":"2.0","id":1,"error":{"code":-32000,"message":"hashes count %d exceeds max %d"}}`,
		n, MaxPillarVoteHashes)
	if !ok || string(out) != want {
		t.Fatalf("response = %s, want %s", out, want)
	}
	alloc := after.TotalAlloc - before.TotalAlloc
	limit := 4 * uint64(len(payload)) // the legacy path allocated about 64x the payload (1006 MiB)
	t.Logf("%d B payload: %d B allocated (limit %d)", len(payload), alloc, limit)
	if alloc > limit {
		t.Fatalf("%d B payload allocated %d B, want <= %d", len(payload), alloc, limit)
	}
}

// FuzzDecodeHashListArgMatchesLegacy checks decodeHashListArg against the
// legacy decoder on arbitrary arguments. Plain go test runs the seed corpus.
func FuzzDecodeHashListArgMatchesLegacy(f *testing.F) {
	for _, tc := range hashListParityCases() {
		if len(tc.arg) <= 4096 {
			f.Add(tc.arg)
		}
	}
	f.Fuzz(func(t *testing.T, arg string) {
		params := hashListParams(arg)
		got, gotErr := decodeHashListArg(params, 1, MaxPillarVoteHashes)
		want, wantErr := legacyDecodePillarVoteHashes(params)
		assertSameHashListResult(t, fmt.Sprintf("%q", arg), got, gotErr, want, wantErr)
	})
}

// zeroHashListParams15MiB returns getPillarVotes params whose hash list is a
// 15 MiB `[0,0,...]` array, the LUP-203 (#66) reproduction.
func zeroHashListParams15MiB() []json.RawMessage {
	arg, _ := repeatedArrayJSON(MaxWSFrameSize-64, "0")
	return []json.RawMessage{json.RawMessage(`"Alpha"`), json.RawMessage(arg)}
}

func BenchmarkDecodeHashListArg15MiB(b *testing.B) {
	params := zeroHashListParams15MiB()
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_, _ = decodeHashListArg(params, 1, MaxPillarVoteHashes)
	}
}

// BenchmarkLegacyDecodePillarVoteHashes15MiB measures the pre-fix decoder for
// comparison (about 976 MiB/op). Run it only on purpose: go test -run '^$'
// -bench LegacyDecodePillarVoteHashes -benchmem ./internal/rpc/
func BenchmarkLegacyDecodePillarVoteHashes15MiB(b *testing.B) {
	params := zeroHashListParams15MiB()
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		_, _ = legacyDecodePillarVoteHashes(params)
	}
}
