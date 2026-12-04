package rpc_test

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/rpc"
)

// LUP-202 (#65): every registered method must answer a params array far past
// its argument limit byte-for-byte as it answers one just past it, without
// paying for every element. Before the fix the 512 KiB array below allocated
// about 33 MiB per call.
func TestOversizedParamsArrayParityAcrossAllMethods(t *testing.T) {
	env := newRPCTestEnv(t, nil, nil)
	defer env.close()
	d := rpc.NewServer(rpc.DefaultConfig(), env.backend).Dispatcher()

	// ledger.subscribe refuses HTTP calls before it reads params.
	paramsUnread := map[string]bool{"ledger.subscribe": true}

	zeros := func(n int) []byte {
		if n == 0 {
			return []byte("[]")
		}
		return []byte("[" + strings.Repeat("0,", n-1) + "0]")
	}
	call := func(method string, params []byte) (resp []byte, alloc uint64) {
		t.Helper()
		payload := fmt.Appendf(nil, `{"jsonrpc":"2.0","id":7,"method":%q,"params":%s}`, method, params)
		runtime.GC()
		var before, after runtime.MemStats
		runtime.ReadMemStats(&before)
		resp, ok := d.HandlePayload(context.Background(), payload)
		runtime.ReadMemStats(&after)
		if !ok {
			t.Fatalf("%s: no response", method)
		}
		return resp, after.TotalAlloc - before.TotalAlloc
	}
	errorOf := func(method string, resp []byte) *rpc.RPCError {
		t.Helper()
		var env struct {
			Error *rpc.RPCError `json:"error"`
		}
		if err := json.Unmarshal(resp, &env); err != nil {
			t.Fatalf("%s: unmarshal response %s: %v", method, resp, err)
		}
		return env.Error
	}

	big := zeros((512<<10 - 1) / 2)
	const maxAlloc = 2*512<<10 + 256<<10 // the envelope's copy of params plus slack
	tooMany := regexp.MustCompile(`^too many arguments, want at most (\d+)$`)

	methods := d.MethodNames()
	sort.Strings(methods)
	if len(methods) != 82 {
		t.Fatalf("registered methods = %d, want 82", len(methods))
	}
	for _, method := range methods {
		ref, _ := call(method, zeros(64))
		got, alloc := call(method, big)
		if !bytes.Equal(got, ref) {
			t.Fatalf("%s: %d-element params = %s, 64-element params = %s", method, (len(big)+1)/2, got, ref)
		}
		if alloc > maxAlloc {
			t.Fatalf("%s: %d-byte params allocated %d bytes, want <= %d", method, len(big), alloc, maxAlloc)
		}

		rpcErr := errorOf(method, ref)
		if paramsUnread[method] {
			if rpcErr == nil || tooMany.MatchString(rpcErr.Message) {
				t.Fatalf("%s: 64-element params = %s, want the HTTP refusal", method, ref)
			}
			continue
		}
		if rpcErr == nil || rpcErr.Code != rpc.ErrCodeInvalidParams {
			t.Fatalf("%s: 64-element params = %s, want -32602", method, ref)
		}
		m := tooMany.FindStringSubmatch(rpcErr.Message)
		if m == nil {
			t.Fatalf("%s: 64-element params = %s, want \"too many arguments\"", method, ref)
		}
		limit, _ := strconv.Atoi(m[1])
		if limit > 5 {
			t.Fatalf("%s: want at most %d, no handler accepts more than 5", method, limit)
		}

		// maxCount+1 is rejected exactly like the oversized array; maxCount
		// gets past the count check.
		if over, _ := call(method, zeros(limit+1)); !bytes.Equal(over, ref) {
			t.Fatalf("%s: %d-element params = %s, want %s", method, limit+1, over, ref)
		}
		if atLimit, _ := call(method, zeros(limit)); bytes.Contains(atLimit, []byte("too many arguments")) {
			t.Fatalf("%s: %d-element params = %s, want past the count check", method, limit, atLimit)
		}

		// Non-array params keep the same -32602 everywhere.
		for _, bad := range []string{`{}`, `"x"`, `7`, `true`} {
			resp, _ := call(method, []byte(bad))
			e := errorOf(method, resp)
			if e == nil || e.Code != rpc.ErrCodeInvalidParams || e.Message != "invalid params: expected JSON array" {
				t.Fatalf("%s: params %s = %s, want -32602 expected JSON array", method, bad, resp)
			}
		}
	}
}
