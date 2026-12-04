package rpc

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"net"
	"net/http"
	"net/http/httptest"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

// LUP-197 (#60): oversized batches must be rejected after O(maxBatch) work.
// Before the fix a 15 MiB `[0,0,…]` frame allocated ~976 MiB (7.9M mallocs)
// just to answer -32600; these tests pin the bounded behavior and the exact
// error codes, messages and precedence around it.

// maxOversizedBatchAllocBytes bounds the bytes one oversized-batch rejection
// may allocate. The bounded scan decodes at most MaxBatchCalls tiny elements
// (well under 200 KiB); 2 MiB leaves room for race-mode and runtime noise
// while sitting ~500x below the pre-fix figure.
const maxOversizedBatchAllocBytes = 2 << 20

// maxOversizedBatchAllocs bounds mallocs per rejection (pre-fix: ~7.9M).
const maxOversizedBatchAllocs = 10_000

// zeroArrayPayload returns `[0,0,…,0]` of at most size bytes.
func zeroArrayPayload(size int) []byte {
	k := (size - 3) / 2
	b := make([]byte, 0, 2*k+3)
	b = append(b, '[')
	for i := 0; i < k; i++ {
		b = append(b, '0', ',')
	}
	return append(b, '0', ']')
}

// zeroArrayOfLen returns `[0,0,…,0]` with exactly n elements.
func zeroArrayOfLen(n int) []byte {
	if n == 0 {
		return []byte("[]")
	}
	return []byte("[" + strings.Repeat("0,", n-1) + "0]")
}

// callBatch returns a batch of n calls to method with ids 1..n.
func callBatch(n int, method string) []byte {
	var b bytes.Buffer
	b.WriteByte('[')
	for i := 1; i <= n; i++ {
		if i > 1 {
			b.WriteByte(',')
		}
		fmt.Fprintf(&b, `{"jsonrpc":"2.0","id":%d,"method":%q}`, i, method)
	}
	b.WriteByte(']')
	return b.Bytes()
}

// decodeSingleError asserts raw is one JSON-RPC error object (not an array)
// with a null id and the given code and message.
func decodeSingleError(t *testing.T, raw []byte, wantCode int, wantMsg string) {
	t.Helper()
	trimmed := bytes.TrimSpace(raw)
	if len(trimmed) == 0 || trimmed[0] != '{' {
		head := trimmed
		if len(head) > 200 {
			head = head[:200]
		}
		t.Fatalf("response is not a single JSON object: %q", head)
	}
	var resp RPCResponse
	if err := json.Unmarshal(trimmed, &resp); err != nil {
		t.Fatalf("decode response %s: %v", trimmed, err)
	}
	if string(resp.ID) != "null" {
		t.Fatalf("response id = %s, want null (%s)", resp.ID, trimmed)
	}
	if resp.Error == nil || resp.Error.Code != wantCode {
		t.Fatalf("response = %s, want code %d", trimmed, wantCode)
	}
	if wantMsg != "" && resp.Error.Message != wantMsg {
		t.Fatalf("response message = %q, want %q", resp.Error.Message, wantMsg)
	}
}

// decodeArray asserts raw is a JSON array of exactly n responses.
func decodeArray(t *testing.T, raw []byte, n int) []RPCResponse {
	t.Helper()
	var out []RPCResponse
	if err := json.Unmarshal(raw, &out); err != nil {
		head := raw
		if len(head) > 200 {
			head = head[:200]
		}
		t.Fatalf("decode batch response %q: %v", head, err)
	}
	if len(out) != n {
		t.Fatalf("batch response has %d elements, want %d", len(out), n)
	}
	return out
}

func TestScanJSONArray(t *testing.T) {
	type want struct {
		elems []string
		over  bool
		err   bool
	}
	for _, tc := range []struct {
		name  string
		raw   string
		limit int
		want  want
	}{
		{"empty", `[]`, 3, want{elems: []string{}}},
		{"empty with whitespace", " [ \n\t ] ", 3, want{elems: []string{}}},
		{"one", `[1]`, 3, want{elems: []string{"1"}}},
		{"exactly limit", `[1,2,3]`, 3, want{elems: []string{"1", "2", "3"}}},
		{"limit plus one", `[1,2,3,4]`, 3, want{over: true}},
		{"limit zero rejects any element", `[1]`, 0, want{over: true}},
		{"limit zero accepts empty", `[]`, 0, want{elems: []string{}}},
		{
			"elements preserved verbatim",
			`[ {"a":[1,{"b":"]"}]} , "x,]" ,null,[1, 2],-1.5e3,true ]`,
			10,
			want{elems: []string{`{"a":[1,{"b":"]"}]}`, `"x,]"`, `null`, `[1, 2]`, `-1.5e3`, `true`}},
		},
		// The scan stops at element limit+1 and never sees what follows;
		// callers validate the whole value first (see HandlePayload tests).
		{"over stops before later syntax error", `[1,2,3,4,}`, 3, want{over: true}},
		{"trailing whitespace ok", "[1]  \n", 3, want{elems: []string{"1"}}},
		{"object is not an array", `{"a":1}`, 3, want{err: true}},
		{"scalar is not an array", `1`, 3, want{err: true}},
		{"empty input", ``, 3, want{err: true}},
		{"trailing comma", `[1,]`, 3, want{err: true}},
		{"leading comma", `[,1]`, 3, want{err: true}},
		{"missing comma", `[1 2]`, 3, want{err: true}},
		{"mismatched close", `[1}`, 3, want{err: true}},
		{"truncated", `[1,2`, 3, want{err: true}},
		{"trailing garbage", `[1] x`, 3, want{err: true}},
		{"trailing value", `[1] [2]`, 3, want{err: true}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			elems, over, err := scanJSONArray([]byte(tc.raw), tc.limit)
			if tc.want.err {
				if err == nil {
					t.Fatalf("scanJSONArray(%q) = (%q, %v, nil), want error", tc.raw, elems, over)
				}
				if elems != nil || over {
					t.Fatalf("scanJSONArray(%q) error result = (%q, %v), want (nil, false)", tc.raw, elems, over)
				}
				return
			}
			if err != nil {
				t.Fatalf("scanJSONArray(%q) error: %v", tc.raw, err)
			}
			if over != tc.want.over {
				t.Fatalf("scanJSONArray(%q) over = %v, want %v", tc.raw, over, tc.want.over)
			}
			if over {
				if elems != nil {
					t.Fatalf("scanJSONArray(%q) over with elems %q, want nil", tc.raw, elems)
				}
				return
			}
			if len(elems) != len(tc.want.elems) {
				t.Fatalf("scanJSONArray(%q) = %d elems %q, want %q", tc.raw, len(elems), elems, tc.want.elems)
			}
			for i := range elems {
				if string(elems[i]) != tc.want.elems[i] {
					t.Fatalf("scanJSONArray(%q)[%d] = %q, want %q", tc.raw, i, elems[i], tc.want.elems[i])
				}
			}
		})
	}
}

func newBatchBoundDispatcher(maxBatch int, calls *atomic.Int64) *Dispatcher {
	d := NewDispatcher(maxBatch, MaxBatchResponseBytes)
	d.RegisterModule("test")
	d.RegisterMethod("test.ok", func(_ context.Context, _ json.RawMessage) (any, error) {
		calls.Add(1)
		return "ok", nil
	})
	return d
}

// TestBatchCountBoundaries pins the exact behavior at 0, 1, maxBatch and
// maxBatch+1 calls, for both the default cap and a configured one.
func TestBatchCountBoundaries(t *testing.T) {
	ctx := context.Background()
	for _, maxBatch := range []int{MaxBatchCalls, 5} {
		t.Run(fmt.Sprintf("max=%d", maxBatch), func(t *testing.T) {
			var calls atomic.Int64
			d := newBatchBoundDispatcher(maxBatch, &calls)
			overMsg := fmt.Sprintf("batch exceeds maximum of %d calls", maxBatch)

			// 0 calls -> single -32600, null id.
			for _, empty := range []string{`[]`, "[ \n ]"} {
				raw, ok := d.HandlePayload(ctx, []byte(empty))
				if !ok {
					t.Fatalf("%q: no response", empty)
				}
				decodeSingleError(t, raw, ErrCodeInvalidRequest, "empty batch request")
			}

			// 1, maxBatch-1 and maxBatch calls -> every call runs, ids echoed in order.
			for _, n := range []int{1, maxBatch - 1, maxBatch} {
				calls.Store(0)
				raw, ok := d.HandlePayload(ctx, callBatch(n, "test.ok"))
				if !ok {
					t.Fatalf("%d calls: no response", n)
				}
				out := decodeArray(t, raw, n)
				for i, r := range out {
					if r.Error != nil || string(r.ID) != fmt.Sprint(i+1) {
						t.Fatalf("%d calls: response[%d] = id %s err %+v", n, i, r.ID, r.Error)
					}
				}
				if got := calls.Load(); got != int64(n) {
					t.Fatalf("%d calls: handler ran %d times", n, got)
				}
			}

			// maxBatch+1 calls -> single -32600 and no handler runs.
			calls.Store(0)
			raw, _ := d.HandlePayload(ctx, callBatch(maxBatch+1, "test.ok"))
			decodeSingleError(t, raw, ErrCodeInvalidRequest, overMsg)
			if got := calls.Load(); got != 0 {
				t.Fatalf("over-cap batch ran %d handlers, want 0", got)
			}

			// Non-object elements count toward the cap the same way.
			raw, _ = d.HandlePayload(ctx, zeroArrayOfLen(maxBatch))
			for i, r := range decodeArray(t, raw, maxBatch) {
				if r.Error == nil || r.Error.Code != ErrCodeInvalidRequest || r.Error.Message != "invalid batch element" {
					t.Fatalf("zero element %d = %+v, want -32600 invalid batch element", i, r.Error)
				}
			}
			raw, _ = d.HandlePayload(ctx, zeroArrayOfLen(maxBatch+1))
			decodeSingleError(t, raw, ErrCodeInvalidRequest, overMsg)
		})
	}
}

// TestBatchParseErrorPrecedence pins -32700 over -32600 and the P7-18
// trailing-token rule around the bounded scan.
func TestBatchParseErrorPrecedence(t *testing.T) {
	ctx := context.Background()
	var calls atomic.Int64
	d := newBatchBoundDispatcher(MaxBatchCalls, &calls)
	overMsg := fmt.Sprintf("batch exceeds maximum of %d calls", MaxBatchCalls)
	big := string(zeroArrayOfLen(3 * MaxBatchCalls))
	bigOpen := big[:len(big)-1] // drop the closing ']'

	for _, tc := range []struct {
		name string
		body string
	}{
		// A syntax error anywhere, even far past element maxBatch+1, wins.
		{"oversized with bad tail", bigOpen + `,}`},
		{"oversized with trailing comma", bigOpen + `,]`},
		{"oversized unterminated string", bigOpen + `,"abc]`},
		{"oversized missing comma", bigOpen + ` 0]`},
		{"small trailing comma", `[{"jsonrpc":"2.0","id":1,"method":"test.ok"},]`},
		{"small leading comma", `[,{"jsonrpc":"2.0","id":1,"method":"test.ok"}]`},
		{"small bare word", `[{"jsonrpc":"2.0","id":1,"method":"test.ok"},xxx]`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			calls.Store(0)
			raw, ok := d.HandlePayload(ctx, []byte(tc.body))
			if !ok {
				t.Fatalf("no response")
			}
			decodeSingleError(t, raw, ErrCodeParseError, "")
			var resp RPCResponse
			_ = json.Unmarshal(raw, &resp)
			if !strings.HasPrefix(resp.Error.Message, "parse error: ") {
				t.Fatalf("message = %q, want parse error: …", resp.Error.Message)
			}
			if got := calls.Load(); got != 0 {
				t.Fatalf("malformed batch ran %d handlers", got)
			}
		})
	}

	// P7-18: tokens after the first complete value are ignored, so an
	// oversized batch followed by garbage is still -32600 ...
	raw, _ := d.HandlePayload(ctx, []byte(big+` trailing}`))
	decodeSingleError(t, raw, ErrCodeInvalidRequest, overMsg)
	// ... a full-size batch followed by garbage still runs every call ...
	calls.Store(0)
	raw, _ = d.HandlePayload(ctx, append(callBatch(MaxBatchCalls, "test.ok"), " ]]garbage"...))
	decodeArray(t, raw, MaxBatchCalls)
	if got := calls.Load(); got != MaxBatchCalls {
		t.Fatalf("full batch with trailing garbage ran %d handlers, want %d", got, MaxBatchCalls)
	}
	// ... and an empty batch followed by garbage is still "empty batch request".
	raw, _ = d.HandlePayload(ctx, []byte(`[] {"x":1}`))
	decodeSingleError(t, raw, ErrCodeInvalidRequest, "empty batch request")
}

// TestOversizedZeroBatchRejectedWithBoundedAlloc is the LUP-197 reproduction:
// a multi-MiB `[0,0,…]` batch at the HTTP (5 MiB) and WS (15 MiB) size caps is
// rejected with -32600 without allocating per element.
func TestOversizedZeroBatchRejectedWithBoundedAlloc(t *testing.T) {
	if testing.Short() {
		t.Skip("allocation benchmark skipped in -short mode")
	}
	ctx := context.Background()
	var calls atomic.Int64
	d := newBatchBoundDispatcher(MaxBatchCalls, &calls)
	overMsg := fmt.Sprintf("batch exceeds maximum of %d calls", MaxBatchCalls)

	for _, tc := range []struct {
		name string
		size int
	}{
		{"http 5MiB", MaxHTTPBodySize},
		{"ws 15MiB", MaxWSFrameSize},
	} {
		t.Run(tc.name, func(t *testing.T) {
			payload := zeroArrayPayload(tc.size)
			if len(payload) > tc.size || len(payload) < tc.size-2 {
				t.Fatalf("payload size %d, want ~%d", len(payload), tc.size)
			}
			raw, ok := d.HandlePayload(ctx, payload)
			if !ok {
				t.Fatalf("no response")
			}
			decodeSingleError(t, raw, ErrCodeInvalidRequest, overMsg)

			res := testing.Benchmark(func(b *testing.B) {
				b.ReportAllocs()
				for i := 0; i < b.N; i++ {
					_, _ = d.HandlePayload(ctx, payload)
				}
			})
			t.Logf("%d-element batch (%d B): %d ns/op, %d B/op, %d allocs/op",
				(len(payload)-1)/2, len(payload), res.NsPerOp(), res.AllocedBytesPerOp(), res.AllocsPerOp())
			if got := res.AllocedBytesPerOp(); got > maxOversizedBatchAllocBytes {
				t.Fatalf("rejecting oversized batch allocated %d B/op, want <= %d", got, maxOversizedBatchAllocBytes)
			}
			if got := res.AllocsPerOp(); got > maxOversizedBatchAllocs {
				t.Fatalf("rejecting oversized batch made %d allocs/op, want <= %d", got, maxOversizedBatchAllocs)
			}
		})
	}
	if got := calls.Load(); got != 0 {
		t.Fatalf("oversized batches ran %d handlers", got)
	}
}

// TestOversizedBatchOverHTTPReturns32600 drives the 5 MiB `[0,0,…]` body
// through the real HTTP handler.
func TestOversizedBatchOverHTTPReturns32600(t *testing.T) {
	var calls atomic.Int64
	d := newBatchBoundDispatcher(MaxBatchCalls, &calls)
	cfg := DefaultConfig()
	cfg.HTTPVirtualHosts = []string{"localhost"}
	h := NewHTTPServer(cfg, d).Handler()

	req := httptest.NewRequest(http.MethodPost, "/", bytes.NewReader(zeroArrayPayload(MaxHTTPBodySize)))
	req.Host = "localhost"
	req.Header.Set("Content-Type", "application/json")
	rec := httptest.NewRecorder()
	h.ServeHTTP(rec, req)
	if rec.Code != http.StatusOK {
		t.Fatalf("status = %d, want 200 (body %q)", rec.Code, rec.Body.String())
	}
	decodeSingleError(t, rec.Body.Bytes(), ErrCodeInvalidRequest, fmt.Sprintf("batch exceeds maximum of %d calls", MaxBatchCalls))
}

func TestWSOverloadErrorBatchBounds(t *testing.T) {
	const overloadMsg = "too many concurrent websocket calls"

	// 0 elements and MaxBatchCalls+1 elements -> one null-id -32005 object.
	for _, tc := range []struct {
		name    string
		payload []byte
	}{
		{"empty", []byte(`[]`)},
		{"over by one call", callBatch(MaxBatchCalls+1, "test.hold")},
		{"over by one zero", zeroArrayOfLen(MaxBatchCalls + 1)},
	} {
		t.Run(tc.name, func(t *testing.T) {
			raw, ok := marshalWSOverloadError(tc.payload)
			if !ok {
				t.Fatalf("no response")
			}
			decodeSingleError(t, raw, ErrCodeLimitExceeded, overloadMsg)
		})
	}

	// 1 and MaxBatchCalls elements -> one -32005 per call, exact ids.
	for _, n := range []int{1, MaxBatchCalls} {
		raw, ok := marshalWSOverloadError(callBatch(n, "test.hold"))
		if !ok {
			t.Fatalf("%d calls: no response", n)
		}
		for i, r := range decodeArray(t, raw, n) {
			if string(r.ID) != fmt.Sprint(i+1) || r.Error == nil || r.Error.Code != ErrCodeLimitExceeded || r.Error.Message != overloadMsg {
				t.Fatalf("%d calls: response[%d] = id %s err %+v", n, i, r.ID, r.Error)
			}
		}
	}

	// MaxBatchCalls non-object elements -> one null-id -32005 per element.
	raw, _ := marshalWSOverloadError(zeroArrayOfLen(MaxBatchCalls))
	for i, r := range decodeArray(t, raw, MaxBatchCalls) {
		if string(r.ID) != "null" || r.Error == nil || r.Error.Code != ErrCodeLimitExceeded {
			t.Fatalf("zero element %d = id %s err %+v", i, r.ID, r.Error)
		}
	}

	// Notifications only -> no response, as before.
	if raw, ok := marshalWSOverloadError([]byte(`[{"jsonrpc":"2.0","method":"test.hold"}]`)); ok {
		t.Fatalf("notification-only batch = %s, want no response", raw)
	}
}

func TestWSOverloadErrorOversizedZeroBatchBoundedAlloc(t *testing.T) {
	if testing.Short() {
		t.Skip("allocation benchmark skipped in -short mode")
	}
	payload := zeroArrayPayload(MaxWSFrameSize)
	raw, ok := marshalWSOverloadError(payload)
	if !ok {
		t.Fatalf("no response")
	}
	decodeSingleError(t, raw, ErrCodeLimitExceeded, "too many concurrent websocket calls")

	res := testing.Benchmark(func(b *testing.B) {
		b.ReportAllocs()
		for i := 0; i < b.N; i++ {
			_, _ = marshalWSOverloadError(payload)
		}
	})
	t.Logf("%d-element overload batch (%d B): %d ns/op, %d B/op, %d allocs/op",
		(len(payload)-1)/2, len(payload), res.NsPerOp(), res.AllocedBytesPerOp(), res.AllocsPerOp())
	if got := res.AllocedBytesPerOp(); got > maxOversizedBatchAllocBytes {
		t.Fatalf("overload reply to oversized batch allocated %d B/op, want <= %d", got, maxOversizedBatchAllocBytes)
	}
	if got := res.AllocsPerOp(); got > maxOversizedBatchAllocs {
		t.Fatalf("overload reply to oversized batch made %d allocs/op, want <= %d", got, maxOversizedBatchAllocs)
	}
}

// TestWSOversizedBatchEndToEnd sends a 15 MiB `[0,0,…]` frame over a real WS
// connection, first with a free call slot (dispatcher path, -32600) and then
// with every slot held (read-loop overload path, -32005). The connection must
// stay usable after both.
func TestWSOversizedBatchEndToEnd(t *testing.T) {
	origTimeout := wsCallBackpressureTimeout
	wsCallBackpressureTimeout = 40 * time.Millisecond
	defer func() { wsCallBackpressureTimeout = origTimeout }()

	releaseGate := make(chan struct{})
	var releaseOnce sync.Once
	release := func() { releaseOnce.Do(func() { close(releaseGate) }) }
	defer release()
	var inHandler atomic.Int64
	allBlocked := make(chan struct{})
	var onceBlocked sync.Once

	disp := NewDispatcher(MaxBatchCalls, MaxBatchResponseBytes)
	disp.RegisterModule("test")
	disp.RegisterMethod("test.ok", func(_ context.Context, _ json.RawMessage) (any, error) {
		return "ok", nil
	})
	disp.RegisterMethod("test.hold", func(ctx context.Context, _ json.RawMessage) (any, error) {
		if inHandler.Add(1) == MaxWSCallsPerConn {
			onceBlocked.Do(func() { close(allBlocked) })
		}
		select {
		case <-releaseGate:
			return "released", nil
		case <-ctx.Done():
			return nil, ctx.Err()
		}
	})

	cfg := DefaultConfig()
	cfg.EnableHTTP = false
	cfg.WSPort = 0
	wsSrv := NewWSServer(cfg, disp, NewSubscriptionManager(DefaultMaxSubsPerConn, DefaultMaxSubsGlobal))
	if err := wsSrv.Start(context.Background()); err != nil {
		t.Fatalf("WSServer.Start: %v", err)
	}
	defer func() { _ = wsSrv.Stop() }()

	conn, err := net.DialTimeout("tcp", wsSrv.Addr(), 2*time.Second)
	if err != nil {
		t.Fatalf("dial WS: %v", err)
	}
	defer func() { _ = conn.Close() }()
	handshake := "GET / HTTP/1.1\r\n" +
		"Host: " + wsSrv.Addr() + "\r\n" +
		"Upgrade: websocket\r\n" +
		"Connection: Upgrade\r\n" +
		"Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n" +
		"Sec-WebSocket-Version: 13\r\n\r\n"
	if _, err := conn.Write([]byte(handshake)); err != nil {
		t.Fatalf("write handshake: %v", err)
	}
	br := bufio.NewReader(conn)
	resp, err := http.ReadResponse(br, nil)
	if err != nil || resp.StatusCode != http.StatusSwitchingProtocols {
		t.Fatalf("WS upgrade failed: resp=%v err=%v", resp, err)
	}
	send := func(payload []byte) {
		t.Helper()
		_ = conn.SetWriteDeadline(time.Now().Add(10 * time.Second))
		if err := writeWSFrame(conn, wsOpText, payload, true); err != nil {
			t.Fatalf("write frame: %v", err)
		}
	}
	readFrame := func() []byte {
		t.Helper()
		_ = conn.SetReadDeadline(time.Now().Add(10 * time.Second))
		_, data, err := readWSMessageMode(br, MaxWSFrameSize, false, nil, nil, nil)
		if err != nil {
			t.Fatalf("read frame: %v", err)
		}
		return data
	}

	big := zeroArrayPayload(MaxWSFrameSize)
	overMsg := fmt.Sprintf("batch exceeds maximum of %d calls", MaxBatchCalls)

	// 1. Free slot: dispatcher answers -32600 and the connection stays open.
	send(big)
	decodeSingleError(t, readFrame(), ErrCodeInvalidRequest, overMsg)
	send([]byte(`{"jsonrpc":"2.0","id":"after-dispatch","method":"test.ok"}`))
	if f := readFrame(); !strings.Contains(string(f), `"id":"after-dispatch"`) || !strings.Contains(string(f), `"result":"ok"`) {
		t.Fatalf("call after oversized batch = %s", f)
	}

	// 2. Every slot held: the read loop answers one null-id -32005.
	for i := 1; i <= MaxWSCallsPerConn; i++ {
		send([]byte(fmt.Sprintf(`{"jsonrpc":"2.0","id":%d,"method":"test.hold"}`, i)))
	}
	select {
	case <-allBlocked:
	case <-time.After(5 * time.Second):
		t.Fatalf("timed out saturating %d WS slots (got %d)", MaxWSCallsPerConn, inHandler.Load())
	}
	send(big)
	decodeSingleError(t, readFrame(), ErrCodeLimitExceeded, "too many concurrent websocket calls")
	send([]byte(`{"jsonrpc":"2.0","id":"after-overload","method":"test.hold"}`))
	if f := readFrame(); !strings.Contains(string(f), `"id":"after-overload"`) || !strings.Contains(string(f), fmt.Sprintf(`"code":%d`, ErrCodeLimitExceeded)) {
		t.Fatalf("overload reply after oversized batch = %s", f)
	}

	// 3. Release the held calls; all of them still complete.
	release()
	for i := 0; i < MaxWSCallsPerConn; i++ {
		var r struct {
			Result string `json:"result"`
		}
		if f := readFrame(); json.Unmarshal(f, &r) != nil || r.Result != "released" {
			t.Fatalf("held response %d = %s", i, f)
		}
	}
}
