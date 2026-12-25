package rpc_test

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/rpc"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/bridge"
)

// TestLUP65DeepBridgeListScansAvoidRedundantABIDecodes verifies that multi-pass
// deep pages on unsigned wrap and unwrap bridge listings do not re-decode the
// entire prefix on every pass: pass 1 decodes each candidate once, skip passes
// decode zero entries, and the final page pass decodes only the returned page.
func TestLUP65DeepBridgeListScansAvoidRedundantABIDecodes(t *testing.T) {
	e := newLUP194Env(t)
	t.Cleanup(rpc.SetBridgeListWindowCapForTest(0))
	rpc.SetBridgeListWindowCapForTest(2)

	var stats lup194SelectStats
	stats.install(t)

	unwrapTo := e.fix.unwrapAddrs[0]
	unwrapCandidates := 0
	for _, u := range e.fix.unwraps {
		if bytes.Contains(u.value, unwrapTo[:]) {
			unwrapCandidates++
		}
	}

	cases := []struct {
		name         string
		call         lup194Call
		prefix       byte
		pass1Decodes int
	}{
		{
			name:         "unsigned_wrap_deep_page",
			call:         lup194WrapUnsigned(5, 2), // offset 10, cap 2 -> 6 passes
			prefix:       bridge.PrefixWrapRequest,
			pass1Decodes: len(e.fix.wraps),
		},
		{
			name:         "unwrap_all_deep_page",
			call:         lup194UnwrapAll(7, 3), // offset 21, cap 2 -> 12 passes
			prefix:       bridge.PrefixUnwrapRequest,
			pass1Decodes: len(e.fix.unwraps),
		},
		{
			name:         "unwrap_by_to_deep_page",
			call:         lup194UnwrapByTo(unwrapTo.String(), 3, 2), // offset 6, cap 2 -> 4 passes
			prefix:       bridge.PrefixUnwrapRequest,
			pass1Decodes: unwrapCandidates,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var dlog lup194DecodeLog
			dlog.install(t, tc.prefix)
			stats.take()

			got, rpcErr := callRPC(t, e.d, tc.call.method, tc.call.params)
			if rpcErr != nil {
				t.Fatalf("%s: unexpected error %v", tc.call, rpcErr)
			}
			selects, passes, peak := stats.take()
			decodes := len(dlog.take())

			legacy, err := tc.call.legacy(e.vctx)
			if err != nil {
				t.Fatalf("%s: legacy: %v", tc.call, err)
			}
			want, err := json.Marshal(legacy)
			if err != nil {
				t.Fatalf("%s: marshal legacy: %v", tc.call, err)
			}
			if !bytes.Equal(got, want) {
				t.Fatalf("%s: response diverges from legacy\n got: %s\nwant: %s", tc.call, got, want)
			}
			var page lup194Page
			if err := json.Unmarshal(got, &page); err != nil {
				t.Fatalf("%s: unmarshal: %v", tc.call, err)
			}
			if selects != 1 || passes < 4 {
				t.Fatalf("%s: selects=%d passes=%d, want 1 selection with >=4 passes", tc.call, selects, passes)
			}
			if bound := max(2, int(tc.call.pSize)); peak > bound {
				t.Fatalf("%s: peak=%d exceeds bound %d", tc.call, peak, bound)
			}
			wantDecodes := tc.pass1Decodes + len(page.List)
			if decodes != wantDecodes {
				t.Fatalf("%s (%d passes): decoded %d entries, want exactly %d (pass1=%d + page=%d; old quadratic was %d)",
					tc.call, passes, decodes, wantDecodes, tc.pass1Decodes, len(page.List), passes*tc.pass1Decodes)
			}
		})
	}
}

func TestLUP65RequestTimeoutDefaults(t *testing.T) {
	cfg := rpc.DefaultConfig()
	if cfg.RequestTimeout != rpc.DefaultRequestTimeout {
		t.Fatalf("DefaultConfig().RequestTimeout = %v, want %v", cfg.RequestTimeout, rpc.DefaultRequestTimeout)
	}
	if rpc.DefaultRequestTimeout <= 0 || rpc.DefaultRequestTimeout >= rpc.HTTPWriteTimeout {
		t.Fatalf("DefaultRequestTimeout = %v must be in (0, HTTPWriteTimeout=%v)", rpc.DefaultRequestTimeout, rpc.HTTPWriteTimeout)
	}
	if rpc.DefaultPublishReorgWaitBudget >= rpc.DefaultRequestTimeout {
		t.Fatalf("DefaultPublishReorgWaitBudget = %v must stay below DefaultRequestTimeout = %v",
			rpc.DefaultPublishReorgWaitBudget, rpc.DefaultRequestTimeout)
	}
}

func TestLUP65HTTPRequestTimeoutEnforcedSingleAndBatch(t *testing.T) {
	const timeout = 60 * time.Millisecond

	disp := rpc.NewDispatcher(rpc.MaxBatchCalls, rpc.MaxBatchResponseBytes)
	var sawDeadline atomic.Bool
	disp.RegisterMethod("test.slow", func(ctx context.Context, _ json.RawMessage) (any, error) {
		if dl, ok := ctx.Deadline(); ok && time.Until(dl) <= timeout+50*time.Millisecond {
			sawDeadline.Store(true)
		}
		<-ctx.Done()
		return nil, ctx.Err()
	})
	var batchSteps atomic.Int32
	disp.RegisterMethod("test.batchStep", func(ctx context.Context, _ json.RawMessage) (any, error) {
		batchSteps.Add(1)
		timer := time.NewTimer(25 * time.Millisecond)
		defer timer.Stop()
		select {
		case <-ctx.Done():
			return nil, ctx.Err()
		case <-timer.C:
			return "ok", nil
		}
	})

	cfg := rpc.DefaultConfig()
	cfg.RequestTimeout = timeout
	httpSrv := rpc.NewHTTPServer(cfg, disp)

	// 1. Single call observes deadline and returns -32000 context deadline exceeded.
	req := httptest.NewRequest(http.MethodPost, "/", strings.NewReader(`{"jsonrpc":"2.0","id":1,"method":"test.slow","params":[]}`))
	req.Host = "localhost"
	req.Header.Set("Content-Type", "application/json")
	rec := httptest.NewRecorder()
	start := time.Now()
	httpSrv.Handler().ServeHTTP(rec, req)
	elapsed := time.Since(start)
	if rec.Code != http.StatusOK {
		t.Fatalf("HTTP single status = %d, want 200 (body=%s)", rec.Code, rec.Body.String())
	}
	if !sawDeadline.Load() {
		t.Fatalf("HTTP handler did not receive a bounded context deadline")
	}
	if elapsed > 2*time.Second {
		t.Fatalf("HTTP single call took %v, expected ~%v", elapsed, timeout)
	}
	var env struct {
		Error *rpc.RPCError `json:"error"`
	}
	if err := json.Unmarshal(rec.Body.Bytes(), &env); err != nil || env.Error == nil {
		t.Fatalf("HTTP single response = %s (%v), want RPC error", rec.Body.String(), err)
	}
	if env.Error.Code != rpc.ErrCodeDefault || env.Error.Message != context.DeadlineExceeded.Error() {
		t.Fatalf("HTTP single error = %+v, want -32000 %q", env.Error, context.DeadlineExceeded.Error())
	}

	// 2. Batch of 50 calls stops promptly once RequestTimeout expires instead of
	//    running all 50 sequentially.
	items := make([]string, 50)
	for i := range items {
		items[i] = fmt.Sprintf(`{"jsonrpc":"2.0","id":%d,"method":"test.batchStep","params":[]}`, i+1)
	}
	batchBody := "[" + strings.Join(items, ",") + "]"
	breq := httptest.NewRequest(http.MethodPost, "/", strings.NewReader(batchBody))
	breq.Host = "localhost"
	breq.Header.Set("Content-Type", "application/json")
	brec := httptest.NewRecorder()
	start = time.Now()
	httpSrv.Handler().ServeHTTP(brec, breq)
	elapsed = time.Since(start)
	if brec.Code != http.StatusOK {
		t.Fatalf("HTTP batch status = %d, want 200", brec.Code)
	}
	if got := batchSteps.Load(); got == 0 || got >= 50 {
		t.Fatalf("HTTP batch executed %d/50 steps, want early stop on RequestTimeout", got)
	}
	if elapsed > 2*time.Second {
		t.Fatalf("HTTP batch took %v, expected ~%v", elapsed, timeout)
	}
	var batchResp []struct {
		Error *rpc.RPCError `json:"error"`
	}
	if err := json.Unmarshal(brec.Body.Bytes(), &batchResp); err != nil || len(batchResp) == 0 {
		t.Fatalf("HTTP batch body = %s (%v), want non-empty JSON array", brec.Body.String(), err)
	}
	last := batchResp[len(batchResp)-1]
	if last.Error == nil || last.Error.Message != context.DeadlineExceeded.Error() {
		t.Fatalf("HTTP batch last item = %+v, want %q", last, context.DeadlineExceeded.Error())
	}
}

func TestLUP65WSRequestTimeoutEnforcedSingleAndBatch(t *testing.T) {
	const timeout = 60 * time.Millisecond

	disp := rpc.NewDispatcher(rpc.MaxBatchCalls, rpc.MaxBatchResponseBytes)
	var sawDeadline atomic.Bool
	disp.RegisterMethod("test.slow", func(ctx context.Context, _ json.RawMessage) (any, error) {
		if dl, ok := ctx.Deadline(); ok && time.Until(dl) <= timeout+50*time.Millisecond {
			sawDeadline.Store(true)
		}
		<-ctx.Done()
		return nil, ctx.Err()
	})
	disp.RegisterMethod("test.fast", func(_ context.Context, _ json.RawMessage) (any, error) {
		return "pong", nil
	})
	var batchSteps atomic.Int32
	disp.RegisterMethod("test.batchStep", func(ctx context.Context, _ json.RawMessage) (any, error) {
		batchSteps.Add(1)
		timer := time.NewTimer(25 * time.Millisecond)
		defer timer.Stop()
		select {
		case <-ctx.Done():
			return nil, ctx.Err()
		case <-timer.C:
			return "ok", nil
		}
	})

	cfg := rpc.DefaultConfig()
	cfg.WSPort = 0
	cfg.RequestTimeout = timeout
	wsSrv := rpc.NewWSServer(cfg, disp, rpc.NewSubscriptionManager(cfg.MaxSubscriptionsPerConn, cfg.MaxSubscriptions))
	if err := wsSrv.Start(context.Background()); err != nil {
		t.Fatalf("WS Start: %v", err)
	}
	defer wsSrv.Stop()

	cli, status, err := dialTestWS(wsSrv.Addr(), "")
	if err != nil || status != http.StatusSwitchingProtocols {
		t.Fatalf("dialTestWS: status=%d err=%v", status, err)
	}
	defer cli.close()

	// 1. Single WS call hits per-request deadline and returns -32000 context deadline exceeded.
	if err := cli.writeMaskedFrame(0x1, true, []byte(`{"jsonrpc":"2.0","id":1,"method":"test.slow","params":[]}`)); err != nil {
		t.Fatalf("write slow: %v", err)
	}
	_, resp, err := cli.readServerFrame(3 * time.Second)
	if err != nil {
		t.Fatalf("read slow resp: %v", err)
	}
	if !sawDeadline.Load() {
		t.Fatalf("WS handler did not receive a bounded context deadline")
	}
	var env struct {
		Error *rpc.RPCError `json:"error"`
	}
	if err := json.Unmarshal(resp, &env); err != nil || env.Error == nil {
		t.Fatalf("WS slow resp = %s (%v), want RPC error", resp, err)
	}
	if env.Error.Code != rpc.ErrCodeDefault || env.Error.Message != context.DeadlineExceeded.Error() {
		t.Fatalf("WS slow error = %+v, want -32000 %q", env.Error, context.DeadlineExceeded.Error())
	}

	// 2. WS batch stops early once RequestTimeout expires.
	items := make([]string, 50)
	for i := range items {
		items[i] = fmt.Sprintf(`{"jsonrpc":"2.0","id":%d,"method":"test.batchStep","params":[]}`, i+1)
	}
	if err := cli.writeMaskedFrame(0x1, true, []byte("["+strings.Join(items, ",")+"]")); err != nil {
		t.Fatalf("write batch: %v", err)
	}
	_, bresp, err := cli.readServerFrame(3 * time.Second)
	if err != nil {
		t.Fatalf("read batch resp: %v", err)
	}
	if got := batchSteps.Load(); got == 0 || got >= 50 {
		t.Fatalf("WS batch executed %d/50 steps, want early stop on RequestTimeout", got)
	}
	var batchResp []struct {
		Error *rpc.RPCError `json:"error"`
	}
	if err := json.Unmarshal(bresp, &batchResp); err != nil || len(batchResp) == 0 {
		t.Fatalf("WS batch resp = %s (%v), want non-empty JSON array", bresp, err)
	}
	if last := batchResp[len(batchResp)-1]; last.Error == nil || last.Error.Message != context.DeadlineExceeded.Error() {
		t.Fatalf("WS batch last item = %+v, want %q", last, context.DeadlineExceeded.Error())
	}

	// 3. Connection remains healthy for subsequent fast calls.
	if err := cli.writeMaskedFrame(0x1, true, []byte(`{"jsonrpc":"2.0","id":99,"method":"test.fast","params":[]}`)); err != nil {
		t.Fatalf("write fast: %v", err)
	}
	_, fresp, err := cli.readServerFrame(2 * time.Second)
	if err != nil {
		t.Fatalf("read fast resp: %v", err)
	}
	if !bytes.Contains(fresp, []byte(`"pong"`)) {
		t.Fatalf("WS fast resp = %s, want pong", fresp)
	}
}

func TestLUP65BridgeScanHonorsServerRequestTimeoutOverHTTPAndWS(t *testing.T) {
	const timeout = 50 * time.Millisecond

	e := newLUP194Env(t)
	// Slow each bridge ABI decode slightly so the scan deterministically crosses RequestTimeout.
	t.Cleanup(rpc.SetBridgeListDecodeHook(func(byte, types.Hash) {
		time.Sleep(10 * time.Millisecond)
	}))

	cfg := rpc.DefaultConfig()
	cfg.HTTPPort = 0
	cfg.WSPort = 0
	cfg.RequestTimeout = timeout
	srv := rpc.NewServer(cfg, e.env.backend)
	if err := srv.Start(context.Background()); err != nil {
		t.Fatalf("Server Start: %v", err)
	}
	defer srv.Stop()

	payload := `{"jsonrpc":"2.0","id":7,"method":"embedded.bridge.getAllUnsignedWrapTokenRequests","params":[0,10]}`

	// HTTP (over real TCP listener)
	httpResp, err := http.Post("http://"+srv.HTTPServer().Addr()+"/", "application/json", strings.NewReader(payload))
	if err != nil {
		t.Fatalf("HTTP POST: %v", err)
	}
	hBody, err := io.ReadAll(httpResp.Body)
	_ = httpResp.Body.Close()
	if err != nil {
		t.Fatalf("HTTP read body: %v", err)
	}
	var hEnv struct {
		Error *rpc.RPCError `json:"error"`
	}
	if err := json.Unmarshal(hBody, &hEnv); err != nil || hEnv.Error == nil {
		t.Fatalf("HTTP bridge scan resp = %s (%v), want deadline error", hBody, err)
	}
	if hEnv.Error.Code != rpc.ErrCodeDefault || hEnv.Error.Message != context.DeadlineExceeded.Error() {
		t.Fatalf("HTTP bridge scan error = %+v, want -32000 %q", hEnv.Error, context.DeadlineExceeded.Error())
	}

	// WS
	cli, status, err := dialTestWS(srv.WSServer().Addr(), "")
	if err != nil || status != http.StatusSwitchingProtocols {
		t.Fatalf("dialTestWS: status=%d err=%v", status, err)
	}
	defer cli.close()
	if err := cli.writeMaskedFrame(0x1, true, []byte(payload)); err != nil {
		t.Fatalf("WS write: %v", err)
	}
	_, wresp, err := cli.readServerFrame(3 * time.Second)
	if err != nil {
		t.Fatalf("WS read: %v", err)
	}
	var wEnv struct {
		Error *rpc.RPCError `json:"error"`
	}
	if err := json.Unmarshal(wresp, &wEnv); err != nil || wEnv.Error == nil {
		t.Fatalf("WS bridge scan resp = %s (%v), want deadline error", wresp, err)
	}
	if wEnv.Error.Code != rpc.ErrCodeDefault || wEnv.Error.Message != context.DeadlineExceeded.Error() {
		t.Fatalf("WS bridge scan error = %+v, want -32000 %q", wEnv.Error, context.DeadlineExceeded.Error())
	}
}
