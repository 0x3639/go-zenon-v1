package rpc

import (
	"bufio"
	"bytes"
	"context"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/common"
)

func TestReadWSMessageIncrementalAllocCap64KiBOn15MiBHeader(t *testing.T) {
	// Build a 14-byte masked RFC 6455 header claiming payloadLen = 15 MiB (MaxWSFrameSize)
	// followed by 0 body bytes (immediate EOF). Incremental allocation MUST allocate at
	// most 64 KiB instead of 15 MiB upfront!
	var hdr [14]byte
	hdr[0] = 0x81 // FIN=1, opcode=wsOpText
	hdr[1] = 0x80 | 127
	binary.BigEndian.PutUint64(hdr[2:10], uint64(MaxWSFrameSize))
	hdr[10], hdr[11], hdr[12], hdr[13] = 0x11, 0x22, 0x33, 0x44

	runtime.GC()
	var before, after runtime.MemStats
	runtime.ReadMemStats(&before)

	_, _, err := readWSMessage(bytes.NewReader(hdr[:]), MaxWSFrameSize, nil)
	if !errors.Is(err, io.EOF) && !errors.Is(err, io.ErrUnexpectedEOF) {
		t.Fatalf("expected EOF/ErrUnexpectedEOF on truncated 15 MiB frame, got %v", err)
	}

	runtime.ReadMemStats(&after)
	allocDelta := after.TotalAlloc - before.TotalAlloc
	const maxAllowedDelta = 512 * 1024 // 512 KiB generous ceiling vs 15 MiB upfront bug
	if allocDelta > maxAllowedDelta {
		t.Fatalf("15 MiB 0-body WS header allocated %d bytes (> %d); upfront 15 MiB alloc regression!",
			allocDelta, maxAllowedDelta)
	}

	// Also verify multi-chunk (> 64 KiB) masked payload round-trips accurately via doubling!
	const bigLen = 200 * 1024
	want := make([]byte, bigLen)
	for i := range want {
		want[i] = byte((i*31 + 7) & 0xff)
	}
	var wire bytes.Buffer
	if err := writeWSFrame(&wire, wsOpBinary, want, true); err != nil {
		t.Fatalf("writeWSFrame(200KiB): %v", err)
	}
	op, got, err := readWSMessage(&wire, MaxWSFrameSize, nil)
	if err != nil {
		t.Fatalf("readWSMessage(200KiB): %v", err)
	}
	if op != wsOpBinary || !bytes.Equal(got, want) {
		t.Fatalf("200KiB round-trip mismatch: op=%d len=%d", op, len(got))
	}
}

func TestStatsOSInfo1sMemStatsTTLCacheOn1000CallBatch(t *testing.T) {
	var calls atomic.Int64
	orig := readSystemMemory
	readSystemMemory = func() (uint64, uint64) {
		calls.Add(1)
		return orig()
	}
	defer func() { readSystemMemory = orig }()

	clk := common.NewMockClock(time.Unix(1_700_000_000, 0))
	d := NewDispatcher(MaxBatchCalls, MaxBatchResponseBytes)
	registerStatsAPI(d, &Backend{Clock: clk})

	// Build a 1,000-call stats.osInfo JSON-RPC batch.
	var batch []map[string]any
	for i := 0; i < MaxBatchCalls; i++ {
		batch = append(batch, map[string]any{
			"jsonrpc": "2.0",
			"id":      i + 1,
			"method":  "stats.osInfo",
			"params":  []any{},
		})
	}
	rawBatch, err := json.Marshal(batch)
	if err != nil {
		t.Fatalf("marshal 1000-call batch: %v", err)
	}

	respBytes, hasResp := d.HandlePayload(context.Background(), rawBatch)
	if !hasResp || len(respBytes) == 0 {
		t.Fatalf("expected non-empty batch response")
	}
	if got := calls.Load(); got != 1 {
		t.Fatalf("1,000-call stats.osInfo batch triggered %d system memory calls, want 1", got)
	}

	// Within 1s TTL (e.g. +999ms), still serves cached value with 0 extra calls.
	clk.Advance(999 * time.Millisecond)
	_, _ = d.HandlePayload(context.Background(), []byte(`{"jsonrpc":"2.0","id":1,"method":"stats.osInfo","params":[]}`))
	if got := calls.Load(); got != 1 {
		t.Fatalf("stats.osInfo at +999ms triggered %d system memory calls, want 1", got)
	}

	// Past 1s TTL (+2ms -> 1.001s), refreshes cache cleanly.
	clk.Advance(2 * time.Millisecond)
	_, _ = d.HandlePayload(context.Background(), []byte(`{"jsonrpc":"2.0","id":2,"method":"stats.osInfo","params":[]}`))
	if got := calls.Load(); got != 2 {
		t.Fatalf("stats.osInfo past 1s TTL triggered %d system memory calls, want 2", got)
	}
}

func TestParseLinuxOSReleaseAndProcMeminfo(t *testing.T) {
	p, fam, ver := parseOSRelease("NAME=\"Ubuntu\"\nID=ubuntu\nID_LIKE=\"debian\"\nVERSION_ID=\"24.04\"\n")
	if p != "ubuntu" || fam != "debian" || ver != "24.04" {
		t.Fatalf("parseOSRelease(ubuntu) = (%q, %q, %q), want (ubuntu, debian, 24.04)", p, fam, ver)
	}
	p, fam, ver = parseOSRelease("ID=debian\nVERSION_ID=\"12\"\n")
	if p != "debian" || fam != "debian" || ver != "12" {
		t.Fatalf("parseOSRelease(debian) = (%q, %q, %q), want (debian, debian, 12)", p, fam, ver)
	}

	tot, free := parseProcMeminfo("MemTotal:       16384000 kB\nMemFree:         2000000 kB\nMemAvailable:    8192000 kB\n")
	if tot != 16384000*1024 || free != 8192000*1024 {
		t.Fatalf("parseProcMeminfo(available) = (%d, %d)", tot, free)
	}
	tot, free = parseProcMeminfo("MemTotal:       8000000 kB\nMemFree:        1234567 kB\n")
	if tot != 8000000*1024 || free != 1234567*1024 {
		t.Fatalf("parseProcMeminfo(fallback MemFree) = (%d, %d)", tot, free)
	}

	// P7-33: macOS vm_stat parser computes (free + inactive + speculative) * pageSize.
	sampleVMStat := `Mach Virtual Memory Statistics: (page size of 16384 bytes)
Pages free:                                   250000.
Pages active:                                 800000.
Pages inactive:                               750000.
Pages speculative:                            100000.
Pages wired down:                             300000.
`
	avail, ok := parseDarwinVMStat(sampleVMStat, 4096)
	wantAvail := uint64(250000+750000+100000) * 16384
	if !ok || avail != wantAvail {
		t.Fatalf("parseDarwinVMStat = (%d, %v), want (%d, true)", avail, ok, wantAvail)
	}
	if _, ok := parseDarwinVMStat("garbage output", 0); ok {
		t.Fatalf("parseDarwinVMStat(garbage) should return ok=false")
	}
}

func TestWSPipelinedOverloadPreservesExactIDs(t *testing.T) {
	// Shorten backpressure wait so this overload test executes quickly.
	origTimeout := wsCallBackpressureTimeout
	wsCallBackpressureTimeout = 40 * time.Millisecond
	defer func() { wsCallBackpressureTimeout = origTimeout }()

	releaseGate := make(chan struct{})
	var inHandler atomic.Int64
	allBlocked := make(chan struct{})
	var onceBlocked sync.Once

	disp := NewDispatcher(MaxBatchCalls, MaxBatchResponseBytes)
	disp.RegisterModule("test")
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
	subs := NewSubscriptionManager(DefaultMaxSubsPerConn, DefaultMaxSubsGlobal)
	wsSrv := NewWSServer(cfg, disp, subs)
	if err := wsSrv.Start(context.Background()); err != nil {
		t.Fatalf("WSServer.Start: %v", err)
	}
	defer func() { _ = wsSrv.Stop() }()

	// Perform RFC 6455 upgrade handshake.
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

	// Fill all 64 worker slots with blocking calls (ids 1..64).
	for i := 1; i <= MaxWSCallsPerConn; i++ {
		req := fmt.Sprintf(`{"jsonrpc":"2.0","id":%d,"method":"test.hold"}`, i)
		if err := writeWSFrame(conn, wsOpText, []byte(req), true); err != nil {
			t.Fatalf("write hold %d: %v", i, err)
		}
	}
	select {
	case <-allBlocked:
	case <-time.After(2 * time.Second):
		t.Fatalf("timed out waiting for all %d WS worker slots to saturate (got %d)", MaxWSCallsPerConn, inHandler.Load())
	}

	// Send overloaded calls while all 64 slots remain held:
	// - single numeric id
	// - single string id
	// - single boolean id
	// - notification (must produce NO error response!)
	// - batch with numeric + string + notification
	overloadReqs := []string{
		`{"jsonrpc":"2.0","id":9001,"method":"test.hold"}`,
		`{"jsonrpc":"2.0","id":"req-str-9002","method":"test.hold"}`,
		`{"jsonrpc":"2.0","id":true,"method":"test.hold"}`,
		`{"jsonrpc":"2.0","method":"test.hold"}`,
		`[{"jsonrpc":"2.0","id":9003,"method":"test.hold"},{"jsonrpc":"2.0","method":"test.hold"},{"jsonrpc":"2.0","id":"batch-9004","method":"test.hold"}]`,
	}
	for _, r := range overloadReqs {
		if err := writeWSFrame(conn, wsOpText, []byte(r), true); err != nil {
			t.Fatalf("write overload req: %v", err)
		}
	}

	readFrame := func() []byte {
		t.Helper()
		_ = conn.SetReadDeadline(time.Now().Add(2 * time.Second))
		_, data, err := readWSMessageMode(br, MaxWSFrameSize, false, nil, nil, nil)
		if err != nil {
			t.Fatalf("readServerFrame: %v", err)
		}
		return data
	}

	// Expect 4 overload frames (notification produces 0 responses!).
	f1 := readFrame()
	if !strings.Contains(string(f1), `"id":9001`) || !strings.Contains(string(f1), fmt.Sprintf(`"code":%d`, ErrCodeLimitExceeded)) {
		t.Fatalf("numeric overload frame = %s, want id=9001 code=-32005", f1)
	}
	f2 := readFrame()
	if !strings.Contains(string(f2), `"id":"req-str-9002"`) || !strings.Contains(string(f2), fmt.Sprintf(`"code":%d`, ErrCodeLimitExceeded)) {
		t.Fatalf("string overload frame = %s, want id=\"req-str-9002\" code=-32005", f2)
	}
	f3 := readFrame()
	if !strings.Contains(string(f3), `"id":true`) || !strings.Contains(string(f3), fmt.Sprintf(`"code":%d`, ErrCodeLimitExceeded)) {
		t.Fatalf("bool overload frame = %s, want id=true code=-32005", f3)
	}
	f4 := readFrame()
	var batchErrs []RPCResponse
	if err := json.Unmarshal(f4, &batchErrs); err != nil || len(batchErrs) != 2 {
		t.Fatalf("batch overload frame = %s (err=%v), want 2-element array skipping notification", f4, err)
	}
	if string(batchErrs[0].ID) != "9003" || batchErrs[0].Error == nil || batchErrs[0].Error.Code != ErrCodeLimitExceeded {
		t.Fatalf("batch overload[0] = %+v", batchErrs[0])
	}
	if string(batchErrs[1].ID) != `"batch-9004"` || batchErrs[1].Error == nil || batchErrs[1].Error.Code != ErrCodeLimitExceeded {
		t.Fatalf("batch overload[1] = %+v", batchErrs[1])
	}

	// Unblock all 64 held calls and verify EVERY SINGLE ONE completes without drops!
	close(releaseGate)
	seen := make(map[int]bool, MaxWSCallsPerConn)
	for i := 0; i < MaxWSCallsPerConn; i++ {
		raw := readFrame()
		var r struct {
			ID     int    `json:"id"`
			Result string `json:"result"`
		}
		if err := json.Unmarshal(raw, &r); err != nil || r.Result != "released" {
			t.Fatalf("held response %d = %s (err=%v)", i, raw, err)
		}
		seen[r.ID] = true
	}
	if len(seen) != MaxWSCallsPerConn {
		t.Fatalf("received %d distinct responses, want %d", len(seen), MaxWSCallsPerConn)
	}
}

// TestWSCallSlotAdmissionNeverLeaksSlots covers acquireCallSlot and
// dispatchCall directly (LUP-205): an admitted call holds exactly one
// per-connection and one global slot, a refused call holds neither, both
// stages share one backpressure window, and the global slot is returned even
// when the handler panics.
func TestWSCallSlotAdmissionNeverLeaksSlots(t *testing.T) {
	origTimeout := wsCallBackpressureTimeout
	defer func() { wsCallBackpressureTimeout = origTimeout }()
	wsCallBackpressureTimeout = 30 * time.Millisecond

	newConn := func(perConn, global int) *wsConn {
		return &wsConn{
			callSem:  make(chan struct{}, perConn),
			closedCh: make(chan struct{}),
			server:   &WSServer{callGate: make(chan struct{}, global)},
		}
	}
	held := func(c *wsConn) (int, int) { return len(c.callSem), len(c.server.callGate) }
	ctx := context.Background()

	// Admitted, then refused by the full global gate: only the first call's slots stay held.
	c := newConn(2, 1)
	if admitted, alive := c.acquireCallSlot(ctx); !admitted || !alive {
		t.Fatalf("first acquire = (%v, %v), want (true, true)", admitted, alive)
	}
	if conn, global := held(c); conn != 1 || global != 1 {
		t.Fatalf("after admit held = (%d, %d), want (1, 1)", conn, global)
	}
	if admitted, alive := c.acquireCallSlot(ctx); admitted || !alive {
		t.Fatalf("acquire with full global gate = (%v, %v), want (false, true)", admitted, alive)
	}
	if conn, global := held(c); conn != 1 || global != 1 {
		t.Fatalf("global-gate timeout leaked slots: held = (%d, %d), want (1, 1)", conn, global)
	}
	c.releaseGlobalCallSlot()
	c.releaseConnCallSlot()
	if conn, global := held(c); conn != 0 || global != 0 {
		t.Fatalf("after release held = (%d, %d), want (0, 0)", conn, global)
	}

	// Refused by the full per-connection quota: the global gate is never touched.
	c = newConn(1, 4)
	c.callSem <- struct{}{}
	if admitted, alive := c.acquireCallSlot(ctx); admitted || !alive {
		t.Fatalf("acquire with full per-conn quota = (%v, %v), want (false, true)", admitted, alive)
	}
	if conn, global := held(c); conn != 1 || global != 0 {
		t.Fatalf("per-conn timeout held = (%d, %d), want (1, 0)", conn, global)
	}

	// Connection closed, or its context cancelled, while waiting for the
	// global slot: not alive, and the per-connection slot is returned.
	wsCallBackpressureTimeout = time.Minute
	c = newConn(2, 1)
	c.server.callGate <- struct{}{}
	close(c.closedCh)
	if admitted, alive := c.acquireCallSlot(ctx); admitted || alive {
		t.Fatalf("acquire on closed conn = (%v, %v), want (false, false)", admitted, alive)
	}
	if conn, _ := held(c); conn != 0 {
		t.Fatalf("closed-conn refusal leaked %d per-conn slots", conn)
	}
	c = newConn(2, 1)
	c.server.callGate <- struct{}{}
	cancelled, cancel := context.WithCancel(ctx)
	cancel()
	if admitted, alive := c.acquireCallSlot(cancelled); admitted || alive {
		t.Fatalf("acquire with cancelled ctx = (%v, %v), want (false, false)", admitted, alive)
	}
	if conn, _ := held(c); conn != 0 {
		t.Fatalf("cancelled-ctx refusal leaked %d per-conn slots", conn)
	}

	// Both stages share one window: waiting 300 ms for the per-conn slot
	// leaves only ~100 ms of a 400 ms budget for the global slot.
	wsCallBackpressureTimeout = 400 * time.Millisecond
	c = newConn(1, 1)
	c.callSem <- struct{}{}
	c.server.callGate <- struct{}{}
	freed := make(chan struct{})
	go func() {
		defer close(freed)
		time.Sleep(300 * time.Millisecond)
		<-c.callSem
	}()
	start := time.Now()
	admitted, alive := c.acquireCallSlot(ctx)
	elapsed := time.Since(start)
	<-freed
	if admitted || !alive {
		t.Fatalf("acquire with shared budget = (%v, %v), want (false, true)", admitted, alive)
	}
	if elapsed >= 650*time.Millisecond {
		t.Fatalf("acquire took %v; per-conn and global waits must share one 400ms budget", elapsed)
	}
	if conn, global := held(c); conn != 0 || global != 1 {
		t.Fatalf("shared-budget timeout held = (%d, %d), want (0, 1)", conn, global)
	}

	// A panicking handler still returns both slots via the deferred releases.
	wsCallBackpressureTimeout = 30 * time.Millisecond
	disp := NewDispatcher(MaxBatchCalls, MaxBatchResponseBytes)
	disp.RegisterMethod("test.panic", func(context.Context, json.RawMessage) (any, error) {
		panic("handler panic")
	})
	c = newConn(1, 1)
	c.dispatcher = disp
	if admitted, alive := c.acquireCallSlot(ctx); !admitted || !alive {
		t.Fatalf("acquire before panic = (%v, %v), want (true, true)", admitted, alive)
	}
	func() {
		defer func() {
			if r := recover(); r == nil {
				t.Fatalf("expected handler panic to propagate")
			}
		}()
		defer c.releaseConnCallSlot()
		c.dispatchCall(ctx, []byte(`{"jsonrpc":"2.0","id":1,"method":"test.panic"}`))
	}()
	if conn, global := held(c); conn != 0 || global != 0 {
		t.Fatalf("panicking handler leaked slots: held = (%d, %d), want (0, 0)", conn, global)
	}

	// A conn without a server (unit-test construction) only uses its own quota.
	bare := &wsConn{callSem: make(chan struct{}, 1), closedCh: make(chan struct{})}
	if admitted, alive := bare.acquireCallSlot(ctx); !admitted || !alive {
		t.Fatalf("serverless acquire = (%v, %v), want (true, true)", admitted, alive)
	}
	bare.releaseGlobalCallSlot()
	bare.releaseConnCallSlot()
	if len(bare.callSem) != 0 {
		t.Fatalf("serverless release left %d per-conn slots held", len(bare.callSem))
	}
}
