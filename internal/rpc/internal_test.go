package rpc

import (
	"bytes"
	"context"
	"encoding/binary"
	"encoding/json"
	"errors"
	"io"
	"runtime"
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
	orig := readMemStats
	readMemStats = func(ms *runtime.MemStats) {
		calls.Add(1)
		orig(ms)
	}
	defer func() { readMemStats = orig }()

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
		t.Fatalf("1,000-call stats.osInfo batch triggered %d ReadMemStats STW calls, want 1", got)
	}

	// Within 1s TTL (e.g. +999ms), still serves cached value with 0 extra STW calls.
	clk.Advance(999 * time.Millisecond)
	_, _ = d.HandlePayload(context.Background(), []byte(`{"jsonrpc":"2.0","id":1,"method":"stats.osInfo","params":[]}`))
	if got := calls.Load(); got != 1 {
		t.Fatalf("stats.osInfo at +999ms triggered %d ReadMemStats calls, want 1", got)
	}

	// Past 1s TTL (+2ms -> 1.001s), refreshes cache cleanly.
	clk.Advance(2 * time.Millisecond)
	_, _ = d.HandlePayload(context.Background(), []byte(`{"jsonrpc":"2.0","id":2,"method":"stats.osInfo","params":[]}`))
	if got := calls.Load(); got != 2 {
		t.Fatalf("stats.osInfo past 1s TTL triggered %d ReadMemStats calls, want 2", got)
	}
}
