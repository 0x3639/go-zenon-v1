package rpc

import (
	"time"

	"github.com/0x3639/go-zenon-v1/internal/types"
)

// SetDetailedMomentumScanHook installs a test-only callback invoked once per
// uncached momentum scan in ledger.getDetailedMomentumsByHeight and returns a
// restore function (P7-49).
func SetDetailedMomentumScanHook(fn func(height uint64, hash types.Hash)) func() {
	var prev *func(height uint64, hash types.Hash)
	if fn != nil {
		f := fn
		prev = detailedMomentumScanHook.Swap(&f)
	} else {
		prev = detailedMomentumScanHook.Swap(nil)
	}
	return func() {
		detailedMomentumScanHook.Store(prev)
	}
}

// WSOutboundQueueCap exposes the per-connection RPC response queue depth.
const WSOutboundQueueCap = wsOutboundQueueCap

// SetWSCallBackpressureTimeout overrides how long a WS call waits for
// admission and returns a restore function. Register the restore with
// t.Cleanup before starting a server so it runs after the server stops.
// Callers must not use t.Parallel.
func SetWSCallBackpressureTimeout(d time.Duration) func() {
	prev := wsCallBackpressureTimeout
	wsCallBackpressureTimeout = d
	return func() { wsCallBackpressureTimeout = prev }
}

// SetWSWriteTimeout overrides the per-frame WS write deadline and returns a
// restore function. Register the restore before starting a server so it runs
// after the server stops. Callers must not use t.Parallel.
func SetWSWriteTimeout(d time.Duration) func() {
	prev := wsWriteTimeout
	wsWriteTimeout = d
	return func() { wsWriteTimeout = prev }
}

// WSGlobalCallsInFlight reports how many server-wide WS call slots are held.
func WSGlobalCallsInFlight(s *WSServer) int { return len(s.callGate) }

// WSGlobalCallCap reports the effective MaxConcurrentWSRequests of s.
func WSGlobalCallCap(s *WSServer) int { return cap(s.callGate) }
