package rpc

import "github.com/0x3639/go-zenon-v1/internal/types"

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

// SetBridgeListDecodeHook installs a test-only callback invoked once per wrap
// or unwrap request ABI decode performed by the embedded.bridge list scans
// (LUP-194), with the entry's storage prefix and id, and returns a restore
// function.
func SetBridgeListDecodeHook(fn func(prefix byte, id types.Hash)) func() {
	var prev *func(prefix byte, id types.Hash)
	if fn != nil {
		f := fn
		prev = bridgeListDecodeHook.Swap(&f)
	} else {
		prev = bridgeListDecodeHook.Swap(nil)
	}
	return func() {
		bridgeListDecodeHook.Store(prev)
	}
}
