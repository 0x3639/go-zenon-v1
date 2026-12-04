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

// SetPillarEpochHistoryLookupHook installs a test-only callback invoked once
// per per-epoch lookup in embedded.pillar.getPillarEpochHistory and returns a
// restore function (LUP-191).
func SetPillarEpochHistoryLookupHook(fn func(name string, epoch uint64)) func() {
	var prev *func(name string, epoch uint64)
	if fn != nil {
		f := fn
		prev = pillarEpochHistoryLookupHook.Swap(&f)
	} else {
		prev = pillarEpochHistoryLookupHook.Swap(nil)
	}
	return func() {
		pillarEpochHistoryLookupHook.Store(prev)
	}
}
