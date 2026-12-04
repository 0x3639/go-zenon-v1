package rpc

import (
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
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

// SetVmContextWrapper makes b wrap every contract VmContext that its handlers
// build through contractVmContext (LUP-191). It only changes b, so each test
// can count the storage reads of its own Backend. Set it before passing b to
// NewServer, which copies the Backend.
func SetVmContextWrapper(b *Backend, wrap func(abi_common.VmContext) abi_common.VmContext) {
	b.vmContextWrap = wrap
}
