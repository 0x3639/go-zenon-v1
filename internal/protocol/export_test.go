package protocol

import "github.com/0x3639/go-zenon-v1/internal/nom"

// Test-only accessors for the external protocol_test package.

// SetTestHookBeforeInsertLock installs fn to run after ApplyBatch's pre-L1
// cooldown scan and Stage-2/3 work, immediately before L1 AcquireInsert(), so
// tests can interleave concurrent importers deterministically. Install it
// before any concurrent ApplyBatch call.
func (rm *ReorgManager) SetTestHookBeforeInsertLock(fn func()) {
	rm.testHookBeforeInsertLock = fn
}

// InFlightImportCount reports how many momentums the active sync session has
// handed to its importer and not yet drained.
func (d *Downloader) InFlightImportCount() int {
	d.mu.Lock()
	defer d.mu.Unlock()
	return len(d.inFlightImportSet)
}

// SetBeforeReorgPruneHook installs fn on rm to run under L1 immediately before
// the post-reorg AccountPool prune pass, so tests can stage pool state that
// only that pass can observe. Not safe to call while rm is in use.
func SetBeforeReorgPruneHook(rm *ReorgManager, fn func()) {
	rm.beforeReorgPrune = fn
}

// SetBlockBytesForTest makes d charge f(dm) block cache bytes for each block,
// so tests can stand valid but small momentums in for large ones.
func SetBlockBytesForTest(d *Downloader, f func(*nom.DetailedMomentum) int64) {
	d.mu.Lock()
	defer d.mu.Unlock()
	d.blockBytes = f
}

// BlockCacheBytesForTest returns the bytes d's block cache holds.
func BlockCacheBytesForTest(d *Downloader) int64 {
	d.mu.Lock()
	defer d.mu.Unlock()
	return d.blockCacheBytes
}

// CachedBlockCount reports how many downloaded momentums the active sync
// session holds in its block cache.
func (d *Downloader) CachedBlockCount() int {
	d.mu.Lock()
	defer d.mu.Unlock()
	return len(d.blockCache)
}

// CacheAccountingErr reports a mismatch between the block cache byte total and
// the bytes charged for the momentums it holds, or nil when they agree.
func (d *Downloader) CacheAccountingErr() error {
	d.mu.Lock()
	defer d.mu.Unlock()
	return lup189CacheAccountingErrLocked(d)
}
