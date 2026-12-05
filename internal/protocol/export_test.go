package protocol

import "github.com/0x3639/go-zenon-v1/internal/nom"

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
