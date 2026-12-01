package pebble

import (
	"errors"
	"sync"

	cpebble "github.com/cockroachdb/pebble/v2"
)

// DefaultSharedCacheBytes is the default process-wide shared Pebble block cache size (512 MiB).
const DefaultSharedCacheBytes int64 = 512 << 20

// ErrCacheClosed is returned when attempting to open a DB against an already unreferenced SharedCache.
var ErrCacheClosed = errors.New("pebble: shared cache already unreferenced")

// CacheMetrics summarizes sharded Clock-PRO block cache usage and hit/miss counters.
type CacheMetrics struct {
	Size   int64
	Count  int64
	Hits   int64
	Misses int64
}

// SharedCache wraps a process-wide sharded *pebble.Cache shared across nom, cache, and consensus DBs.
// Callers MUST invoke Unref() only after all DBs referencing the cache have closed (OWNERSHIP.tsv).
type SharedCache struct {
	mu       sync.RWMutex
	raw      *cpebble.Cache
	unreffed bool
}

// NewSharedCache allocates a sharded Clock-PRO block cache with the given byte capacity.
// If sizeBytes <= 0, DefaultSharedCacheBytes (512 MiB) is used.
func NewSharedCache(sizeBytes int64) *SharedCache {
	if sizeBytes <= 0 {
		sizeBytes = DefaultSharedCacheBytes
	}
	return &SharedCache{
		raw: cpebble.NewCache(sizeBytes),
	}
}

// Unref releases the creator's reference to the shared block cache. Idempotent.
func (c *SharedCache) Unref() {
	if c == nil {
		return
	}
	c.mu.Lock()
	if c.unreffed || c.raw == nil {
		c.mu.Unlock()
		return
	}
	raw := c.raw
	c.unreffed = true
	c.raw = nil
	c.mu.Unlock()
	raw.Unref()
}

// Metrics returns current block cache statistics (zeros if already unreferenced).
func (c *SharedCache) Metrics() CacheMetrics {
	if c == nil {
		return CacheMetrics{}
	}
	c.mu.RLock()
	defer c.mu.RUnlock()
	if c.unreffed || c.raw == nil {
		return CacheMetrics{}
	}
	m := c.raw.Metrics()
	return CacheMetrics{
		Size:   m.Size,
		Count:  m.Count,
		Hits:   m.Hits,
		Misses: m.Misses,
	}
}

// MaxSize returns the configured capacity in bytes (0 if already unreferenced).
func (c *SharedCache) MaxSize() int64 {
	if c == nil {
		return 0
	}
	c.mu.RLock()
	defer c.mu.RUnlock()
	if c.unreffed || c.raw == nil {
		return 0
	}
	return c.raw.MaxSize()
}

// borrowRef takes a temporary ref on the underlying Pebble cache so Open cannot race with Unref.
func (c *SharedCache) borrowRef() (*cpebble.Cache, error) {
	c.mu.RLock()
	defer c.mu.RUnlock()
	if c.unreffed || c.raw == nil {
		return nil, ErrCacheClosed
	}
	c.raw.Ref()
	return c.raw, nil
}
