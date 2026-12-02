package election

import (
	"sync"
	"testing"
)

// TestPhase3_P307_ShardedLruCacheBoundsAndConcurrency verifies P3-07:
//   - Capacities >= 16 partition into 16 independent shards while preserving exact Cap().
//   - Small capacities (< 16) use 1 shard preserving exact global LRU eviction.
//   - Concurrent multi-goroutine Get/Put/Peek/Delete/Len/Clear stays race-free.
func TestPhase3_P307_ShardedLruCacheBoundsAndConcurrency(t *testing.T) {
	sharded := NewLruCache[uint64, uint64](DefaultLRUCap)
	if sharded.ShardCount() != 16 {
		t.Fatalf("DefaultLRUCap ShardCount = %d, want 16", sharded.ShardCount())
	}
	if sharded.Cap() != DefaultLRUCap {
		t.Fatalf("DefaultLRUCap Cap = %d, want %d", sharded.Cap(), DefaultLRUCap)
	}

	small := NewLruCache[uint64, uint64](4)
	if small.ShardCount() != 1 || small.Cap() != 4 {
		t.Fatalf("small cache = (shards=%d, cap=%d), want (1, 4)", small.ShardCount(), small.Cap())
	}
	for i := uint64(1); i <= 4; i++ {
		small.Put(i, i*10)
	}
	// Touch key 1 so key 2 is global LRU; inserting key 5 MUST evict key 2.
	if v, ok := small.Get(1); !ok || v != 10 {
		t.Fatalf("small.Get(1) = (%d, %v), want (10, true)", v, ok)
	}
	small.Put(5, 50)
	if _, ok := small.Peek(2); ok {
		t.Fatal("small 1-shard cache failed to evict global LRU key 2")
	}
	if small.Len() != 4 {
		t.Fatalf("small.Len() = %d, want 4", small.Len())
	}

	// Concurrent 16-goroutine -race stress test on sharded cache.
	var wg sync.WaitGroup
	for g := 0; g < 16; g++ {
		wg.Add(1)
		go func(id uint64) {
			defer wg.Done()
			for i := uint64(0); i < 1000; i++ {
				k := (id*1009 + i) % 4096
				sharded.Put(k, k^0x55aa)
				_, _ = sharded.Get(k)
				_, _ = sharded.Peek(k + 1)
				if i%17 == 0 {
					sharded.Delete(k)
				}
				if i%250 == 0 {
					_ = sharded.Len()
				}
			}
		}(uint64(g))
	}
	wg.Wait()

	if sharded.Len() > DefaultLRUCap {
		t.Fatalf("sharded.Len() = %d exceeded Cap %d", sharded.Len(), DefaultLRUCap)
	}
	sharded.Clear()
	if sharded.Len() != 0 {
		t.Fatalf("sharded.Len() after Clear = %d, want 0", sharded.Len())
	}
}
