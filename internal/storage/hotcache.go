package storage

import (
	"sync"
	"sync/atomic"
)

const (
	// DefaultHotCacheBytes is the default total memory budget for HotStateCache (128 MiB).
	DefaultHotCacheBytes int64 = 128 << 20
	hotCacheNumShards          = 256
	minShardBytes        int64 = 1024
)

// HotCacheStats reports point-in-time usage and lifetime counters for HotStateCache.
type HotCacheStats struct {
	Entries   int64
	Bytes     int64
	MaxBytes  int64
	Hits      uint64
	Misses    uint64
	Evictions uint64
}

type hotCacheNode struct {
	key  string
	val  []byte
	size int64
	prev *hotCacheNode
	next *hotCacheNode
}

type hotCacheShard struct {
	mu       sync.RWMutex // lock rank L6 (leaf)
	maxBytes int64
	used     int64
	entries  map[string]*hotCacheNode
	head     *hotCacheNode // oldest entry (evicted first)
	tail     *hotCacheNode // newest entry
}

// HotStateCache is a 256-shard write-through cache for hot frontier state
// (account frontiers, balances, ZNN weights, active fusions) with bounded
// memory usage.
//
// Concurrency model (OWNERSHIP.tsv):
//   - Get uses a shard RLock fast path for misses and MRU-tail hits, upgrading
//     to shard Lock only when promoting a non-tail hit to MRU so eviction at
//     s.head is true LRU.
//   - Put / Delete / ApplyPatch are driven by the single writer under L1/L5 and
//     rewind deterministically on VersionedStore.Pop() before publishing the
//     rolled-back FrontierView so stale values are never served after Pop().
type HotStateCache struct {
	shards    [hotCacheNumShards]hotCacheShard
	maxBytes  int64
	hits      atomic.Uint64
	misses    atomic.Uint64
	evictions atomic.Uint64
}

// NewHotStateCache constructs a 256-shard HotStateCache capped at maxBytes.
// When maxBytes <= 0, DefaultHotCacheBytes (128 MiB) is used.
func NewHotStateCache(maxBytes int64) *HotStateCache {
	if maxBytes <= 0 {
		maxBytes = DefaultHotCacheBytes
	}
	shardCap := maxBytes / hotCacheNumShards
	if shardCap < minShardBytes {
		shardCap = minShardBytes
	}
	c := &HotStateCache{
		maxBytes: shardCap * hotCacheNumShards,
	}
	for i := range c.shards {
		c.shards[i].maxBytes = shardCap
		c.shards[i].entries = make(map[string]*hotCacheNode)
	}
	return c
}

// shardIndex computes a fast FNV-1a hash distributing keys evenly across all
// 256 shards even when keys share common prefixes.
func hotCacheShardIndex(key []byte) uint8 {
	const (
		offset64 = 14695981039346656037
		prime64  = 1099511628211
	)
	var h uint64 = offset64
	for _, b := range key {
		h ^= uint64(b)
		h *= prime64
	}
	return uint8((h >> 32) ^ h)
}

func hotCacheEntrySize(keyLen, valLen int) int64 {
	// Include approximate per-node struct & map overhead (64 bytes).
	return int64(keyLen) + int64(valLen) + 64
}

// Get retrieves a copy of key's cached value if present, promoting hits to the
// shard's MRU tail so eviction at s.head follows true LRU ordering.
func (c *HotStateCache) Get(key []byte) ([]byte, bool) {
	if c == nil {
		return nil, false
	}
	s := &c.shards[hotCacheShardIndex(key)]
	s.mu.RLock()
	node, ok := s.entries[string(key)]
	if !ok {
		s.mu.RUnlock()
		c.misses.Add(1)
		return nil, false
	}
	if node == s.tail {
		out := cloneBytes(node.val)
		s.mu.RUnlock()
		c.hits.Add(1)
		return out, true
	}
	s.mu.RUnlock()

	s.mu.Lock()
	node, ok = s.entries[string(key)]
	if !ok {
		s.mu.Unlock()
		c.misses.Add(1)
		return nil, false
	}
	if node != s.tail {
		s.removeNodeLocked(node)
		s.appendTailLocked(node)
	}
	out := cloneBytes(node.val)
	s.mu.Unlock()
	c.hits.Add(1)
	return out, true
}

// Put inserts or replaces key -> value in the cache, evicting oldest entries in
// the shard if needed to remain within the shard memory budget.
func (c *HotStateCache) Put(key, value []byte) {
	if c == nil {
		return
	}
	s := &c.shards[hotCacheShardIndex(key)]
	kStr := string(key)
	valCopy := cloneBytes(value)
	sz := hotCacheEntrySize(len(kStr), len(valCopy))

	s.mu.Lock()
	defer s.mu.Unlock()

	if existing, ok := s.entries[kStr]; ok {
		s.removeNodeLocked(existing)
		delete(s.entries, kStr)
		s.used -= existing.size
	}

	if sz > s.maxBytes {
		// Never retain a stale older value and never exceed shard memory cap.
		return
	}

	for s.used+sz > s.maxBytes && s.head != nil {
		victim := s.head
		s.removeNodeLocked(victim)
		delete(s.entries, victim.key)
		s.used -= victim.size
		c.evictions.Add(1)
	}

	node := &hotCacheNode{
		key:  kStr,
		val:  valCopy,
		size: sz,
	}
	s.appendTailLocked(node)
	s.entries[kStr] = node
	s.used += sz
}

// Delete removes key from the cache so subsequent reads fall through to the
// underlying snapshot (preventing stale values after Delete or Pop).
func (c *HotStateCache) Delete(key []byte) {
	if c == nil {
		return
	}
	s := &c.shards[hotCacheShardIndex(key)]
	s.mu.Lock()
	if node, ok := s.entries[string(key)]; ok {
		s.removeNodeLocked(node)
		delete(s.entries, node.key)
		s.used -= node.size
	}
	s.mu.Unlock()
}

// ApplyPatch updates the cache deterministically with all Put and Delete
// mutations in p.
func (c *HotStateCache) ApplyPatch(p *Patch) {
	if c == nil || p == nil || p.Len() == 0 {
		return
	}
	for _, e := range p.rawEntries() {
		if e.Deleted {
			c.Delete(e.Key)
		} else {
			c.Put(e.Key, e.Value)
		}
	}
}

// Clear removes every entry from all shards.
func (c *HotStateCache) Clear() {
	if c == nil {
		return
	}
	for i := range c.shards {
		s := &c.shards[i]
		s.mu.Lock()
		clear(s.entries)
		s.head = nil
		s.tail = nil
		s.used = 0
		s.mu.Unlock()
	}
}

// Stats returns a consistent snapshot of cache entries, memory usage, and
// lifetime hit/miss/eviction counters.
func (c *HotStateCache) Stats() HotCacheStats {
	if c == nil {
		return HotCacheStats{}
	}
	var entries, used int64
	for i := range c.shards {
		s := &c.shards[i]
		s.mu.RLock()
		entries += int64(len(s.entries))
		used += s.used
		s.mu.RUnlock()
	}
	return HotCacheStats{
		Entries:   entries,
		Bytes:     used,
		MaxBytes:  c.maxBytes,
		Hits:      c.hits.Load(),
		Misses:    c.misses.Load(),
		Evictions: c.evictions.Load(),
	}
}

func (s *hotCacheShard) appendTailLocked(n *hotCacheNode) {
	n.prev = s.tail
	n.next = nil
	if s.tail != nil {
		s.tail.next = n
	} else {
		s.head = n
	}
	s.tail = n
}

func (s *hotCacheShard) removeNodeLocked(n *hotCacheNode) {
	if n.prev != nil {
		n.prev.next = n.next
	} else {
		s.head = n.next
	}
	if n.next != nil {
		n.next.prev = n.prev
	} else {
		s.tail = n.prev
	}
	n.prev = nil
	n.next = nil
}
