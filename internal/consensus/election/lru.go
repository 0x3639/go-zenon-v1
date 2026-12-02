package election

import (
	"hash/maphash"
	"sync"
)

// DefaultLRUCap is the canonical bounded entry count for each consensus LRU
// cache (elections, periodPoints, epochPoints) per OWNERSHIP.tsv line 17.
const (
	DefaultLRUCap = 2016
	lruShardCount = 16
)

type lruNode[K comparable, V any] struct {
	key  K
	val  V
	prev *lruNode[K, V]
	next *lruNode[K, V]
}

type lruShard[K comparable, V any] struct {
	mu    sync.Mutex
	cap   int
	items map[K]*lruNode[K, V]
	head  *lruNode[K, V] // most recently used
	tail  *lruNode[K, V] // least recently used
}

// LruCache is an unboxed, thread-safe sharded generic LRU cache backed by
// intrusive doubly-linked lists and typed maps (zero interface{} boxing,
// P3-07, OWNERSHIP.tsv line 17).
//
// Capacities >= 16 are partitioned across 16 independent shards via
// stdlib hash/maphash.Comparable to eliminate global mutex contention under
// concurrent consensus/RPC traffic. Small capacities (< 16) use a single shard
// to preserve exact global LRU eviction ordering.
type LruCache[K comparable, V any] struct {
	cap    int
	seed   maphash.Seed
	mask   uint64
	shards []lruShard[K, V]
}

// NewLruCache creates an unboxed sharded LruCache with the given capacity.
// Non-positive capacities default to DefaultLRUCap (2016).
func NewLruCache[K comparable, V any](capacity int) *LruCache[K, V] {
	if capacity <= 0 {
		capacity = DefaultLRUCap
	}
	numShards := 1
	if capacity >= lruShardCount {
		numShards = lruShardCount
	}
	shards := make([]lruShard[K, V], numShards)
	baseCap := capacity / numShards
	rem := capacity % numShards
	for i := range shards {
		sc := baseCap
		if i < rem {
			sc++
		}
		shards[i] = lruShard[K, V]{
			cap:   sc,
			items: make(map[K]*lruNode[K, V], sc),
		}
	}
	return &LruCache[K, V]{
		cap:    capacity,
		seed:   maphash.MakeSeed(),
		mask:   uint64(numShards - 1),
		shards: shards,
	}
}

func (c *LruCache[K, V]) shardFor(key K) *lruShard[K, V] {
	if c.mask == 0 {
		return &c.shards[0]
	}
	h := maphash.Comparable(c.seed, key)
	return &c.shards[h&c.mask]
}

// ShardCount returns the number of independent lock shards backing c.
func (c *LruCache[K, V]) ShardCount() int {
	return len(c.shards)
}

// Cap returns the maximum number of entries retained by c.
func (c *LruCache[K, V]) Cap() int {
	return c.cap
}

// Len returns the current number of entries stored across all shards of c.
func (c *LruCache[K, V]) Len() int {
	total := 0
	for i := range c.shards {
		s := &c.shards[i]
		s.mu.Lock()
		total += len(s.items)
		s.mu.Unlock()
	}
	return total
}

// Get retrieves key from c and promotes it to most-recently-used on hit.
func (c *LruCache[K, V]) Get(key K) (V, bool) {
	s := c.shardFor(key)
	s.mu.Lock()
	defer s.mu.Unlock()

	node, ok := s.items[key]
	if !ok {
		var zero V
		return zero, false
	}
	s.moveToFrontLocked(node)
	return node.val, true
}

// Peek retrieves key from c without modifying its recency position.
func (c *LruCache[K, V]) Peek(key K) (V, bool) {
	s := c.shardFor(key)
	s.mu.Lock()
	defer s.mu.Unlock()

	node, ok := s.items[key]
	if !ok {
		var zero V
		return zero, false
	}
	return node.val, true
}

// Put inserts or updates key with value, promoting it to most-recently-used
// and evicting the least-recently-used entry in its shard if capacity would be exceeded.
func (c *LruCache[K, V]) Put(key K, value V) {
	s := c.shardFor(key)
	s.mu.Lock()
	defer s.mu.Unlock()

	if node, ok := s.items[key]; ok {
		node.val = value
		s.moveToFrontLocked(node)
		return
	}

	if len(s.items) >= s.cap && s.tail != nil {
		// Reuse the evicted tail node to keep steady-state Put allocation-free.
		evicted := s.tail
		delete(s.items, evicted.key)
		s.removeLocked(evicted)
		evicted.key = key
		evicted.val = value
		s.pushFrontLocked(evicted)
		s.items[key] = evicted
		return
	}

	node := &lruNode[K, V]{key: key, val: value}
	s.pushFrontLocked(node)
	s.items[key] = node
}

// Delete removes key from c if present and reports whether an entry was deleted.
func (c *LruCache[K, V]) Delete(key K) bool {
	s := c.shardFor(key)
	s.mu.Lock()
	defer s.mu.Unlock()

	node, ok := s.items[key]
	if !ok {
		return false
	}
	delete(s.items, key)
	s.removeLocked(node)
	var zeroK K
	var zeroV V
	node.key = zeroK
	node.val = zeroV
	return true
}

// Clear removes all entries from c and releases all node references for GC.
func (c *LruCache[K, V]) Clear() {
	var zeroK K
	var zeroV V
	for i := range c.shards {
		s := &c.shards[i]
		s.mu.Lock()
		for n := s.head; n != nil; {
			next := n.next
			n.key = zeroK
			n.val = zeroV
			n.prev = nil
			n.next = nil
			n = next
		}
		clear(s.items)
		s.head = nil
		s.tail = nil
		s.mu.Unlock()
	}
}

func (s *lruShard[K, V]) pushFrontLocked(node *lruNode[K, V]) {
	node.prev = nil
	node.next = s.head
	if s.head != nil {
		s.head.prev = node
	} else {
		s.tail = node
	}
	s.head = node
}

func (s *lruShard[K, V]) removeLocked(node *lruNode[K, V]) {
	if node.prev != nil {
		node.prev.next = node.next
	} else {
		s.head = node.next
	}
	if node.next != nil {
		node.next.prev = node.prev
	} else {
		s.tail = node.prev
	}
	node.prev = nil
	node.next = nil
}

func (s *lruShard[K, V]) moveToFrontLocked(node *lruNode[K, V]) {
	if s.head == node {
		return
	}
	s.removeLocked(node)
	s.pushFrontLocked(node)
}
