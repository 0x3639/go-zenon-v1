package election

import "sync"

// DefaultLRUCap is the canonical bounded entry count for each consensus LRU
// cache (elections, periodPoints, epochPoints) per OWNERSHIP.tsv line 17.
const DefaultLRUCap = 2016

type lruNode[K comparable, V any] struct {
	key  K
	val  V
	prev *lruNode[K, V]
	next *lruNode[K, V]
}

// LruCache is an unboxed, thread-safe generic LRU cache backed by an intrusive
// doubly-linked list and a typed map (zero interface{} boxing).
type LruCache[K comparable, V any] struct {
	mu    sync.Mutex
	cap   int
	items map[K]*lruNode[K, V]
	head  *lruNode[K, V] // most recently used
	tail  *lruNode[K, V] // least recently used
}

// NewLruCache creates an unboxed LruCache with the given capacity.
// Non-positive capacities default to DefaultLRUCap (2016).
func NewLruCache[K comparable, V any](capacity int) *LruCache[K, V] {
	if capacity <= 0 {
		capacity = DefaultLRUCap
	}
	return &LruCache[K, V]{
		cap:   capacity,
		items: make(map[K]*lruNode[K, V], capacity),
	}
}

// Cap returns the maximum number of entries retained by c.
func (c *LruCache[K, V]) Cap() int {
	return c.cap
}

// Len returns the current number of entries stored in c.
func (c *LruCache[K, V]) Len() int {
	c.mu.Lock()
	defer c.mu.Unlock()
	return len(c.items)
}

// Get retrieves key from c and promotes it to most-recently-used on hit.
func (c *LruCache[K, V]) Get(key K) (V, bool) {
	c.mu.Lock()
	defer c.mu.Unlock()

	node, ok := c.items[key]
	if !ok {
		var zero V
		return zero, false
	}
	c.moveToFrontLocked(node)
	return node.val, true
}

// Peek retrieves key from c without modifying its recency position.
func (c *LruCache[K, V]) Peek(key K) (V, bool) {
	c.mu.Lock()
	defer c.mu.Unlock()

	node, ok := c.items[key]
	if !ok {
		var zero V
		return zero, false
	}
	return node.val, true
}

// Put inserts or updates key with value, promoting it to most-recently-used
// and evicting the least-recently-used entry if capacity would be exceeded.
func (c *LruCache[K, V]) Put(key K, value V) {
	c.mu.Lock()
	defer c.mu.Unlock()

	if node, ok := c.items[key]; ok {
		node.val = value
		c.moveToFrontLocked(node)
		return
	}

	if len(c.items) >= c.cap && c.tail != nil {
		// Reuse the evicted tail node to keep steady-state Put allocation-free.
		evicted := c.tail
		delete(c.items, evicted.key)
		c.removeLocked(evicted)
		evicted.key = key
		evicted.val = value
		c.pushFrontLocked(evicted)
		c.items[key] = evicted
		return
	}

	node := &lruNode[K, V]{key: key, val: value}
	c.pushFrontLocked(node)
	c.items[key] = node
}

// Delete removes key from c if present and reports whether an entry was deleted.
func (c *LruCache[K, V]) Delete(key K) bool {
	c.mu.Lock()
	defer c.mu.Unlock()

	node, ok := c.items[key]
	if !ok {
		return false
	}
	delete(c.items, key)
	c.removeLocked(node)
	var zeroK K
	var zeroV V
	node.key = zeroK
	node.val = zeroV
	return true
}

// Clear removes all entries from c and releases all node references for GC.
func (c *LruCache[K, V]) Clear() {
	c.mu.Lock()
	defer c.mu.Unlock()

	var zeroK K
	var zeroV V
	for n := c.head; n != nil; {
		next := n.next
		n.key = zeroK
		n.val = zeroV
		n.prev = nil
		n.next = nil
		n = next
	}
	clear(c.items)
	c.head = nil
	c.tail = nil
}

func (c *LruCache[K, V]) pushFrontLocked(node *lruNode[K, V]) {
	node.prev = nil
	node.next = c.head
	if c.head != nil {
		c.head.prev = node
	} else {
		c.tail = node
	}
	c.head = node
}

func (c *LruCache[K, V]) removeLocked(node *lruNode[K, V]) {
	if node.prev != nil {
		node.prev.next = node.next
	} else {
		c.head = node.next
	}
	if node.next != nil {
		node.next.prev = node.prev
	} else {
		c.tail = node.prev
	}
	node.prev = nil
	node.next = nil
}

func (c *LruCache[K, V]) moveToFrontLocked(node *lruNode[K, V]) {
	if c.head == node {
		return
	}
	c.removeLocked(node)
	c.pushFrontLocked(node)
}
