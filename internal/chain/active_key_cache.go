package chain

import (
	"crypto/sha3"
	"encoding/binary"
	"sync"
	"sync/atomic"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

const (
	// DefaultActiveKeyCacheBytes is the default 512 MiB RAM budget for ActiveKeyCache
	// on server-class Pillar and full nodes (D-4, F-08; ~120k ML-DSA-44 or ~235k
	// FN-DSA-512 pre-expanded verifier keys).
	DefaultActiveKeyCacheBytes int64 = 512 << 20

	activeKeyCacheNumShards          = 256
	activeKeyCacheCounterMask        = 63
	activeKeyCacheCounterCount       = activeKeyCacheCounterMask + 1
	minActiveKeyShardBytes     int64 = 16 << 10 // >= 16 KiB per shard (~3+ hybrid/ML-DSA keys)
	activeKeyNodeOverhead      int64 = 128      // approximate Go map bucket + doubly-linked node overhead
)

// ActiveKeyCacheKey uniquely and immutably identifies a parsed PQ/classical wire
// public key for an account by content hash (Address, SHA3-256(pubWire)).
// Because PubKeyHash commits to [algID] || rawPub, entries are strictly content-addressed
// and remain valid across key rotations and chain reorganizations without invalidation races.
type ActiveKeyCacheKey struct {
	Address    types.Address
	PubKeyHash [32]byte
}

// ActiveKeyCacheStats reports point-in-time occupancy and lifetime counters for ActiveKeyCache.
type ActiveKeyCacheStats struct {
	Entries   int64
	Bytes     int64
	MaxBytes  int64
	Hits      uint64
	Misses    uint64
	Evictions uint64
}

type activeKeyNode struct {
	key      ActiveKeyCacheKey
	parsed   *crypto.ParsedPQPublicKey // immutable once constructed
	size     int64
	accessed atomic.Bool
	prev     *activeKeyNode
	next     *activeKeyNode
}

type activeKeyShard struct {
	// Lock-free atomic fast slot for repeated same-account bursts within a shard.
	fast atomic.Pointer[activeKeyNode]
	_    [56]byte

	mu       sync.RWMutex // lock rank L6 (leaf); never calls out while held
	maxBytes int64
	used     int64
	entries  map[ActiveKeyCacheKey]*activeKeyNode
	head     *activeKeyNode // clock-sweep hand / oldest entry
	tail     *activeKeyNode // newest entry
	_        [16]byte
}

type activeKeyCounterStripe struct {
	hits      atomic.Uint64
	misses    atomic.Uint64
	evictions atomic.Uint64
	_         [40]byte
}

// ActiveKeyCache is a 256-shard bounded-memory clock-sweep LRU cache holding
// pre-expanded *crypto.ParsedPQPublicKey verifiers (parsed Go 1.27 *mldsa.PublicKey
// matrices/tr, NTT-domain FN-DSA-512 h, and validated non-torsion Ed25519 points)
// for concurrent Stage-2/3 signature verification (D-4, F-08).
//
// Lock rank: L6 (leaf). Get uses lock-free fast-slot or shard RLock only.
type ActiveKeyCache struct {
	shards    [activeKeyCacheNumShards]activeKeyShard
	counters  [activeKeyCacheCounterCount]activeKeyCounterStripe
	stripeSeq atomic.Uint64
	maxBytes  int64
}

// NewActiveKeyCache constructs a 256-shard ActiveKeyCache capped at maxBytes
// (defaulting to DefaultActiveKeyCacheBytes = 512 MiB when maxBytes <= 0).
func NewActiveKeyCache(maxBytes int64) *ActiveKeyCache {
	if maxBytes <= 0 {
		maxBytes = DefaultActiveKeyCacheBytes
	}
	shardCap := maxBytes / activeKeyCacheNumShards
	if shardCap < minActiveKeyShardBytes {
		shardCap = minActiveKeyShardBytes
	}
	c := &ActiveKeyCache{
		maxBytes: shardCap * activeKeyCacheNumShards,
	}
	for i := range c.shards {
		c.shards[i].maxBytes = shardCap
		c.shards[i].entries = make(map[ActiveKeyCacheKey]*activeKeyNode)
	}
	return c
}

func activeKeyShardIndex(k ActiveKeyCacheKey) uint8 {
	// PubKeyHash is already FIPS-202 SHA3-256; mix with Address bytes so same-key
	// multi-address synthetic tests still distribute across shards.
	w0 := binary.LittleEndian.Uint64(k.PubKeyHash[0:8])
	w1 := binary.LittleEndian.Uint64(k.Address[0:8]) ^ binary.LittleEndian.Uint64(k.Address[12:20])
	mix := w0 ^ (w1 * 0x9e3779b97f4a7c15)
	return uint8((mix >> 32) ^ mix)
}

func activeKeyEntryBytes(p *crypto.ParsedPQPublicKey) int64 {
	approx := int64(p.ApproxBytes())
	if approx <= 0 {
		approx = 256
	}
	return approx + activeKeyNodeOverhead
}

func (c *ActiveKeyCache) nextCounterIdx() uint64 {
	return c.stripeSeq.Add(1) & activeKeyCacheCounterMask
}

func (c *ActiveKeyCache) recordHit() {
	c.counters[c.nextCounterIdx()].hits.Add(1)
}

func (c *ActiveKeyCache) recordMiss() {
	c.counters[c.nextCounterIdx()].misses.Add(1)
}

func (c *ActiveKeyCache) recordEviction() {
	c.counters[c.nextCounterIdx()].evictions.Add(1)
}

// Get looks up the pre-expanded *crypto.ParsedPQPublicKey for (addr, pubKeyHash)
// without ever taking an exclusive shard lock (0 heap allocations).
func (c *ActiveKeyCache) Get(addr types.Address, pubKeyHash [32]byte) (*crypto.ParsedPQPublicKey, bool) {
	if c == nil {
		return nil, false
	}
	k := ActiveKeyCacheKey{Address: addr, PubKeyHash: pubKeyHash}
	s := &c.shards[activeKeyShardIndex(k)]

	if n := s.fast.Load(); n != nil && n.key == k {
		if !n.accessed.Load() {
			n.accessed.Store(true)
		}
		c.recordHit()
		return n.parsed, true
	}

	s.mu.RLock()
	node, ok := s.entries[k]
	if !ok {
		s.mu.RUnlock()
		c.recordMiss()
		return nil, false
	}
	if !node.accessed.Load() {
		node.accessed.Store(true)
		s.fast.Store(node)
	}
	s.mu.RUnlock()
	c.recordHit()
	return node.parsed, true
}

// Put inserts parsed under (addr, parsed.PubKeyHash()), evicting cold entries in
// the target shard via second-chance clock sweep so shard memory never exceeds maxBytes.
func (c *ActiveKeyCache) Put(addr types.Address, parsed *crypto.ParsedPQPublicKey) bool {
	if c == nil || parsed == nil {
		return false
	}
	k := ActiveKeyCacheKey{Address: addr, PubKeyHash: parsed.PubKeyHash()}
	sz := activeKeyEntryBytes(parsed)
	s := &c.shards[activeKeyShardIndex(k)]

	s.mu.Lock()
	defer s.mu.Unlock()

	if existing, ok := s.entries[k]; ok {
		if !existing.accessed.Load() {
			existing.accessed.Store(true)
		}
		s.fast.Store(existing)
		return true
	}
	if sz > s.maxBytes {
		return false
	}

	for s.used+sz > s.maxBytes && s.head != nil {
		victim := s.head
		if victim.accessed.Load() {
			victim.accessed.Store(false)
			if victim != s.tail {
				s.unlinkLocked(victim)
				s.appendTailLocked(victim)
			}
			continue
		}
		s.removeEntryLocked(victim)
		c.recordEviction()
	}

	node := &activeKeyNode{
		key:    k,
		parsed: parsed,
		size:   sz,
	}
	s.appendTailLocked(node)
	s.entries[k] = node
	s.used += sz
	s.fast.Store(node)
	return true
}

// GetOrParse resolves (addr, SHA3-256(pubWire)) from c in O(1), or parses pubWire
// via crypto.ParsePQPublicKey and caches the resulting verifier key on miss.
func (c *ActiveKeyCache) GetOrParse(addr types.Address, pubWire []byte) (*crypto.ParsedPQPublicKey, error) {
	if _, err := crypto.ValidatePublicKeyWire(pubWire); err != nil {
		return nil, err
	}
	pubHash := sha3.Sum256(pubWire)
	if c != nil {
		if cached, ok := c.Get(addr, pubHash); ok {
			return cached, nil
		}
	}
	parsed, err := crypto.ParsePQPublicKey(pubWire)
	if err != nil {
		return nil, err
	}
	if c != nil {
		c.Put(addr, parsed)
	}
	return parsed, nil
}

// Delete removes (addr, pubKeyHash) from c if present.
func (c *ActiveKeyCache) Delete(addr types.Address, pubKeyHash [32]byte) {
	if c == nil {
		return
	}
	k := ActiveKeyCacheKey{Address: addr, PubKeyHash: pubKeyHash}
	s := &c.shards[activeKeyShardIndex(k)]
	s.mu.RLock()
	_, ok := s.entries[k]
	s.mu.RUnlock()
	if !ok {
		return
	}
	s.mu.Lock()
	if node, ok := s.entries[k]; ok {
		s.removeEntryLocked(node)
	}
	s.mu.Unlock()
}

// Clear drops all cached verifier keys across all 256 shards.
func (c *ActiveKeyCache) Clear() {
	if c == nil {
		return
	}
	for i := range c.shards {
		s := &c.shards[i]
		s.mu.Lock()
		s.fast.Store(nil)
		clear(s.entries)
		s.head = nil
		s.tail = nil
		s.used = 0
		s.mu.Unlock()
	}
}

// Stats returns a point-in-time snapshot of occupancy and hit/miss/eviction counters.
func (c *ActiveKeyCache) Stats() ActiveKeyCacheStats {
	if c == nil {
		return ActiveKeyCacheStats{}
	}
	var entries, used int64
	for i := range c.shards {
		s := &c.shards[i]
		s.mu.RLock()
		entries += int64(len(s.entries))
		used += s.used
		s.mu.RUnlock()
	}
	var hits, misses, evictions uint64
	for i := range c.counters {
		hits += c.counters[i].hits.Load()
		misses += c.counters[i].misses.Load()
		evictions += c.counters[i].evictions.Load()
	}
	return ActiveKeyCacheStats{
		Entries:   entries,
		Bytes:     used,
		MaxBytes:  c.maxBytes,
		Hits:      hits,
		Misses:    misses,
		Evictions: evictions,
	}
}

func (s *activeKeyShard) appendTailLocked(n *activeKeyNode) {
	n.prev = s.tail
	n.next = nil
	if s.tail != nil {
		s.tail.next = n
	} else {
		s.head = n
	}
	s.tail = n
}

func (s *activeKeyShard) removeEntryLocked(n *activeKeyNode) {
	s.unlinkLocked(n)
	delete(s.entries, n.key)
	s.used -= n.size
	if s.fast.Load() == n {
		s.fast.Store(nil)
	}
}

func (s *activeKeyShard) unlinkLocked(n *activeKeyNode) {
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
