package storage

import (
	"bytes"
	"io"
	"slices"
	"sync"
	"sync/atomic"
)

type memEntry struct {
	key []byte
	val []byte
}

// MemEngine is a thread-safe, sorted in-memory KVEngine with immutable MVCC
// snapshots, atomic batches, and lexicographical forward/reverse iterators.
type MemEngine struct {
	mu      sync.RWMutex
	entries []memEntry
	closed  atomic.Bool
}

// NewMemEngine constructs an empty in-memory KVEngine.
func NewMemEngine() *MemEngine {
	return &MemEngine{}
}

func findMemEntry(entries []memEntry, key []byte) (int, bool) {
	return slices.BinarySearchFunc(entries, key, func(e memEntry, target []byte) int {
		return bytes.Compare(e.key, target)
	})
}

func comparePrefixedKey(full []byte, prefix byte, key []byte) int {
	if len(full) == 0 {
		return -1
	}
	if full[0] < prefix {
		return -1
	}
	if full[0] > prefix {
		return 1
	}
	return bytes.Compare(full[1:], key)
}

func findMemEntryPrefixed(entries []memEntry, prefix byte, key []byte) (int, bool) {
	lo, hi := 0, len(entries)
	for lo < hi {
		mid := int(uint(lo+hi) >> 1)
		cmp := comparePrefixedKey(entries[mid].key, prefix, key)
		if cmp < 0 {
			lo = mid + 1
		} else if cmp > 0 {
			hi = mid
		} else {
			return mid, true
		}
	}
	return lo, false
}

// Get retrieves key from the current committed state.
func (e *MemEngine) Get(key []byte) ([]byte, io.Closer, error) {
	if e.closed.Load() {
		return nil, nil, ErrClosed
	}
	e.mu.RLock()
	if e.closed.Load() {
		e.mu.RUnlock()
		return nil, nil, ErrClosed
	}
	entries := e.entries
	e.mu.RUnlock()

	idx, found := findMemEntry(entries, key)
	if !found {
		return nil, nil, ErrNotFound
	}
	return cloneBytes(entries[idx].val), sharedNopCloser, nil
}

// GetPrefixed implements PrefixedKVReader without allocating a prefixed key buffer.
func (e *MemEngine) GetPrefixed(prefix byte, key []byte) ([]byte, io.Closer, error) {
	if e.closed.Load() {
		return nil, nil, ErrClosed
	}
	e.mu.RLock()
	if e.closed.Load() {
		e.mu.RUnlock()
		return nil, nil, ErrClosed
	}
	entries := e.entries
	e.mu.RUnlock()

	idx, found := findMemEntryPrefixed(entries, prefix, key)
	if !found {
		return nil, nil, ErrNotFound
	}
	return cloneBytes(entries[idx].val), sharedNopCloser, nil
}

// NewIter opens a lexicographical iterator over [lower, upper) on the current
// committed state (captured as an immutable snapshot at creation time).
func (e *MemEngine) NewIter(lower, upper []byte) (KVIterator, error) {
	if e.closed.Load() {
		return nil, ErrClosed
	}
	e.mu.RLock()
	if e.closed.Load() {
		e.mu.RUnlock()
		return nil, ErrClosed
	}
	entries := e.entries
	e.mu.RUnlock()
	return newMemIterator(entries, lower, upper), nil
}

// NewSnapshot captures an O(1) immutable MVCC snapshot of the current state.
func (e *MemEngine) NewSnapshot() KVSnapshot {
	e.mu.RLock()
	closed := e.closed.Load()
	entries := e.entries
	e.mu.RUnlock()
	snap := &memSnapshot{entries: entries}
	if closed {
		snap.closed.Store(true)
	}
	return snap
}

// NewBatch creates a new uncommitted mutation batch targeting e.
func (e *MemEngine) NewBatch() KVBatch {
	b := &memBatch{engine: e}
	if e.closed.Load() {
		b.closed = true
	}
	return b
}

// Compact is a no-op for the in-memory engine (returns ErrClosed if closed).
func (e *MemEngine) Compact(_, _ []byte) error {
	if e.closed.Load() {
		return ErrClosed
	}
	return nil
}

// Flush is a no-op for the in-memory engine (returns ErrClosed if closed).
func (e *MemEngine) Flush() error {
	if e.closed.Load() {
		return ErrClosed
	}
	return nil
}

// Close marks the engine closed (idempotent).
func (e *MemEngine) Close() error {
	e.mu.Lock()
	e.closed.Store(true)
	e.entries = nil
	e.mu.Unlock()
	return nil
}

// memSnapshot holds an immutable slice of sorted memEntry values.
type memSnapshot struct {
	entries []memEntry
	closed  atomic.Bool
}

func (s *memSnapshot) Get(key []byte) ([]byte, io.Closer, error) {
	if s.closed.Load() {
		return nil, nil, ErrClosed
	}
	idx, found := findMemEntry(s.entries, key)
	if !found {
		return nil, nil, ErrNotFound
	}
	return cloneBytes(s.entries[idx].val), sharedNopCloser, nil
}

// GetPrefixed implements PrefixedKVReader with zero key-buffer allocation.
func (s *memSnapshot) GetPrefixed(prefix byte, key []byte) ([]byte, io.Closer, error) {
	if s.closed.Load() {
		return nil, nil, ErrClosed
	}
	idx, found := findMemEntryPrefixed(s.entries, prefix, key)
	if !found {
		return nil, nil, ErrNotFound
	}
	return s.entries[idx].val, sharedNopCloser, nil
}

// ViewPrefixed implements PrefixedKVViewer with zero copies and zero allocations.
func (s *memSnapshot) ViewPrefixed(prefix byte, key []byte, fn func([]byte) error) error {
	if s.closed.Load() {
		return ErrClosed
	}
	idx, found := findMemEntryPrefixed(s.entries, prefix, key)
	if !found {
		return ErrNotFound
	}
	return fn(s.entries[idx].val)
}

func (s *memSnapshot) NewIter(lower, upper []byte) (KVIterator, error) {
	if s.closed.Load() {
		return nil, ErrClosed
	}
	return newMemIterator(s.entries, lower, upper), nil
}

func (s *memSnapshot) Close() error {
	s.closed.Store(true)
	return nil
}

type memBatchOpKind uint8

const (
	memOpSet memBatchOpKind = iota
	memOpDelete
	memOpDeleteRange
)

type memBatchOp struct {
	kind  memBatchOpKind
	key   []byte
	val   []byte // value for memOpSet; exclusive end key for memOpDeleteRange
	order int
}

type memBatch struct {
	engine *MemEngine
	ops    []memBatchOp
	closed bool
}

func (b *memBatch) Set(key, value []byte) error {
	if b.closed {
		return ErrClosed
	}
	b.ops = append(b.ops, memBatchOp{
		kind:  memOpSet,
		key:   cloneBytes(key),
		val:   cloneBytes(value),
		order: len(b.ops),
	})
	return nil
}

func (b *memBatch) Delete(key []byte) error {
	if b.closed {
		return ErrClosed
	}
	b.ops = append(b.ops, memBatchOp{
		kind:  memOpDelete,
		key:   cloneBytes(key),
		order: len(b.ops),
	})
	return nil
}

func (b *memBatch) DeleteRange(start, end []byte) error {
	if b.closed {
		return ErrClosed
	}
	b.ops = append(b.ops, memBatchOp{
		kind:  memOpDeleteRange,
		key:   cloneBytes(start),
		val:   cloneBytes(end),
		order: len(b.ops),
	})
	return nil
}

func (b *memBatch) Commit(_ bool) error {
	if b.closed {
		return ErrClosed
	}
	b.engine.mu.Lock()
	defer b.engine.mu.Unlock()
	if b.engine.closed.Load() {
		return ErrClosed
	}
	if len(b.ops) == 0 {
		return nil
	}

	hasRange := false
	for i := range b.ops {
		if b.ops[i].kind == memOpDeleteRange {
			hasRange = true
			break
		}
	}

	if hasRange {
		b.engine.entries = applyMemOpsChronological(b.engine.entries, b.ops)
	} else {
		b.engine.entries = mergeMemPointOps(b.engine.entries, b.ops)
	}
	return nil
}

func (b *memBatch) Reset() {
	if b.closed {
		return
	}
	clear(b.ops)
	b.ops = b.ops[:0]
}

func (b *memBatch) Count() int {
	if b.closed {
		return 0
	}
	return len(b.ops)
}

func (b *memBatch) Close() error {
	if b.closed {
		return nil
	}
	b.closed = true
	clear(b.ops)
	b.ops = nil
	return nil
}

// mergeMemPointOps merges point Set/Delete operations into a fresh sorted slice
// in O(N + M log M) without mutating base.
func mergeMemPointOps(base []memEntry, ops []memBatchOp) []memEntry {
	sorted := make([]memBatchOp, len(ops))
	copy(sorted, ops)
	slices.SortFunc(sorted, func(a, b memBatchOp) int {
		if cmp := bytes.Compare(a.key, b.key); cmp != 0 {
			return cmp
		}
		if a.order < b.order {
			return -1
		}
		if a.order > b.order {
			return 1
		}
		return 0
	})

	// Deduplicate sorted ops keeping the last chronological op per key.
	dedup := sorted[:0]
	for i := 0; i < len(sorted); i++ {
		if i+1 < len(sorted) && bytes.Equal(sorted[i].key, sorted[i+1].key) {
			continue
		}
		dedup = append(dedup, sorted[i])
	}

	out := make([]memEntry, 0, len(base)+len(dedup))
	i, j := 0, 0
	for i < len(base) && j < len(dedup) {
		cmp := bytes.Compare(base[i].key, dedup[j].key)
		switch {
		case cmp < 0:
			out = append(out, base[i])
			i++
		case cmp > 0:
			if dedup[j].kind == memOpSet {
				out = append(out, memEntry{key: dedup[j].key, val: dedup[j].val})
			}
			j++
		default:
			if dedup[j].kind == memOpSet {
				out = append(out, memEntry{key: dedup[j].key, val: dedup[j].val})
			}
			i++
			j++
		}
	}
	out = append(out, base[i:]...)
	for ; j < len(dedup); j++ {
		if dedup[j].kind == memOpSet {
			out = append(out, memEntry{key: dedup[j].key, val: dedup[j].val})
		}
	}
	return out
}

// applyMemOpsChronological replays mixed point and DeleteRange ops in exact
// chronological order and produces a fresh sorted slice without mutating base.
func applyMemOpsChronological(base []memEntry, ops []memBatchOp) []memEntry {
	m := make(map[string]memEntry, len(base)+len(ops))
	for _, e := range base {
		m[string(e.key)] = e
	}
	for _, op := range ops {
		switch op.kind {
		case memOpSet:
			m[string(op.key)] = memEntry{key: op.key, val: op.val}
		case memOpDelete:
			delete(m, string(op.key))
		case memOpDeleteRange:
			if bytes.Compare(op.key, op.val) >= 0 {
				continue
			}
			for k, e := range m {
				if bytes.Compare(e.key, op.key) >= 0 && bytes.Compare(e.key, op.val) < 0 {
					delete(m, k)
				}
			}
		}
	}
	out := make([]memEntry, 0, len(m))
	for _, e := range m {
		out = append(out, e)
	}
	slices.SortFunc(out, func(a, b memEntry) int {
		return bytes.Compare(a.key, b.key)
	})
	return out
}

type memIterator struct {
	sub    []memEntry
	pos    int
	closed bool
	err    error
}

func newMemIterator(entries []memEntry, lower, upper []byte) *memIterator {
	lo := 0
	if lower != nil {
		lo, _ = findMemEntry(entries, lower)
	}
	hi := len(entries)
	if upper != nil {
		hi, _ = findMemEntry(entries, upper)
	}
	var sub []memEntry
	if lo < hi {
		sub = entries[lo:hi]
	}
	return &memIterator{sub: sub, pos: -1}
}

func (it *memIterator) Valid() bool {
	return !it.closed && it.pos >= 0 && it.pos < len(it.sub)
}

func (it *memIterator) First() bool {
	if it.closed || len(it.sub) == 0 {
		it.pos = -1
		return false
	}
	it.pos = 0
	return true
}

func (it *memIterator) Last() bool {
	if it.closed || len(it.sub) == 0 {
		it.pos = len(it.sub)
		return false
	}
	it.pos = len(it.sub) - 1
	return true
}

func (it *memIterator) Next() bool {
	if it.closed {
		return false
	}
	if it.pos < len(it.sub) {
		it.pos++
	}
	return it.Valid()
}

func (it *memIterator) Prev() bool {
	if it.closed {
		return false
	}
	if it.pos >= 0 {
		it.pos--
	}
	return it.Valid()
}

func (it *memIterator) SeekGE(key []byte) bool {
	if it.closed {
		return false
	}
	idx, _ := findMemEntry(it.sub, key)
	it.pos = idx
	return it.Valid()
}

func (it *memIterator) SeekLT(key []byte) bool {
	if it.closed {
		return false
	}
	idx, _ := findMemEntry(it.sub, key)
	it.pos = idx - 1
	return it.Valid()
}

func (it *memIterator) Key() []byte {
	if !it.Valid() {
		return nil
	}
	return it.sub[it.pos].key
}

func (it *memIterator) Value() []byte {
	if !it.Valid() {
		return nil
	}
	return it.sub[it.pos].val
}

func (it *memIterator) Error() error {
	return it.err
}

func (it *memIterator) Close() error {
	it.closed = true
	it.sub = nil
	it.pos = -1
	return nil
}
