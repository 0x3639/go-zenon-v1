package storage

import (
	"errors"
	"io"
	"sync"
	"sync/atomic"
)

// Storage sentinel errors.
var (
	ErrNotFound             = errors.New("storage: key not found")
	ErrClosed               = errors.New("storage: store closed")
	ErrHeightMismatch       = errors.New("storage: height mismatch")
	ErrBelowFinalizedHeight = errors.New("storage: cannot pop below finalized height")
	ErrCorruptPatch         = errors.New("storage: corrupt patch encoding")
	ErrEmptyStore           = errors.New("storage: cannot pop empty store")
	ErrInvalidMetadataKey   = errors.New("storage: invalid metadata key")
)

// KVReader provides read-only point lookup and lexicographical range iteration.
//
// Callers of Get MUST close the returned io.Closer promptly once they have
// parsed or copied the returned byte slice; the slice is invalid after Close.
// Never defer closer.Close() inside a loop.
type KVReader interface {
	Get(key []byte) ([]byte, io.Closer, error)
	NewIter(lower, upper []byte) (KVIterator, error)
}

// PrefixedKVReader is an optional zero-allocation fast-path interface that
// KVReader / KVSnapshot implementations (such as Pebble and MemEngine) may
// provide so FrontierView.Get avoids heap-allocating a prefixed key buffer.
type PrefixedKVReader interface {
	GetPrefixed(prefix byte, key []byte) ([]byte, io.Closer, error)
}

// PrefixedKVViewer is an optional zero-copy read interface allowing callers to
// inspect a prefixed key's value bytes via a callback without cloning.
type PrefixedKVViewer interface {
	ViewPrefixed(prefix byte, key []byte, fn func([]byte) error) error
}

// KVSnapshot is an immutable point-in-time MVCC view of a KVEngine.
type KVSnapshot interface {
	KVReader
	Close() error
}

// KVBatch accumulates atomic key-value mutations before committing to a KVEngine.
type KVBatch interface {
	Set(key, value []byte) error
	Delete(key []byte) error
	DeleteRange(start, end []byte) error
	Commit(sync bool) error
	Reset()
	Count() int
	Close() error
}

// KVIterator iterates lexicographically over keys within an optional [lower, upper)
// byte-range bound. Slices returned by Key and Value are valid only until the next
// positioning call or Close.
type KVIterator interface {
	First() bool
	Last() bool
	Next() bool
	Prev() bool
	SeekGE(key []byte) bool
	SeekLT(key []byte) bool
	Valid() bool
	Key() []byte
	Value() []byte
	Error() error
	Close() error
}

// KVEngine is the backing persistent or in-memory key-value storage engine.
type KVEngine interface {
	KVReader
	NewSnapshot() KVSnapshot
	NewBatch() KVBatch
	Compact(start, end []byte) error
	Flush() error
	Close() error
}

// AppendPrefixedKey appends prefix and key to dst without allocating when dst
// has sufficient spare capacity (e.g., a caller-owned [128]byte buffer).
func AppendPrefixedKey(dst, prefix, key []byte) []byte {
	dst = append(dst, prefix...)
	dst = append(dst, key...)
	return dst
}

// PrefixUpperBound returns the smallest byte slice strictly greater than every
// key beginning with prefix, suitable as the exclusive upper bound for NewIter.
// Returns nil if prefix is empty or consists solely of 0xff bytes (unbounded).
func PrefixUpperBound(prefix []byte) []byte {
	for i := len(prefix) - 1; i >= 0; i-- {
		if prefix[i] < 0xff {
			out := make([]byte, i+1)
			copy(out, prefix[:i+1])
			out[i]++
			return out
		}
	}
	return nil
}

// cloneBytes returns an independent copy of src, preserving non-nil empty slices.
func cloneBytes(src []byte) []byte {
	if len(src) == 0 {
		return []byte{}
	}
	out := make([]byte, len(src))
	copy(out, src)
	return out
}

// copyInto copies src into dst[:0] without allocating when cap(dst) >= len(src),
// preserving a non-nil empty slice when len(src) == 0.
func copyInto(dst, src []byte) []byte {
	if len(src) == 0 {
		if dst == nil {
			return []byte{}
		}
		return dst[:0]
	}
	return append(dst[:0], src...)
}

type nopCloser struct{}

func (nopCloser) Close() error { return nil }

var sharedNopCloser io.Closer = nopCloser{}

// keyBufPool recycles small key-assembly scratch buffers so interface-dispatched
// KVReader/KVBatch calls avoid per-call heap escapes on keys <= 128 bytes.
var keyBufPool = sync.Pool{
	New: func() any {
		return new([128]byte)
	},
}

func borrowKeyBuf() *[128]byte {
	return keyBufPool.Get().(*[128]byte)
}

func releaseKeyBuf(b *[128]byte) {
	keyBufPool.Put(b)
}

// Per-P stripe index pool for zero-contention sharded refcounts and stats.
// Backing pointers refer to a static array so Pool.New never heap-allocates
// even under -race when sync.Pool intentionally drops entries.
var (
	staticStripeIDs [64]uint32
	nextStripeID    atomic.Uint32
)

func init() {
	for i := range staticStripeIDs {
		staticStripeIDs[i] = uint32(i)
	}
}

var stripeIDPool = sync.Pool{
	New: func() any {
		id := nextStripeID.Add(1) - 1
		return &staticStripeIDs[id&63]
	},
}

func acquireStripeIdx(mask uint32) uint32 {
	p := stripeIDPool.Get().(*uint32)
	idx := *p & mask
	stripeIDPool.Put(p)
	return idx
}
