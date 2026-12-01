package storage

import (
	"errors"
	"io"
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
// has sufficient spare capacity (e.g., a caller-owned [128]byte stack buffer).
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

type nopCloser struct{}

func (nopCloser) Close() error { return nil }

var sharedNopCloser io.Closer = nopCloser{}
