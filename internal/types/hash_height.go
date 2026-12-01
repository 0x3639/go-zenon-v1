package types

import (
	"bytes"
	"encoding/binary"
	"errors"
)

// HashHeightSize is the exact canonical serialized byte length of HashHeight (32 + 8 = 40).
const HashHeightSize = HashSize + 8

// ErrInvalidHashHeightBytes is returned when decoding a slice whose length is not 40 bytes.
var ErrInvalidHashHeightBytes = errors.New("types: invalid HashHeight byte length")

// HashHeight identifies a momentum or account block by its (Hash, Height) pair.
type HashHeight struct {
	Hash   Hash   `json:"hash"`
	Height uint64 `json:"height"`
}

// ZeroHashHeight is the zero-valued HashHeight.
var ZeroHashHeight HashHeight

// Bytes returns the canonical 40-byte big-endian encoding: Hash[32] || be_u64(Height)[8].
// Note: Hash precedes Height (opposite to AccountHeader.Bytes()).
func (hh HashHeight) Bytes() [HashHeightSize]byte {
	var out [HashHeightSize]byte
	copy(out[0:HashSize], hh.Hash[:])
	binary.BigEndian.PutUint64(out[HashSize:HashHeightSize], hh.Height)
	return out
}

// HashHeightFromBytes decodes a 40-byte canonical HashHeight (Hash[32] || be_u64(Height)[8]).
func HashHeightFromBytes(b []byte) (HashHeight, error) {
	if len(b) != HashHeightSize {
		return ZeroHashHeight, ErrInvalidHashHeightBytes
	}
	var hh HashHeight
	copy(hh.Hash[:], b[0:HashSize])
	hh.Height = binary.BigEndian.Uint64(b[HashSize:HashHeightSize])
	return hh, nil
}

// IsZero reports whether hh equals ZeroHashHeight.
func (hh HashHeight) IsZero() bool {
	return hh == ZeroHashHeight
}

// Cmp compares hh and other lexicographically by their 40-byte canonical Bytes() encoding.
func (hh HashHeight) Cmp(other HashHeight) int {
	a := hh.Bytes()
	b := other.Bytes()
	return bytes.Compare(a[:], b[:])
}
