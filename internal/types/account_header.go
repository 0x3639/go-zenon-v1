package types

import (
	"bytes"
	"encoding/binary"
	"errors"
)

// AccountHeaderSize is the exact canonical serialized byte length of AccountHeader (20 + 8 + 32 = 60).
const AccountHeaderSize = AddressSize + 8 + HashSize

// ErrInvalidAccountHeaderBytes is returned when decoding a slice whose length is not 60 bytes.
var ErrInvalidAccountHeaderBytes = errors.New("types: invalid AccountHeader byte length")

// AccountHeader identifies an AccountBlock inside Momentum.Content.
// Embedding HashHeight matches Zenon's flat JSON schema ({"address","hash","height"})
// and nested RLP layout ([Address, [Hash, Height]]).
type AccountHeader struct {
	Address Address `json:"address"`
	HashHeight
}

// Identifier returns the embedded HashHeight of ah.
func (ah AccountHeader) Identifier() HashHeight {
	return ah.HashHeight
}

// Bytes returns the canonical 60-byte preimage and MomentumContent sort key:
// Address[20] || be_u64(Height)[8] || Hash[32].
// Note: Height precedes Hash (opposite to HashHeight.Bytes()).
func (ah AccountHeader) Bytes() [AccountHeaderSize]byte {
	var out [AccountHeaderSize]byte
	copy(out[0:AddressSize], ah.Address[:])
	binary.BigEndian.PutUint64(out[AddressSize:AddressSize+8], ah.Height)
	copy(out[AddressSize+8:AccountHeaderSize], ah.Hash[:])
	return out
}

// AccountHeaderFromBytes decodes a 60-byte canonical AccountHeader
// (Address[20] || be_u64(Height)[8] || Hash[32]).
func AccountHeaderFromBytes(b []byte) (AccountHeader, error) {
	if len(b) != AccountHeaderSize {
		return AccountHeader{}, ErrInvalidAccountHeaderBytes
	}
	var ah AccountHeader
	copy(ah.Address[:], b[0:AddressSize])
	ah.Height = binary.BigEndian.Uint64(b[AddressSize : AddressSize+8])
	copy(ah.Hash[:], b[AddressSize+8:AccountHeaderSize])
	return ah, nil
}

// Cmp compares ah and other lexicographically by their 60-byte Bytes() representation,
// matching MomentumContent canonical ascending sort order.
func (ah AccountHeader) Cmp(other AccountHeader) int {
	a := ah.Bytes()
	b := other.Bytes()
	return bytes.Compare(a[:], b[:])
}

// IsZero reports whether ah has zero Address, Hash, and Height.
func (ah AccountHeader) IsZero() bool {
	return ah.Address == ZeroAddress && ah.HashHeight == ZeroHashHeight
}
