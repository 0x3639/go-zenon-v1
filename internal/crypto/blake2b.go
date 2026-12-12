package crypto

import (
	"encoding/binary"
	"errors"
	"math/bits"
)

const blake2bBlockSize = 128

// ErrInvalidBlake2bSize is returned when the requested Blake2b output length is not in [1, 64].
var ErrInvalidBlake2bSize = errors.New("crypto: invalid blake2b output size")

var blake2bIV = [8]uint64{
	0x6a09e667f3bcc908, 0xbb67ae8584caa73b,
	0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
	0x510e527fade682d1, 0x9b05688c2b3e6c1f,
	0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
}

var blake2bSigma = [12][16]byte{
	{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15},
	{14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3},
	{11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4},
	{7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8},
	{9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13},
	{2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9},
	{12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11},
	{13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10},
	{6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5},
	{10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0},
	{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15},
	{14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3},
}

// Blake2bDigest is a pure value-type streaming unkeyed RFC 7693 Blake2b hasher.
type Blake2bDigest struct {
	h      [8]uint64
	t0, t1 uint64
	buf    [blake2bBlockSize]byte
	pos    int
	outLen int
}

// NewBlake2b creates a new unkeyed Blake2b digest with output length outLen in [1, 64].
func NewBlake2b(outLen int) (Blake2bDigest, error) {
	if outLen < 1 || outLen > 64 {
		return Blake2bDigest{}, ErrInvalidBlake2bSize
	}
	var d Blake2bDigest
	d.outLen = outLen
	d.Reset()
	return d, nil
}

// Reset restores the Blake2b digest to its initial parameter-mixed IV state.
func (d *Blake2bDigest) Reset() {
	d.h = blake2bIV
	d.h[0] ^= 0x01010000 ^ uint64(d.outLen)
	d.t0 = 0
	d.t1 = 0
	d.pos = 0
}

// Write absorbs p into the Blake2b digest, always buffering the final block until Sum.
func (d *Blake2bDigest) Write(p []byte) (int, error) {
	n := len(p)
	if n == 0 {
		return 0, nil
	}
	if d.pos > 0 {
		rem := blake2bBlockSize - d.pos
		if n <= rem {
			copy(d.buf[d.pos:], p)
			d.pos += n
			return n, nil
		}
		copy(d.buf[d.pos:], p[:rem])
		p = p[rem:]
		d.addCounter(blake2bBlockSize)
		blake2bCompress(&d.h, d.buf[:], d.t0, d.t1, false)
		d.pos = 0
	}
	for len(p) > blake2bBlockSize {
		d.addCounter(blake2bBlockSize)
		blake2bCompress(&d.h, p[:blake2bBlockSize], d.t0, d.t1, false)
		p = p[blake2bBlockSize:]
	}
	d.pos = copy(d.buf[:], p)
	return n, nil
}

func (d *Blake2bDigest) addCounter(inc uint64) {
	var carry uint64
	d.t0, carry = bits.Add64(d.t0, inc, 0)
	d.t1 += carry
}

// SumBytes finalizes a value copy of d and writes outLen digest bytes into dst.
func (d Blake2bDigest) SumBytes(dst []byte) []byte {
	clear(d.buf[d.pos:])
	d.addCounter(uint64(d.pos))
	blake2bCompress(&d.h, d.buf[:], d.t0, d.t1, true)

	var full [64]byte
	for i := 0; i < 8; i++ {
		binary.LittleEndian.PutUint64(full[8*i:8*i+8], d.h[i])
	}
	return append(dst, full[:d.outLen]...)
}

// Blake2b512 computes the 64-byte RFC 7693 Blake2b-512 digest of the concatenation of parts.
func Blake2b512(parts ...[]byte) [64]byte {
	d, _ := NewBlake2b(64)
	for _, p := range parts {
		_, _ = d.Write(p)
	}
	var out [64]byte
	d.SumBytes(out[:0])
	return out
}

// Blake2b512WithSalt computes an unkeyed 64-byte RFC 7693 Blake2b-512 digest
// parameterized with a 16-byte salt (bytes 32..48 of the RFC 7693 parameter block,
// used by HashX/Equi-X program key derivation; 0 heap allocs).
func Blake2b512WithSalt(salt [16]byte, data []byte) [64]byte {
	var d Blake2bDigest
	d.outLen = 64
	d.h = blake2bIV
	d.h[0] ^= 0x01010000 ^ 64
	d.h[4] ^= binary.LittleEndian.Uint64(salt[0:8])
	d.h[5] ^= binary.LittleEndian.Uint64(salt[8:16])
	_, _ = d.Write(data)
	var out [64]byte
	d.SumBytes(out[:0])
	return out
}

// Blake2bSum computes an unkeyed RFC 7693 Blake2b digest of outLen bytes (1..64).
func Blake2bSum(outLen int, parts ...[]byte) ([]byte, error) {
	d, err := NewBlake2b(outLen)
	if err != nil {
		return nil, err
	}
	for _, p := range parts {
		_, _ = d.Write(p)
	}
	out := make([]byte, 0, outLen)
	return d.SumBytes(out), nil
}

func blake2bG(v *[16]uint64, a, b, c, d int, x, y uint64) {
	v[a] = v[a] + v[b] + x
	v[d] = bits.RotateLeft64(v[d]^v[a], -32)
	v[c] = v[c] + v[d]
	v[b] = bits.RotateLeft64(v[b]^v[c], -24)
	v[a] = v[a] + v[b] + y
	v[d] = bits.RotateLeft64(v[d]^v[a], -16)
	v[c] = v[c] + v[d]
	v[b] = bits.RotateLeft64(v[b]^v[c], -63)
}

func blake2bCompress(h *[8]uint64, block []byte, t0, t1 uint64, final bool) {
	var m [16]uint64
	for i := 0; i < 16; i++ {
		m[i] = binary.LittleEndian.Uint64(block[8*i : 8*i+8])
	}

	var v [16]uint64
	copy(v[0:8], h[:])
	copy(v[8:16], blake2bIV[:])
	v[12] ^= t0
	v[13] ^= t1
	if final {
		v[14] = ^v[14]
	}

	for r := 0; r < 12; r++ {
		s := &blake2bSigma[r]
		blake2bG(&v, 0, 4, 8, 12, m[s[0]], m[s[1]])
		blake2bG(&v, 1, 5, 9, 13, m[s[2]], m[s[3]])
		blake2bG(&v, 2, 6, 10, 14, m[s[4]], m[s[5]])
		blake2bG(&v, 3, 7, 11, 15, m[s[6]], m[s[7]])
		blake2bG(&v, 0, 5, 10, 15, m[s[8]], m[s[9]])
		blake2bG(&v, 1, 6, 11, 12, m[s[10]], m[s[11]])
		blake2bG(&v, 2, 7, 8, 13, m[s[12]], m[s[13]])
		blake2bG(&v, 3, 4, 9, 14, m[s[14]], m[s[15]])
	}

	for i := 0; i < 8; i++ {
		h[i] ^= v[i] ^ v[i+8]
	}
}
