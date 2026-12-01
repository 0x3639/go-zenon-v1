package crypto

import (
	"crypto/sha256"
	"encoding/binary"
	"math/bits"
)

const ripemd160BlockSize = 64

var (
	ripemdKL = [5]uint32{0x00000000, 0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xa953fd4e}
	ripemdKR = [5]uint32{0x50a28be6, 0x5c4dd124, 0x6d703ef3, 0x7a6d76e9, 0x00000000}

	ripemdRL = [80]byte{
		0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
		7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
		3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
		1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
		4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13,
	}

	ripemdRR = [80]byte{
		5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
		6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
		15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
		8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
		12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11,
	}

	ripemdSL = [80]int{
		11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
		7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
		11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
		11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
		9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6,
	}

	ripemdSR = [80]int{
		8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
		9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
		9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
		15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
		8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11,
	}
)

// RIPEMD160Digest is a pure value-type streaming RIPEMD-160 hasher.
type RIPEMD160Digest struct {
	h   [5]uint32
	buf [ripemd160BlockSize]byte
	pos int
	len uint64
}

// NewRIPEMD160 returns an initialized RIPEMD-160 digest.
func NewRIPEMD160() RIPEMD160Digest {
	var d RIPEMD160Digest
	d.Reset()
	return d
}

// Reset initializes the digest to the RIPEMD-160 IV.
func (d *RIPEMD160Digest) Reset() {
	d.h = [5]uint32{0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0}
	d.pos = 0
	d.len = 0
}

// Write absorbs p into the RIPEMD-160 digest.
func (d *RIPEMD160Digest) Write(p []byte) (int, error) {
	n := len(p)
	d.len += uint64(n)
	if d.pos > 0 {
		copied := copy(d.buf[d.pos:], p)
		d.pos += copied
		p = p[copied:]
		if d.pos == ripemd160BlockSize {
			ripemd160Compress(&d.h, d.buf[:])
			d.pos = 0
		}
	}
	for len(p) >= ripemd160BlockSize {
		ripemd160Compress(&d.h, p[:ripemd160BlockSize])
		p = p[ripemd160BlockSize:]
	}
	if len(p) > 0 {
		d.pos = copy(d.buf[:], p)
	}
	return n, nil
}

// Sum finalizes a copy of the digest and returns the 20-byte RIPEMD-160 hash.
func (d RIPEMD160Digest) Sum() [20]byte {
	bitLen := d.len * 8
	var pad [ripemd160BlockSize]byte
	pad[0] = 0x80
	var padLen int
	if d.pos < 56 {
		padLen = 56 - d.pos
	} else {
		padLen = 64 + 56 - d.pos
	}
	_, _ = d.Write(pad[:padLen])
	var lenBuf [8]byte
	binary.LittleEndian.PutUint64(lenBuf[:], bitLen)
	_, _ = d.Write(lenBuf[:])

	var out [20]byte
	binary.LittleEndian.PutUint32(out[0:4], d.h[0])
	binary.LittleEndian.PutUint32(out[4:8], d.h[1])
	binary.LittleEndian.PutUint32(out[8:12], d.h[2])
	binary.LittleEndian.PutUint32(out[12:16], d.h[3])
	binary.LittleEndian.PutUint32(out[16:20], d.h[4])
	return out
}

// RIPEMD160 computes the 20-byte RIPEMD-160 digest of data.
func RIPEMD160(data []byte) [20]byte {
	d := NewRIPEMD160()
	_, _ = d.Write(data)
	return d.Sum()
}

// Hash160 computes Bitcoin Hash160(data) = RIPEMD160(SHA256(data)).
func Hash160(data []byte) [20]byte {
	s := sha256.Sum256(data)
	return RIPEMD160(s[:])
}

func ripemdF(round int, x, y, z uint32) uint32 {
	switch round {
	case 0:
		return x ^ y ^ z
	case 1:
		return (x & y) | (^x & z)
	case 2:
		return (x | ^y) ^ z
	case 3:
		return (x & z) | (y & ^z)
	default:
		return x ^ (y | ^z)
	}
}

func ripemd160Compress(h *[5]uint32, block []byte) {
	var x [16]uint32
	for i := 0; i < 16; i++ {
		x[i] = binary.LittleEndian.Uint32(block[4*i : 4*i+4])
	}

	aL, bL, cL, dL, eL := h[0], h[1], h[2], h[3], h[4]
	aR, bR, cR, dR, eR := h[0], h[1], h[2], h[3], h[4]

	for j := 0; j < 80; j++ {
		r := j >> 4
		tL := bits.RotateLeft32(aL+ripemdF(r, bL, cL, dL)+x[ripemdRL[j]]+ripemdKL[r], ripemdSL[j]) + eL
		aL, bL, cL, dL, eL = eL, tL, bL, bits.RotateLeft32(cL, 10), dL

		tR := bits.RotateLeft32(aR+ripemdF(4-r, bR, cR, dR)+x[ripemdRR[j]]+ripemdKR[r], ripemdSR[j]) + eR
		aR, bR, cR, dR, eR = eR, tR, bR, bits.RotateLeft32(cR, 10), dR
	}

	t := h[1] + cL + dR
	h[1] = h[2] + dL + eR
	h[2] = h[3] + eL + aR
	h[3] = h[4] + aL + bR
	h[4] = h[0] + bL + cR
	h[0] = t
}
