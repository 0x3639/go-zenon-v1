package crypto

import (
	"encoding/binary"
	"math/bits"
)

const (
	// KeccakRate256 is the byte rate (1088 bits = 17 lanes) for 256-bit Keccak-f[1600] sponges.
	KeccakRate256 = 136
	// DomainSHA3 is the FIPS-202 SHA3-256 domain separation padding byte.
	DomainSHA3 byte = 0x06
	// DomainKeccak256 is the pre-FIPS legacy Ethereum Keccak-256 padding byte.
	DomainKeccak256 byte = 0x01
)

var keccakRC = [24]uint64{
	0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
	0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
	0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
	0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
	0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
	0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
}

// KeccakSponge is a pure value-type Keccak-f[1600] 256-bit sponge supporting
// FIPS-202 SHA3-256 (default zero value, domain 0x06) and legacy Keccak-256 (domain 0x01).
// Copying a KeccakSponge copies its full state without heap allocation.
type KeccakSponge struct {
	a      [25]uint64
	buf    [KeccakRate256]byte
	pos    int
	legacy bool
}

// NewSHA3256 returns a fresh FIPS-202 SHA3-256 sponge (domain byte 0x06).
func NewSHA3256() KeccakSponge {
	return KeccakSponge{legacy: false}
}

// NewKeccak256 returns a fresh legacy Ethereum Keccak-256 sponge (domain byte 0x01).
func NewKeccak256() KeccakSponge {
	return KeccakSponge{legacy: true}
}

// Reset clears the sponge state while preserving its domain separation mode.
func (s *KeccakSponge) Reset() {
	s.a = [25]uint64{}
	s.buf = [KeccakRate256]byte{}
	s.pos = 0
}

// Write absorbs p into the sponge. It never returns an error.
func (s *KeccakSponge) Write(p []byte) (int, error) {
	n := len(p)
	if s.pos > 0 {
		copied := copy(s.buf[s.pos:], p)
		s.pos += copied
		p = p[copied:]
		if s.pos == KeccakRate256 {
			s.absorbBlock(s.buf[:])
			s.pos = 0
		}
	}
	for len(p) >= KeccakRate256 {
		s.absorbBlock(p[:KeccakRate256])
		p = p[KeccakRate256:]
	}
	if len(p) > 0 {
		s.pos = copy(s.buf[:], p)
	}
	return n, nil
}

// WriteByte absorbs a single byte into the sponge.
func (s *KeccakSponge) WriteByte(b byte) error {
	s.buf[s.pos] = b
	s.pos++
	if s.pos == KeccakRate256 {
		s.absorbBlock(s.buf[:])
		s.pos = 0
	}
	return nil
}

// CloneSum finalizes a value copy of the sponge and returns the 32-byte digest
// without mutating the caller's sponge state (required for RLPx running MACs).
func (s KeccakSponge) CloneSum() [32]byte {
	return s.finalize()
}

// Sum is a non-destructive alias for CloneSum.
func (s KeccakSponge) Sum() [32]byte {
	return s.finalize()
}

func (s *KeccakSponge) finalize() [32]byte {
	clear(s.buf[s.pos:])
	domain := DomainSHA3
	if s.legacy {
		domain = DomainKeccak256
	}
	s.buf[s.pos] ^= domain
	s.buf[KeccakRate256-1] ^= 0x80
	s.absorbBlock(s.buf[:])

	var out [32]byte
	binary.LittleEndian.PutUint64(out[0:8], s.a[0])
	binary.LittleEndian.PutUint64(out[8:16], s.a[1])
	binary.LittleEndian.PutUint64(out[16:24], s.a[2])
	binary.LittleEndian.PutUint64(out[24:32], s.a[3])
	return out
}

// SHA3256 computes the FIPS-202 SHA3-256 digest over the concatenation of parts on the stack.
func SHA3256(parts ...[]byte) [32]byte {
	var s KeccakSponge
	for _, p := range parts {
		_, _ = s.Write(p)
	}
	return s.finalize()
}

// Keccak256 computes the legacy pre-FIPS Keccak-256 digest over the concatenation of parts on the stack.
func Keccak256(parts ...[]byte) [32]byte {
	s := KeccakSponge{legacy: true}
	for _, p := range parts {
		_, _ = s.Write(p)
	}
	return s.finalize()
}

func (s *KeccakSponge) absorbBlock(block []byte) {
	_ = block[KeccakRate256-1]
	s.a[0] ^= binary.LittleEndian.Uint64(block[0:8])
	s.a[1] ^= binary.LittleEndian.Uint64(block[8:16])
	s.a[2] ^= binary.LittleEndian.Uint64(block[16:24])
	s.a[3] ^= binary.LittleEndian.Uint64(block[24:32])
	s.a[4] ^= binary.LittleEndian.Uint64(block[32:40])
	s.a[5] ^= binary.LittleEndian.Uint64(block[40:48])
	s.a[6] ^= binary.LittleEndian.Uint64(block[48:56])
	s.a[7] ^= binary.LittleEndian.Uint64(block[56:64])
	s.a[8] ^= binary.LittleEndian.Uint64(block[64:72])
	s.a[9] ^= binary.LittleEndian.Uint64(block[72:80])
	s.a[10] ^= binary.LittleEndian.Uint64(block[80:88])
	s.a[11] ^= binary.LittleEndian.Uint64(block[88:96])
	s.a[12] ^= binary.LittleEndian.Uint64(block[96:104])
	s.a[13] ^= binary.LittleEndian.Uint64(block[104:112])
	s.a[14] ^= binary.LittleEndian.Uint64(block[112:120])
	s.a[15] ^= binary.LittleEndian.Uint64(block[120:128])
	s.a[16] ^= binary.LittleEndian.Uint64(block[128:136])
	keccakF1600(&s.a)
}

// keccakF1600 executes the 24-round FIPS-202 Keccak-f[1600] permutation using
// 25 scalar lane registers, 2-round ping-pong unrolling, compile-time constant
// rotations, fused Rho/Pi/Chi/Iota, and bit-clear (&^) Chi operations.
func keccakF1600(a *[25]uint64) {
	a00, a01, a02, a03, a04 := a[0], a[1], a[2], a[3], a[4]
	a05, a06, a07, a08, a09 := a[5], a[6], a[7], a[8], a[9]
	a10, a11, a12, a13, a14 := a[10], a[11], a[12], a[13], a[14]
	a15, a16, a17, a18, a19 := a[15], a[16], a[17], a[18], a[19]
	a20, a21, a22, a23, a24 := a[20], a[21], a[22], a[23], a[24]

	for ir := 0; ir < 24; ir += 2 {
		// Round ir: a -> b
		c0 := a00 ^ a05 ^ a10 ^ a15 ^ a20
		c1 := a01 ^ a06 ^ a11 ^ a16 ^ a21
		c2 := a02 ^ a07 ^ a12 ^ a17 ^ a22
		c3 := a03 ^ a08 ^ a13 ^ a18 ^ a23
		c4 := a04 ^ a09 ^ a14 ^ a19 ^ a24

		d := c4 ^ bits.RotateLeft64(c1, 1)
		a00 ^= d
		a05 ^= d
		a10 ^= d
		a15 ^= d
		a20 ^= d

		d = c0 ^ bits.RotateLeft64(c2, 1)
		a01 ^= d
		a06 ^= d
		a11 ^= d
		a16 ^= d
		a21 ^= d

		d = c1 ^ bits.RotateLeft64(c3, 1)
		a02 ^= d
		a07 ^= d
		a12 ^= d
		a17 ^= d
		a22 ^= d

		d = c2 ^ bits.RotateLeft64(c4, 1)
		a03 ^= d
		a08 ^= d
		a13 ^= d
		a18 ^= d
		a23 ^= d

		d = c3 ^ bits.RotateLeft64(c0, 1)
		a04 ^= d
		a09 ^= d
		a14 ^= d
		a19 ^= d
		a24 ^= d

		r0 := a00
		r1 := bits.RotateLeft64(a06, 44)
		r2 := bits.RotateLeft64(a12, 43)
		r3 := bits.RotateLeft64(a18, 21)
		r4 := bits.RotateLeft64(a24, 14)
		b00 := r0 ^ (r2 &^ r1) ^ keccakRC[ir]
		b01 := r1 ^ (r3 &^ r2)
		b02 := r2 ^ (r4 &^ r3)
		b03 := r3 ^ (r0 &^ r4)
		b04 := r4 ^ (r1 &^ r0)

		r0 = bits.RotateLeft64(a03, 28)
		r1 = bits.RotateLeft64(a09, 20)
		r2 = bits.RotateLeft64(a10, 3)
		r3 = bits.RotateLeft64(a16, 45)
		r4 = bits.RotateLeft64(a22, 61)
		b05 := r0 ^ (r2 &^ r1)
		b06 := r1 ^ (r3 &^ r2)
		b07 := r2 ^ (r4 &^ r3)
		b08 := r3 ^ (r0 &^ r4)
		b09 := r4 ^ (r1 &^ r0)

		r0 = bits.RotateLeft64(a01, 1)
		r1 = bits.RotateLeft64(a07, 6)
		r2 = bits.RotateLeft64(a13, 25)
		r3 = bits.RotateLeft64(a19, 8)
		r4 = bits.RotateLeft64(a20, 18)
		b10 := r0 ^ (r2 &^ r1)
		b11 := r1 ^ (r3 &^ r2)
		b12 := r2 ^ (r4 &^ r3)
		b13 := r3 ^ (r0 &^ r4)
		b14 := r4 ^ (r1 &^ r0)

		r0 = bits.RotateLeft64(a04, 27)
		r1 = bits.RotateLeft64(a05, 36)
		r2 = bits.RotateLeft64(a11, 10)
		r3 = bits.RotateLeft64(a17, 15)
		r4 = bits.RotateLeft64(a23, 56)
		b15 := r0 ^ (r2 &^ r1)
		b16 := r1 ^ (r3 &^ r2)
		b17 := r2 ^ (r4 &^ r3)
		b18 := r3 ^ (r0 &^ r4)
		b19 := r4 ^ (r1 &^ r0)

		r0 = bits.RotateLeft64(a02, 62)
		r1 = bits.RotateLeft64(a08, 55)
		r2 = bits.RotateLeft64(a14, 39)
		r3 = bits.RotateLeft64(a15, 41)
		r4 = bits.RotateLeft64(a21, 2)
		b20 := r0 ^ (r2 &^ r1)
		b21 := r1 ^ (r3 &^ r2)
		b22 := r2 ^ (r4 &^ r3)
		b23 := r3 ^ (r0 &^ r4)
		b24 := r4 ^ (r1 &^ r0)

		// Round ir+1: b -> a
		c0 = b00 ^ b05 ^ b10 ^ b15 ^ b20
		c1 = b01 ^ b06 ^ b11 ^ b16 ^ b21
		c2 = b02 ^ b07 ^ b12 ^ b17 ^ b22
		c3 = b03 ^ b08 ^ b13 ^ b18 ^ b23
		c4 = b04 ^ b09 ^ b14 ^ b19 ^ b24

		d = c4 ^ bits.RotateLeft64(c1, 1)
		b00 ^= d
		b05 ^= d
		b10 ^= d
		b15 ^= d
		b20 ^= d

		d = c0 ^ bits.RotateLeft64(c2, 1)
		b01 ^= d
		b06 ^= d
		b11 ^= d
		b16 ^= d
		b21 ^= d

		d = c1 ^ bits.RotateLeft64(c3, 1)
		b02 ^= d
		b07 ^= d
		b12 ^= d
		b17 ^= d
		b22 ^= d

		d = c2 ^ bits.RotateLeft64(c4, 1)
		b03 ^= d
		b08 ^= d
		b13 ^= d
		b18 ^= d
		b23 ^= d

		d = c3 ^ bits.RotateLeft64(c0, 1)
		b04 ^= d
		b09 ^= d
		b14 ^= d
		b19 ^= d
		b24 ^= d

		r0 = b00
		r1 = bits.RotateLeft64(b06, 44)
		r2 = bits.RotateLeft64(b12, 43)
		r3 = bits.RotateLeft64(b18, 21)
		r4 = bits.RotateLeft64(b24, 14)
		a00 = r0 ^ (r2 &^ r1) ^ keccakRC[ir+1]
		a01 = r1 ^ (r3 &^ r2)
		a02 = r2 ^ (r4 &^ r3)
		a03 = r3 ^ (r0 &^ r4)
		a04 = r4 ^ (r1 &^ r0)

		r0 = bits.RotateLeft64(b03, 28)
		r1 = bits.RotateLeft64(b09, 20)
		r2 = bits.RotateLeft64(b10, 3)
		r3 = bits.RotateLeft64(b16, 45)
		r4 = bits.RotateLeft64(b22, 61)
		a05 = r0 ^ (r2 &^ r1)
		a06 = r1 ^ (r3 &^ r2)
		a07 = r2 ^ (r4 &^ r3)
		a08 = r3 ^ (r0 &^ r4)
		a09 = r4 ^ (r1 &^ r0)

		r0 = bits.RotateLeft64(b01, 1)
		r1 = bits.RotateLeft64(b07, 6)
		r2 = bits.RotateLeft64(b13, 25)
		r3 = bits.RotateLeft64(b19, 8)
		r4 = bits.RotateLeft64(b20, 18)
		a10 = r0 ^ (r2 &^ r1)
		a11 = r1 ^ (r3 &^ r2)
		a12 = r2 ^ (r4 &^ r3)
		a13 = r3 ^ (r0 &^ r4)
		a14 = r4 ^ (r1 &^ r0)

		r0 = bits.RotateLeft64(b04, 27)
		r1 = bits.RotateLeft64(b05, 36)
		r2 = bits.RotateLeft64(b11, 10)
		r3 = bits.RotateLeft64(b17, 15)
		r4 = bits.RotateLeft64(b23, 56)
		a15 = r0 ^ (r2 &^ r1)
		a16 = r1 ^ (r3 &^ r2)
		a17 = r2 ^ (r4 &^ r3)
		a18 = r3 ^ (r0 &^ r4)
		a19 = r4 ^ (r1 &^ r0)

		r0 = bits.RotateLeft64(b02, 62)
		r1 = bits.RotateLeft64(b08, 55)
		r2 = bits.RotateLeft64(b14, 39)
		r3 = bits.RotateLeft64(b15, 41)
		r4 = bits.RotateLeft64(b21, 2)
		a20 = r0 ^ (r2 &^ r1)
		a21 = r1 ^ (r3 &^ r2)
		a22 = r2 ^ (r4 &^ r3)
		a23 = r3 ^ (r0 &^ r4)
		a24 = r4 ^ (r1 &^ r0)
	}

	a[0], a[1], a[2], a[3], a[4] = a00, a01, a02, a03, a04
	a[5], a[6], a[7], a[8], a[9] = a05, a06, a07, a08, a09
	a[10], a[11], a[12], a[13], a[14] = a10, a11, a12, a13, a14
	a[15], a[16], a[17], a[18], a[19] = a15, a16, a17, a18, a19
	a[20], a[21], a[22], a[23], a[24] = a20, a21, a22, a23, a24
}
