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

var keccakRotOffsets = [25]int{
	0, 1, 62, 28, 27,
	36, 44, 6, 55, 20,
	3, 10, 43, 25, 39,
	41, 45, 15, 21, 8,
	18, 2, 61, 56, 14,
}

var keccakPiDest = [25]int{
	0, 10, 20, 5, 15,
	16, 1, 11, 21, 6,
	7, 17, 2, 12, 22,
	23, 8, 18, 3, 13,
	14, 24, 9, 19, 4,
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

// Sum is a non-destructive alias for CloneSum.
func (s KeccakSponge) Sum() [32]byte {
	return s.CloneSum()
}

// SHA3256 computes the FIPS-202 SHA3-256 digest over the concatenation of parts on the stack.
func SHA3256(parts ...[]byte) [32]byte {
	var s KeccakSponge
	for _, p := range parts {
		_, _ = s.Write(p)
	}
	return s.CloneSum()
}

// Keccak256 computes the legacy pre-FIPS Keccak-256 digest over the concatenation of parts on the stack.
func Keccak256(parts ...[]byte) [32]byte {
	s := KeccakSponge{legacy: true}
	for _, p := range parts {
		_, _ = s.Write(p)
	}
	return s.CloneSum()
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

func keccakF1600(a *[25]uint64) {
	var b [25]uint64
	var c [5]uint64
	var d [5]uint64

	for ir := 0; ir < 24; ir++ {
		// Theta
		c[0] = a[0] ^ a[5] ^ a[10] ^ a[15] ^ a[20]
		c[1] = a[1] ^ a[6] ^ a[11] ^ a[16] ^ a[21]
		c[2] = a[2] ^ a[7] ^ a[12] ^ a[17] ^ a[22]
		c[3] = a[3] ^ a[8] ^ a[13] ^ a[18] ^ a[23]
		c[4] = a[4] ^ a[9] ^ a[14] ^ a[19] ^ a[24]

		d[0] = c[4] ^ bits.RotateLeft64(c[1], 1)
		d[1] = c[0] ^ bits.RotateLeft64(c[2], 1)
		d[2] = c[1] ^ bits.RotateLeft64(c[3], 1)
		d[3] = c[2] ^ bits.RotateLeft64(c[4], 1)
		d[4] = c[3] ^ bits.RotateLeft64(c[0], 1)

		for y := 0; y < 25; y += 5 {
			a[y+0] ^= d[0]
			a[y+1] ^= d[1]
			a[y+2] ^= d[2]
			a[y+3] ^= d[3]
			a[y+4] ^= d[4]
		}

		// Rho and Pi
		for i := 0; i < 25; i++ {
			b[keccakPiDest[i]] = bits.RotateLeft64(a[i], keccakRotOffsets[i])
		}

		// Chi
		for y := 0; y < 25; y += 5 {
			a[y+0] = b[y+0] ^ (^b[y+1] & b[y+2])
			a[y+1] = b[y+1] ^ (^b[y+2] & b[y+3])
			a[y+2] = b[y+2] ^ (^b[y+3] & b[y+4])
			a[y+3] = b[y+3] ^ (^b[y+4] & b[y+0])
			a[y+4] = b[y+4] ^ (^b[y+0] & b[y+1])
		}

		// Iota
		a[0] ^= keccakRC[ir]
	}
}
