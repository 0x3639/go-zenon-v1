package zkverify

import (
	"encoding/binary"
	"math/bits"
)

const (
	// KoalaBearPrime is p = 2^31 - 2^24 + 1 = 2130706433 (p - 1 = 127 * 2^24).
	KoalaBearPrime uint32 = 2130706433

	// KoalaBearTwoAdicity is the exact 2-adic valuation of p - 1 (24).
	KoalaBearTwoAdicity = 24

	// KoalaBearPrimitiveRoot is the multiplicative generator g = 3 of F_p^*.
	KoalaBearPrimitiveRoot Elem = 3

	// KoalaBearTwoAdicRoot is g^127 mod p = 3^127 mod p = 1791270792, a primitive 2^24-th root of unity.
	KoalaBearTwoAdicRoot Elem = 1791270792

	// KoalaBearCosetShift is the multiplicative coset shift s = 3 used for disjoint LDE domains.
	KoalaBearCosetShift Elem = 3

	// KoalaBearExtNonResidue is the non-residue 3 defining KoalaBear^8 = F_p[u] / (u^8 - 3).
	KoalaBearExtNonResidue Elem = 3
)

// Elem is a canonical element of the KoalaBear base field F_p (0 <= Elem < KoalaBearPrime).
type Elem uint32

// NewElem validates that v is strictly canonical (< KoalaBearPrime).
func NewElem(v uint32) (Elem, bool) {
	if v >= KoalaBearPrime {
		return 0, false
	}
	return Elem(v), true
}

// ElemFromUint64 reduces an arbitrary uint64 modulo KoalaBearPrime (for internal arithmetic/constants).
func ElemFromUint64(v uint64) Elem {
	return Elem(v % uint64(KoalaBearPrime))
}

// DecodeElemLE decodes a 4-byte little-endian canonical base-field element, failing closed on >= p.
func DecodeElemLE(b []byte) (Elem, bool) {
	if len(b) < 4 {
		return 0, false
	}
	v := binary.LittleEndian.Uint32(b[:4])
	if v >= KoalaBearPrime {
		return 0, false
	}
	return Elem(v), true
}

// EncodeElemLE writes a canonical base-field element as 4 little-endian bytes.
func EncodeElemLE(dst []byte, a Elem) {
	binary.LittleEndian.PutUint32(dst[:4], uint32(a))
}

// PackedBaseBytesLen returns the exact byte length of n packed 31-bit canonical KoalaBear elements.
func PackedBaseBytesLen(n int) int {
	return (n*31 + 7) >> 3
}

// PackBaseElemsCanonical packs canonical base-field elements as a contiguous little-endian 31-bit stream.
// Any unused high bits in the final byte are zeroed.
func PackBaseElemsCanonical(dst []byte, src []Elem) {
	need := PackedBaseBytesLen(len(src))
	clear(dst[:need])
	bitPos := 0
	for _, e := range src {
		v := uint64(e)
		byteIdx := bitPos >> 3
		bitOff := uint(bitPos & 7)
		// Write up to 5 bytes covering 31 bits at bitOff (bitOff + 31 <= 38 <= 40 bits).
		for k := 0; k < 5 && byteIdx+k < need; k++ {
			dst[byteIdx+k] |= byte(v << bitOff >> uint(8*k))
		}
		bitPos += 31
	}
}

// UnpackBaseElemsCanonical decodes n 31-bit canonical base-field elements from src into dst.
// It fails closed if len(src) != PackedBaseBytesLen(n), if any 31-bit value is >= KoalaBearPrime,
// or if any trailing padding bits in the final byte are non-zero (preventing wire malleability).
func UnpackBaseElemsCanonical(dst []Elem, src []byte) bool {
	n := len(dst)
	need := PackedBaseBytesLen(n)
	if len(src) != need {
		return false
	}
	// Reject non-zero trailing padding bits in the final byte.
	remBits := (n * 31) & 7
	if remBits != 0 && need > 0 {
		mask := byte(0xff) << uint(remBits)
		if (src[need-1] & mask) != 0 {
			return false
		}
	}
	bitPos := 0
	for i := 0; i < n; i++ {
		byteIdx := bitPos >> 3
		bitOff := uint(bitPos & 7)
		var raw uint64
		for k := 0; k < 5 && byteIdx+k < need; k++ {
			raw |= uint64(src[byteIdx+k]) << uint(8*k)
		}
		val := uint32((raw >> bitOff) & 0x7fffffff)
		if val >= KoalaBearPrime {
			return false
		}
		dst[i] = Elem(val)
		bitPos += 31
	}
	return true
}

// Add returns (a + b) mod p.
func (a Elem) Add(b Elem) Elem {
	s := uint32(a) + uint32(b)
	if s >= KoalaBearPrime {
		s -= KoalaBearPrime
	}
	return Elem(s)
}

// Sub returns (a - b) mod p.
func (a Elem) Sub(b Elem) Elem {
	if a >= b {
		return a - b
	}
	return Elem(uint32(a) + KoalaBearPrime - uint32(b))
}

// Neg returns (-a) mod p.
func (a Elem) Neg() Elem {
	if a == 0 {
		return 0
	}
	return Elem(KoalaBearPrime - uint32(a))
}

// Mul returns (a * b) mod p.
func (a Elem) Mul(b Elem) Elem {
	return Elem((uint64(a) * uint64(b)) % uint64(KoalaBearPrime))
}

// Sqr returns a^2 mod p.
func (a Elem) Sqr() Elem {
	return Elem((uint64(a) * uint64(a)) % uint64(KoalaBearPrime))
}

// Pow returns a^exp mod p (with 0^0 = 1).
func (a Elem) Pow(exp uint64) Elem {
	res := Elem(1)
	base := a
	for exp > 0 {
		if (exp & 1) != 0 {
			res = res.Mul(base)
		}
		base = base.Sqr()
		exp >>= 1
	}
	return res
}

// Inv returns (a^-1 mod p, true) for a != 0, and (0, false) for a == 0.
func (a Elem) Inv() (Elem, bool) {
	if a == 0 {
		return 0, false
	}
	return a.Pow(uint64(KoalaBearPrime - 2)), true
}

// TwoAdicGenerator returns the canonical primitive 2^logN-th root of unity in F_p (0 <= logN <= 24).
func TwoAdicGenerator(logN int) (Elem, bool) {
	if logN < 0 || logN > KoalaBearTwoAdicity {
		return 0, false
	}
	g := KoalaBearTwoAdicRoot
	for i := logN; i < KoalaBearTwoAdicity; i++ {
		g = g.Sqr()
	}
	return g, true
}

// BatchInvBase computes dst[i] = src[i]^-1 mod p using Montgomery's trick with prefix scratch buffer.
// len(dst) and len(prefixScratch) must be >= len(src). Fails closed (returns false) if any src[i] == 0.
// Performs 0 heap allocations.
func BatchInvBase(dst, src, prefixScratch []Elem) bool {
	n := len(src)
	if n == 0 {
		return true
	}
	if len(dst) < n || len(prefixScratch) < n {
		return false
	}
	acc := Elem(1)
	for i := 0; i < n; i++ {
		if src[i] == 0 {
			return false
		}
		prefixScratch[i] = acc
		acc = acc.Mul(src[i])
	}
	invAcc, ok := acc.Inv()
	if !ok {
		return false
	}
	for i := n - 1; i >= 0; i-- {
		val := src[i] // safe even if dst aliases src
		dst[i] = invAcc.Mul(prefixScratch[i])
		invAcc = invAcc.Mul(val)
	}
	return true
}

// ExtElem is a canonical element of KoalaBear^8 = F_p[u] / (u^8 - 3).
// Wire representation is 32 bytes = 8 little-endian uint32 limbs each < KoalaBearPrime.
type ExtElem [8]Elem

// ExtZero returns the additive identity 0 in KoalaBear^8.
func ExtZero() ExtElem {
	return ExtElem{}
}

// ExtOne returns the multiplicative identity 1 in KoalaBear^8.
func ExtOne() ExtElem {
	return ExtElem{1, 0, 0, 0, 0, 0, 0, 0}
}

// ExtFromBase embeds a base-field element into KoalaBear^8.
func ExtFromBase(a Elem) ExtElem {
	return ExtElem{a, 0, 0, 0, 0, 0, 0, 0}
}

// DecodeExtElemLE decodes a 32-byte canonical KoalaBear^8 element, failing closed if any limb >= p.
func DecodeExtElemLE(b []byte) (ExtElem, bool) {
	var out ExtElem
	if len(b) < 32 {
		return out, false
	}
	for i := 0; i < 8; i++ {
		v := binary.LittleEndian.Uint32(b[4*i : 4*i+4])
		if v >= KoalaBearPrime {
			return ExtElem{}, false
		}
		out[i] = Elem(v)
	}
	return out, true
}

// EncodeExtElemLE encodes an ExtElem into 32 bytes (8 little-endian uint32 limbs).
func EncodeExtElemLE(dst []byte, a ExtElem) {
	_ = dst[31]
	for i := 0; i < 8; i++ {
		binary.LittleEndian.PutUint32(dst[4*i:4*i+4], uint32(a[i]))
	}
}

// IsZero reports whether all 8 limbs are zero.
func (a ExtElem) IsZero() bool {
	return a == (ExtElem{})
}

// IsBase reports whether limbs 1..7 are all zero (element lies in F_p).
func (a ExtElem) IsBase() bool {
	return a[1] == 0 && a[2] == 0 && a[3] == 0 && a[4] == 0 && a[5] == 0 && a[6] == 0 && a[7] == 0
}

// Add returns a + b in KoalaBear^8.
func (a ExtElem) Add(b ExtElem) ExtElem {
	return ExtElem{
		a[0].Add(b[0]),
		a[1].Add(b[1]),
		a[2].Add(b[2]),
		a[3].Add(b[3]),
		a[4].Add(b[4]),
		a[5].Add(b[5]),
		a[6].Add(b[6]),
		a[7].Add(b[7]),
	}
}

// Sub returns a - b in KoalaBear^8.
func (a ExtElem) Sub(b ExtElem) ExtElem {
	return ExtElem{
		a[0].Sub(b[0]),
		a[1].Sub(b[1]),
		a[2].Sub(b[2]),
		a[3].Sub(b[3]),
		a[4].Sub(b[4]),
		a[5].Sub(b[5]),
		a[6].Sub(b[6]),
		a[7].Sub(b[7]),
	}
}

// Neg returns -a in KoalaBear^8.
func (a ExtElem) Neg() ExtElem {
	return ExtElem{
		a[0].Neg(),
		a[1].Neg(),
		a[2].Neg(),
		a[3].Neg(),
		a[4].Neg(),
		a[5].Neg(),
		a[6].Neg(),
		a[7].Neg(),
	}
}

// AddBase returns a + c for base-field element c.
func (a ExtElem) AddBase(c Elem) ExtElem {
	a[0] = a[0].Add(c)
	return a
}

// SubBase returns a - c for base-field element c.
func (a ExtElem) SubBase(c Elem) ExtElem {
	a[0] = a[0].Sub(c)
	return a
}

// ScaleBase returns c * a for base-field scalar c.
func (a ExtElem) ScaleBase(c Elem) ExtElem {
	p := uint64(KoalaBearPrime)
	cv := uint64(c)
	return ExtElem{
		Elem((uint64(a[0]) * cv) % p),
		Elem((uint64(a[1]) * cv) % p),
		Elem((uint64(a[2]) * cv) % p),
		Elem((uint64(a[3]) * cv) % p),
		Elem((uint64(a[4]) * cv) % p),
		Elem((uint64(a[5]) * cv) % p),
		Elem((uint64(a[6]) * cv) % p),
		Elem((uint64(a[7]) * cv) % p),
	}
}

// Mul returns a * b in F_p[u] / (u^8 - 3).
// Note: 4 * (p - 1)^2 = 1.8159e19 < 2^64 - 1 = 1.8446e19, so at most 4 limb products
// are accumulated per uint64 before modular reduction, guaranteeing 0 uint64 overflow
// even when all limbs equal p - 1.
func (a ExtElem) Mul(b ExtElem) ExtElem {
	const p = uint64(KoalaBearPrime)
	a0, a1, a2, a3 := uint64(a[0]), uint64(a[1]), uint64(a[2]), uint64(a[3])
	a4, a5, a6, a7 := uint64(a[4]), uint64(a[5]), uint64(a[6]), uint64(a[7])
	b0, b1, b2, b3 := uint64(b[0]), uint64(b[1]), uint64(b[2]), uint64(b[3])
	b4, b5, b6, b7 := uint64(b[4]), uint64(b[5]), uint64(b[6]), uint64(b[7])

	// Limb 0: a0*b0 + 3*(a1*b7 + a2*b6 + a3*b5 + a4*b4 + a5*b3 + a6*b2 + a7*b1)
	hi0 := ((a1*b7+a2*b6+a3*b5+a4*b4)%p + (a5*b3+a6*b2+a7*b1)%p) % p
	c0 := ((a0*b0)%p + 3*hi0) % p

	// Limb 1: (a0*b1 + a1*b0) + 3*(a2*b7 + a3*b6 + a4*b5 + a5*b4 + a6*b3 + a7*b2)
	lo1 := (a0*b1 + a1*b0) % p
	hi1 := ((a2*b7+a3*b6+a4*b5+a5*b4)%p + (a6*b3+a7*b2)%p) % p
	c1 := (lo1 + 3*hi1) % p

	// Limb 2: (a0*b2 + a1*b1 + a2*b0) + 3*(a3*b7 + a4*b6 + a5*b5 + a6*b4 + a7*b3)
	lo2 := (a0*b2 + a1*b1 + a2*b0) % p
	hi2 := ((a3*b7+a4*b6+a5*b5+a6*b4)%p + (a7*b3)%p) % p
	c2 := (lo2 + 3*hi2) % p

	// Limb 3: (a0*b3 + a1*b2 + a2*b1 + a3*b0) + 3*(a4*b7 + a5*b6 + a6*b5 + a7*b4)
	lo3 := (a0*b3 + a1*b2 + a2*b1 + a3*b0) % p
	hi3 := (a4*b7 + a5*b6 + a6*b5 + a7*b4) % p
	c3 := (lo3 + 3*hi3) % p

	// Limb 4: (a0*b4 + a1*b3 + a2*b2 + a3*b1 + a4*b0) + 3*(a5*b7 + a6*b6 + a7*b5)
	lo4 := ((a0*b4+a1*b3+a2*b2+a3*b1)%p + (a4*b0)%p) % p
	hi4 := (a5*b7 + a6*b6 + a7*b5) % p
	c4 := (lo4 + 3*hi4) % p

	// Limb 5: (a0*b5 + a1*b4 + a2*b3 + a3*b2 + a4*b1 + a5*b0) + 3*(a6*b7 + a7*b6)
	lo5 := ((a0*b5+a1*b4+a2*b3+a3*b2)%p + (a4*b1+a5*b0)%p) % p
	hi5 := (a6*b7 + a7*b6) % p
	c5 := (lo5 + 3*hi5) % p

	// Limb 6: (a0*b6 + a1*b5 + a2*b4 + a3*b3 + a4*b2 + a5*b1 + a6*b0) + 3*(a7*b7)
	lo6 := ((a0*b6+a1*b5+a2*b4+a3*b3)%p + (a4*b2+a5*b1+a6*b0)%p) % p
	hi6 := (a7 * b7) % p
	c6 := (lo6 + 3*hi6) % p

	// Limb 7: a0*b7 + a1*b6 + a2*b5 + a3*b4 + a4*b3 + a5*b2 + a6*b1 + a7*b0
	c7 := ((a0*b7+a1*b6+a2*b5+a3*b4)%p + (a4*b3+a5*b2+a6*b1+a7*b0)%p) % p

	return ExtElem{
		Elem(c0), Elem(c1), Elem(c2), Elem(c3),
		Elem(c4), Elem(c5), Elem(c6), Elem(c7),
	}
}

// Sqr returns a^2 in KoalaBear^8.
func (a ExtElem) Sqr() ExtElem {
	return a.Mul(a)
}

// Pow returns a^exp in KoalaBear^8 (with 0^0 = 1).
func (a ExtElem) Pow(exp uint64) ExtElem {
	res := ExtOne()
	base := a
	for exp > 0 {
		if (exp & 1) != 0 {
			res = res.Mul(base)
		}
		base = base.Sqr()
		exp >>= 1
	}
	return res
}

// ext2 represents F_p[w] / (w^2 - 3) for 3-level quadratic norm tower inversion.
type ext2 [2]Elem

func (a ext2) add(b ext2) ext2 { return ext2{a[0].Add(b[0]), a[1].Add(b[1])} }
func (a ext2) sub(b ext2) ext2 { return ext2{a[0].Sub(b[0]), a[1].Sub(b[1])} }
func (a ext2) neg() ext2       { return ext2{a[0].Neg(), a[1].Neg()} }
func (a ext2) mul(b ext2) ext2 {
	const p = uint64(KoalaBearPrime)
	a0, a1 := uint64(a[0]), uint64(a[1])
	b0, b1 := uint64(b[0]), uint64(b[1])
	return ext2{
		Elem((a0*b0 + 3*((a1*b1)%p)) % p),
		Elem((a0*b1 + a1*b0) % p),
	}
}
func (a ext2) mulW() ext2 {
	// (a0 + a1*w) * w = 3*a1 + a0*w
	return ext2{a[1].Mul(KoalaBearExtNonResidue), a[0]}
}
func (a ext2) inv() (ext2, bool) {
	// norm = a0^2 - 3*a1^2 in F_p
	norm := a[0].Sqr().Sub(KoalaBearExtNonResidue.Mul(a[1].Sqr()))
	normInv, ok := norm.Inv()
	if !ok {
		return ext2{}, false
	}
	return ext2{a[0].Mul(normInv), a[1].Neg().Mul(normInv)}, true
}

// ext4 represents F_p[v] / (v^4 - 3) = ext2[v] / (v^2 - w) where w = v^2 (w^2 = 3).
type ext4 struct {
	c0, c1 ext2 // c0 + c1*v
}

func (a ext4) sub(b ext4) ext4 { return ext4{a.c0.sub(b.c0), a.c1.sub(b.c1)} }
func (a ext4) mul(b ext4) ext4 {
	// (a0 + a1*v)(b0 + b1*v) = (a0*b0 + w*a1*b1) + (a0*b1 + a1*b0)*v
	t0 := a.c0.mul(b.c0)
	t1 := a.c1.mul(b.c1)
	mid := a.c0.add(a.c1).mul(b.c0.add(b.c1)).sub(t0).sub(t1)
	return ext4{
		c0: t0.add(t1.mulW()),
		c1: mid,
	}
}
func (a ext4) mulV() ext4 {
	// (c0 + c1*v) * v = (c1*w) + c0*v
	return ext4{c0: a.c1.mulW(), c1: a.c0}
}
func (a ext4) inv() (ext4, bool) {
	// norm = c0^2 - w*c1^2 in ext2
	norm := a.c0.mul(a.c0).sub(a.c1.mul(a.c1).mulW())
	normInv, ok := norm.inv()
	if !ok {
		return ext4{}, false
	}
	return ext4{
		c0: a.c0.mul(normInv),
		c1: a.c1.neg().mul(normInv),
	}, true
}

// Inv computes the multiplicative inverse in KoalaBear^8 = F_p[u]/(u^8 - 3) via the 3-level
// quadratic norm tower F_{p^8} -> F_{p^4} -> F_{p^2} -> F_p (0 heap allocations).
// Returns (ExtZero(), false) iff a == 0.
func (a ExtElem) Inv() (ExtElem, bool) {
	if a.IsZero() {
		return ExtElem{}, false
	}
	// Write a = e0 + u*e1 where v = u^2, w = v^2 = u^4:
	// e0 = (a0 + a4*w) + (a2 + a6*w)*v
	// e1 = (a1 + a5*w) + (a3 + a7*w)*v
	e0 := ext4{c0: ext2{a[0], a[4]}, c1: ext2{a[2], a[6]}}
	e1 := ext4{c0: ext2{a[1], a[5]}, c1: ext2{a[3], a[7]}}

	// norm = e0^2 - v*e1^2 in ext4
	norm := e0.mul(e0).sub(e1.mul(e1).mulV())
	normInv, ok := norm.inv()
	if !ok {
		return ExtElem{}, false
	}
	r0 := e0.mul(normInv)
	r1 := ext4{c0: e1.c0.neg(), c1: e1.c1.neg()}.mul(normInv)
	return ExtElem{
		r0.c0[0],
		r1.c0[0],
		r0.c1[0],
		r1.c1[0],
		r0.c0[1],
		r1.c0[1],
		r0.c1[1],
		r1.c1[1],
	}, true
}

// BatchInvExt computes dst[i] = src[i]^-1 in KoalaBear^8 using Montgomery's trick (0 heap allocations).
func BatchInvExt(dst, src, prefixScratch []ExtElem) bool {
	n := len(src)
	if n == 0 {
		return true
	}
	if len(dst) < n || len(prefixScratch) < n {
		return false
	}
	acc := ExtOne()
	for i := 0; i < n; i++ {
		if src[i].IsZero() {
			return false
		}
		prefixScratch[i] = acc
		acc = acc.Mul(src[i])
	}
	invAcc, ok := acc.Inv()
	if !ok {
		return false
	}
	for i := n - 1; i >= 0; i-- {
		val := src[i]
		dst[i] = invAcc.Mul(prefixScratch[i])
		invAcc = invAcc.Mul(val)
	}
	return true
}

// EvalPolyExt evaluates p(x) = sum_{i=0}^{len(coeffs)-1} coeffs[i] * x^i via Horner's method (0 allocs).
func EvalPolyExt(coeffs []ExtElem, x ExtElem) ExtElem {
	if len(coeffs) == 0 {
		return ExtZero()
	}
	acc := coeffs[len(coeffs)-1]
	for i := len(coeffs) - 2; i >= 0; i-- {
		acc = acc.Mul(x).Add(coeffs[i])
	}
	return acc
}

// BitReverse reverses the lowest bitWidth bits of v (0 <= bitWidth <= 32).
func BitReverse(v uint32, bitWidth int) uint32 {
	if bitWidth <= 0 {
		return 0
	}
	return bits.Reverse32(v) >> uint(32-bitWidth)
}

// bitReversePermuteBase permutes a in-place by bit-reversed indices.
func bitReversePermuteBase(a []Elem, logN int) {
	n := uint32(len(a))
	for i := uint32(0); i < n; i++ {
		j := BitReverse(i, logN)
		if i < j {
			a[i], a[j] = a[j], a[i]
		}
	}
}

// bitReversePermuteExt permutes a in-place by bit-reversed indices.
func bitReversePermuteExt(a []ExtElem, logN int) {
	n := uint32(len(a))
	for i := uint32(0); i < n; i++ {
		j := BitReverse(i, logN)
		if i < j {
			a[i], a[j] = a[j], a[i]
		}
	}
}

// NTTBase performs an in-place radix-2 Number Theoretic Transform over F_p.
// len(a) must be a power of two <= 2^24. Output is in natural order (a[i] = P(omega^i)).
func NTTBase(a []Elem) bool {
	n := len(a)
	if n == 0 || (n&(n-1)) != 0 {
		return false
	}
	logN := bits.TrailingZeros(uint(n))
	if logN > KoalaBearTwoAdicity {
		return false
	}
	if n == 1 {
		return true
	}
	bitReversePermuteBase(a, logN)
	for s := 1; s <= logN; s++ {
		m := 1 << s
		half := m >> 1
		wM, _ := TwoAdicGenerator(s)
		for k := 0; k < n; k += m {
			w := Elem(1)
			for j := 0; j < half; j++ {
				u := a[k+j]
				t := w.Mul(a[k+j+half])
				a[k+j] = u.Add(t)
				a[k+j+half] = u.Sub(t)
				w = w.Mul(wM)
			}
		}
	}
	return true
}

// INTTBase performs an in-place inverse radix-2 NTT over F_p, recovering polynomial coefficients.
func INTTBase(a []Elem) bool {
	n := len(a)
	if !NTTBase(a) {
		return false
	}
	if n > 1 {
		for i, j := 1, n-1; i < j; i, j = i+1, j-1 {
			a[i], a[j] = a[j], a[i]
		}
		nInv, _ := Elem(uint32(n)).Inv()
		for i := range a {
			a[i] = a[i].Mul(nInv)
		}
	}
	return true
}

// NTTExt performs an in-place radix-2 NTT over KoalaBear^8 using base-field roots of unity.
func NTTExt(a []ExtElem) bool {
	n := len(a)
	if n == 0 || (n&(n-1)) != 0 {
		return false
	}
	logN := bits.TrailingZeros(uint(n))
	if logN > KoalaBearTwoAdicity {
		return false
	}
	if n == 1 {
		return true
	}
	bitReversePermuteExt(a, logN)
	for s := 1; s <= logN; s++ {
		m := 1 << s
		half := m >> 1
		wM, _ := TwoAdicGenerator(s)
		for k := 0; k < n; k += m {
			w := Elem(1)
			for j := 0; j < half; j++ {
				u := a[k+j]
				t := a[k+j+half].ScaleBase(w)
				a[k+j] = u.Add(t)
				a[k+j+half] = u.Sub(t)
				w = w.Mul(wM)
			}
		}
	}
	return true
}

// INTTExt performs an in-place inverse radix-2 NTT over KoalaBear^8.
func INTTExt(a []ExtElem) bool {
	n := len(a)
	if !NTTExt(a) {
		return false
	}
	if n > 1 {
		for i, j := 1, n-1; i < j; i, j = i+1, j-1 {
			a[i], a[j] = a[j], a[i]
		}
		nInv, _ := Elem(uint32(n)).Inv()
		for i := range a {
			a[i] = a[i].ScaleBase(nInv)
		}
	}
	return true
}

// CosetLDEBase evaluates a degree-<len(coeffs) base-field polynomial on the shifted coset
// D_LDE = {shift * g^j : j = 0 .. M-1} where M = len(coeffs) << logBlowup, writing natural-order
// evaluations into out (len(out) == M).
func CosetLDEBase(coeffs []Elem, shift Elem, logBlowup int, out []Elem) bool {
	n := len(coeffs)
	m := n << uint(logBlowup)
	if n == 0 || (n&(n-1)) != 0 || logBlowup < 0 || len(out) != m {
		return false
	}
	clear(out)
	sPow := Elem(1)
	for i := 0; i < n; i++ {
		out[i] = coeffs[i].Mul(sPow)
		sPow = sPow.Mul(shift)
	}
	return NTTBase(out)
}

// CosetLDEExt evaluates a degree-<len(coeffs) extension-field polynomial on D_LDE = shift * G.
func CosetLDEExt(coeffs []ExtElem, shift Elem, logBlowup int, out []ExtElem) bool {
	n := len(coeffs)
	m := n << uint(logBlowup)
	if n == 0 || (n&(n-1)) != 0 || logBlowup < 0 || len(out) != m {
		return false
	}
	clear(out)
	sPow := Elem(1)
	for i := 0; i < n; i++ {
		out[i] = coeffs[i].ScaleBase(sPow)
		sPow = sPow.Mul(shift)
	}
	return NTTExt(out)
}

// KummerBarycentric is a 0-heap-alloc stack context for fast OOD barycentric evaluation on H
// at z in KoalaBear^8 \ H, exploiting Gal(F_{p^8}/F_p) = <u -> zeta_8 * u> so that
// (z - T)^-1 = M_z(T)^-1 * Adj_z(T) with M_z(T) in F_p[T] (reducing inversions from E to F_p!).
type KummerBarycentric struct {
	N         int
	Omega     Elem
	ScaleZHN  ExtElem    // (z^N - 1) / N
	Mz        [9]Elem    // degree-8 norm polynomial M_z(T) in F_p[T]
	Adj       [8]ExtElem // degree-7 adjoint polynomial Adj_z(T) = sum_{d=0}^7 Adj[d] * T^d in E[T]
}

// InitKummerBarycentric initializes a stack-only KummerBarycentric evaluator at z for domain size 2^logN.
// Returns false if logN is invalid or z lies in H (z^N == 1).
func InitKummerBarycentric(kb *KummerBarycentric, z ExtElem, logN int) bool {
	omega, ok := TwoAdicGenerator(logN)
	if !ok {
		return false
	}
	n := 1 << uint(logN)
	zPowN := z.Pow(uint64(n))
	zh := zPowN.Sub(ExtOne())
	if zh.IsZero() {
		return false
	}
	nInv, ok := Elem(uint32(n)).Inv()
	if !ok {
		return false
	}

	// Primitive 8th root of unity zeta_8 in F_p.
	zeta8, _ := TwoAdicGenerator(3)

	// Compute the 8 Galois conjugates sigma_m(z)_j = z_j * zeta_8^(m*j) for m = 0..7.
	var conjs [8]ExtElem
	conjs[0] = z
	zPowM := Elem(1)
	for m := 1; m < 8; m++ {
		zPowM = zPowM.Mul(zeta8)
		cur := Elem(1)
		for j := 0; j < 8; j++ {
			conjs[m][j] = z[j].Mul(cur)
			cur = cur.Mul(zPowM)
		}
	}

	// Build Adj_z(T) = prod_{m=1}^7 (conjs[m] - T) in E[T].
	var poly [9]ExtElem
	poly[0] = ExtOne()
	deg := 0
	for m := 1; m < 8; m++ {
		cm := conjs[m]
		for d := deg; d >= 0; d-- {
			coeff := poly[d]
			poly[d+1] = poly[d+1].Sub(coeff)
			poly[d] = coeff.Mul(cm)
		}
		deg++
	}
	for d := 0; d < 8; d++ {
		kb.Adj[d] = poly[d]
	}

	// Multiply Adj_z(T) by (z - T) to obtain M_z(T) in F_p[T].
	var mzExt [9]ExtElem
	for d := 0; d < 8; d++ {
		mzExt[d] = mzExt[d].Add(kb.Adj[d].Mul(z))
		mzExt[d+1] = mzExt[d+1].Sub(kb.Adj[d])
	}
	for d := 0; d < 9; d++ {
		kb.Mz[d] = mzExt[d][0]
	}
	kb.N = n
	kb.Omega = omega
	kb.ScaleZHN = zh.ScaleBase(nInv)
	return true
}

// EvalMz evaluates the base-field norm polynomial M_z(x) in F_p for x in F_p.
func (kb *KummerBarycentric) EvalMz(x Elem) Elem {
	acc := kb.Mz[8]
	for d := 7; d >= 0; d-- {
		acc = acc.Mul(x).Add(kb.Mz[d])
	}
	return acc
}

// LagrangeKernelFromInv returns (omega^r / (z - omega^r)) given x = omega^r and mzInv = M_z(x)^-1.
// Multiply the result by kb.ScaleZHN to obtain L_r(z).
func (kb *KummerBarycentric) LagrangeKernelFromInv(x, mzInv Elem) ExtElem {
	// x * (z - x)^-1 = (x * mzInv) * sum_{d=0}^7 Adj[d] * x^d
	var out ExtElem
	scale := x.Mul(mzInv)
	for d := 0; d < 8; d++ {
		out = out.Add(kb.Adj[d].ScaleBase(scale))
		scale = scale.Mul(x)
	}
	return out
}

// EvalLagrangeAt returns L_r(z) = ((z^N - 1)/N) * omega^r / (z - omega^r) for a single row r (0 allocs).
func (kb *KummerBarycentric) EvalLagrangeAt(r int) (ExtElem, bool) {
	x := kb.Omega.Pow(uint64(r))
	mz := kb.EvalMz(x)
	mzInv, ok := mz.Inv()
	if !ok {
		return ExtElem{}, false
	}
	return kb.ScaleZHN.Mul(kb.LagrangeKernelFromInv(x, mzInv)), true
}

// DegreeShaver precomputes the exact K x K inverse Vandermonde tail operator so the prover can
// solve for the final K unconstrained tail rows (N-K .. N-1) to zero out the top K polynomial
// coefficients (X^{N-K} .. X^{N-1}), enforcing deg(T_j) <= N - K - 1 while preserving all
// deterministic circuit rows and independent crypto/rand zero-knowledge randomizer rows.
type DegreeShaver struct {
	N      int
	K      int
	InvMat []Elem // K x K row-major matrix mapping current top-K INTT coeffs (with tail=0) to -tail[0..K-1]
}

// NewDegreeShaver constructs a DegreeShaver for domain size 2^logN and shave count K (0 <= K < N).
func NewDegreeShaver(logN, k int) *DegreeShaver {
	n := 1 << uint(logN)
	if k <= 0 {
		return &DegreeShaver{N: n, K: 0}
	}
	omega, ok := TwoAdicGenerator(logN)
	if !ok || k >= n {
		panic("zkverify: invalid DegreeShaver parameters")
	}
	omegaInv, _ := omega.Inv()
	nInv, _ := Elem(uint32(n)).Inv()

	// In INTT, coeff[N - K + r] = (1/N) * sum_{m=0}^{N-1} eval[m] * omega^{-m * (N - K + r)}.
	// For tail rows m = N - K + c (c = 0..K-1), matrix entry M[r, c] = (1/N) * omega^{-(N - K + c)*(N - K + r)}.
	mat := make([]Elem, k*k)
	inv := make([]Elem, k*k)
	for r := 0; r < k; r++ {
		inv[r*k+r] = 1
		freq := uint64(n - k + r)
		for c := 0; c < k; c++ {
			pos := uint64(n - k + c)
			exp := (pos * freq) % uint64(n)
			mat[r*k+c] = nInv.Mul(omegaInv.Pow(exp))
		}
	}

	// Gauss-Jordan elimination over F_p.
	for col := 0; col < k; col++ {
		pivot := -1
		for row := col; row < k; row++ {
			if mat[row*k+col] != 0 {
				pivot = row
				break
			}
		}
		if pivot < 0 {
			panic("zkverify: singular Vandermonde tail block")
		}
		if pivot != col {
			for j := 0; j < k; j++ {
				mat[col*k+j], mat[pivot*k+j] = mat[pivot*k+j], mat[col*k+j]
				inv[col*k+j], inv[pivot*k+j] = inv[pivot*k+j], inv[col*k+j]
			}
		}
		pInv, _ := mat[col*k+col].Inv()
		for j := 0; j < k; j++ {
			mat[col*k+j] = mat[col*k+j].Mul(pInv)
			inv[col*k+j] = inv[col*k+j].Mul(pInv)
		}
		for row := 0; row < k; row++ {
			if row == col {
				continue
			}
			factor := mat[row*k+col]
			if factor == 0 {
				continue
			}
			for j := 0; j < k; j++ {
				mat[row*k+j] = mat[row*k+j].Sub(factor.Mul(mat[col*k+j]))
				inv[row*k+j] = inv[row*k+j].Sub(factor.Mul(inv[col*k+j]))
			}
		}
	}
	return &DegreeShaver{N: n, K: k, InvMat: inv}
}

// ShaveColumn solves for evals[N-K .. N-1] in-place and returns the resulting INTT polynomial
// coefficients coeffs[0 .. N-1] with coeffs[N-K .. N-1] == 0.
func (ds *DegreeShaver) ShaveColumn(evals []Elem, coeffsOut []Elem) {
	n, k := ds.N, ds.K
	if k == 0 {
		copy(coeffsOut, evals)
		INTTBase(coeffsOut)
		return
	}
	for c := 0; c < k; c++ {
		evals[n-k+c] = 0
	}
	copy(coeffsOut, evals)
	INTTBase(coeffsOut)

	// Solve M * tail = -topCoeffs => tail[c] = -sum_{r=0}^{K-1} InvMat[c, r] * coeffsOut[N-K+r].
	const p = uint64(KoalaBearPrime)
	for c := 0; c < k; c++ {
		var acc uint64
		rowOff := c * k
		for r := 0; r < k; r++ {
			acc = (acc + uint64(ds.InvMat[rowOff+r])*uint64(coeffsOut[n-k+r])) % p
		}
		evals[n-k+c] = Elem(acc).Neg()
	}
	copy(coeffsOut, evals)
	INTTBase(coeffsOut)
}
