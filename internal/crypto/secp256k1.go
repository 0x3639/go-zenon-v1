package crypto

import (
	"crypto/hmac"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"math/bits"
)

var (
	ErrInvalidSecp256k1Pubkey    = errors.New("crypto: invalid secp256k1 public key")
	ErrInvalidSecp256k1Scalar    = errors.New("crypto: invalid secp256k1 scalar")
	ErrInvalidSecp256k1Signature = errors.New("crypto: invalid secp256k1 signature")
	ErrInvalidSecp256k1Digest    = errors.New("crypto: invalid secp256k1 32-byte digest")
)

const secpPC uint64 = 0x1000003d1 // 2^256 - p = 2^32 + 977

var (
	// p = 2^256 - 2^32 - 977
	secpP = [4]uint64{
		0xfffffffefffffc2f,
		0xffffffffffffffff,
		0xffffffffffffffff,
		0xffffffffffffffff,
	}

	// p - 2 (for Fermat inversion mod p)
	secpPm2 = [4]uint64{
		0xfffffffefffffc2d,
		0xffffffffffffffff,
		0xffffffffffffffff,
		0xffffffffffffffff,
	}

	// (p + 1) / 4 (for square root mod p, since p ≡ 3 mod 4)
	secpPPlus1Div4 = [4]uint64{
		0xffffffffbfffff0c,
		0xffffffffffffffff,
		0xffffffffffffffff,
		0x3fffffffffffffff,
	}

	// Curve order n
	secpN = [4]uint64{
		0xbfd25e8cd0364141,
		0xbaaedce6af48a03b,
		0xfffffffffffffffe,
		0xffffffffffffffff,
	}

	// n - 2 (for Fermat inversion mod n)
	secpNm2 = [4]uint64{
		0xbfd25e8cd036413f,
		0xbaaedce6af48a03b,
		0xfffffffffffffffe,
		0xffffffffffffffff,
	}

	// floor(n / 2)
	secpHalfN = [4]uint64{
		0xdfe92f46681b20a0,
		0x5d576e7357a4501d,
		0xffffffffffffffff,
		0x7fffffffffffffff,
	}

	// 2^256 - n (129-bit constant)
	secpNC = [3]uint64{
		0x402da1732fc9bebf,
		0x4551231950b75fc4,
		0x0000000000000001,
	}

	// Generator G = (Gx, Gy)
	secpGx = feSecp{
		0x59f2815b16f81798,
		0x029bfcdb2dce28d9,
		0x55a06295ce870b07,
		0x79be667ef9dcbbac,
	}
	secpGy = feSecp{
		0x9c47d08ffb10d4b8,
		0xfd17b448a6855419,
		0x5da4fbfc0e1108a8,
		0x483ada7726a3c465,
	}

	feSecpZero  = feSecp{0, 0, 0, 0}
	feSecpOne   = feSecp{1, 0, 0, 0}
	feSecpSeven = feSecp{7, 0, 0, 0}
)

// feSecp represents a canonical element of F_p (0 <= x < p) in 4 little-endian uint64 limbs.
type feSecp [4]uint64

// scSecp represents a canonical scalar mod n (0 <= x < n) in 4 little-endian uint64 limbs.
type scSecp [4]uint64

func cmp256(a, b [4]uint64) int {
	for i := 3; i >= 0; i-- {
		if a[i] < b[i] {
			return -1
		}
		if a[i] > b[i] {
			return 1
		}
	}
	return 0
}

func isZero256(a [4]uint64) bool {
	return (a[0] | a[1] | a[2] | a[3]) == 0
}

func add256(a, b [4]uint64) ([4]uint64, uint64) {
	var r [4]uint64
	var c uint64
	r[0], c = bits.Add64(a[0], b[0], 0)
	r[1], c = bits.Add64(a[1], b[1], c)
	r[2], c = bits.Add64(a[2], b[2], c)
	r[3], c = bits.Add64(a[3], b[3], c)
	return r, c
}

func sub256(a, b [4]uint64) ([4]uint64, uint64) {
	var r [4]uint64
	var bw uint64
	r[0], bw = bits.Sub64(a[0], b[0], 0)
	r[1], bw = bits.Sub64(a[1], b[1], bw)
	r[2], bw = bits.Sub64(a[2], b[2], bw)
	r[3], bw = bits.Sub64(a[3], b[3], bw)
	return r, bw
}

func mul256x256(a, b [4]uint64) [8]uint64 {
	var t [8]uint64
	for i := 0; i < 4; i++ {
		var carry uint64
		for j := 0; j < 4; j++ {
			hi, lo := bits.Mul64(a[i], b[j])
			lo, c1 := bits.Add64(lo, t[i+j], 0)
			lo, c2 := bits.Add64(lo, carry, 0)
			t[i+j] = lo
			carry = hi + c1 + c2
		}
		t[i+4] = carry
	}
	return t
}

func fromBE32(b []byte) [4]uint64 {
	_ = b[31]
	return [4]uint64{
		binary.BigEndian.Uint64(b[24:32]),
		binary.BigEndian.Uint64(b[16:24]),
		binary.BigEndian.Uint64(b[8:16]),
		binary.BigEndian.Uint64(b[0:8]),
	}
}

func toBE32(a [4]uint64) [32]byte {
	var out [32]byte
	binary.BigEndian.PutUint64(out[0:8], a[3])
	binary.BigEndian.PutUint64(out[8:16], a[2])
	binary.BigEndian.PutUint64(out[16:24], a[1])
	binary.BigEndian.PutUint64(out[24:32], a[0])
	return out
}

func bit256(a [4]uint64, idx int) uint64 {
	return (a[idx>>6] >> uint(idx&63)) & 1
}

// fe256CMov sets *dst = *src iff choice&1 == 1 in constant time without branching.
func fe256CMov(dst, src *[4]uint64, choice uint64) {
	mask := -(choice & 1)
	dst[0] ^= mask & (dst[0] ^ src[0])
	dst[1] ^= mask & (dst[1] ^ src[1])
	dst[2] ^= mask & (dst[2] ^ src[2])
	dst[3] ^= mask & (dst[3] ^ src[3])
}

// ctIsZero256 returns 1 if a == 0 and 0 otherwise without branching.
func ctIsZero256(a [4]uint64) uint64 {
	v := a[0] | a[1] | a[2] | a[3]
	return ((v | -v) >> 63) ^ 1
}

// --- Field F_p arithmetic ---

func feSecpFromBE32(b []byte) (feSecp, bool) {
	v := fromBE32(b)
	if cmp256(v, secpP) >= 0 {
		return feSecpZero, false
	}
	return feSecp(v), true
}

func feSecpAdd(a, b feSecp) feSecp {
	s, c := add256(a, b)
	s2, bw := sub256(s, secpP)
	fe256CMov(&s, &s2, c|(bw^1))
	return feSecp(s)
}

func feSecpSub(a, b feSecp) feSecp {
	d, bw := sub256(a, b)
	d2, _ := add256(d, secpP)
	fe256CMov(&d, &d2, bw)
	return feSecp(d)
}

func feSecpNeg(a feSecp) feSecp {
	return feSecpSub(feSecpZero, a)
}

func feSecpMul(a, b feSecp) feSecp {
	t := mul256x256(a, b)

	// u[0..4] = t[0..3] + t[4..7] * secpPC
	var u [5]uint64
	var carry uint64
	for i := 0; i < 4; i++ {
		hi, lo := bits.Mul64(t[i+4], secpPC)
		lo, c1 := bits.Add64(lo, t[i], 0)
		lo, c2 := bits.Add64(lo, carry, 0)
		u[i] = lo
		carry = hi + c1 + c2
	}
	u[4] = carry

	// Reduce u[4] * secpPC into u[0..3] without secret-dependent branches.
	hi, lo := bits.Mul64(u[4], secpPC)
	r, c := add256([4]uint64{u[0], u[1], u[2], u[3]}, [4]uint64{lo, hi, 0, 0})
	r1, _ := add256(r, [4]uint64{secpPC, 0, 0, 0})
	fe256CMov(&r, &r1, c)
	r2, bw := sub256(r, secpP)
	fe256CMov(&r, &r2, bw^1)
	return feSecp(r)
}

func feSecpSqr(a feSecp) feSecp {
	return feSecpMul(a, a)
}

func feSecpPow(base feSecp, exp [4]uint64) feSecp {
	res := feSecpOne
	cur := base
	for i := 0; i < 256; i++ {
		if bit256(exp, i) == 1 {
			res = feSecpMul(res, cur)
		}
		cur = feSecpSqr(cur)
	}
	return res
}

func feSecpInv(a feSecp) feSecp {
	return feSecpPow(a, secpPm2)
}

func feSecpSqrt(a feSecp) (feSecp, bool) {
	y := feSecpPow(a, secpPPlus1Div4)
	if feSecpSqr(y) != a {
		return feSecpZero, false
	}
	return y, true
}

func (a feSecp) isZero() bool {
	return isZero256(a)
}

func (a feSecp) isOdd() bool {
	return a[0]&1 == 1
}

// --- Scalar F_n arithmetic ---

func scSecpReduce256(v [4]uint64) scSecp {
	v2, bw := sub256(v, secpN)
	fe256CMov(&v, &v2, bw^1)
	return scSecp(v)
}

func scSecpFromBE32Strict(b []byte) (scSecp, bool) {
	v := fromBE32(b)
	if isZero256(v) || cmp256(v, secpN) >= 0 {
		return scSecp{}, false
	}
	return scSecp(v), true
}

func scSecpAdd(a, b scSecp) scSecp {
	s, c := add256(a, b)
	s2, bw := sub256(s, secpN)
	fe256CMov(&s, &s2, c|(bw^1))
	return scSecp(s)
}

func scSecpNeg(a scSecp) scSecp {
	r, _ := sub256(secpN, a)
	var zero [4]uint64
	fe256CMov(&r, &zero, ctIsZero256(a))
	return scSecp(r)
}

func scSecpMul(a, b scSecp) scSecp {
	t := mul256x256(a, b)

	// Step 1: u[0..6] = t[0..3] + t[4..7] * secpNC
	var u [7]uint64
	copy(u[:4], t[:4])
	for i := 0; i < 4; i++ {
		var carry uint64
		for j := 0; j < 3; j++ {
			hi, lo := bits.Mul64(t[i+4], secpNC[j])
			lo, c1 := bits.Add64(lo, u[i+j], 0)
			lo, c2 := bits.Add64(lo, carry, 0)
			u[i+j] = lo
			carry = hi + c1 + c2
		}
		for k := i + 3; k < 7; k++ {
			u[k], carry = bits.Add64(u[k], carry, 0)
		}
	}

	// Step 2: v[0..4] = u[0..3] + u[4..6] * secpNC
	var v [5]uint64
	copy(v[:4], u[:4])
	for i := 0; i < 3; i++ {
		var carry uint64
		for j := 0; j < 3; j++ {
			hi, lo := bits.Mul64(u[i+4], secpNC[j])
			lo, c1 := bits.Add64(lo, v[i+j], 0)
			lo, c2 := bits.Add64(lo, carry, 0)
			v[i+j] = lo
			carry = hi + c1 + c2
		}
		for k := i + 3; k < 5; k++ {
			v[k], carry = bits.Add64(v[k], carry, 0)
		}
	}

	// Step 3: w[0..3] + c = v[0..3] + v[4] * secpNC (always < 2*secpN; branchless final reduction)
	var p3 [4]uint64
	var carry uint64
	for j := 0; j < 3; j++ {
		hi, lo := bits.Mul64(v[4], secpNC[j])
		lo, c1 := bits.Add64(lo, carry, 0)
		p3[j] = lo
		carry = hi + c1
	}
	p3[3] = carry

	w, c := add256([4]uint64{v[0], v[1], v[2], v[3]}, p3)
	w2, bw := sub256(w, secpN)
	fe256CMov(&w, &w2, c|(bw^1))
	return scSecp(w)
}

func scSecpPow(base scSecp, exp [4]uint64) scSecp {
	res := scSecp{1, 0, 0, 0}
	cur := base
	for i := 0; i < 256; i++ {
		if bit256(exp, i) == 1 {
			res = scSecpMul(res, cur)
		}
		cur = scSecpMul(cur, cur)
	}
	return res
}

func scSecpInv(a scSecp) scSecp {
	return scSecpPow(a, secpNm2)
}

// --- Jacobian curve operations on y^2 = x^3 + 7 ---

type affPoint struct {
	x, y feSecp
}

type jacPoint struct {
	x, y, z feSecp
}

// jacPointCMov sets *dst = *src iff choice&1 == 1 in constant time without branching.
func jacPointCMov(dst, src *jacPoint, choice uint64) {
	fe256CMov((*[4]uint64)(&dst.x), (*[4]uint64)(&src.x), choice)
	fe256CMov((*[4]uint64)(&dst.y), (*[4]uint64)(&src.y), choice)
	fe256CMov((*[4]uint64)(&dst.z), (*[4]uint64)(&src.z), choice)
}

func jacFromAffine(x, y feSecp) jacPoint {
	return jacPoint{x: x, y: y, z: feSecpOne}
}

func (p jacPoint) isInfinity() bool {
	return p.z.isZero()
}

func (p jacPoint) toAffine() (feSecp, feSecp, bool) {
	if p.isInfinity() {
		return feSecpZero, feSecpZero, false
	}
	zInv := feSecpInv(p.z)
	zInv2 := feSecpSqr(zInv)
	zInv3 := feSecpMul(zInv2, zInv)
	return feSecpMul(p.x, zInv2), feSecpMul(p.y, zInv3), true
}

// jacDouble doubles p in Jacobian coordinates without secret-dependent branches.
// When p is infinity (z == 0) or y == 0, z3 = 2*y*z = 0 preserves infinity naturally.
func jacDouble(p jacPoint) jacPoint {
	a := feSecpSqr(p.x)
	b := feSecpSqr(p.y)
	c := feSecpSqr(b)

	xb := feSecpAdd(p.x, b)
	d := feSecpSub(feSecpSub(feSecpSqr(xb), a), c)
	d = feSecpAdd(d, d)

	e := feSecpAdd(feSecpAdd(a, a), a)
	f := feSecpSqr(e)

	x3 := feSecpSub(f, feSecpAdd(d, d))

	c8 := feSecpAdd(c, c)
	c8 = feSecpAdd(c8, c8)
	c8 = feSecpAdd(c8, c8)
	y3 := feSecpSub(feSecpMul(e, feSecpSub(d, x3)), c8)

	yz := feSecpMul(p.y, p.z)
	z3 := feSecpAdd(yz, yz)

	return jacPoint{x: x3, y: y3, z: z3}
}

// jacAddMixed computes p1 + p2 for a valid affine curve point p2 in constant time
// (handling p1 == O, p1 == p2, and p1 == -p2 branchlessly via jacPointCMov).
func jacAddMixed(p1 jacPoint, p2 affPoint) jacPoint {
	z1z1 := feSecpSqr(p1.z)
	u2 := feSecpMul(p2.x, z1z1)
	s2 := feSecpMul(p2.y, feSecpMul(p1.z, z1z1))

	h := feSecpSub(u2, p1.x)
	r := feSecpSub(s2, p1.y)

	hh := feSecpSqr(h)
	hhh := feSecpMul(h, hh)
	u1hh := feSecpMul(p1.x, hh)

	x3 := feSecpSub(feSecpSub(feSecpSqr(r), hhh), feSecpAdd(u1hh, u1hh))
	y3 := feSecpSub(feSecpMul(r, feSecpSub(u1hh, x3)), feSecpMul(p1.y, hhh))
	z3 := feSecpMul(h, p1.z)

	out := jacPoint{x: x3, y: y3, z: z3}

	// If p1 == p2 (Z1 != 0, H == 0, R == 0), select 2*p2; if p1 == -p2 (H == 0, R != 0),
	// z3 = h * p1.z is already 0 (infinity).
	z1Zero := ctIsZero256(p1.z)
	hZero := ctIsZero256(h)
	rZero := ctIsZero256(r)
	dbl := jacDouble(jacFromAffine(p2.x, p2.y))
	jacPointCMov(&out, &dbl, (z1Zero^1)&hZero&rZero)

	// If p1 is infinity (Z1 == 0), p1 + p2 = p2.
	aff := jacFromAffine(p2.x, p2.y)
	jacPointCMov(&out, &aff, z1Zero)
	return out
}

func jacAdd(p1, p2 jacPoint) jacPoint {
	if p1.isInfinity() {
		return p2
	}
	if p2.isInfinity() {
		return p1
	}

	z1z1 := feSecpSqr(p1.z)
	z2z2 := feSecpSqr(p2.z)
	u1 := feSecpMul(p1.x, z2z2)
	u2 := feSecpMul(p2.x, z1z1)
	s1 := feSecpMul(p1.y, feSecpMul(p2.z, z2z2))
	s2 := feSecpMul(p2.y, feSecpMul(p1.z, z1z1))

	h := feSecpSub(u2, u1)
	r := feSecpSub(s2, s1)
	if h.isZero() {
		if r.isZero() {
			return jacDouble(p1)
		}
		return jacPoint{}
	}

	hh := feSecpSqr(h)
	hhh := feSecpMul(h, hh)
	u1hh := feSecpMul(u1, hh)

	x3 := feSecpSub(feSecpSub(feSecpSqr(r), hhh), feSecpAdd(u1hh, u1hh))
	y3 := feSecpSub(feSecpMul(r, feSecpSub(u1hh, x3)), feSecpMul(s1, hhh))
	z3 := feSecpMul(h, feSecpMul(p1.z, p2.z))

	return jacPoint{x: x3, y: y3, z: z3}
}

func jacAddAffine(p1 jacPoint, x2, y2 feSecp) jacPoint {
	if p1.isInfinity() {
		return jacFromAffine(x2, y2)
	}
	z1z1 := feSecpSqr(p1.z)
	u2 := feSecpMul(x2, z1z1)
	s2 := feSecpMul(y2, feSecpMul(p1.z, z1z1))

	h := feSecpSub(u2, p1.x)
	r := feSecpSub(s2, p1.y)
	if h.isZero() {
		if r.isZero() {
			return jacDouble(p1)
		}
		return jacPoint{}
	}

	hh := feSecpSqr(h)
	hhh := feSecpMul(h, hh)
	u1hh := feSecpMul(p1.x, hh)

	x3 := feSecpSub(feSecpSub(feSecpSqr(r), hhh), feSecpAdd(u1hh, u1hh))
	y3 := feSecpSub(feSecpMul(r, feSecpSub(u1hh, x3)), feSecpMul(p1.y, hhh))
	z3 := feSecpMul(h, p1.z)

	return jacPoint{x: x3, y: y3, z: z3}
}

// jacScalarMultAffine computes [k](px, py) in constant time across all 256 scalar bits
// without secret-bit or leading-zero branches.
func jacScalarMultAffine(k scSecp, px, py feSecp) jacPoint {
	p := affPoint{x: px, y: py}
	var res jacPoint
	for i := 255; i >= 0; i-- {
		res = jacDouble(res)
		cand := jacAddMixed(res, p)
		jacPointCMov(&res, &cand, bit256(k, i))
	}
	return res
}

func jacScalarBaseMult(k scSecp) jacPoint {
	return jacScalarMultAffine(k, secpGx, secpGy)
}

// jacMulAdd computes [u1]G + [u2]P using Shamir's trick.
func jacMulAdd(u1, u2 scSecp, px, py feSecp) jacPoint {
	gp := jacAddAffine(jacFromAffine(secpGx, secpGy), px, py)
	var r jacPoint
	for i := 255; i >= 0; i-- {
		r = jacDouble(r)
		b1 := bit256(u1, i)
		b2 := bit256(u2, i)
		switch (b1 << 1) | b2 {
		case 1:
			r = jacAddAffine(r, px, py)
		case 2:
			r = jacAddAffine(r, secpGx, secpGy)
		case 3:
			r = jacAdd(r, gp)
		}
	}
	return r
}

func secpLiftXParity(x feSecp, odd bool) (feSecp, bool) {
	if x.isZero() {
		return feSecpZero, false
	}
	x2 := feSecpSqr(x)
	rhs := feSecpAdd(feSecpMul(x2, x), feSecpSeven)
	y, ok := feSecpSqrt(rhs)
	if !ok {
		return feSecpZero, false
	}
	if y.isOdd() != odd {
		y = feSecpNeg(y)
	}
	return y, true
}

func secpIsOnCurve(x, y feSecp) bool {
	if x.isZero() || y.isZero() {
		return false
	}
	lhs := feSecpSqr(y)
	rhs := feSecpAdd(feSecpMul(feSecpSqr(x), x), feSecpSeven)
	return lhs == rhs
}

// --- Public secp256k1 API ---

// DecompressPubkeyCoords decompresses a 33-byte SEC1 compressed secp256k1 public key
// into canonical 32-byte big-endian (X, Y) coordinates.
func DecompressPubkeyCoords(pub33 []byte) (xBytes, yBytes [32]byte, err error) {
	if len(pub33) != 33 || (pub33[0] != 0x02 && pub33[0] != 0x03) {
		return xBytes, yBytes, ErrInvalidSecp256k1Pubkey
	}
	x, ok := feSecpFromBE32(pub33[1:33])
	if !ok || x.isZero() {
		return xBytes, yBytes, ErrInvalidSecp256k1Pubkey
	}
	y, ok := secpLiftXParity(x, pub33[0]&1 == 1)
	if !ok {
		return xBytes, yBytes, ErrInvalidSecp256k1Pubkey
	}
	return toBE32(x), toBE32(y), nil
}

// DecompressPubkey decompresses a 33-byte compressed secp256k1 public key into a
// 65-byte padded uncompressed key (0x04 || BE_32(X) || BE_32(Y)).
func DecompressPubkey(pub33 []byte) ([65]byte, error) {
	var out [65]byte
	x, y, err := DecompressPubkeyCoords(pub33)
	if err != nil {
		return out, err
	}
	out[0] = 0x04
	copy(out[1:33], x[:])
	copy(out[33:65], y[:])
	return out, nil
}

// DecompressPubkeyLegacyMinimal decompresses a 33-byte compressed secp256k1 public key
// into the pre-DynamicPlasma PR #347 minimal big-endian format (0x04 || MinimalBE(X) || MinimalBE(Y)).
func DecompressPubkeyLegacyMinimal(pub33 []byte) ([]byte, error) {
	x, y, err := DecompressPubkeyCoords(pub33)
	if err != nil {
		return nil, err
	}
	xm := trimLeadingZeros32(x[:])
	ym := trimLeadingZeros32(y[:])
	out := make([]byte, 1+len(xm)+len(ym))
	out[0] = 0x04
	copy(out[1:], xm)
	copy(out[1+len(xm):], ym)
	return out, nil
}

func trimLeadingZeros32(b []byte) []byte {
	i := 0
	for i < len(b) && b[i] == 0 {
		i++
	}
	return b[i:]
}

// ValidateNodeID64 validates a 64-byte secp256k1 NodeID (BE_32(X) || BE_32(Y))
// ensuring 0 < X < p, 0 < Y < p, and Y^2 ≡ X^3 + 7 (mod p).
func ValidateNodeID64(pub64 []byte) error {
	if len(pub64) != 64 {
		return ErrInvalidSecp256k1Pubkey
	}
	x, okX := feSecpFromBE32(pub64[0:32])
	y, okY := feSecpFromBE32(pub64[32:64])
	if !okX || !okY || !secpIsOnCurve(x, y) {
		return ErrInvalidSecp256k1Pubkey
	}
	return nil
}

// ValidateUncompressed65 validates a 65-byte uncompressed secp256k1 public key (0x04 || X || Y).
func ValidateUncompressed65(pub65 []byte) error {
	if len(pub65) != 65 || pub65[0] != 0x04 {
		return ErrInvalidSecp256k1Pubkey
	}
	return ValidateNodeID64(pub65[1:65])
}

// CompressPubkeyCoords validates (X, Y) on secp256k1 and returns the 33-byte compressed key.
func CompressPubkeyCoords(xBytes, yBytes [32]byte) ([33]byte, error) {
	var out [33]byte
	x, okX := feSecpFromBE32(xBytes[:])
	y, okY := feSecpFromBE32(yBytes[:])
	if !okX || !okY || !secpIsOnCurve(x, y) {
		return out, ErrInvalidSecp256k1Pubkey
	}
	out[0] = 0x02 + byte(y[0]&1)
	copy(out[1:33], xBytes[:])
	return out, nil
}

// CompressPubkey validates a 65-byte uncompressed secp256k1 public key and returns its 33-byte compressed form.
func CompressPubkey(pub65 []byte) ([33]byte, error) {
	var out [33]byte
	if err := ValidateUncompressed65(pub65); err != nil {
		return out, err
	}
	out[0] = 0x02 + (pub65[64] & 1)
	copy(out[1:33], pub65[1:33])
	return out, nil
}

// ScalarBaseMult computes [k]G as a 65-byte uncompressed secp256k1 public key, rejecting k == 0 or k >= n.
func ScalarBaseMult(k [32]byte) ([65]byte, error) {
	var out [65]byte
	sc, ok := scSecpFromBE32Strict(k[:])
	if !ok {
		return out, ErrInvalidSecp256k1Scalar
	}
	x, y, ok := jacScalarBaseMult(sc).toAffine()
	if !ok {
		return out, ErrInvalidSecp256k1Scalar
	}
	xb := toBE32(x)
	yb := toBE32(y)
	out[0] = 0x04
	copy(out[1:33], xb[:])
	copy(out[33:65], yb[:])
	return out, nil
}

// ScalarBaseMultCompressed computes [k]G as a 33-byte compressed secp256k1 public key, rejecting k == 0 or k >= n.
func ScalarBaseMultCompressed(k [32]byte) ([33]byte, error) {
	var out [33]byte
	pub65, err := ScalarBaseMult(k)
	if err != nil {
		return out, err
	}
	out[0] = 0x02 + (pub65[64] & 1)
	copy(out[1:33], pub65[1:33])
	return out, nil
}

// ECDHX computes the 32-byte big-endian X coordinate of [priv]pub65 for RLPx ECIES key agreement.
func ECDHX(priv [32]byte, pub65 []byte) ([32]byte, error) {
	var out [32]byte
	sc, ok := scSecpFromBE32Strict(priv[:])
	if !ok {
		return out, ErrInvalidSecp256k1Scalar
	}
	if err := ValidateUncompressed65(pub65); err != nil {
		return out, err
	}
	px, _ := feSecpFromBE32(pub65[1:33])
	py, _ := feSecpFromBE32(pub65[33:65])

	sx, _, ok := jacScalarMultAffine(sc, px, py).toAffine()
	if !ok {
		return out, ErrInvalidSecp256k1Pubkey
	}
	return toBE32(sx), nil
}

// RecoverPubkey recovers the 65-byte uncompressed secp256k1 public key from a 32-byte digest
// and a 65-byte recoverable signature (R[32] || S[32] || V[1]).
// Consensus rule: accepts BOTH low-S and high-S (1 <= s < n) and v in {0, 1, 2, 3}.
func RecoverPubkey(msg32, sig65 []byte) ([65]byte, error) {
	var out [65]byte
	if len(msg32) != 32 {
		return out, ErrInvalidSecp256k1Digest
	}
	if len(sig65) != 65 {
		return out, ErrInvalidSecp256k1Signature
	}

	r, okR := scSecpFromBE32Strict(sig65[0:32])
	s, okS := scSecpFromBE32Strict(sig65[32:64])
	v := sig65[64]
	if !okR || !okS || v > 3 {
		return out, ErrInvalidSecp256k1Signature
	}

	// x = r + (v >> 1) * n
	xRaw := [4]uint64(r)
	if v >= 2 {
		var carry uint64
		xRaw, carry = add256(xRaw, secpN)
		if carry != 0 {
			return out, ErrInvalidSecp256k1Signature
		}
	}
	if cmp256(xRaw, secpP) >= 0 {
		return out, ErrInvalidSecp256k1Signature
	}
	rx := feSecp(xRaw)
	ry, ok := secpLiftXParity(rx, v&1 == 1)
	if !ok {
		return out, ErrInvalidSecp256k1Signature
	}

	e := scSecpReduce256(fromBE32(msg32))
	rInv := scSecpInv(r)
	u1 := scSecpMul(scSecpNeg(e), rInv)
	u2 := scSecpMul(s, rInv)

	qx, qy, ok := jacMulAdd(u1, u2, rx, ry).toAffine()
	if !ok {
		return out, ErrInvalidSecp256k1Signature
	}

	xb := toBE32(qx)
	yb := toBE32(qy)
	out[0] = 0x04
	copy(out[1:33], xb[:])
	copy(out[33:65], yb[:])
	return out, nil
}

// SignRecoverable produces a deterministic RFC 6979 (HMAC-SHA256) low-S recoverable ECDSA
// signature (R[32] || S[32] || V[1] with v in {0..3}) over a 32-byte digest.
func SignRecoverable(msg32, priv32 []byte) ([65]byte, error) {
	var sig [65]byte
	if len(msg32) != 32 {
		return sig, ErrInvalidSecp256k1Digest
	}
	if len(priv32) != 32 {
		return sig, ErrInvalidSecp256k1Scalar
	}
	d, ok := scSecpFromBE32Strict(priv32)
	if !ok {
		return sig, ErrInvalidSecp256k1Scalar
	}

	z := scSecpReduce256(fromBE32(msg32))
	bxH1 := toBE32(z)

	var v [32]byte
	for i := range v {
		v[i] = 0x01
	}
	var kKey [32]byte

	mac := func(key []byte, parts ...[]byte) [32]byte {
		h := hmac.New(sha256.New, key)
		for _, p := range parts {
			_, _ = h.Write(p)
		}
		var out [32]byte
		h.Sum(out[:0])
		return out
	}

	kKey = mac(kKey[:], v[:], []byte{0x00}, priv32, bxH1[:])
	v = mac(kKey[:], v[:])
	kKey = mac(kKey[:], v[:], []byte{0x01}, priv32, bxH1[:])
	v = mac(kKey[:], v[:])

	for {
		v = mac(kKey[:], v[:])
		k, okK := scSecpFromBE32Strict(v[:])
		if okK {
			rx, ry, okPt := jacScalarBaseMult(k).toAffine()
			if okPt {
				recID := byte(ry[0] & 1)
				rRaw := [4]uint64(rx)
				if cmp256(rRaw, secpN) >= 0 {
					rRaw, _ = sub256(rRaw, secpN)
					recID |= 2
				}
				if !isZero256(rRaw) {
					r := scSecp(rRaw)
					kInv := scSecpInv(k)
					s := scSecpMul(kInv, scSecpAdd(z, scSecpMul(r, d)))
					if !isZero256(s) {
						if cmp256(s, secpHalfN) > 0 {
							s = scSecpNeg(s)
							recID ^= 1
						}
						rb := toBE32(r)
						sb := toBE32(s)
						copy(sig[0:32], rb[:])
						copy(sig[32:64], sb[:])
						sig[64] = recID
						return sig, nil
					}
				}
			}
		}
		kKey = mac(kKey[:], v[:], []byte{0x00})
		v = mac(kKey[:], v[:])
	}
}
