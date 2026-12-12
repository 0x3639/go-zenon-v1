package crypto

import (
	"crypto/ed25519"
	"encoding/binary"
	"errors"
	"math/bits"
)

var (
	ErrInvalidEd25519PrivateKey = errors.New("crypto: invalid ed25519 private key length")
	ErrInvalidEd25519Seed       = errors.New("crypto: invalid ed25519 seed length")
	ErrInvalidEd25519Point      = errors.New("crypto: invalid ed25519 point encoding")
	ErrEd25519SmallOrder        = errors.New("crypto: ed25519 point is in small-order subgroup")
)

// VerifyEd25519 verifies an Ed25519 signature using Go stdlib RFC 8032 cofactorless
// verification while safely guarding public key and signature lengths (never panicking).
func VerifyEd25519(pub, msg, sig []byte) bool {
	if len(pub) != ed25519.PublicKeySize || len(sig) != ed25519.SignatureSize {
		return false
	}
	return ed25519.Verify(pub, msg, sig)
}

// SignEd25519 signs msg with a 64-byte Ed25519 private key without panicking on invalid key length.
func SignEd25519(priv, msg []byte) ([64]byte, error) {
	var out [64]byte
	if len(priv) != ed25519.PrivateKeySize {
		return out, ErrInvalidEd25519PrivateKey
	}
	sig := ed25519.Sign(ed25519.PrivateKey(priv), msg)
	copy(out[:], sig)
	return out, nil
}

// Ed25519KeyPairFromSeed derives an Ed25519 public/private keypair from a 32-byte seed.
func Ed25519KeyPairFromSeed(seed []byte) (ed25519.PublicKey, ed25519.PrivateKey, error) {
	if len(seed) != ed25519.SeedSize {
		return nil, nil, ErrInvalidEd25519Seed
	}
	priv := ed25519.NewKeyFromSeed(seed)
	pub := make(ed25519.PublicKey, ed25519.PublicKeySize)
	copy(pub, priv[32:])
	return pub, priv, nil
}

// fe25519 represents an element of GF(2^255 - 19) in radix-2^51 limbs.
type fe25519 [5]uint64

const (
	mask51    uint64 = (1 << 51) - 1
	fourP0    uint64 = 4 * ((1 << 51) - 19)
	fourP1234 uint64 = 4 * ((1 << 51) - 1)
)

var (
	fe25519Zero = fe25519{0, 0, 0, 0, 0}
	fe25519One  = fe25519{1, 0, 0, 0, 0}

	// d = -121665 * 121666^-1 mod (2^255 - 19)
	// = 0x52036cee2b6ffe738cc740797779e89800700a4d4141d8ab75eb4dca135978a3
	ed25519D = fe25519FromLE32([32]byte{
		0xa3, 0x78, 0x59, 0x13, 0xca, 0x4d, 0xeb, 0x75,
		0xab, 0xd8, 0x41, 0x41, 0x4d, 0x0a, 0x70, 0x00,
		0x98, 0xe8, 0x79, 0x77, 0x79, 0x40, 0xc7, 0x8c,
		0x73, 0xfe, 0x6f, 0x2b, 0xee, 0x6c, 0x03, 0x52,
	})

	// sqrt(-1) = 2^((p-1)/4) mod (2^255 - 19)
	// = 0x2b8324804fc1df0b2b4d00993dfbd7a72f431806ad2fe478c4ee1b274a0ea0b0
	ed25519SqrtM1 = fe25519FromLE32([32]byte{
		0xb0, 0xa0, 0x0e, 0x4a, 0x27, 0x1b, 0xee, 0xc4,
		0x78, 0xe4, 0x2f, 0xad, 0x06, 0x18, 0x43, 0x2f,
		0xa7, 0xd7, 0xfb, 0x3d, 0x99, 0x00, 0x4d, 0x2b,
		0x0b, 0xdf, 0xc1, 0x4f, 0x80, 0x24, 0x83, 0x2b,
	})
)

func fe25519FromLE32(b [32]byte) fe25519 {
	var f fe25519
	f[0] = binary.LittleEndian.Uint64(b[0:8]) & mask51
	f[1] = (binary.LittleEndian.Uint64(b[6:14]) >> 3) & mask51
	f[2] = (binary.LittleEndian.Uint64(b[12:20]) >> 6) & mask51
	f[3] = (binary.LittleEndian.Uint64(b[19:27]) >> 1) & mask51
	f[4] = (binary.LittleEndian.Uint64(b[24:32]) >> 12) & mask51
	return fe25519ReduceCanonical(f)
}

func fe25519ReduceWeak(f fe25519) fe25519 {
	c := f[0] >> 51
	f[0] &= mask51
	f[1] += c

	c = f[1] >> 51
	f[1] &= mask51
	f[2] += c

	c = f[2] >> 51
	f[2] &= mask51
	f[3] += c

	c = f[3] >> 51
	f[3] &= mask51
	f[4] += c

	c = f[4] >> 51
	f[4] &= mask51
	f[0] += c * 19

	c = f[0] >> 51
	f[0] &= mask51
	f[1] += c

	return f
}

func fe25519ReduceCanonical(f fe25519) fe25519 {
	f = fe25519ReduceWeak(f)
	f = fe25519ReduceWeak(f)

	q := (f[0] + 19) >> 51
	q = (f[1] + q) >> 51
	q = (f[2] + q) >> 51
	q = (f[3] + q) >> 51
	q = (f[4] + q) >> 51

	f[0] += 19 * q

	c := f[0] >> 51
	f[0] &= mask51
	f[1] += c

	c = f[1] >> 51
	f[1] &= mask51
	f[2] += c

	c = f[2] >> 51
	f[2] &= mask51
	f[3] += c

	c = f[3] >> 51
	f[3] &= mask51
	f[4] += c
	f[4] &= mask51

	return f
}

func fe25519Add(a, b fe25519) fe25519 {
	return fe25519ReduceWeak(fe25519{
		a[0] + b[0],
		a[1] + b[1],
		a[2] + b[2],
		a[3] + b[3],
		a[4] + b[4],
	})
}

func fe25519Sub(a, b fe25519) fe25519 {
	return fe25519ReduceWeak(fe25519{
		a[0] + fourP0 - b[0],
		a[1] + fourP1234 - b[1],
		a[2] + fourP1234 - b[2],
		a[3] + fourP1234 - b[3],
		a[4] + fourP1234 - b[4],
	})
}

func fe25519Neg(a fe25519) fe25519 {
	return fe25519Sub(fe25519Zero, a)
}

func addMul128(hi, lo, x, y uint64) (uint64, uint64) {
	pHi, pLo := bits.Mul64(x, y)
	lo, c := bits.Add64(lo, pLo, 0)
	hi += pHi + c
	return hi, lo
}

func fe25519Mul(a, b fe25519) fe25519 {
	b19_1 := 19 * b[1]
	b19_2 := 19 * b[2]
	b19_3 := 19 * b[3]
	b19_4 := 19 * b[4]

	var t0Hi, t0Lo uint64
	t0Hi, t0Lo = addMul128(t0Hi, t0Lo, a[0], b[0])
	t0Hi, t0Lo = addMul128(t0Hi, t0Lo, a[1], b19_4)
	t0Hi, t0Lo = addMul128(t0Hi, t0Lo, a[2], b19_3)
	t0Hi, t0Lo = addMul128(t0Hi, t0Lo, a[3], b19_2)
	t0Hi, t0Lo = addMul128(t0Hi, t0Lo, a[4], b19_1)

	var t1Hi, t1Lo uint64
	t1Hi, t1Lo = addMul128(t1Hi, t1Lo, a[0], b[1])
	t1Hi, t1Lo = addMul128(t1Hi, t1Lo, a[1], b[0])
	t1Hi, t1Lo = addMul128(t1Hi, t1Lo, a[2], b19_4)
	t1Hi, t1Lo = addMul128(t1Hi, t1Lo, a[3], b19_3)
	t1Hi, t1Lo = addMul128(t1Hi, t1Lo, a[4], b19_2)

	var t2Hi, t2Lo uint64
	t2Hi, t2Lo = addMul128(t2Hi, t2Lo, a[0], b[2])
	t2Hi, t2Lo = addMul128(t2Hi, t2Lo, a[1], b[1])
	t2Hi, t2Lo = addMul128(t2Hi, t2Lo, a[2], b[0])
	t2Hi, t2Lo = addMul128(t2Hi, t2Lo, a[3], b19_4)
	t2Hi, t2Lo = addMul128(t2Hi, t2Lo, a[4], b19_3)

	var t3Hi, t3Lo uint64
	t3Hi, t3Lo = addMul128(t3Hi, t3Lo, a[0], b[3])
	t3Hi, t3Lo = addMul128(t3Hi, t3Lo, a[1], b[2])
	t3Hi, t3Lo = addMul128(t3Hi, t3Lo, a[2], b[1])
	t3Hi, t3Lo = addMul128(t3Hi, t3Lo, a[3], b[0])
	t3Hi, t3Lo = addMul128(t3Hi, t3Lo, a[4], b19_4)

	var t4Hi, t4Lo uint64
	t4Hi, t4Lo = addMul128(t4Hi, t4Lo, a[0], b[4])
	t4Hi, t4Lo = addMul128(t4Hi, t4Lo, a[1], b[3])
	t4Hi, t4Lo = addMul128(t4Hi, t4Lo, a[2], b[2])
	t4Hi, t4Lo = addMul128(t4Hi, t4Lo, a[3], b[1])
	t4Hi, t4Lo = addMul128(t4Hi, t4Lo, a[4], b[0])

	var r fe25519
	var c uint64

	r[0] = t0Lo & mask51
	c = (t0Hi << 13) | (t0Lo >> 51)

	t1Lo, carry := bits.Add64(t1Lo, c, 0)
	t1Hi += carry
	r[1] = t1Lo & mask51
	c = (t1Hi << 13) | (t1Lo >> 51)

	t2Lo, carry = bits.Add64(t2Lo, c, 0)
	t2Hi += carry
	r[2] = t2Lo & mask51
	c = (t2Hi << 13) | (t2Lo >> 51)

	t3Lo, carry = bits.Add64(t3Lo, c, 0)
	t3Hi += carry
	r[3] = t3Lo & mask51
	c = (t3Hi << 13) | (t3Lo >> 51)

	t4Lo, carry = bits.Add64(t4Lo, c, 0)
	t4Hi += carry
	r[4] = t4Lo & mask51
	c = (t4Hi << 13) | (t4Lo >> 51)

	r[0] += c * 19
	c = r[0] >> 51
	r[0] &= mask51
	r[1] += c

	return r
}

func fe25519Sqr(a fe25519) fe25519 {
	return fe25519Mul(a, a)
}

// fe25519Pow22523 computes z^((p-5)/8) = z^(2^252 - 3) mod (2^255 - 19).
func fe25519Pow22523(z fe25519) fe25519 {
	acc := z
	for i := 0; i < 249; i++ {
		acc = fe25519Sqr(acc)
		acc = fe25519Mul(acc, z)
	}
	acc = fe25519Sqr(acc)
	acc = fe25519Sqr(acc)
	return fe25519Mul(acc, z)
}

func (f fe25519) equal(other fe25519) bool {
	a := fe25519ReduceCanonical(f)
	b := fe25519ReduceCanonical(other)
	return a == b
}

func (f fe25519) isZero() bool {
	a := fe25519ReduceCanonical(f)
	return a == fe25519Zero
}

func (f fe25519) isOdd() bool {
	a := fe25519ReduceCanonical(f)
	return a[0]&1 == 1
}

// Ed25519Point represents a point on the Twisted Edwards curve -x^2 + y^2 = 1 + d*x^2*y^2
// over GF(2^255 - 19) in extended homogeneous coordinates (X : Y : Z : T) where x = X/Z, y = Y/Z, xy = T/Z.
type Ed25519Point struct {
	X, Y, Z, T fe25519
}

// Double computes [2]P using complete extended Twisted Edwards doubling.
func (p Ed25519Point) Double() Ed25519Point {
	a := fe25519Sqr(p.X)
	b := fe25519Sqr(p.Y)
	z2 := fe25519Sqr(p.Z)
	c := fe25519Add(z2, z2)
	h := fe25519Add(a, b)
	xy := fe25519Add(p.X, p.Y)
	e := fe25519Sub(h, fe25519Sqr(xy))
	g := fe25519Sub(a, b)
	f := fe25519Add(c, g)

	return Ed25519Point{
		X: fe25519Mul(e, f),
		Y: fe25519Mul(g, h),
		Z: fe25519Mul(f, g),
		T: fe25519Mul(e, h),
	}
}

// IsIdentity reports whether P represents the neutral point (0, 1).
func (p Ed25519Point) IsIdentity() bool {
	return !p.Z.isZero() && p.X.isZero() && p.Y.equal(p.Z)
}

// IsSmallOrder reports whether [8]P equals the neutral identity point, identifying
// all 8 torsion points of orders 1, 2, 4, and 8.
func (p Ed25519Point) IsSmallOrder() bool {
	p8 := p.Double().Double().Double()
	return p8.IsIdentity()
}

// DecompressEd25519Point decodes a 32-byte compressed Ed25519 point matching
// exact Point.SetBytes semantics: y = y_raw mod (2^255 - 19) and accepting (x = 0, sign = 1).
func DecompressEd25519Point(b []byte) (Ed25519Point, error) {
	if len(b) != 32 {
		return Ed25519Point{}, ErrInvalidEd25519Point
	}
	var raw [32]byte
	copy(raw[:], b)
	sign := raw[31] >> 7
	raw[31] &= 0x7f

	y := fe25519FromLE32(raw)
	y2 := fe25519Sqr(y)
	u := fe25519Sub(y2, fe25519One)
	v := fe25519Add(fe25519Mul(ed25519D, y2), fe25519One)

	v2 := fe25519Sqr(v)
	v3 := fe25519Mul(v2, v)
	v7 := fe25519Mul(fe25519Sqr(v3), v)
	uv7 := fe25519Mul(u, v7)

	x0 := fe25519Mul(fe25519Mul(u, v3), fe25519Pow22523(uv7))
	vx2 := fe25519Mul(v, fe25519Sqr(x0))

	var x fe25519
	if vx2.equal(u) {
		x = x0
	} else if vx2.equal(fe25519Neg(u)) {
		x = fe25519Mul(x0, ed25519SqrtM1)
	} else {
		return Ed25519Point{}, ErrInvalidEd25519Point
	}

	x = fe25519ReduceCanonical(x)
	if x.isOdd() != (sign == 1) {
		x = fe25519ReduceCanonical(fe25519Neg(x))
	}

	return Ed25519Point{
		X: x,
		Y: y,
		Z: fe25519One,
		T: fe25519Mul(x, y),
	}, nil
}

// ValidateEd25519PointLock validates a 32-byte PTLC PointTypeED25519 lock:
// it must decompress via Point.SetBytes semantics and have [8]P != Identity.
func ValidateEd25519PointLock(pointLock []byte) error {
	p, err := DecompressEd25519Point(pointLock)
	if err != nil {
		return err
	}
	if p.IsSmallOrder() {
		return ErrEd25519SmallOrder
	}
	return nil
}

// isCanonicalEd25519Y reports whether the 255-bit little-endian integer in b[0..31]
// (with sign bit b[31]&0x80 ignored) is strictly less than p = 2^255 - 19 (RFC 8032 §5.1.3).
func isCanonicalEd25519Y(b []byte) bool {
	if len(b) != 32 {
		return false
	}
	if (b[31] & 0x7f) < 0x7f {
		return true
	}
	for i := 30; i >= 1; i-- {
		if b[i] < 0xff {
			return true
		}
	}
	return b[0] < 0xed
}

// ValidateEd25519PublicKey enforces strict RFC 8032 canonical public-key encoding
// (y < 2^255 - 19, valid curve point, no negative zero x=0 with sign=1) AND rejects
// all 8 small-order torsion points ([8]A == Identity) so torsion keys cannot verify
// arbitrary messages in v2 / hybrid 0x81 key parsing.
func ValidateEd25519PublicKey(pub []byte) error {
	if len(pub) != Ed25519PubKeySize || !isCanonicalEd25519Y(pub) {
		return ErrInvalidEd25519Point
	}
	pt, err := DecompressEd25519Point(pub)
	if err != nil {
		return err
	}
	if pt.X.isZero() && (pub[31]>>7) == 1 {
		return ErrInvalidEd25519Point
	}
	if pt.IsSmallOrder() {
		return ErrEd25519SmallOrder
	}
	return nil
}
