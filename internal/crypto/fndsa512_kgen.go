package crypto

import "crypto/sha3"

const fndsa512KeygenSeedDomain = "zenon-fndsa512-keygen:v1"

// DeriveFNDSA512KeygenSeed derives a domain-separated 32-byte FN-DSA-512 keygen seed
// from a 32-byte leaf key using SHA3-256("zenon-fndsa512-keygen:v1" || leafKey[:]).
func DeriveFNDSA512KeygenSeed(leafKey [32]byte) [32]byte {
	var buf [len(fndsa512KeygenSeedDomain) + FNDSA512SeedSize]byte
	n := copy(buf[:], fndsa512KeygenSeedDomain)
	copy(buf[n:], leafKey[:])
	out := sha3.Sum256(buf[:])
	clear(buf[:])
	return out
}

// KeygenFNDSA512FromSeed deterministically generates an FN-DSA-512 (fn-dsa v0.3.0, logn = 9)
// public/private keypair from a 32-byte seed using 0 floating-point instructions.
func KeygenFNDSA512FromSeed(seed [32]byte) (pub [FNDSA512PubKeySize]byte, priv [FNDSA512PrivKeySize]byte) {
	var tmpI8 [4 * fndsa512N]int8
	var tmpU16 [2 * fndsa512N]uint16
	var tmpU32 [6 * fndsa512N]uint32
	var tmpFXR [5 * fndsa512N]fndsaFXR

	f := tmpI8[0*fndsa512N : 1*fndsa512N]
	g := tmpI8[1*fndsa512N : 2*fndsa512N]
	bigF := tmpI8[2*fndsa512N : 3*fndsa512N]
	bigG := tmpI8[3*fndsa512N : 4*fndsa512N]
	h := tmpU16[0:fndsa512N]
	t16 := tmpU16[fndsa512N : 2*fndsa512N]

	fndsaKeygenFromSeedBytes(FNDSA512LogN, seed[:], f, g, bigF, bigG, t16, tmpU32[:], tmpFXR[:])
	fndsaMQPolyDivSmall(FNDSA512LogN, f, g, h, t16)

	// Encode signing key: header (0x50 + logn) || f (6-bit) || g (6-bit) || F (8-bit).
	priv[0] = 0x50 + byte(FNDSA512LogN)
	j := 1 + fndsaTrimI8Encode(f, fndsa512NBitsFG, priv[1:])
	j += fndsaTrimI8Encode(g, fndsa512NBitsFG, priv[j:])
	_ = fndsaTrimI8Encode(bigF, 8, priv[j:])

	// Encode verifying key: header (0x00 + logn) || h (14-bit mod q).
	pub[0] = byte(FNDSA512LogN)
	_ = fndsaModQEncode(h, pub[1:])

	clear(tmpI8[:])
	clear(tmpU16[:])
	clear(tmpU32[:])
	clear(tmpFXR[:])
	return pub, priv
}

func fndsaKeygenFromSeedBytes(
	logn uint32,
	seed []byte,
	f, g, bigF, bigG []int8,
	tmpU16 []uint16,
	tmpU32 []uint32,
	tmpFXR []fndsaFXR,
) {
	n := 1 << logn
	rng := newFNDSASHAKE256PRNG(seed)

	for {
		fndsaSampleF(logn, &rng, f)
		fndsaSampleF(logn, &rng, g)

		var sn int32
		for i := 0; i < n; i++ {
			xf := int32(f[i])
			xg := int32(g[i])
			sn += xf*xf + xg*xg
		}
		if sn >= 16823 {
			continue
		}

		if !fndsaMQPolySmallIsInvertible(logn, f, tmpU16[:n]) {
			continue
		}

		if !fndsaCheckOrthoNorm(logn, f, g, tmpFXR) {
			continue
		}

		if fndsaSolveNTRU(logn, f, g, bigF, bigG, tmpU32, tmpFXR) {
			break
		}
	}
}

// ============================================================================
// Gaussian sampling for (f, g) (fn_dsa_kgen::gauss)
// ============================================================================

var fndsaGTab8 = [48]uint16{
	1, 3, 6, 11, 22, 40, 73, 129,
	222, 371, 602, 950, 1460, 2183, 3179, 4509,
	6231, 8395, 11032, 14150, 17726, 21703, 25995, 30487,
	35048, 39540, 43832, 47809, 51385, 54503, 57140, 59304,
	61026, 62356, 63352, 64075, 64585, 64933, 65164, 65313,
	65406, 65462, 65495, 65513, 65524, 65529, 65532, 65534,
}

var fndsaGTab9 = [34]uint16{
	1, 4, 11, 28, 65, 146, 308, 615,
	1164, 2083, 3535, 5692, 8706, 12669, 17574, 23285,
	29542, 35993, 42250, 47961, 52866, 56829, 59843, 62000,
	63452, 64371, 64920, 65227, 65389, 65470, 65507, 65524,
	65531, 65534,
}

var fndsaGTab10 = [24]uint16{
	2, 8, 28, 94, 280, 742, 1761, 3753,
	7197, 12472, 19623, 28206, 37329, 45912, 53063, 58338,
	61782, 63774, 64793, 65255, 65441, 65507, 65527, 65533,
}

func fndsaSampleF(logn uint32, rng *fndsaSHAKE256PRNG, f []int8) {
	n := 1 << logn
	var tab []uint16
	var zz int
	switch logn {
	case 9:
		tab = fndsaGTab9[:]
		zz = 1
	case 10:
		tab = fndsaGTab10[:]
		zz = 1
	default:
		tab = fndsaGTab8[:]
		zz = 1 << (8 - logn)
	}
	kmax := int32(len(tab) >> 1)

	for {
		var parity uint32
		i := 0
		for i < n {
			var v int32
			for u := 0; u < zz; u++ {
				y := uint32(rng.nextU16())
				v -= kmax
				for k := 0; k < len(tab); k++ {
					v += int32((uint32(tab[k]) - y) >> 31)
				}
			}
			if v < -127 || v > 127 {
				continue
			}
			f[i] = int8(v)
			i++
			parity ^= uint32(v)
		}
		if (parity & 1) != 0 {
			break
		}
	}
}

// ============================================================================
// Pure-integer 32.32 fixed-point arithmetic (fn_dsa_kgen::fxp)
// ============================================================================

type fndsaFXR uint64

const fndsaFXRZero = fndsaFXR(0)

func fndsaFXRFromI32(j int32) fndsaFXR {
	return fndsaFXR(uint64(uint32(j)) << 32)
}

func (x fndsaFXR) round() int32 {
	v := uint64(x) + 0x80000000
	return int32(int64(v) >> 32)
}

func (x fndsaFXR) add(y fndsaFXR) fndsaFXR {
	return fndsaFXR(uint64(x) + uint64(y))
}

func (x fndsaFXR) sub(y fndsaFXR) fndsaFXR {
	return fndsaFXR(uint64(x) - uint64(y))
}

func (x fndsaFXR) neg() fndsaFXR {
	return fndsaFXR(-uint64(x))
}

func (x fndsaFXR) mul(y fndsaFXR) fndsaFXR {
	xl := uint32(x)
	xh := int32(uint64(x) >> 32)
	yl := uint32(y)
	yh := int32(uint64(y) >> 32)
	z0 := (uint64(xl) * uint64(yl)) >> 32
	z1 := uint64(int64(xl) * int64(yh))
	z2 := uint64(int64(xh) * int64(yl))
	z3 := uint64(uint32(xh)*uint32(yh)) << 32
	return fndsaFXR(z0 + z1 + z2 + z3)
}

func (x fndsaFXR) sqr() fndsaFXR {
	return x.mul(x)
}

func (x fndsaFXR) div2e(e uint32) fndsaFXR {
	z := uint64(x) + ((uint64(1) << e) >> 1)
	return fndsaFXR(uint64(int64(z) >> e))
}

func (x fndsaFXR) half() fndsaFXR {
	return x.div2e(1)
}

func (x fndsaFXR) mul2e(e uint32) fndsaFXR {
	return fndsaFXR(uint64(x) << e)
}

func (x fndsaFXR) div(y fndsaFXR) fndsaFXR {
	return fndsaFXR(fndsaFXRInnerDiv(uint64(x), uint64(y)))
}

func fndsaFXRInnerDiv(x, y uint64) uint64 {
	sx := uint64(int64(x) >> 63)
	x = (x ^ sx) - sx
	sy := uint64(int64(y) >> 63)
	y = (y ^ sy) - sy

	var q uint64
	num := x >> 31
	for i := uint32(63); i >= 33; i-- {
		b := uint64((int64(num-y) >> 63) + 1)
		q |= b << i
		num -= y & (-b)
		num <<= 1
		num |= (x >> (i - 33)) & 1
	}
	for i := int32(32); i >= 0; i-- {
		b := uint64((int64(num-y) >> 63) + 1)
		q |= b << uint32(i)
		num -= y & (-b)
		num <<= 1
	}
	b := uint64((int64(num-y) >> 63) + 1)
	q += b

	s := sx ^ sy
	q = (q ^ s) - s
	return q
}

func (x fndsaFXR) lt(y fndsaFXR) bool {
	return int64(x) < int64(y)
}

type fndsaFXC struct {
	re fndsaFXR
	im fndsaFXR
}

func (c fndsaFXC) add(o fndsaFXC) fndsaFXC {
	return fndsaFXC{re: c.re.add(o.re), im: c.im.add(o.im)}
}

func (c fndsaFXC) sub(o fndsaFXC) fndsaFXC {
	return fndsaFXC{re: c.re.sub(o.re), im: c.im.sub(o.im)}
}

func (c fndsaFXC) half() fndsaFXC {
	return fndsaFXC{re: c.re.half(), im: c.im.half()}
}

func (c fndsaFXC) conj() fndsaFXC {
	return fndsaFXC{re: c.re, im: c.im.neg()}
}

func (c fndsaFXC) mul(o fndsaFXC) fndsaFXC {
	z0 := c.re.mul(o.re)
	z1 := c.im.mul(o.im)
	z2 := c.re.add(c.im).mul(o.re.add(o.im))
	return fndsaFXC{
		re: z0.sub(z1),
		im: z2.sub(z0.add(z1)),
	}
}

// ============================================================================
// Fixed-point vector operations (fn_dsa_kgen::vect)
// ============================================================================

func fndsaVectFFT(logn uint32, f []fndsaFXR) {
	hn := 1 << (logn - 1)
	t := hn
	for lm := uint32(1); lm < logn; lm++ {
		m := 1 << lm
		ht := t >> 1
		j0 := 0
		for i := 0; i < (m >> 1); i++ {
			s := fndsaFXPGMTab[m+i]
			for j := j0; j < j0+ht; j++ {
				x := fndsaFXC{re: f[j], im: f[j+hn]}
				y := fndsaFXC{re: f[j+ht], im: f[j+ht+hn]}
				z := s.mul(y)
				w1 := x.add(z)
				f[j] = w1.re
				f[j+hn] = w1.im
				w2 := x.sub(z)
				f[j+ht] = w2.re
				f[j+ht+hn] = w2.im
			}
			j0 += t
		}
		t = ht
	}
}

func fndsaVectIFFT(logn uint32, f []fndsaFXR) {
	hn := 1 << (logn - 1)
	ht := 1
	for lm := int32(logn) - 1; lm >= 1; lm-- {
		m := 1 << uint32(lm)
		t := ht << 1
		j0 := 0
		for i := 0; i < (m >> 1); i++ {
			s := fndsaFXPGMTab[m+i].conj()
			for j := j0; j < j0+ht; j++ {
				x := fndsaFXC{re: f[j], im: f[j+hn]}
				y := fndsaFXC{re: f[j+ht], im: f[j+ht+hn]}
				z1 := x.add(y).half()
				f[j] = z1.re
				f[j+hn] = z1.im
				z2 := s.mul(x.sub(y).half())
				f[j+ht] = z2.re
				f[j+ht+hn] = z2.im
			}
			j0 += t
		}
		ht = t
	}
}

func fndsaVectToFXR(logn uint32, d []fndsaFXR, f []int8) {
	n := 1 << logn
	for i := 0; i < n; i++ {
		d[i] = fndsaFXRFromI32(int32(f[i]))
	}
}

func fndsaVectAdd(logn uint32, a, b []fndsaFXR) {
	n := 1 << logn
	for i := 0; i < n; i++ {
		a[i] = a[i].add(b[i])
	}
}

func fndsaVectMulRealConst(logn uint32, a []fndsaFXR, c fndsaFXR) {
	n := 1 << logn
	for i := 0; i < n; i++ {
		a[i] = a[i].mul(c)
	}
}

func fndsaVectMul2e(logn uint32, a []fndsaFXR, e uint32) {
	n := 1 << logn
	for i := 0; i < n; i++ {
		a[i] = a[i].mul2e(e)
	}
}

func fndsaVectMulFFT(logn uint32, a, b []fndsaFXR) {
	hn := 1 << (logn - 1)
	for i := 0; i < hn; i++ {
		x := fndsaFXC{re: a[i], im: a[i+hn]}
		y := fndsaFXC{re: b[i], im: b[i+hn]}
		z := x.mul(y)
		a[i] = z.re
		a[i+hn] = z.im
	}
}

func fndsaVectAdjFFT(logn uint32, a []fndsaFXR) {
	n := 1 << logn
	for i := n >> 1; i < n; i++ {
		a[i] = a[i].neg()
	}
}

func fndsaVectMulSelfAdjFFT(logn uint32, a, b []fndsaFXR) {
	hn := 1 << (logn - 1)
	for i := 0; i < hn; i++ {
		c := b[i]
		a[i] = a[i].mul(c)
		a[i+hn] = a[i+hn].mul(c)
	}
}

func fndsaVectDivSelfAdjFFT(logn uint32, a, b []fndsaFXR) {
	hn := 1 << (logn - 1)
	for i := 0; i < hn; i++ {
		c := b[i]
		a[i] = a[i].div(c)
		a[i+hn] = a[i+hn].div(c)
	}
}

func fndsaVectNormFFT(logn uint32, d, a, b []fndsaFXR) {
	hn := 1 << (logn - 1)
	for i := 0; i < hn; i++ {
		d[i] = a[i].sqr().add(a[i+hn].sqr()).add(b[i].sqr()).add(b[i+hn].sqr())
	}
}

func fndsaVectInvNormFFT(logn uint32, d, a, b []fndsaFXR, e uint32) {
	hn := 1 << (logn - 1)
	r := fndsaFXRFromI32(int32(1) << e)
	for i := 0; i < hn; i++ {
		z1 := a[i].sqr().add(a[i+hn].sqr())
		z2 := b[i].sqr().add(b[i+hn].sqr())
		d[i] = r.div(z1.add(z2))
	}
}

// ============================================================================
// Small-prime modular arithmetic (fn_dsa_kgen::mp31)
// ============================================================================

func fndsaTBMask(x uint32) uint32 {
	return uint32(int32(x) >> 31)
}

func fndsaMPSet(v int32, p uint32) uint32 {
	w := uint32(v)
	return w + (p & fndsaTBMask(w))
}

func fndsaMPSetU(v, p uint32) uint32 {
	w := v - p
	return w + (p & fndsaTBMask(w))
}

func fndsaMPNorm(x, p uint32) int32 {
	c := fndsaTBMask(x - ((p + 1) >> 1))
	return int32(x - (p & ^c))
}

func fndsaMPR(p uint32) uint32 {
	return (-p) << 1
}

func fndsaMPHR(p uint32) uint32 {
	return 0x80000000 - p
}

func fndsaMPAdd(a, b, p uint32) uint32 {
	d := a + b - p
	return d + (p & fndsaTBMask(d))
}

func fndsaMPSub(a, b, p uint32) uint32 {
	d := a - b
	return d + (p & fndsaTBMask(d))
}

func fndsaMPHalf(a, p uint32) uint32 {
	return (a + (p & -(a & 1))) >> 1
}

func fndsaMPMMul(a, b, p, p0i uint32) uint32 {
	z := uint64(a) * uint64(b)
	w := uint32(z) * p0i
	d := uint32((z+uint64(w)*uint64(p))>>32) - p
	return d + (p & fndsaTBMask(d))
}

func fndsaMPRx31(e, p, p0i, r2 uint32) uint32 {
	x := fndsaMPHalf(r2, p)
	d := uint32(1)
	for {
		if (e & 1) != 0 {
			d = fndsaMPMMul(d, x, p, p0i)
		}
		e >>= 1
		if e == 0 {
			return d
		}
		x = fndsaMPMMul(x, x, p, p0i)
	}
}

// ============================================================================
// Big integers in base 2^31 / RNS (fn_dsa_kgen::zint31)
// ============================================================================

func fndsaZIntMulSmall(m []uint32, x uint32) uint32 {
	var cc uint32
	for i := 0; i < len(m); i++ {
		z := uint64(m[i])*uint64(x) + uint64(cc)
		m[i] = uint32(z) & 0x7FFFFFFF
		cc = uint32(z >> 31)
	}
	return cc
}

func fndsaZIntModSmallUnsigned(d []uint32, dlen, dstride int, p, p0i, r2 uint32) uint32 {
	var x uint32
	z := fndsaMPHalf(r2, p)
	j := dlen * dstride
	for j > 0 {
		j -= dstride
		x = fndsaMPMMul(x, z, p, p0i)
		x = fndsaMPAdd(x, fndsaMPSetU(d[j], p), p)
	}
	return x
}

func fndsaZIntModSmallSigned(d []uint32, dlen, dstride int, p, p0i, r2, rx uint32) uint32 {
	if dlen == 0 {
		return 0
	}
	r := fndsaZIntModSmallUnsigned(d, dlen, dstride, p, p0i, r2)
	return fndsaMPSub(r, rx&(-(d[dstride*(dlen-1)] >> 30)), p)
}

func fndsaZIntAddMulSmall(d []uint32, dstride int, a []uint32, s uint32) {
	var cc uint32
	j := 0
	for i := 0; i < len(a); i++ {
		z := uint64(s)*uint64(a[i]) + uint64(d[j]) + uint64(cc)
		d[j] = uint32(z) & 0x7FFFFFFF
		j += dstride
		cc = uint32(z >> 31)
	}
	d[j] = cc
}

func fndsaZIntNormZero(x []uint32, xstride int, m []uint32) {
	var r uint32
	var bb uint32
	j := len(m) * xstride
	i := len(m)
	for i > 0 {
		i--
		mw := m[i]
		hmw := (mw >> 1) | (bb << 30)
		bb = mw & 1

		j -= xstride
		xw := x[j]

		cc := hmw - xw
		cc = ((-cc) >> 31) | fndsaTBMask(cc)
		r |= cc & ((r & 1) - 1)
	}

	var cc uint32
	mk := fndsaTBMask(r)
	j = 0
	for i = 0; i < len(m); i++ {
		xw := x[j] - (m[i] & mk) - cc
		x[j] = xw & 0x7FFFFFFF
		j += xstride
		cc = xw >> 31
	}
}

func fndsaZIntRebuildCRT(xx []uint32, xlen, n, numSets int, normalizeSigned bool, tmp []uint32) {
	tmp[0] = fndsaPRIMES[0].p
	for i := 1; i < xlen; i++ {
		p := fndsaPRIMES[i].p
		p0i := fndsaPRIMES[i].p0i
		r2 := fndsaPRIMES[i].r2
		s := fndsaPRIMES[i].s
		for j := 0; j < numSets; j++ {
			setBase := j * (n * xlen)
			for k := 0; k < n; k++ {
				xq := xx[setBase+k:]
				xp := xq[i*n]
				xr := fndsaZIntModSmallUnsigned(xq, i, n, p, p0i, r2)
				xt := fndsaMPMMul(s, fndsaMPSub(xp, xr, p), p, p0i)
				fndsaZIntAddMulSmall(xq, n, tmp[:i], xt)
			}
		}
		tmp[i] = fndsaZIntMulSmall(tmp[:i], p)
	}

	if normalizeSigned {
		for j := 0; j < numSets; j++ {
			for k := 0; k < n; k++ {
				fndsaZIntNormZero(xx[j*n*xlen+k:], n, tmp[:xlen])
			}
		}
	}
}

func fndsaZIntNegate(a []uint32, ctl uint32) {
	m := ctl >> 1
	cc := ctl
	for i := 0; i < len(a); i++ {
		z := (a[i] ^ m) - cc
		cc = z >> 31
		a[i] = z & 0x7FFFFFFF
	}
}

func fndsaZIntCoLinDiv31Abs(a, b []uint32, xa, xb, ya, yb int64) (uint32, uint32) {
	var cca int64
	var ccb int64
	nlen := len(a)
	for i := 0; i < nlen; i++ {
		aw := uint64(a[i])
		bw := uint64(b[i])
		za := aw*uint64(xa) + bw*uint64(xb) + uint64(cca)
		zb := aw*uint64(ya) + bw*uint64(yb) + uint64(ccb)
		if i > 0 {
			a[i-1] = uint32(za) & 0x7FFFFFFF
			b[i-1] = uint32(zb) & 0x7FFFFFFF
		}
		cca = int64(za) >> 31
		ccb = int64(zb) >> 31
	}
	a[nlen-1] = uint32(cca) & 0x7FFFFFFF
	b[nlen-1] = uint32(ccb) & 0x7FFFFFFF

	nega := uint32(cca >> 63)
	negb := uint32(ccb >> 63)
	fndsaZIntNegate(a, nega)
	fndsaZIntNegate(b, negb)
	return nega, negb
}

func fndsaZIntFinishMod(a, m []uint32, neg uint32) {
	var cc uint32
	for i := 0; i < len(a); i++ {
		cc = (a[i] - m[i] - cc) >> 31
	}

	xm := neg >> 1
	ym := neg | (cc - 1)
	cc = neg & 1
	for i := 0; i < len(a); i++ {
		z := a[i] - ((m[i] ^ xm) & ym) - cc
		a[i] = z & 0x7FFFFFFF
		cc = z >> 31
	}
}

func fndsaZIntCoLinMod(a, b, m []uint32, m0i uint32, xa, xb, ya, yb int64) {
	var cca int64
	var ccb int64
	fa := ((a[0]*uint32(xa) + b[0]*uint32(xb)) * m0i) & 0x7FFFFFFF
	fb := ((a[0]*uint32(ya) + b[0]*uint32(yb)) * m0i) & 0x7FFFFFFF
	nlen := len(a)
	for i := 0; i < nlen; i++ {
		aw := uint64(a[i])
		bw := uint64(b[i])
		mw := uint64(m[i])
		za := aw*uint64(xa) + bw*uint64(xb) + mw*uint64(fa) + uint64(cca)
		zb := aw*uint64(ya) + bw*uint64(yb) + mw*uint64(fb) + uint64(ccb)
		if i > 0 {
			a[i-1] = uint32(za) & 0x7FFFFFFF
			b[i-1] = uint32(zb) & 0x7FFFFFFF
		}
		cca = int64(za) >> 31
		ccb = int64(zb) >> 31
	}
	a[nlen-1] = uint32(cca)
	b[nlen-1] = uint32(ccb)

	fndsaZIntFinishMod(a, m, uint32(cca>>63))
	fndsaZIntFinishMod(b, m, uint32(ccb>>63))
}

func fndsaNInv31(x uint32) uint32 {
	y := uint32(2) - x
	y = y * (2 - x*y)
	y = y * (2 - x*y)
	y = y * (2 - x*y)
	y = y * (2 - x*y)
	return (-y) & 0x7FFFFFFF
}

func fndsaLZCnt32(x uint32) uint32 {
	m := fndsaTBMask((x >> 16) - 1)
	s := m & 16
	x = (x >> 16) ^ (m & (x ^ (x >> 16)))

	m = fndsaTBMask((x >> 8) - 1)
	s |= m & 8
	x = (x >> 8) ^ (m & (x ^ (x >> 8)))

	m = fndsaTBMask((x >> 4) - 1)
	s |= m & 4
	x = (x >> 4) ^ (m & (x ^ (x >> 4)))

	m = fndsaTBMask((x >> 2) - 1)
	s |= m & 2
	x = (x >> 2) ^ (m & (x ^ (x >> 2)))

	s += (2 - x) & ((x - 3) >> 2)
	return s
}

func fndsaBitLength32(x uint32) uint32 {
	return 32 - fndsaLZCnt32(x)
}

func fndsaZIntBezout(u, v, x, y, tmp []uint32) uint32 {
	nlen := len(x)
	if nlen == 0 {
		return 0
	}

	u1 := u[:nlen]
	v1 := v[:nlen]
	u0 := tmp[0*nlen : 1*nlen]
	v0 := tmp[1*nlen : 2*nlen]
	a := tmp[2*nlen : 3*nlen]
	b := tmp[3*nlen : 4*nlen]

	copy(a, x)
	copy(b, y)
	clear(u0)
	u0[0] = 1
	copy(u1, y)
	clear(v0)
	copy(v1, x)
	v1[0] = x[0] - 1

	x0i := fndsaNInv31(x[0])
	y0i := fndsaNInv31(y[0])

	num := 62*nlen + 31
	for num >= 31 {
		num -= 31

		c0 := uint32(0xFFFFFFFF)
		c1 := uint32(0xFFFFFFFF)
		cp := uint32(0xFFFFFFFF)
		var a0, a1, b0, b1 uint32
		for i := nlen - 1; i >= 0; i-- {
			aw := a[i]
			bw := b[i]
			a1 ^= c1 & (a1 ^ aw)
			a0 ^= c0 & (a0 ^ aw)
			b1 ^= c1 & (b1 ^ bw)
			b0 ^= c0 & (b0 ^ bw)
			cp = c0
			c0 = c1
			c1 &= (((aw | bw) + 0x7FFFFFFF) >> 31) - 1
		}

		s := fndsaLZCnt32(a1 | b1 | ((cp & c0) >> 1))
		ha := (a1 << s) | (a0 >> (31 - s))
		hb := (b1 << s) | (b0 >> (31 - s))

		ha ^= cp & (ha ^ a1)
		hb ^= cp & (hb ^ b1)

		ha &= ^c0
		hb &= ^c0

		xa := (uint64(ha) << 31) | uint64(a[0])
		xb := (uint64(hb) << 31) | uint64(b[0])

		fg0 := uint64(1)
		fg1 := uint64(1) << 32
		for iter := 0; iter < 31; iter++ {
			aOdd := -(xa & 1)
			swap := aOdd & uint64(int64(xa-xb)>>63)
			t1 := swap & (xa ^ xb)
			xa ^= t1
			xb ^= t1
			t2 := swap & (fg0 ^ fg1)
			fg0 ^= t2
			fg1 ^= t2
			xa -= aOdd & xb
			fg0 -= aOdd & fg1
			xa >>= 1
			fg1 <<= 1
		}

		fg0 += 0x7FFFFFFF7FFFFFFF
		fg1 += 0x7FFFFFFF7FFFFFFF
		f0 := int64(fg0&0xFFFFFFFF) - 0x7FFFFFFF
		g0 := int64(fg0>>32) - 0x7FFFFFFF
		f1 := int64(fg1&0xFFFFFFFF) - 0x7FFFFFFF
		g1 := int64(fg1>>32) - 0x7FFFFFFF

		nega, negb := fndsaZIntCoLinDiv31Abs(a, b, f0, g0, f1, g1)
		maskA := int64(uint64(nega) | (uint64(nega) << 32))
		maskB := int64(uint64(negb) | (uint64(negb) << 32))
		f0 -= (f0 + f0) & maskA
		g0 -= (g0 + g0) & maskA
		f1 -= (f1 + f1) & maskB
		g1 -= (g1 + g1) & maskB
		fndsaZIntCoLinMod(u0, u1, y, y0i, f0, g0, f1, g1)
		fndsaZIntCoLinMod(v0, v1, x, x0i, f0, g0, f1, g1)
	}

	r := b[0] ^ 1
	for i := 1; i < nlen; i++ {
		r |= b[i]
	}
	r |= (x[0] & y[0] & 1) ^ 1
	return ((r | (-r)) >> 31) - 1
}

func fndsaZIntAddScaledMulSmall(
	x []uint32, xlen int,
	y []uint32, ylen, xystride int,
	k int32, sch, scl uint32,
) {
	schi := int(sch)
	if ylen == 0 || schi >= xlen {
		return
	}
	ysign := (-(y[(ylen-1)*xystride] >> 30)) >> 1
	var tw uint32
	var cc int32
	ija := schi * xystride
	i := ija
	for u := schi; u < xlen; u++ {
		j := i - ija
		wy := ysign
		if u < schi+ylen {
			wy = y[j]
		}
		wys := ((wy << scl) & 0x7FFFFFFF) | tw
		tw = wy >> (31 - scl)
		z := int64(wys)*int64(k) + int64(x[i]) + int64(cc)
		x[i] = uint32(z) & 0x7FFFFFFF
		cc = int32(z >> 31)
		i += xystride
	}
}

func fndsaZIntSubScaled(
	x []uint32, xlen int,
	y []uint32, ylen, xystride int,
	sch, scl uint32,
) {
	schi := int(sch)
	if ylen == 0 || schi >= xlen {
		return
	}
	ysign := (-(y[(ylen-1)*xystride] >> 30)) >> 1
	var tw uint32
	var cc uint32
	ija := schi * xystride
	i := ija
	for u := schi; u < xlen; u++ {
		j := i - ija
		wy := ysign
		if u < schi+ylen {
			wy = y[j]
		}
		wys := ((wy << scl) & 0x7FFFFFFF) | tw
		tw = wy >> (31 - scl)
		z := x[i] - wys - cc
		x[i] = z & 0x7FFFFFFF
		cc = z >> 31
		i += xystride
	}
}

// ============================================================================
// Polynomials mod X^n + 1 over RNS / base 2^31 (fn_dsa_kgen::poly)
// ============================================================================

func fndsaMPMkGMIGM(logn, g, ig, p, p0i uint32, gm, igm []uint32) {
	for u := logn; u < 10; u++ {
		g = fndsaMPMMul(g, g, p, p0i)
		ig = fndsaMPMMul(ig, ig, p, p0i)
	}
	k := 10 - logn
	x1 := fndsaMPR(p)
	x2 := fndsaMPHR(p)
	n := 1 << logn
	for i := 0; i < n; i++ {
		v := int(fndsaREV10[i<<k])
		gm[v] = x1
		igm[v] = x2
		x1 = fndsaMPMMul(x1, g, p, p0i)
		x2 = fndsaMPMMul(x2, ig, p, p0i)
	}
}

func fndsaMPMkGM(logn, g, p, p0i uint32, gm []uint32) {
	for u := logn; u < 10; u++ {
		g = fndsaMPMMul(g, g, p, p0i)
	}
	k := 10 - logn
	x1 := fndsaMPR(p)
	n := 1 << logn
	for i := 0; i < n; i++ {
		v := int(fndsaREV10[i<<k])
		gm[v] = x1
		x1 = fndsaMPMMul(x1, g, p, p0i)
	}
}

func fndsaMPMkIGM(logn, ig, p, p0i uint32, igm []uint32) {
	for u := logn; u < 10; u++ {
		ig = fndsaMPMMul(ig, ig, p, p0i)
	}
	k := 10 - logn
	x2 := fndsaMPHR(p)
	n := 1 << logn
	for i := 0; i < n; i++ {
		v := int(fndsaREV10[i<<k])
		igm[v] = x2
		x2 = fndsaMPMMul(x2, ig, p, p0i)
	}
}

func fndsaMPNTT(logn uint32, a, gm []uint32, p, p0i uint32) {
	if logn == 0 {
		return
	}
	t := 1 << logn
	for lm := uint32(0); lm < logn; lm++ {
		m := 1 << lm
		ht := t >> 1
		j0 := 0
		for i := 0; i < m; i++ {
			s := gm[i+m]
			for j := 0; j < ht; j++ {
				j1 := j0 + j
				j2 := j1 + ht
				x1 := a[j1]
				x2 := fndsaMPMMul(a[j2], s, p, p0i)
				a[j1] = fndsaMPAdd(x1, x2, p)
				a[j2] = fndsaMPSub(x1, x2, p)
			}
			j0 += t
		}
		t = ht
	}
}

func fndsaMPINTT(logn uint32, a, igm []uint32, p, p0i uint32) {
	if logn == 0 {
		return
	}
	t := 1
	for lm := uint32(0); lm < logn; lm++ {
		hm := 1 << (logn - 1 - lm)
		dt := t << 1
		j0 := 0
		for i := 0; i < hm; i++ {
			s := igm[i+hm]
			for j := 0; j < t; j++ {
				j1 := j0 + j
				j2 := j1 + t
				x1 := a[j1]
				x2 := a[j2]
				a[j1] = fndsaMPHalf(fndsaMPAdd(x1, x2, p), p)
				a[j2] = fndsaMPMMul(fndsaMPSub(x1, x2, p), s, p, p0i)
			}
			j0 += dt
		}
		t = dt
	}
}

func fndsaPolyMPSetSmall(logn uint32, f []int8, p uint32, d []uint32) {
	n := 1 << logn
	for i := 0; i < n; i++ {
		d[i] = fndsaMPSet(int32(f[i]), p)
	}
}

func fndsaPolyMPSet(logn uint32, f []uint32, p uint32) {
	n := 1 << logn
	for i := 0; i < n; i++ {
		x := f[i]
		f[i] = fndsaMPSet(int32(x|((x&0x40000000)<<1)), p)
	}
}

func fndsaPolyMPNorm(logn uint32, f []uint32, p uint32) {
	n := 1 << logn
	for i := 0; i < n; i++ {
		f[i] = uint32(fndsaMPNorm(f[i], p))
	}
}

func fndsaPolyMaxBitLength(logn uint32, x []uint32, xlen int) uint32 {
	n := 1 << logn
	var t uint32
	var tk uint32
	for i := 0; i < n; i++ {
		m := (-(x[i+((xlen-1)<<logn)] >> 30)) & 0x7FFFFFFF
		var c uint32
		var ck uint32
		for j := 0; j < xlen; j++ {
			w := x[i+(j<<logn)] ^ m
			nz := ((w - 1) >> 31) - 1
			c ^= nz & (c ^ w)
			ck ^= nz & (ck ^ uint32(j))
		}
		nz1 := tk - ck
		nz2 := ((tk ^ ck) - 1) & (t - c)
		nz := fndsaTBMask(nz1 | nz2)
		t ^= nz & (t ^ c)
		tk ^= nz & (tk ^ ck)
	}
	return 31*tk + fndsaBitLength32(t)
}

func fndsaDivRem31(x uint32) (uint32, uint32) {
	q := (x * 67651) >> 21
	r := x - 31*q
	return q, r
}

func fndsaPolyBigToFixed(logn uint32, f []uint32, flen int, sc uint32, d []fndsaFXR) {
	n := 1 << logn
	if flen == 0 {
		for i := 0; i < n; i++ {
			d[i] = fndsaFXRZero
		}
		return
	}

	sch, scl := fndsaDivRem31(sc)
	t := (scl - 1) >> 5
	sch -= t & 1
	scl |= t & 31

	t0 := (sch - 1) & 0xFFFF
	t1 := sch & 0xFFFF
	t2 := (sch + 1) & 0xFFFF
	for i := 0; i < n; i++ {
		var w0, w1, w2 uint32
		for j := 0; j < flen; j++ {
			w := f[i+(j<<logn)]
			tj := uint32(j)
			w0 |= w & uint32(int32((tj^t0)-1)>>16)
			w1 |= w & uint32(int32((tj^t1)-1)>>16)
			w2 |= w & uint32(int32((tj^t2)-1)>>16)
		}

		ws := (-(f[i+((flen-1)<<logn)] >> 30)) >> 1
		ff := int32(uint32(flen) - sch)
		w0 |= ws & uint32(ff>>31)
		w1 |= ws & uint32((ff-1)>>31)
		w2 |= ws & uint32((ff-2)>>31)

		w2 |= (w2 & 0x40000000) << 1
		xl := (w0 >> (scl - 1)) | (w1 << (32 - scl))
		xh := (w1 >> scl) | (w2 << (31 - scl))
		d[i] = fndsaFXR(uint64(xl) | (uint64(xh) << 32))
	}
}

func fndsaPolySubScaled(logn uint32, bigF []uint32, bigFLen int, f []uint32, flen int, k []uint32, sc uint32) {
	if flen == 0 {
		return
	}
	sch, scl := fndsaDivRem31(sc)
	if int(sch) >= bigFLen {
		return
	}
	if rem := bigFLen - int(sch); flen > rem {
		flen = rem
	}

	n := 1 << logn
	for i := 0; i < n; i++ {
		kf := int32(-k[i])
		for j := i; j < n; j++ {
			fndsaZIntAddScaledMulSmall(bigF[j:], bigFLen, f[j-i:], flen, n, kf, sch, scl)
		}
		kf = -kf
		for j := 0; j < i; j++ {
			fndsaZIntAddScaledMulSmall(bigF[j:], bigFLen, f[(j+n)-i:], flen, n, kf, sch, scl)
		}
	}
}

func fndsaPolySubScaledNTT(
	logn uint32,
	bigF []uint32, bigFLen int,
	f []uint32, flen int,
	k []uint32, sc uint32,
	tmp []uint32,
) {
	n := 1 << logn
	tlen := flen + 1

	gm := tmp[0:n]
	igm := tmp[n : 2*n]
	fk := tmp[2*n : 2*n+tlen*n]
	t1 := tmp[2*n+tlen*n:]

	for i := 0; i < tlen; i++ {
		p := fndsaPRIMES[i].p
		p0i := fndsaPRIMES[i].p0i
		r2 := fndsaPRIMES[i].r2
		fndsaMPMkGMIGM(logn, fndsaPRIMES[i].g, fndsaPRIMES[i].ig, p, p0i, gm, igm)
		for j := 0; j < n; j++ {
			t1[j] = fndsaMPSet(int32(k[j]), p)
		}
		fndsaMPNTT(logn, t1[:n], gm, p, p0i)
		fs := f[i<<logn:]
		ff := fk[i<<logn : (i+1)<<logn]
		for j := 0; j < n; j++ {
			ff[j] = fndsaMPMMul(fndsaMPMMul(t1[j], fs[j], p, p0i), r2, p, p0i)
		}
		fndsaMPINTT(logn, ff, igm, p, p0i)
	}

	fndsaZIntRebuildCRT(fk, tlen, n, 1, true, t1)

	sch, scl := fndsaDivRem31(sc)
	for i := 0; i < n; i++ {
		fndsaZIntSubScaled(bigF[i:], bigFLen, fk[i:], tlen, n, sch, scl)
	}
}

func fndsaPolySubKFGScaledDepth1(
	lognTop uint32,
	bigF, bigG []uint32, fgLen int,
	k []uint32, sc uint32,
	f, g []int8,
	tmp []uint32,
) {
	logn := lognTop - 1
	n := 1 << logn
	hn := n >> 1
	gm := tmp[0:n]
	t1 := tmp[n : 2*n]
	t2 := tmp[2*n : 3*n]

	if fgLen == 1 {
		p := fndsaPRIMES[0].p
		for i := 0; i < n; i++ {
			xf := bigF[i]
			xg := bigG[i]
			xf |= (xf & 0x40000000) << 1
			xg |= (xg & 0x40000000) << 1
			bigF[i] = fndsaMPSet(int32(xf), p)
			bigG[i] = fndsaMPSet(int32(xg), p)
		}
	} else {
		p0 := fndsaPRIMES[0].p
		p0_0i := fndsaPRIMES[0].p0i
		z0 := fndsaMPHalf(fndsaPRIMES[0].r2, p0)
		p1 := fndsaPRIMES[1].p
		p1_0i := fndsaPRIMES[1].p0i
		z1 := fndsaMPHalf(fndsaPRIMES[1].r2, p1)
		for i := 0; i < n; i++ {
			xl := bigF[i]
			xh := bigF[i+n] | ((bigF[i+n] & 0x40000000) << 1)
			yl0 := fndsaMPSetU(xl, p0)
			yh0 := fndsaMPSet(int32(xh), p0)
			r0 := fndsaMPAdd(yl0, fndsaMPMMul(yh0, z0, p0, p0_0i), p0)
			yl1 := fndsaMPSetU(xl, p1)
			yh1 := fndsaMPSet(int32(xh), p1)
			r1 := fndsaMPAdd(yl1, fndsaMPMMul(yh1, z1, p1, p1_0i), p1)
			bigF[i] = r0
			bigF[i+n] = r1

			xl = bigG[i]
			xh = bigG[i+n] | ((bigG[i+n] & 0x40000000) << 1)
			yl0 = fndsaMPSetU(xl, p0)
			yh0 = fndsaMPSet(int32(xh), p0)
			r0 = fndsaMPAdd(yl0, fndsaMPMMul(yh0, z0, p0, p0_0i), p0)
			yl1 = fndsaMPSetU(xl, p1)
			yh1 = fndsaMPSet(int32(xh), p1)
			r1 = fndsaMPAdd(yl1, fndsaMPMMul(yh1, z1, p1, p1_0i), p1)
			bigG[i] = r0
			bigG[i+n] = r1
		}
	}

	for i := 0; i < fgLen; i++ {
		p := fndsaPRIMES[i].p
		p0i := fndsaPRIMES[i].p0i
		r2 := fndsaPRIMES[i].r2
		r3 := fndsaMPMMul(r2, r2, p, p0i)
		fndsaMPMkGM(logn, fndsaPRIMES[i].g, p, p0i, gm)

		scv := fndsaMPMMul(uint32(1)<<(sc&31), r2, p, p0i)
		for u := uint32(0); u < (sc >> 5); u++ {
			scv = fndsaMPMMul(scv, r2, p, p0i)
		}
		for j := 0; j < n; j++ {
			x := fndsaMPSet(int32(k[j]), p)
			k[j] = fndsaMPMMul(scv, x, p, p0i)
		}
		fndsaMPNTT(logn, k[:n], gm, p, p0i)

		fu := bigF[i<<logn : (i+1)<<logn]
		gu := bigG[i<<logn : (i+1)<<logn]
		fndsaMPNTT(logn, fu, gm, p, p0i)
		fndsaMPNTT(logn, gu, gm, p, p0i)

		for j := 0; j < n; j++ {
			t1[j] = fndsaMPSet(int32(f[(j<<1)+0]), p)
			t2[j] = fndsaMPSet(int32(f[(j<<1)+1]), p)
		}
		fndsaMPNTT(logn, t1, gm, p, p0i)
		fndsaMPNTT(logn, t2, gm, p, p0i)
		for j := 0; j < hn; j++ {
			xe0 := t1[(j<<1)+0]
			xe1 := t1[(j<<1)+1]
			xo0 := t2[(j<<1)+0]
			xo1 := t2[(j<<1)+1]
			xv0 := gm[j+hn]
			xv1 := p - xv0
			xe0 = fndsaMPMMul(xe0, xe0, p, p0i)
			xe1 = fndsaMPMMul(xe1, xe1, p, p0i)
			xo0 = fndsaMPMMul(xo0, xo0, p, p0i)
			xo1 = fndsaMPMMul(xo1, xo1, p, p0i)
			xf0 := fndsaMPSub(xe0, fndsaMPMMul(xo0, xv0, p, p0i), p)
			xf1 := fndsaMPSub(xe1, fndsaMPMMul(xo1, xv1, p, p0i), p)
			xkf0 := fndsaMPMMul(fndsaMPMMul(xf0, k[(j<<1)+0], p, p0i), r3, p, p0i)
			xkf1 := fndsaMPMMul(fndsaMPMMul(xf1, k[(j<<1)+1], p, p0i), r3, p, p0i)
			fu[(j<<1)+0] = fndsaMPSub(fu[(j<<1)+0], xkf0, p)
			fu[(j<<1)+1] = fndsaMPSub(fu[(j<<1)+1], xkf1, p)
		}

		for j := 0; j < n; j++ {
			t1[j] = fndsaMPSet(int32(g[(j<<1)+0]), p)
			t2[j] = fndsaMPSet(int32(g[(j<<1)+1]), p)
		}
		fndsaMPNTT(logn, t1, gm, p, p0i)
		fndsaMPNTT(logn, t2, gm, p, p0i)
		for j := 0; j < hn; j++ {
			xe0 := t1[(j<<1)+0]
			xe1 := t1[(j<<1)+1]
			xo0 := t2[(j<<1)+0]
			xo1 := t2[(j<<1)+1]
			xv0 := gm[j+hn]
			xv1 := p - xv0
			xe0 = fndsaMPMMul(xe0, xe0, p, p0i)
			xe1 = fndsaMPMMul(xe1, xe1, p, p0i)
			xo0 = fndsaMPMMul(xo0, xo0, p, p0i)
			xo1 = fndsaMPMMul(xo1, xo1, p, p0i)
			xg0 := fndsaMPSub(xe0, fndsaMPMMul(xo0, xv0, p, p0i), p)
			xg1 := fndsaMPSub(xe1, fndsaMPMMul(xo1, xv1, p, p0i), p)
			xkg0 := fndsaMPMMul(fndsaMPMMul(xg0, k[(j<<1)+0], p, p0i), r3, p, p0i)
			xkg1 := fndsaMPMMul(fndsaMPMMul(xg1, k[(j<<1)+1], p, p0i), r3, p, p0i)
			gu[(j<<1)+0] = fndsaMPSub(gu[(j<<1)+0], xkg0, p)
			gu[(j<<1)+1] = fndsaMPSub(gu[(j<<1)+1], xkg1, p)
		}

		fndsaMPMkIGM(logn, fndsaPRIMES[i].ig, p, p0i, t1)
		fndsaMPINTT(logn, fu, t1, p, p0i)
		fndsaMPINTT(logn, gu, t1, p, p0i)

		if i+1 < fgLen {
			fndsaMPINTT(logn, k[:n], t1, p, p0i)
			scv = uint32(1) << ((-sc) & 31)
			for u := uint32(0); u < (sc >> 5); u++ {
				scv = fndsaMPMMul(scv, 1, p, p0i)
			}
			for j := 0; j < n; j++ {
				k[j] = uint32(fndsaMPNorm(fndsaMPMMul(scv, k[j], p, p0i), p))
			}
		}
	}

	if fgLen == 1 {
		p := fndsaPRIMES[0].p
		for i := 0; i < n; i++ {
			bigF[i] = uint32(fndsaMPNorm(bigF[i], p)) & 0x7FFFFFFF
			bigG[i] = uint32(fndsaMPNorm(bigG[i], p)) & 0x7FFFFFFF
		}
	} else {
		p0 := fndsaPRIMES[0].p
		p1 := fndsaPRIMES[1].p
		p1_0i := fndsaPRIMES[1].p0i
		s := fndsaPRIMES[1].s
		pp := uint64(p0) * uint64(p1)
		hpp := pp >> 1
		for i := 0; i < n; i++ {
			x0 := bigF[i]
			x1 := bigF[i+n]
			x0m1 := x0 - (p1 & ^fndsaTBMask(x0-p1))
			y := fndsaMPMMul(fndsaMPSub(x1, x0m1, p1), s, p1, p1_0i)
			z := uint64(x0) + uint64(p0)*uint64(y)
			z -= pp & (-((hpp - z) >> 63))
			bigF[i] = uint32(z) & 0x7FFFFFFF
			bigF[i+n] = uint32(z>>31) & 0x7FFFFFFF
		}
		for i := 0; i < n; i++ {
			x0 := bigG[i]
			x1 := bigG[i+n]
			x0m1 := x0 - (p1 & ^fndsaTBMask(x0-p1))
			y := fndsaMPMMul(fndsaMPSub(x1, x0m1, p1), s, p1, p1_0i)
			z := uint64(x0) + uint64(p0)*uint64(y)
			z -= pp & (-((hpp - z) >> 63))
			bigG[i] = uint32(z) & 0x7FFFFFFF
			bigG[i+n] = uint32(z>>31) & 0x7FFFFFFF
		}
	}
}

// ============================================================================
// Solving the NTRU equation (fn_dsa_kgen::ntru)
// ============================================================================

var (
	fndsaModSmallBL = [11]int{1, 1, 2, 3, 4, 8, 14, 27, 53, 104, 207}
	fndsaModLargeBL = [10]int{1, 2, 3, 6, 11, 21, 40, 78, 155, 308}
	fndsaMinSaveFG  = [11]uint32{0, 0, 1, 2, 2, 2, 2, 2, 2, 3, 3}
	fndsaWordWin    = [10]int{1, 1, 2, 2, 2, 3, 3, 4, 5, 7}
	fndsaReduceBits = [11]uint32{16, 16, 16, 16, 16, 16, 16, 16, 16, 13, 11}
)

const fndsaMinLogNFGNTT = uint32(4)

func fndsaCheckOrthoNorm(logn uint32, f, g []int8, tmp []fndsaFXR) bool {
	n := 1 << logn
	hn := n >> 1
	fx := tmp[0:n]
	gx := tmp[n : 2*n]
	rt3 := tmp[2*n : 2*n+hn]

	fndsaVectToFXR(logn, fx, f)
	fndsaVectToFXR(logn, gx, g)
	fndsaVectFFT(logn, fx)
	fndsaVectFFT(logn, gx)
	fndsaVectInvNormFFT(logn, rt3, fx, gx, 0)
	fndsaVectAdjFFT(logn, fx)
	fndsaVectAdjFFT(logn, gx)
	fndsaVectMulRealConst(logn, fx, fndsaFXRFromI32(int32(fndsaQ)))
	fndsaVectMulRealConst(logn, gx, fndsaFXRFromI32(int32(fndsaQ)))
	fndsaVectMulSelfAdjFFT(logn, fx, rt3)
	fndsaVectMulSelfAdjFFT(logn, gx, rt3)
	fndsaVectIFFT(logn, fx)
	fndsaVectIFFT(logn, gx)

	sn := fndsaFXRZero
	for i := 0; i < n; i++ {
		sn = sn.add(fx[i].sqr().add(gx[i].sqr()))
	}
	return sn.lt(fndsaFXR(72251709809335))
}

func fndsaSolveNTRU(
	logn uint32,
	f, g, bigF, bigG []int8,
	tmpU32 []uint32,
	tmpFXR []fndsaFXR,
) bool {
	n := 1 << logn

	if !fndsaSolveNTRUDeepest(logn, f, g, tmpU32) {
		return false
	}
	for depth := int32(logn) - 1; depth >= 1; depth-- {
		if !fndsaSolveNTRUIntermediate(logn, f, g, uint32(depth), tmpU32, tmpFXR) {
			return false
		}
	}
	if !fndsaSolveNTRUDepth0(logn, f, g, tmpU32, tmpFXR) {
		return false
	}

	for i := 0; i < 2*n; i++ {
		z := int32(tmpU32[i])
		if z < -127 || z > 127 {
			return false
		}
	}

	for i := 0; i < n; i++ {
		bigF[i] = int8(int32(tmpU32[i]))
		bigG[i] = int8(int32(tmpU32[i+n]))
	}
	return true
}

func fndsaSolveNTRUDeepest(logn uint32, f, g []int8, tmp []uint32) bool {
	slen := fndsaModSmallBL[logn]

	if !fndsaMakeFGDeepest(logn, f, g, tmp) {
		return false
	}

	copy(tmp[2*slen:4*slen], tmp[0:2*slen])
	fpOut := tmp[0:slen]
	gpOut := tmp[slen : 2*slen]
	fgp := tmp[2*slen : 4*slen]
	t1 := tmp[4*slen:]

	fndsaZIntRebuildCRT(fgp, slen, 1, 2, false, t1)
	fp := fgp[0:slen]
	gp := fgp[slen : 2*slen]

	if fndsaZIntBezout(gpOut, fpOut, fp, gp, t1) != 0xFFFFFFFF {
		return false
	}

	if fndsaZIntMulSmall(fpOut, fndsaQ) != 0 || fndsaZIntMulSmall(gpOut, fndsaQ) != 0 {
		return false
	}
	return true
}

func fndsaSolveNTRUIntermediate(
	lognTop uint32,
	f, g []int8,
	depth uint32,
	tmpU32 []uint32,
	tmpFXR []fndsaFXR,
) bool {
	logn := lognTop - depth
	n := 1 << logn
	hn := n >> 1

	slen := fndsaModSmallBL[depth]
	llen := fndsaModLargeBL[depth]
	tlen := fndsaModSmallBL[depth+1]

	minSav := fndsaMinSaveFG[lognTop]
	if depth < minSav {
		fndsaMakeFGIntermediate(lognTop, f, g, depth, tmpU32[2*tlen*hn:])
	} else {
		savOff := len(tmpU32)
		for d := minSav; d <= depth; d++ {
			savOff -= fndsaModSmallBL[d] << (lognTop + 1 - d)
		}
		copy(tmpU32[2*tlen*hn:2*tlen*hn+2*slen*n], tmpU32[savOff:savOff+2*slen*n])
	}

	copy(tmpU32[2*(llen+slen)*n:2*(llen+slen)*n+2*tlen*hn], tmpU32[0:2*tlen*hn])
	copy(tmpU32[2*llen*n:2*llen*n+2*slen*n], tmpU32[2*tlen*hn:2*tlen*hn+2*slen*n])

	{
		bigFt := tmpU32[0 : llen*n]
		bigGt := tmpU32[llen*n : 2*llen*n]
		fd := tmpU32[2*(llen+slen)*n : 2*(llen+slen)*n+tlen*hn]
		gd := tmpU32[2*(llen+slen)*n+tlen*hn : 2*(llen+slen)*n+2*tlen*hn]
		for i := 0; i < llen; i++ {
			p := fndsaPRIMES[i].p
			p0i := fndsaPRIMES[i].p0i
			r2 := fndsaPRIMES[i].r2
			rx := fndsaMPRx31(uint32(tlen), p, p0i, r2)
			kt := i*n + hn
			for j := 0; j < hn; j++ {
				bigFt[kt+j] = fndsaZIntModSmallSigned(fd[j:], tlen, hn, p, p0i, r2, rx)
				bigGt[kt+j] = fndsaZIntModSmallSigned(gd[j:], tlen, hn, p, p0i, r2, rx)
			}
		}
	}

	{
		fgtBig := tmpU32[0 : 2*llen*n]
		fgtSmall := tmpU32[2*llen*n : 2*(llen+slen)*n]
		work := tmpU32[2*(llen+slen)*n:]
		for i := 0; i < llen; i++ {
			p := fndsaPRIMES[i].p
			p0i := fndsaPRIMES[i].p0i
			r2 := fndsaPRIMES[i].r2

			bigFt := fgtBig[0 : llen*n]
			bigGt := fgtBig[llen*n : 2*llen*n]
			ft := fgtSmall[0 : slen*n]
			gt := fgtSmall[slen*n : 2*slen*n]
			gm := work[0:n]
			igm := work[n : 2*n]
			fx := work[2*n : 3*n]
			gx := work[3*n : 4*n]

			fndsaMPMkGMIGM(logn, fndsaPRIMES[i].g, fndsaPRIMES[i].ig, p, p0i, gm, igm)
			if i < slen {
				copy(fx, ft[i*n:(i+1)*n])
				copy(gx, gt[i*n:(i+1)*n])
				fndsaMPINTT(logn, ft[i*n:(i+1)*n], igm, p, p0i)
				fndsaMPINTT(logn, gt[i*n:(i+1)*n], igm, p, p0i)
			} else {
				rx := fndsaMPRx31(uint32(slen), p, p0i, r2)
				for j := 0; j < n; j++ {
					fx[j] = fndsaZIntModSmallSigned(ft[j:], slen, n, p, p0i, r2, rx)
					gx[j] = fndsaZIntModSmallSigned(gt[j:], slen, n, p, p0i, r2, rx)
				}
				fndsaMPNTT(logn, fx, gm, p, p0i)
				fndsaMPNTT(logn, gx, gm, p, p0i)
			}

			kt := i*n + hn
			fndsaMPNTT(logn-1, bigFt[kt:kt+hn], gm, p, p0i)
			fndsaMPNTT(logn-1, bigGt[kt:kt+hn], gm, p, p0i)

			kt = i * n
			for j := 0; j < hn; j++ {
				fa := fx[2*j+0]
				fb := fx[2*j+1]
				ga := gx[2*j+0]
				gb := gx[2*j+1]
				mFp := fndsaMPMMul(bigFt[kt+hn+j], r2, p, p0i)
				mGp := fndsaMPMMul(bigGt[kt+hn+j], r2, p, p0i)
				bigFt[kt+2*j+0] = fndsaMPMMul(gb, mFp, p, p0i)
				bigFt[kt+2*j+1] = fndsaMPMMul(ga, mFp, p, p0i)
				bigGt[kt+2*j+0] = fndsaMPMMul(fb, mGp, p, p0i)
				bigGt[kt+2*j+1] = fndsaMPMMul(fa, mGp, p, p0i)
			}
			fndsaMPINTT(logn, bigFt[kt:kt+n], igm, p, p0i)
			fndsaMPINTT(logn, bigGt[kt:kt+n], igm, p, p0i)

			if i+1 == slen {
				fndsaZIntRebuildCRT(fgtSmall, slen, n, 2, true, work)
			}
		}

		fndsaZIntRebuildCRT(fgtBig, llen, n, 2, true, work)
	}

	useSubNTT := depth > 1 && logn >= fndsaMinLogNFGNTT
	if useSubNTT {
		copy(tmpU32[2*llen*n+(slen+1)*n:2*llen*n+(2*slen+1)*n], tmpU32[2*llen*n+slen*n:2*llen*n+2*slen*n])
	}
	slenAdj := slen
	if useSubNTT {
		slenAdj = slen + 1
	}

	rlen := fndsaWordWin[depth]
	blen := slen - rlen

	scaleFG := uint32(31 * blen)
	scaleBigFG := uint32(31 * llen)
	var scaleX uint32

	{
		ft := tmpU32[2*n*llen : 2*n*llen+n*slenAdj]
		gt := tmpU32[2*n*llen+n*slenAdj : 2*n*llen+2*n*slenAdj]

		rt3 := tmpFXR[0:n]
		rt4 := tmpFXR[n : 2*n]
		rt1 := tmpFXR[2*n : 2*n+hn]

		scaleXF := fndsaPolyMaxBitLength(logn, ft[n*blen:], rlen)
		scaleXG := fndsaPolyMaxBitLength(logn, gt[n*blen:], rlen)
		scaleX = scaleXF ^ ((scaleXF ^ scaleXG) & fndsaTBMask(scaleXF-scaleXG))

		scaleT := 15 - logn
		scaleT ^= (scaleT ^ scaleX) & fndsaTBMask(scaleX-scaleT)
		scdiff := scaleX - scaleT

		fndsaPolyBigToFixed(logn, ft[n*blen:], rlen, scdiff, rt3)
		fndsaPolyBigToFixed(logn, gt[n*blen:], rlen, scdiff, rt4)

		fndsaVectFFT(logn, rt3)
		fndsaVectFFT(logn, rt4)
		fndsaVectNormFFT(logn, rt1, rt3, rt4)
		fndsaVectMul2e(logn, rt3, scaleT)
		fndsaVectMul2e(logn, rt4, scaleT)
		for i := 0; i < hn; i++ {
			rt3[i] = rt3[i].div(rt1[i])
			rt3[i+hn] = rt3[i+hn].neg().div(rt1[i])
			rt4[i] = rt4[i].div(rt1[i])
			rt4[i+hn] = rt4[i+hn].neg().div(rt1[i])
		}
	}

	{
		bigFt := tmpU32[0 : llen*n]
		bigGt := tmpU32[llen*n : 2*llen*n]
		fgtSize := 0
		if depth != 1 {
			fgtSize = 2 * slenAdj * n
		}
		fgt := tmpU32[2*llen*n : 2*llen*n+fgtSize]
		k := tmpU32[2*llen*n+fgtSize : 2*llen*n+fgtSize+n]
		t2 := tmpU32[2*llen*n+fgtSize+n:]

		rt3 := tmpFXR[0:n]
		rt4 := tmpFXR[n : 2*n]
		rt1 := tmpFXR[2*n : 3*n]
		rt2 := tmpFXR[3*n : 4*n]

		if useSubNTT {
			ft := fgt[0 : slenAdj*n]
			gt := fgt[slenAdj*n : 2*slenAdj*n]
			gm := t2[0:n]
			tn := t2[n:]
			for i := 0; i < slenAdj; i++ {
				p := fndsaPRIMES[i].p
				p0i := fndsaPRIMES[i].p0i
				r2 := fndsaPRIMES[i].r2
				rx := fndsaMPRx31(uint32(slen), p, p0i, r2)
				fndsaMPMkGM(logn, fndsaPRIMES[i].g, p, p0i, gm)
				for j := 0; j < n; j++ {
					tn[(i<<logn)+j] = fndsaZIntModSmallSigned(ft[j:], slen, n, p, p0i, r2, rx)
				}
				fndsaMPNTT(logn, tn[i<<logn:(i+1)<<logn], gm, p, p0i)
			}
			copy(ft, tn[:slenAdj*n])
			for i := 0; i < slenAdj; i++ {
				p := fndsaPRIMES[i].p
				p0i := fndsaPRIMES[i].p0i
				r2 := fndsaPRIMES[i].r2
				rx := fndsaMPRx31(uint32(slen), p, p0i, r2)
				fndsaMPMkGM(logn, fndsaPRIMES[i].g, p, p0i, gm)
				for j := 0; j < n; j++ {
					tn[(i<<logn)+j] = fndsaZIntModSmallSigned(gt[j:], slen, n, p, p0i, r2, rx)
				}
				fndsaMPNTT(logn, tn[i<<logn:(i+1)<<logn], gm, p, p0i)
			}
			copy(gt, tn[:slenAdj*n])
		}

		fgLen := llen
		reduceBits := fndsaReduceBits[lognTop]
		for {
			sch, coff := fndsaDivRem31(scaleBigFG)
			clen := int(sch)
			fndsaPolyBigToFixed(logn, bigFt[clen*n:], fgLen-clen, scaleX+coff, rt1)
			fndsaPolyBigToFixed(logn, bigGt[clen*n:], fgLen-clen, scaleX+coff, rt2)

			fndsaVectFFT(logn, rt1)
			fndsaVectFFT(logn, rt2)
			fndsaVectMulFFT(logn, rt1, rt3)
			fndsaVectMulFFT(logn, rt2, rt4)
			fndsaVectAdd(logn, rt2, rt1)
			fndsaVectIFFT(logn, rt2)

			for i := 0; i < n; i++ {
				k[i] = uint32(rt2[i].round())
			}

			scaleK := scaleBigFG - scaleFG

			if depth == 1 {
				fndsaPolySubKFGScaledDepth1(lognTop, bigFt, bigGt, fgLen, k, scaleK, f, g, t2)
			} else if useSubNTT {
				ft := fgt[0 : slenAdj*n]
				gt := fgt[slenAdj*n : 2*slenAdj*n]
				fndsaPolySubScaledNTT(logn, bigFt, fgLen, ft, slen, k, scaleK, t2)
				fndsaPolySubScaledNTT(logn, bigGt, fgLen, gt, slen, k, scaleK, t2)
			} else {
				ft := fgt[0 : slenAdj*n]
				gt := fgt[slenAdj*n : 2*slenAdj*n]
				fndsaPolySubScaled(logn, bigFt, fgLen, ft, slen, k, scaleK)
				fndsaPolySubScaled(logn, bigGt, fgLen, gt, slen, k, scaleK)
			}

			if scaleBigFG <= scaleFG {
				break
			}
			if scaleBigFG <= scaleFG+reduceBits {
				scaleBigFG = scaleFG
			} else {
				scaleBigFG -= reduceBits
			}
			for fgLen > slen && uint32(31*(fgLen-slen)) > scaleBigFG-scaleFG+30 {
				fgLen--
			}
		}
	}

	copy(tmpU32[slen*n:2*slen*n], tmpU32[llen*n:(llen+slen)*n])

	if depth == 1 {
		return true
	}

	if useSubNTT {
		copy(tmpU32[2*slen*n:(2*slen+1)*n], tmpU32[2*llen*n:(2*llen+1)*n])
		copy(tmpU32[3*slen*n:(3*slen+1)*n], tmpU32[(2*llen+slenAdj)*n:(2*llen+slenAdj+1)*n])
	} else {
		copy(tmpU32[2*slen*n:4*slen*n], tmpU32[2*llen*n:2*(llen+slen)*n])
	}

	{
		bigFt := tmpU32[0 : slen*n]
		bigGt := tmpU32[slen*n : 2*slen*n]
		ft := tmpU32[2*slen*n : 3*slen*n]
		gt := tmpU32[3*slen*n : 4*slen*n]
		t1 := tmpU32[4*slen*n : 5*slen*n]
		t2 := tmpU32[5*slen*n : 6*slen*n]
		gm := tmpU32[6*slen*n : 6*slen*n+n]

		p0 := fndsaPRIMES[0]
		p := p0.p
		p0i := p0.p0i
		r2 := p0.r2
		rx := fndsaMPRx31(uint32(slen), p, p0i, r2)
		fndsaMPMkGM(logn, p0.g, p, p0i, gm)

		if !useSubNTT {
			for i := 0; i < n; i++ {
				ft[i] = fndsaZIntModSmallSigned(ft[i:], slen, n, p, p0i, r2, rx)
				gt[i] = fndsaZIntModSmallSigned(gt[i:], slen, n, p, p0i, r2, rx)
			}
			fndsaMPNTT(logn, ft[:n], gm, p, p0i)
			fndsaMPNTT(logn, gt[:n], gm, p, p0i)
		}

		for i := 0; i < n; i++ {
			t1[i] = fndsaZIntModSmallSigned(bigFt[i:], slen, n, p, p0i, r2, rx)
			t2[i] = fndsaZIntModSmallSigned(bigGt[i:], slen, n, p, p0i, r2, rx)
		}
		fndsaMPNTT(logn, t1[:n], gm, p, p0i)
		fndsaMPNTT(logn, t2[:n], gm, p, p0i)

		rv := fndsaMPMMul(fndsaQ, 1, p, p0i)
		for i := 0; i < n; i++ {
			x := fndsaMPMMul(ft[i], t2[i], p, p0i)
			y := fndsaMPMMul(gt[i], t1[i], p, p0i)
			if rv != fndsaMPSub(x, y, p) {
				return false
			}
		}
	}

	return true
}

func fndsaSolveNTRUDepth0(
	logn uint32,
	f, g []int8,
	tmpU32 []uint32,
	tmpFXR []fndsaFXR,
) bool {
	n := 1 << logn
	hn := n >> 1

	p0 := fndsaPRIMES[0]
	p := p0.p
	p0i := p0.p0i
	r2 := p0.r2

	{
		fd := tmpU32[0:hn]
		gd := tmpU32[hn : 2*hn]
		ft := tmpU32[n : 2*n]
		gt := tmpU32[2*n : 3*n]
		gm := tmpU32[3*n : 4*n]

		fndsaMPMkGM(logn, p0.g, p, p0i, gm)
		fndsaPolyMPSetSmall(logn, f, p, ft)
		fndsaPolyMPSetSmall(logn, g, p, gt)
		fndsaMPNTT(logn, ft, gm, p, p0i)
		fndsaMPNTT(logn, gt, gm, p, p0i)

		fndsaPolyMPSet(logn-1, fd, p)
		fndsaPolyMPSet(logn-1, gd, p)
		fndsaMPNTT(logn-1, fd, gm, p, p0i)
		fndsaMPNTT(logn-1, gd, gm, p, p0i)

		for i := 0; i < hn; i++ {
			fa := ft[(i<<1)+0]
			fb := ft[(i<<1)+1]
			ga := gt[(i<<1)+0]
			gb := gt[(i<<1)+1]
			mFd := fndsaMPMMul(fd[i], r2, p, p0i)
			mGd := fndsaMPMMul(gd[i], r2, p, p0i)
			ft[(i<<1)+0] = fndsaMPMMul(gb, mFd, p, p0i)
			ft[(i<<1)+1] = fndsaMPMMul(ga, mFd, p, p0i)
			gt[(i<<1)+0] = fndsaMPMMul(fb, mGd, p, p0i)
			gt[(i<<1)+1] = fndsaMPMMul(fa, mGd, p, p0i)
		}
	}

	copy(tmpU32[0:2*n], tmpU32[n:3*n])

	{
		fp := tmpU32[0:n]
		gp := tmpU32[n : 2*n]
		t1 := tmpU32[2*n : 3*n]
		t2 := tmpU32[3*n : 4*n]
		t3 := tmpU32[4*n : 5*n]
		t4 := tmpU32[5*n : 6*n]

		fndsaPolyMPSetSmall(logn, f, p, t4)
		fndsaMPNTT(logn, t4, t2, p, p0i)

		for i := 0; i < n; i++ {
			w := fndsaMPMMul(t4[(n-1)-i], r2, p, p0i)
			t1[i] = fndsaMPMMul(w, fp[i], p, p0i)
			t3[i] = fndsaMPMMul(w, t4[i], p, p0i)
		}

		fndsaPolyMPSetSmall(logn, g, p, t4)
		fndsaMPNTT(logn, t4, t2, p, p0i)

		for i := 0; i < n; i++ {
			w := fndsaMPMMul(t4[(n-1)-i], r2, p, p0i)
			t1[i] = fndsaMPAdd(t1[i], fndsaMPMMul(w, gp[i], p, p0i), p)
			t3[i] = fndsaMPAdd(t3[i], fndsaMPMMul(w, t4[i], p, p0i), p)
		}

		fndsaMPMkIGM(logn, p0.ig, p, p0i, t4)
		fndsaMPINTT(logn, t1, t4, p, p0i)
		fndsaMPINTT(logn, t3, t4, p, p0i)
		for i := 0; i < n; i++ {
			t1[i] = uint32(fndsaMPNorm(t1[i], p))
			t2[i] = uint32(fndsaMPNorm(t3[i], p))
		}
	}

	{
		t1 := tmpU32[2*n : 3*n]
		t2 := tmpU32[3*n : 4*n]
		rt2 := tmpFXR[0:hn]
		rt3 := tmpFXR[hn : hn+n]

		for i := 0; i < n; i++ {
			x := int64(int32(t2[i])) << 22
			rt3[i] = fndsaFXR(uint64(x))
		}
		fndsaVectFFT(logn, rt3)
		copy(rt2, rt3[:hn])

		for i := 0; i < n; i++ {
			x := int64(int32(t1[i])) << 22
			rt3[i] = fndsaFXR(uint64(x))
		}
		fndsaVectFFT(logn, rt3)

		fndsaVectDivSelfAdjFFT(logn, rt3, rt2)
		fndsaVectIFFT(logn, rt3)
		for i := 0; i < n; i++ {
			t1[i] = fndsaMPSet(rt3[i].round(), p)
		}
	}

	{
		fp := tmpU32[0:n]
		gp := tmpU32[n : 2*n]
		t1 := tmpU32[2*n : 3*n]
		t2 := tmpU32[3*n : 4*n]
		t3 := tmpU32[4*n : 5*n]
		t4 := tmpU32[5*n : 6*n]

		fndsaMPMkGM(logn, p0.g, p, p0i, t4)
		fndsaMPNTT(logn, t1, t4, p, p0i)

		fndsaPolyMPSetSmall(logn, f, p, t2)
		fndsaPolyMPSetSmall(logn, g, p, t3)
		fndsaMPNTT(logn, t2, t4, p, p0i)
		fndsaMPNTT(logn, t3, t4, p, p0i)
		rv := fndsaMPMMul(fndsaQ, 1, p, p0i)
		for i := 0; i < n; i++ {
			kv := fndsaMPMMul(t1[i], r2, p, p0i)
			fp[i] = fndsaMPSub(fp[i], fndsaMPMMul(kv, t2[i], p, p0i), p)
			gp[i] = fndsaMPSub(gp[i], fndsaMPMMul(kv, t3[i], p, p0i), p)
			x := fndsaMPSub(
				fndsaMPMMul(t2[i], gp[i], p, p0i),
				fndsaMPMMul(t3[i], fp[i], p, p0i),
				p,
			)
			if x != rv {
				return false
			}
		}

		fndsaMPMkIGM(logn, p0.ig, p, p0i, t4)
		fndsaMPINTT(logn, fp, t4, p, p0i)
		fndsaMPINTT(logn, gp, t4, p, p0i)
		fndsaPolyMPNorm(logn, fp, p)
		fndsaPolyMPNorm(logn, gp, p)
	}

	return true
}

func fndsaMakeFGDepth0(logn uint32, f, g []int8, tmp []uint32) {
	n := 1 << logn
	p0 := fndsaPRIMES[0]
	ft := tmp[0:n]
	gt := tmp[n : 2*n]
	gm := tmp[2*n : 3*n]
	fndsaPolyMPSetSmall(logn, f, p0.p, ft)
	fndsaPolyMPSetSmall(logn, g, p0.p, gt)
	fndsaMPMkGM(logn, p0.g, p0.p, p0.p0i, gm)
	fndsaMPNTT(logn, ft, gm, p0.p, p0.p0i)
	fndsaMPNTT(logn, gt, gm, p0.p, p0.p0i)
}

func fndsaMakeFGStep(lognTop, depth uint32, work []uint32) {
	logn := lognTop - depth
	n := 1 << logn
	hn := n >> 1
	slen := fndsaModSmallBL[depth]
	tlen := fndsaModSmallBL[depth+1]

	copy(work[2*hn*tlen:2*hn*tlen+2*n*slen], work[0:2*n*slen])
	fd := work[0 : hn*tlen]
	gd := work[hn*tlen : 2*hn*tlen]
	fgs := work[2*hn*tlen : 2*hn*tlen+2*n*slen]
	data := work[2*hn*tlen+2*n*slen:]

	{
		fs := fgs[0 : n*slen]
		gs := fgs[n*slen : 2*n*slen]
		igm := data[0:n]
		for i := 0; i < slen; i++ {
			p := fndsaPRIMES[i].p
			p0i := fndsaPRIMES[i].p0i
			r2 := fndsaPRIMES[i].r2
			ks := i * n
			kd := i * hn
			for j := 0; j < hn; j++ {
				fd[kd+j] = fndsaMPMMul(fndsaMPMMul(fs[ks+2*j], fs[ks+2*j+1], p, p0i), r2, p, p0i)
				gd[kd+j] = fndsaMPMMul(fndsaMPMMul(gs[ks+2*j], gs[ks+2*j+1], p, p0i), r2, p, p0i)
			}
			fndsaMPMkIGM(logn, fndsaPRIMES[i].ig, p, p0i, igm)
			fndsaMPINTT(logn, fs[ks:ks+n], igm, p, p0i)
			fndsaMPINTT(logn, gs[ks:ks+n], igm, p, p0i)
		}
	}

	if tlen > slen {
		fndsaZIntRebuildCRT(fgs, slen, n, 2, true, data)

		fs := fgs[0 : n*slen]
		gs := fgs[n*slen : 2*n*slen]
		gm := data[0:n]
		t2 := data[n : 2*n]
		for i := slen; i < tlen; i++ {
			p := fndsaPRIMES[i].p
			p0i := fndsaPRIMES[i].p0i
			r2 := fndsaPRIMES[i].r2
			rx := fndsaMPRx31(uint32(slen), p, p0i, r2)
			fndsaMPMkGM(logn, fndsaPRIMES[i].g, p, p0i, gm)
			kd := i * hn

			for j := 0; j < n; j++ {
				t2[j] = fndsaZIntModSmallSigned(fs[j:], slen, n, p, p0i, r2, rx)
			}
			fndsaMPNTT(logn, t2, gm, p, p0i)
			for j := 0; j < hn; j++ {
				fd[kd+j] = fndsaMPMMul(fndsaMPMMul(t2[2*j], t2[2*j+1], p, p0i), r2, p, p0i)
			}

			for j := 0; j < n; j++ {
				t2[j] = fndsaZIntModSmallSigned(gs[j:], slen, n, p, p0i, r2, rx)
			}
			fndsaMPNTT(logn, t2, gm, p, p0i)
			for j := 0; j < hn; j++ {
				gd[kd+j] = fndsaMPMMul(fndsaMPMMul(t2[2*j], t2[2*j+1], p, p0i), r2, p, p0i)
			}
		}
	}
}

func fndsaMakeFGIntermediate(lognTop uint32, f, g []int8, depth uint32, work []uint32) {
	fndsaMakeFGDepth0(lognTop, f, g, work)
	for d := uint32(0); d < depth; d++ {
		fndsaMakeFGStep(lognTop, d, work)
	}
}

func fndsaMakeFGDeepest(logn uint32, f, g []int8, work []uint32) bool {
	fndsaMakeFGDepth0(logn, f, g, work)

	n := 1 << logn
	var b uint32
	for i := 0; i < n; i++ {
		b |= work[i] - 1
	}
	r := (b >> 31) == 0

	for d := uint32(0); d < logn; d++ {
		fndsaMakeFGStep(logn, d, work)
		d2 := d + 1
		if d2 < logn && d2 >= fndsaMinSaveFG[logn] {
			slen := fndsaModSmallBL[d2]
			fglen := slen << (logn + 1 - d2)
			savOff := len(work) - fglen
			copy(work[savOff:savOff+fglen], work[0:fglen])
			work = work[:savOff]
		}
	}

	return r
}
