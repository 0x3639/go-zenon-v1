package crypto

import (
	"crypto/rand"
	"crypto/sha3"
	"errors"
	"io"
)

const (
	fndsa512DetRNGDomain    = "zenon-fndsa512-det-rng:v1"
	fndsa512HedgedRNGDomain = "zenon-fndsa512-hedged-rng:v1"
)

// FNDSA512SigningKey is a decoded FN-DSA-512 (fn-dsa v0.3.0, logn = 9) private key
// holding the NTRU trapdoor polynomials, derived verifying key, 64-byte verifying key digest,
// and pre-expanded FFT basis B = [[g, -f], [G, -F]] in pure-integer emulated binary64 format.
type FNDSA512SigningKey struct {
	f             [fndsa512N]int8
	g             [fndsa512N]int8
	bigF          [fndsa512N]int8
	bigG          [fndsa512N]int8
	vrfyKey       [FNDSA512PubKeySize]byte
	hashedVrfyKey [64]byte
	basis         [4 * fndsa512N]fndsaFLR
	valid         bool
}

// ParseFNDSA512SigningKey decodes and validates a 1281-byte FN-DSA-512 private key,
// recomputing G = g*F/f mod q (verifying invertibility of f and coefficient bounds of G)
// and h = g/f mod q.
func ParseFNDSA512SigningKey(rawPriv []byte) (*FNDSA512SigningKey, error) {
	if len(rawPriv) != FNDSA512PrivKeySize {
		return nil, ErrInvalidFNDSA512PrivateKey
	}
	if rawPriv[0] != 0x50+byte(FNDSA512LogN) {
		return nil, ErrInvalidFNDSA512PrivateKey
	}

	var sk FNDSA512SigningKey
	n1, ok := fndsaTrimI8Decode(rawPriv[1:], sk.f[:], fndsa512NBitsFG)
	if !ok {
		sk.Zeroize()
		return nil, ErrInvalidFNDSA512PrivateKey
	}
	j := 1 + n1
	n2, ok := fndsaTrimI8Decode(rawPriv[j:], sk.g[:], fndsa512NBitsFG)
	if !ok {
		sk.Zeroize()
		return nil, ErrInvalidFNDSA512PrivateKey
	}
	j += n2
	n3, ok := fndsaTrimI8Decode(rawPriv[j:], sk.bigF[:], 8)
	if !ok || j+n3 != FNDSA512PrivKeySize {
		sk.Zeroize()
		return nil, ErrInvalidFNDSA512PrivateKey
	}

	var tmpU16 [2 * fndsa512N]uint16
	w0 := tmpU16[0:fndsa512N]
	w1 := tmpU16[fndsa512N : 2*fndsa512N]

	// w0 <- g/f (NTT)
	fndsaMQPolySmallToInt(FNDSA512LogN, sk.g[:], w0)
	fndsaMQPolySmallToInt(FNDSA512LogN, sk.f[:], w1)
	fndsaMQPolyIntToNTT(FNDSA512LogN, w0)
	fndsaMQPolyIntToNTT(FNDSA512LogN, w1)
	if !fndsaMQPolyDivNTT(FNDSA512LogN, w0, w1) {
		clear(tmpU16[:])
		sk.Zeroize()
		return nil, ErrInvalidFNDSA512PrivateKey
	}

	// w1 <- h*F = g*F/f = G (NTT)
	fndsaMQPolySmallToInt(FNDSA512LogN, sk.bigF[:], w1)
	fndsaMQPolyIntToNTT(FNDSA512LogN, w1)
	fndsaMQPolyMulNTT(FNDSA512LogN, w1, w0)

	// Encode verifying key h and hash it with SHAKE256.
	fndsaMQPolyNTTToInt(FNDSA512LogN, w0)
	fndsaMQPolyIntToExt(FNDSA512LogN, w0)
	sk.vrfyKey[0] = byte(FNDSA512LogN)
	_ = fndsaModQEncode(w0, sk.vrfyKey[1:])

	var sh sha3.SHAKE
	_, _ = sh.Write(sk.vrfyKey[:])
	_, _ = sh.Read(sk.hashedVrfyKey[:])

	// Recover G and verify all coefficients lie in [-127, +127].
	fndsaMQPolyNTTToInt(FNDSA512LogN, w1)
	if !fndsaMQPolyIntToSmall(FNDSA512LogN, w1, sk.bigG[:]) {
		clear(tmpU16[:])
		sk.Zeroize()
		return nil, ErrInvalidFNDSA512PrivateKey
	}
	clear(tmpU16[:])

	fndsaComputeBasis(FNDSA512LogN, sk.f[:], sk.g[:], sk.bigF[:], sk.bigG[:], sk.basis[:])
	sk.valid = true
	return &sk, nil
}

// PublicKeyBytes returns the 897-byte encoded FN-DSA-512 public key corresponding to sk.
func (sk *FNDSA512SigningKey) PublicKeyBytes() [FNDSA512PubKeySize]byte {
	if sk == nil || !sk.valid {
		return [FNDSA512PubKeySize]byte{}
	}
	return sk.vrfyKey
}

// Zeroize overwrites all secret key material and precomputed basis buffers in sk.
func (sk *FNDSA512SigningKey) Zeroize() {
	if sk == nil {
		return
	}
	clear(sk.f[:])
	clear(sk.g[:])
	clear(sk.bigF[:])
	clear(sk.bigG[:])
	clear(sk.vrfyKey[:])
	clear(sk.hashedVrfyKey[:])
	clear(sk.basis[:])
	sk.valid = false
}

// SignWithRNG generates a 666-byte FN-DSA-512 signature using entropy from rng,
// domain separation context domainCtx (at most 255 bytes), FN-DSA v0.3.0 hash identifier
// hashID ([0x00] for raw message signing or a DER ASN.1 OID for pre-hashed digests),
// and message/digest hv.
func (sk *FNDSA512SigningKey) SignWithRNG(
	rng io.Reader,
	domainCtx []byte,
	hashID []byte,
	hv []byte,
) ([FNDSA512SigSize]byte, error) {
	var sig [FNDSA512SigSize]byte
	if sk == nil || !sk.valid {
		return sig, ErrInvalidFNDSA512PrivateKey
	}
	if rng == nil {
		return sig, errors.New("crypto: nil RNG for FN-DSA-512 signing")
	}
	if len(domainCtx) > 255 {
		return sig, ErrInvalidFNDSA512Context
	}
	isRaw, ok := fndsaValidateHashID(hashID)
	if !ok {
		return sig, ErrInvalidFNDSA512Context
	}

	const n = fndsa512N
	var nonce [fndsa512NonceSize]byte
	var seed [56]byte
	var hm [n]uint16
	var s2 [n]int16
	var tmpFLR [9 * n]fndsaFLR

	defer func() {
		clear(nonce[:])
		clear(seed[:])
		clear(hm[:])
		clear(s2[:])
		clear(tmpFLR[:])
	}()

	invQ := fndsaFLRScaled(6004310871091074, -66)

	for {
		if _, err := io.ReadFull(rng, nonce[:]); err != nil {
			return [FNDSA512SigSize]byte{}, err
		}
		fndsaHashToPoint(nonce[:], &sk.hashedVrfyKey, domainCtx, hashID, isRaw, hv, &hm)

		if _, err := io.ReadFull(rng, seed[:]); err != nil {
			return [FNDSA512SigSize]byte{}, err
		}
		samp := newFNDSASampler(FNDSA512LogN, seed[:])

		b00 := sk.basis[0*n : 1*n]
		b01 := sk.basis[1*n : 2*n]
		b10 := sk.basis[2*n : 3*n]
		b11 := sk.basis[3*n : 4*n]

		{
			g00 := tmpFLR[0*n : 1*n]
			g01 := tmpFLR[1*n : 2*n]
			g11 := tmpFLR[2*n : 3*n]
			t0 := tmpFLR[3*n : 4*n]
			t1 := tmpFLR[4*n : 5*n]

			copy(g00, b00)
			fndsaFLRPolyMulOwnAdjFFT(FNDSA512LogN, g00)
			copy(t0, b01)
			fndsaFLRPolyMulOwnAdjFFT(FNDSA512LogN, t0)
			fndsaFLRPolyAdd(FNDSA512LogN, g00, t0)

			copy(g01, b00)
			fndsaFLRPolyMulAdjFFT(FNDSA512LogN, g01, b10)
			copy(t0, b01)
			fndsaFLRPolyMulAdjFFT(FNDSA512LogN, t0, b11)
			fndsaFLRPolyAdd(FNDSA512LogN, g01, t0)

			copy(g11, b10)
			fndsaFLRPolyMulOwnAdjFFT(FNDSA512LogN, g11)
			copy(t0, b11)
			fndsaFLRPolyMulOwnAdjFFT(FNDSA512LogN, t0)
			fndsaFLRPolyAdd(FNDSA512LogN, g11, t0)

			copy(t0, b11)
			copy(t1, b01)
		}

		// Layout in tmpFLR: g00, g01, g11, b11, b01.
		{
			tb11 := tmpFLR[3*n : 4*n]
			tb01 := tmpFLR[4*n : 5*n]
			t0 := tmpFLR[5*n : 6*n]
			t1 := tmpFLR[6*n : 7*n]

			for i := 0; i < n; i++ {
				t0[i] = fndsaFLRFromI32(int32(hm[i]))
			}

			fndsaFLRFFT(FNDSA512LogN, t0)
			copy(t1, t0)
			fndsaFLRPolyMulFFT(FNDSA512LogN, t1, tb01)
			fndsaFLRPolyMulConst(FNDSA512LogN, t1, invQ.neg())
			fndsaFLRPolyMulFFT(FNDSA512LogN, t0, tb11)
			fndsaFLRPolyMulConst(FNDSA512LogN, t0, invQ)
		}

		copy(tmpFLR[3*n:5*n], tmpFLR[5*n:7*n])

		// Layout in tmpFLR: g00, g01, g11, t0, t1, work(4*n).
		{
			g00 := tmpFLR[0*n : 1*n]
			g01 := tmpFLR[1*n : 2*n]
			g11 := tmpFLR[2*n : 3*n]
			t0 := tmpFLR[3*n : 4*n]
			t1 := tmpFLR[4*n : 5*n]
			work := tmpFLR[5*n : 9*n]
			samp.ffsampFFT(t0, t1, g00, g01, g11, work)
		}

		// Rearrange layout to: b00, b01, b10, b11, t0, t1, tx, ty.
		copy(tmpFLR[4*n:6*n], tmpFLR[3*n:5*n])
		copy(tmpFLR[0:4*n], sk.basis[:])

		tb00 := tmpFLR[0*n : 1*n]
		tb01 := tmpFLR[1*n : 2*n]
		tb10 := tmpFLR[2*n : 3*n]
		tb11 := tmpFLR[3*n : 4*n]
		t0 := tmpFLR[4*n : 5*n]
		t1 := tmpFLR[5*n : 6*n]
		tx := tmpFLR[6*n : 7*n]
		ty := tmpFLR[7*n : 8*n]

		copy(tx, t0)
		copy(ty, t1)
		fndsaFLRPolyMulFFT(FNDSA512LogN, tx, tb00)
		fndsaFLRPolyMulFFT(FNDSA512LogN, ty, tb10)
		fndsaFLRPolyAdd(FNDSA512LogN, tx, ty)
		copy(ty, t0)
		fndsaFLRPolyMulFFT(FNDSA512LogN, ty, tb01)
		copy(t0, tx)
		fndsaFLRPolyMulFFT(FNDSA512LogN, t1, tb11)
		fndsaFLRPolyAdd(FNDSA512LogN, t1, ty)
		fndsaFLRIFFT(FNDSA512LogN, t0)
		fndsaFLRIFFT(FNDSA512LogN, t1)

		var sqn uint32
		var ng uint32
		for i := 0; i < n; i++ {
			z := int32(hm[i]) - int32(t0[i].rint())
			zs := int32(int16(z))
			sqn += uint32(zs * zs)
			ng |= sqn
		}

		for i := 0; i < n; i++ {
			sz := int16(-t1[i].rint())
			z := int32(sz)
			sqn += uint32(z * z)
			ng |= sqn
			s2[i] = sz
		}

		sqn |= uint32(int32(ng) >> 31)
		if sqn > fndsaSQBeta512 {
			continue
		}

		if fndsaCompEncode(s2[:], sig[1+fndsa512NonceSize:]) {
			sig[0] = 0x30 + byte(FNDSA512LogN)
			copy(sig[1:1+fndsa512NonceSize], nonce[:])
			return sig, nil
		}
	}
}

// SignFNDSA512Hedged signs raw message msg under domainCtx using HASH_ID_RAW ([0x00])
// and a genuinely hedged SHAKE256 stream mixing 64 bytes of fresh crypto/rand entropy
// with rawPriv, domainCtx, and msg (so CSPRNG randomness protects against multi-implementation
// transcript divergence while key+message hedging protects against RNG degradation, LOW-3).
func SignFNDSA512Hedged(
	rawPriv []byte,
	msg []byte,
	domainCtx string,
) ([FNDSA512SigSize]byte, error) {
	if len(domainCtx) > 255 {
		return [FNDSA512SigSize]byte{}, ErrInvalidFNDSA512Context
	}
	sk, err := ParseFNDSA512SigningKey(rawPriv)
	if err != nil {
		return [FNDSA512SigSize]byte{}, err
	}
	defer sk.Zeroize()

	var sysRnd [64]byte
	if _, err := io.ReadFull(rand.Reader, sysRnd[:]); err != nil {
		return [FNDSA512SigSize]byte{}, err
	}
	defer clear(sysRnd[:])

	hedgedRNG := sha3.NewSHAKE256()
	_, _ = hedgedRNG.Write([]byte(fndsa512HedgedRNGDomain))
	_, _ = hedgedRNG.Write(sysRnd[:])
	_, _ = hedgedRNG.Write(rawPriv)
	var ctxBuf [256]byte
	ctxBuf[0] = byte(len(domainCtx))
	ctxN := copy(ctxBuf[1:], domainCtx)
	_, _ = hedgedRNG.Write(ctxBuf[:1+ctxN])
	if len(msg) > 0 {
		_, _ = hedgedRNG.Write(msg)
	}

	var rawHashID = [1]byte{0x00}
	return sk.SignWithRNG(hedgedRNG, ctxBuf[1:1+ctxN], rawHashID[:], msg)
}

// SignFNDSA512Deterministic deterministically signs raw message msg under domainCtx
// using HASH_ID_RAW ([0x00]) and a SHAKE256 stream seeded with
// "zenon-fndsa512-det-rng:v1" || rawPriv || [byte(len(domainCtx))] || domainCtx || msg.
// Prefer SignFNDSA512Hedged in production; deterministic mode is intended for KATs
// and bit-exact reproducible test vectors.
func SignFNDSA512Deterministic(
	rawPriv []byte,
	msg []byte,
	domainCtx string,
) ([FNDSA512SigSize]byte, error) {
	if len(domainCtx) > 255 {
		return [FNDSA512SigSize]byte{}, ErrInvalidFNDSA512Context
	}
	sk, err := ParseFNDSA512SigningKey(rawPriv)
	if err != nil {
		return [FNDSA512SigSize]byte{}, err
	}
	defer sk.Zeroize()

	var detRNG sha3.SHAKE
	_, _ = detRNG.Write([]byte(fndsa512DetRNGDomain))
	_, _ = detRNG.Write(rawPriv)
	var ctxBuf [256]byte
	ctxBuf[0] = byte(len(domainCtx))
	ctxN := copy(ctxBuf[1:], domainCtx)
	_, _ = detRNG.Write(ctxBuf[:1+ctxN])
	if len(msg) > 0 {
		_, _ = detRNG.Write(msg)
	}

	var rawHashID = [1]byte{0x00}
	return sk.SignWithRNG(&detRNG, ctxBuf[1:1+ctxN], rawHashID[:], msg)
}

func fndsaComputeBasis(logn uint32, f, g, bigF, bigG []int8, basis []fndsaFLR) {
	n := 1 << logn
	b00 := basis[0*n : 1*n]
	b01 := basis[1*n : 2*n]
	b10 := basis[2*n : 3*n]
	b11 := basis[3*n : 4*n]

	fndsaFLRPolySetSmall(logn, b01, f)
	fndsaFLRPolySetSmall(logn, b00, g)
	fndsaFLRPolySetSmall(logn, b11, bigF)
	fndsaFLRPolySetSmall(logn, b10, bigG)
	fndsaFLRFFT(logn, b01)
	fndsaFLRFFT(logn, b00)
	fndsaFLRFFT(logn, b11)
	fndsaFLRFFT(logn, b10)
	fndsaFLRPolyNeg(logn, b01)
	fndsaFLRPolyNeg(logn, b11)
}

// ============================================================================
// Pure-integer IEEE-754 binary64 emulation (fn_dsa_sign::flr_emu)
// ============================================================================

type fndsaFLR uint64

const (
	fndsaFLRM63   = uint64(0x7FFFFFFFFFFFFFFF)
	fndsaFLRM52   = uint64(0x000FFFFFFFFFFFFF)
	fndsaFLRZero  = fndsaFLR(0)
	fndsaFLRNZero = fndsaFLR(uint64(1) << 63)
	fndsaFLROne   = fndsaFLR(0x3ff0000000000000)
)

var fndsaFLRExpmCoeffs = [13]uint64{
	0x00000004741183A3,
	0x00000036548CFC06,
	0x0000024FDCBF140A,
	0x0000171D939DE045,
	0x0000D00CF58F6F84,
	0x000680681CF796E3,
	0x002D82D8305B0FEA,
	0x011111110E066FD0,
	0x0555555555070F00,
	0x155555555581FF00,
	0x400000000002B400,
	0x7FFFFFFFFFFF4800,
	0x8000000000000000,
}

func fndsaLZCntNZ64Step(x, n, c uint32) (uint32, uint32) {
	y := x >> n
	m := uint32(int32(y-1) >> n)
	return y | (m & x), c + (n & m)
}

func fndsaLZCntNZ64(x uint64) uint32 {
	x |= 1
	y := x >> 32
	m := uint32((y - 1) >> 32)
	x32 := uint32(y) | (m & uint32(x))
	c := m & 32

	x32, c = fndsaLZCntNZ64Step(x32, 16, c)
	x32, c = fndsaLZCntNZ64Step(x32, 8, c)
	x32, c = fndsaLZCntNZ64Step(x32, 4, c)
	x32, c = fndsaLZCntNZ64Step(x32, 2, c)
	return c + (1 - (x32 >> 1))
}

func fndsaFLRNorm64(m uint64, e int32) (uint64, int32) {
	c := fndsaLZCntNZ64(m | 1)
	return m << c, e - int32(c)
}

func fndsaFLRMake(s uint64, e int32, m uint64) fndsaFLR {
	cc := (uint64(0xC8) >> (uint32(m) & 7)) & 1
	return fndsaFLR((s << 63) + (uint64(int64(e+1076)) << 52) + (m >> 2) + cc)
}

func fndsaFLRMakeZ(s uint64, e int32, m uint64) fndsaFLR {
	t := -uint32(m >> 54)
	eu := uint32(e+1076) & t
	cc := (uint64(0xC8) >> (uint32(m) & 7)) & 1
	return fndsaFLR((s << 63) + (uint64(eu) << 52) + (m >> 2) + cc)
}

func fndsaFLRScaled(j int64, sc int32) fndsaFLR {
	s := uint64(j >> 63)
	ju := (uint64(j) ^ s) - s
	m, e := fndsaFLRNorm64(ju, sc+9)
	m = (m | ((m & 0x1FF) + 0x1FF)) >> 9
	return fndsaFLRMakeZ(s, e, m)
}

func fndsaFLRFromI64(j int64) fndsaFLR {
	return fndsaFLRScaled(j, 0)
}

func fndsaFLRFromI32(j int32) fndsaFLR {
	return fndsaFLRScaled(int64(j), 0)
}

func (a fndsaFLR) half() fndsaFLR {
	x := uint64(a)
	y := x - (uint64(1) << 52)
	return fndsaFLR(y + (((x ^ y) >> 11) & (uint64(1) << 52)))
}

func (a fndsaFLR) double() fndsaFLR {
	x := uint64(a)
	d := ((x & 0x7FF0000000000000) + 0x7FF0000000000000) >> 11
	return fndsaFLR(x + (d & (uint64(1) << 52)))
}

func (a fndsaFLR) mul2p63() fndsaFLR {
	x := uint64(a)
	d := int64((x & 0x7FF0000000000000) + 0x7FF0000000000000)
	du := uint64(d>>11) & (uint64(63) << 52)
	return fndsaFLR(x + du)
}

func fndsaFLRSliceDiv2e(f []fndsaFLR, e uint32) {
	ee := uint64(e) << 52
	for i := 0; i < len(f); i++ {
		x := uint64(f[i])
		y := x - ee
		ov := uint64(int64(x^y) >> 11)
		f[i] = fndsaFLR(y + (ov & ee))
	}
}

func (a fndsaFLR) rint() int64 {
	xu := uint64(a)
	m := ((xu << 10) | (uint64(1) << 62)) & fndsaFLRM63
	ei := int32(1085) - (int32(xu>>52) & 0x7FF)
	m &= uint64(int64(ei-64) >> 14)
	e := uint32(ei & 63)

	z := m << (63 - e)
	y := ((z & 0x3FFFFFFFFFFFFFFF) + 0x3FFFFFFFFFFFFFFF) >> 1
	lo := (z | y) >> 61
	cc := (uint64(0xC8) >> uint32(lo)) & 1

	x := (m >> e) + cc
	s := uint64(int64(xu) >> 63)
	return int64((x ^ s) - s)
}

func (a fndsaFLR) floor() int64 {
	xu := uint64(a)
	m := ((xu << 10) | (uint64(1) << 62)) & fndsaFLRM63
	s := int64(xu) >> 63
	x := (int64(m) ^ s) - s
	ei := int32(1085) - (int32(xu>>52) & 0x7FF)
	e := uint32(ei|((63-ei)>>16)) & 63
	return x >> e
}

func (a fndsaFLR) trunc() int64 {
	xu := uint64(a)
	m := ((xu << 10) | (uint64(1) << 62)) & fndsaFLRM63
	ei := int32(1085) - (int32(xu>>52) & 0x7FF)
	e := uint32(ei|((63-ei)>>16)) & 63
	x := m >> e
	s := int64(xu) >> 63
	return (int64(x) ^ s) - s
}

func (a fndsaFLR) add(other fndsaFLR) fndsaFLR {
	x, y := uint64(a), uint64(other)
	za := (x & fndsaFLRM63) - (y & fndsaFLRM63)
	za |= (za - 1) & x
	mask := (x ^ y) & uint64(int64(za)>>63)
	x ^= mask
	y ^= mask

	exu := uint32(x >> 52)
	sx := exu >> 11
	exu &= 0x7FF
	xu := ((x & fndsaFLRM52) << 3) | (uint64((exu+0x7FF)>>11) << 55)
	ex := int32(exu) - 1078

	eyu := uint32(y >> 52)
	sy := eyu >> 11
	eyu &= 0x7FF
	yu := ((y & fndsaFLRM52) << 3) | (uint64((eyu+0x7FF)>>11) << 55)
	ey := int32(eyu) - 1078

	ni := ex - ey
	yu &= uint64(int64((ni - 60) >> 16))
	n := uint32(ni) & 63

	m := (uint64(1) << n) - 1
	yu = (yu | ((yu & m) + m)) >> n

	dm := -uint64(sx ^ sy)
	zu := xu + (yu - ((yu << 1) & dm))

	zu, ez := fndsaFLRNorm64(zu, ex)
	zu = (zu | ((zu & 0x1FF) + 0x1FF)) >> 9
	ez += 9
	return fndsaFLRMakeZ(uint64(sx), ez, zu)
}

func (a fndsaFLR) sub(other fndsaFLR) fndsaFLR {
	return a.add(fndsaFLR(uint64(other) ^ (uint64(1) << 63)))
}

func (a fndsaFLR) neg() fndsaFLR {
	return fndsaFLR(uint64(a) ^ (uint64(1) << 63))
}

func (a fndsaFLR) abs() fndsaFLR {
	return fndsaFLR(uint64(a) & fndsaFLRM63)
}

func (a fndsaFLR) mul(other fndsaFLR) fndsaFLR {
	a0, b0 := uint64(a), uint64(other)
	xu := (a0 & fndsaFLRM52) | (uint64(1) << 52)
	yu := (b0 & fndsaFLRM52) | (uint64(1) << 52)

	x0, x1 := uint32(xu)&0x01FFFFFF, uint32(xu>>25)
	y0, y1 := uint32(yu)&0x01FFFFFF, uint32(yu>>25)
	w := uint64(x0) * uint64(y0)
	z0, z1 := uint32(w)&0x01FFFFFF, uint32(w>>25)
	w = uint64(x1) * uint64(y0)
	z1 += uint32(w) & 0x01FFFFFF
	h := uint32(w >> 25)
	w = uint64(x0) * uint64(y1)
	z1 += uint32(w) & 0x01FFFFFF
	h += uint32(w >> 25)
	w = uint64(x1) * uint64(y1)
	zu := w + uint64(h+(z1>>25))
	z1 &= 0x01FFFFFF

	zu |= uint64(((z0 | z1) + 0x01FFFFFF) >> 25)
	es := uint32(zu>>55) & 1
	zu = (zu >> es) | (zu & 1)

	ex := int32(a0>>52) & 0x7FF
	ey := int32(b0>>52) & 0x7FF
	e := ex + ey - 2100 + int32(es)
	s := (a0 ^ b0) >> 63

	dz := ((ex - 1) | (ey - 1)) >> 16
	e ^= dz & (e ^ -1076)
	zu &= ^uint64(int64(dz))
	return fndsaFLRMake(s, e, zu)
}

func (a fndsaFLR) square() fndsaFLR {
	return a.mul(a)
}

func (a fndsaFLR) div(other fndsaFLR) fndsaFLR {
	a0, b0 := uint64(a), uint64(other)
	xu := (a0 & fndsaFLRM52) | (uint64(1) << 52)
	yu := (b0 & fndsaFLRM52) | (uint64(1) << 52)

	var q uint64
	for i := 0; i < 55; i++ {
		b := ((xu - yu) >> 63) - 1
		xu -= b & yu
		q |= b & 1
		xu <<= 1
		q <<= 1
	}
	q |= (xu | (-xu)) >> 63

	es := uint32(q>>55) & 1
	q = (q >> es) | (q & 1)

	ex := int32(a0>>52) & 0x7FF
	ey := int32(b0>>52) & 0x7FF
	e := ex - ey - 55 + int32(es)
	s := (a0 ^ b0) >> 63

	dz := (ex - 1) >> 16
	e ^= dz & (e ^ -1076)
	dm := ^uint64(int64(dz))
	s &= dm
	q &= dm
	return fndsaFLRMake(s, e, q)
}

func (a fndsaFLR) sqrt() fndsaFLR {
	a0 := uint64(a)
	xu := (a0 & fndsaFLRM52) | (uint64(1) << 52)
	ex := uint32(a0>>52) & 0x7FF
	e := int32(ex) - 1023

	xu += uint64(int64(-(e & 1))) & xu
	e >>= 1
	xu <<= 1

	var q, s uint64
	r := uint64(1) << 53
	for i := 0; i < 54; i++ {
		t := s + r
		b := ((xu - t) >> 63) - 1
		s += (r << 1) & b
		xu -= t & b
		q += r & b
		xu <<= 1
		r >>= 1
	}
	q <<= 1
	q |= (xu | (-xu)) >> 63
	e -= 54
	q &= -uint64((ex + 0x7FF) >> 11)
	return fndsaFLRMakeZ(0, e, q)
}

func (a fndsaFLR) expmP63(ccs fndsaFLR) uint64 {
	y := fndsaFLRExpmCoeffs[0]
	z := uint64(a.mul2p63().trunc()) << 1
	z0, z1 := uint32(z), uint32(z>>32)
	for i := 1; i < len(fndsaFLRExpmCoeffs); i++ {
		y0, y1 := uint32(y), uint32(y>>32)
		f := uint64(z0) * uint64(y0)
		aa := uint64(z0)*uint64(y1) + (f >> 32)
		bb := uint64(z1) * uint64(y0)
		c := (aa >> 32) + (bb >> 32) +
			((uint64(uint32(aa)) + uint64(uint32(bb))) >> 32) +
			uint64(z1)*uint64(y1)
		y = fndsaFLRExpmCoeffs[i] - c
	}

	z = uint64(ccs.mul2p63().trunc()) << 1
	z0, z1 = uint32(z), uint32(z>>32)
	y0, y1 := uint32(y), uint32(y>>32)
	f := uint64(z0) * uint64(y0)
	aa := uint64(z0)*uint64(y1) + (f >> 32)
	bb := uint64(z1) * uint64(y0)
	y = (aa >> 32) + (bb >> 32) +
		((uint64(uint32(aa)) + uint64(uint32(bb))) >> 32) +
		uint64(z1)*uint64(y1)
	return y
}

// ============================================================================
// Emulated binary64 polynomial operations (fn_dsa_sign::poly, portable FLR)
// ============================================================================

func fndsaFLCMul(xRe, xIm, yRe, yIm fndsaFLR) (fndsaFLR, fndsaFLR) {
	return xRe.mul(yRe).sub(xIm.mul(yIm)), xRe.mul(yIm).add(xIm.mul(yRe))
}

func fndsaFLRFFT(logn uint32, f []fndsaFLR) {
	n := 1 << logn
	hn := n >> 1
	t := hn
	for lm := uint32(1); lm < logn; lm++ {
		m := 1 << lm
		hm := m >> 1
		ht := t >> 1
		j0 := 0
		for i := 0; i < hm; i++ {
			sRe := fndsaFLRGM[((m+i)<<1)+0]
			sIm := fndsaFLRGM[((m+i)<<1)+1]
			for j := 0; j < ht; j++ {
				j1 := j0 + j
				j2 := j1 + ht
				xRe := f[j1]
				xIm := f[j1+hn]
				yRe := f[j2]
				yIm := f[j2+hn]
				zRe, zIm := fndsaFLCMul(yRe, yIm, sRe, sIm)
				f[j1] = xRe.add(zRe)
				f[j1+hn] = xIm.add(zIm)
				f[j2] = xRe.sub(zRe)
				f[j2+hn] = xIm.sub(zIm)
			}
			j0 += t
		}
		t = ht
	}
}

func fndsaFLRIFFT(logn uint32, f []fndsaFLR) {
	n := 1 << logn
	hn := n >> 1
	t := 1
	for lm := uint32(1); lm < logn; lm++ {
		hm := 1 << (logn - lm)
		dt := t << 1
		j0 := 0
		for i := 0; i < (hm >> 1); i++ {
			sRe := fndsaFLRGM[((hm+i)<<1)+0]
			sIm := fndsaFLRGM[((hm+i)<<1)+1].neg()
			for j := 0; j < t; j++ {
				j1 := j0 + j
				j2 := j1 + t
				xRe := f[j1]
				xIm := f[j1+hn]
				yRe := f[j2]
				yIm := f[j2+hn]
				f[j1] = xRe.add(yRe)
				f[j1+hn] = xIm.add(yIm)
				dxRe := xRe.sub(yRe)
				dxIm := xIm.sub(yIm)
				zRe, zIm := fndsaFLCMul(dxRe, dxIm, sRe, sIm)
				f[j2] = zRe
				f[j2+hn] = zIm
			}
			j0 += dt
		}
		t = dt
	}
	fndsaFLRSliceDiv2e(f[:n], logn-1)
}

func fndsaFLRPolySetSmall(logn uint32, d []fndsaFLR, f []int8) {
	n := 1 << logn
	for i := 0; i < n; i++ {
		d[i] = fndsaFLRFromI32(int32(f[i]))
	}
}

func fndsaFLRPolyAdd(logn uint32, a, b []fndsaFLR) {
	n := 1 << logn
	for i := 0; i < n; i++ {
		a[i] = a[i].add(b[i])
	}
}

func fndsaFLRPolySub(logn uint32, a, b []fndsaFLR) {
	n := 1 << logn
	for i := 0; i < n; i++ {
		a[i] = a[i].sub(b[i])
	}
}

func fndsaFLRPolyNeg(logn uint32, a []fndsaFLR) {
	n := 1 << logn
	for i := 0; i < n; i++ {
		a[i] = a[i].neg()
	}
}

func fndsaFLRPolyMulFFT(logn uint32, a, b []fndsaFLR) {
	hn := 1 << (logn - 1)
	for i := 0; i < hn; i++ {
		re, im := fndsaFLCMul(a[i], a[i+hn], b[i], b[i+hn])
		a[i] = re
		a[i+hn] = im
	}
}

func fndsaFLRPolyMulAdjFFT(logn uint32, a, b []fndsaFLR) {
	hn := 1 << (logn - 1)
	for i := 0; i < hn; i++ {
		re, im := fndsaFLCMul(a[i], a[i+hn], b[i], b[i+hn].neg())
		a[i] = re
		a[i+hn] = im
	}
}

func fndsaFLRPolyMulOwnAdjFFT(logn uint32, a []fndsaFLR) {
	hn := 1 << (logn - 1)
	for i := 0; i < hn; i++ {
		a[i] = a[i].square().add(a[i+hn].square())
		a[i+hn] = fndsaFLRZero
	}
}

func fndsaFLRPolyMulConst(logn uint32, a []fndsaFLR, x fndsaFLR) {
	n := 1 << logn
	for i := 0; i < n; i++ {
		a[i] = a[i].mul(x)
	}
}

func fndsaFLRPolyLDLFFT(logn uint32, g00, g01, g11 []fndsaFLR) {
	hn := 1 << (logn - 1)
	for i := 0; i < hn; i++ {
		g00Re := g00[i]
		g01Re, g01Im := g01[i], g01[i+hn]
		g11Re := g11[i]
		invG00Re := fndsaFLROne.div(g00Re)
		muRe, muIm := g01Re.mul(invG00Re), g01Im.mul(invG00Re)
		zoRe := muRe.mul(g01Re).add(muIm.mul(g01Im))
		g11[i] = g11Re.sub(zoRe)
		g01[i] = muRe
		g01[i+hn] = muIm.neg()
	}
}

func fndsaFLRPolySplitFFT(logn uint32, f0, f1, f []fndsaFLR) {
	if logn == 1 {
		f0[0] = f[0]
		f1[0] = f[1]
		return
	}
	hn := 1 << (logn - 1)
	qn := hn >> 1
	for i := 0; i < qn; i++ {
		aRe, aIm := f[(i<<1)+0], f[(i<<1)+0+hn]
		bRe, bIm := f[(i<<1)+1], f[(i<<1)+1+hn]

		tRe, tIm := aRe.add(bRe), aIm.add(bIm)
		f0[i] = tRe.half()
		f0[i+qn] = tIm.half()

		tRe, tIm = aRe.sub(bRe), aIm.sub(bIm)
		uRe, uIm := fndsaFLCMul(
			tRe, tIm,
			fndsaFLRGM[((i+hn)<<1)+0],
			fndsaFLRGM[((i+hn)<<1)+1].neg(),
		)
		f1[i] = uRe.half()
		f1[i+qn] = uIm.half()
	}
}

func fndsaFLRPolySplitSelfAdjFFT(logn uint32, f0, f1, f []fndsaFLR) {
	if logn == 1 {
		f0[0] = f[0]
		f1[0] = fndsaFLRZero
		return
	}
	hn := 1 << (logn - 1)
	qn := hn >> 1
	for i := 0; i < qn; i++ {
		aRe := f[(i<<1)+0]
		bRe := f[(i<<1)+1]

		tRe := aRe.add(bRe)
		f0[i] = tRe.half()
		f0[i+qn] = fndsaFLRZero

		tRe = aRe.sub(bRe).half()
		f1[i] = tRe.mul(fndsaFLRGM[((i+hn)<<1)+0])
		f1[i+qn] = tRe.mul(fndsaFLRGM[((i+hn)<<1)+1].neg())
	}
}

func fndsaFLRPolyMergeFFT(logn uint32, f, f0, f1 []fndsaFLR) {
	if logn == 1 {
		f[0] = f0[0]
		f[1] = f1[0]
		return
	}
	hn := 1 << (logn - 1)
	qn := hn >> 1
	for i := 0; i < qn; i++ {
		aRe, aIm := f0[i], f0[i+qn]
		bRe, bIm := fndsaFLCMul(
			f1[i], f1[i+qn],
			fndsaFLRGM[((i+hn)<<1)+0],
			fndsaFLRGM[((i+hn)<<1)+1],
		)
		f[(i<<1)+0] = aRe.add(bRe)
		f[(i<<1)+0+hn] = aIm.add(bIm)
		f[(i<<1)+1] = aRe.sub(bRe)
		f[(i<<1)+1+hn] = aIm.sub(bIm)
	}
}

// ============================================================================
// Fast Fourier Gaussian Sampler (fn_dsa_sign::sampler)
// ============================================================================

var fndsaInvSigma = [11]fndsaFLR{
	fndsaFLRZero,
	fndsaFLRScaled(7961475618707097, -60),
	fndsaFLRScaled(7851656902127320, -60),
	fndsaFLRScaled(7746260754658859, -60),
	fndsaFLRScaled(7595833604889141, -60),
	fndsaFLRScaled(7453842886538220, -60),
	fndsaFLRScaled(7319528409832599, -60),
	fndsaFLRScaled(7192222552237877, -60),
	fndsaFLRScaled(7071336252758509, -60),
	fndsaFLRScaled(6956347512113097, -60),
	fndsaFLRScaled(6846791885593314, -60),
}

var fndsaSigmaMin = [11]fndsaFLR{
	fndsaFLRZero,
	fndsaFLRScaled(5028307297130123, -52),
	fndsaFLRScaled(5098636688852518, -52),
	fndsaFLRScaled(5168009084304506, -52),
	fndsaFLRScaled(5270355833453349, -52),
	fndsaFLRScaled(5370752584786614, -52),
	fndsaFLRScaled(5469306724145091, -52),
	fndsaFLRScaled(5566116128735780, -52),
	fndsaFLRScaled(5661270305715104, -52),
	fndsaFLRScaled(5754851361258101, -52),
	fndsaFLRScaled(5846934829975396, -52),
}

var fndsaGauss0 = [18][3]uint32{
	{10745844, 3068844, 3741698},
	{5559083, 1580863, 8248194},
	{2260429, 13669192, 2736639},
	{708981, 4421575, 10046180},
	{169348, 7122675, 4136815},
	{30538, 13063405, 7650655},
	{4132, 14505003, 7826148},
	{417, 16768101, 11363290},
	{31, 8444042, 8086568},
	{1, 12844466, 265321},
	{0, 1232676, 13644283},
	{0, 38047, 9111839},
	{0, 870, 6138264},
	{0, 14, 12545723},
	{0, 0, 3104126},
	{0, 0, 28824},
	{0, 0, 198},
	{0, 0, 1},
}

type fndsaPRNG interface {
	nextU8() uint8
	nextU64() uint64
}

type fndsaSampler struct {
	rng        fndsaSHAKE256PRNG
	customPRNG fndsaPRNG
	logn       uint32
}

func newFNDSASampler(logn uint32, seed []byte) fndsaSampler {
	return fndsaSampler{
		rng:  newFNDSASHAKE256PRNG(seed),
		logn: logn,
	}
}

func (s *fndsaSampler) prngNextU8() uint8 {
	if s.customPRNG != nil {
		return s.customPRNG.nextU8()
	}
	return s.rng.nextU8()
}

func (s *fndsaSampler) prngNextU64() uint64 {
	if s.customPRNG != nil {
		return s.customPRNG.nextU64()
	}
	return s.rng.nextU64()
}

func (s *fndsaSampler) next(mu, isigma fndsaFLR) int32 {
	inv2SqrSigma0 := fndsaFLRScaled(5435486223186882, -55)

	si := mu.floor()
	r := mu.sub(fndsaFLRFromI64(si))
	sInt := int32(si)

	dss := isigma.square().half()
	ccs := isigma.mul(fndsaSigmaMin[s.logn])

	for {
		z0 := s.gaussian0()
		b := int32(s.prngNextU8()) & 1
		z := b + ((b<<1)-1)*z0

		x := fndsaFLRFromI64(int64(z)).sub(r).square().mul(dss)
		x = x.sub(fndsaFLRFromI64(int64(z0 * z0)).mul(inv2SqrSigma0))
		if s.berExp(x, ccs) {
			return sInt + z
		}
	}
}

func (s *fndsaSampler) gaussian0() int32 {
	lo := s.prngNextU64()
	hi := s.prngNextU8()
	v0 := uint32(lo) & 0xFFFFFF
	v1 := uint32(lo>>24) & 0xFFFFFF
	v2 := uint32(lo>>48) | (uint32(hi) << 16)

	var z int32
	for i := 0; i < len(fndsaGauss0); i++ {
		cc := (v0 - fndsaGauss0[i][2]) >> 31
		cc = (v1 - fndsaGauss0[i][1] - cc) >> 31
		cc = (v2 - fndsaGauss0[i][0] - cc) >> 31
		z += int32(cc)
	}
	return z
}

func (s *fndsaSampler) berExp(x, ccs fndsaFLR) bool {
	log2 := fndsaFLRScaled(6243314768165359, -53)
	invLog2 := fndsaFLRScaled(6497320848556798, -52)

	si := x.mul(invLog2).trunc()
	r := x.sub(fndsaFLRFromI64(si).mul(log2))

	sw := uint32(si)
	su := (sw | ((uint32(63) - sw) >> 16)) & 63

	z := (r.expmP63(ccs) << 1) - 1
	z >>= su

	for i := 0; i < 8; i++ {
		w := s.prngNextU8()
		bz := uint8(z >> (56 - (i << 3)))
		if w != bz {
			return w < bz
		}
	}
	return false
}

func (s *fndsaSampler) ffsampFFT(t0, t1, g00, g01, g11, tmp []fndsaFLR) {
	s.ffsampFFTInner(s.logn, t0, t1, g00, g01, g11, tmp)
}

func (s *fndsaSampler) ffsampFFTInner(logn uint32, t0, t1, g00, g01, g11, tmp []fndsaFLR) {
	if logn == 1 {
		g00Re := g00[0]
		g01Re, g01Im := g01[0], g01[1]
		g11Re := g11[0]
		invG00Re := fndsaFLROne.div(g00Re)
		muRe, muIm := g01Re.mul(invG00Re), g01Im.mul(invG00Re)
		zoRe := muRe.mul(g01Re).add(muIm.mul(g01Im))
		d00Re := g00Re
		l01Re := muRe
		l01Im := muIm.neg()
		d11Re := g11Re.sub(zoRe)

		w0 := t1[0]
		w1 := t1[1]

		leaf := d11Re.sqrt().mul(fndsaInvSigma[s.logn])
		y0 := fndsaFLRFromI32(s.next(w0, leaf))
		y1 := fndsaFLRFromI32(s.next(w1, leaf))

		aRe, aIm := w0.sub(y0), w1.sub(y1)
		bRe, bIm := fndsaFLCMul(aRe, aIm, l01Re, l01Im)
		x0, x1 := t0[0].add(bRe), t0[1].add(bIm)
		t1[0] = y0
		t1[1] = y1

		leaf = d00Re.sqrt().mul(fndsaInvSigma[s.logn])
		t0[0] = fndsaFLRFromI32(s.next(x0, leaf))
		t0[1] = fndsaFLRFromI32(s.next(x1, leaf))
		return
	}

	n := 1 << logn
	hn := n >> 1

	fndsaFLRPolyLDLFFT(logn, g00, g01, g11)

	if logn > 1 {
		w0 := tmp[0:hn]
		w1 := tmp[hn : 2*hn]
		fndsaFLRPolySplitSelfAdjFFT(logn, w0, w1, g00)
		copy(g00[0:hn], w0)
		copy(g00[hn:n], w1)
		fndsaFLRPolySplitSelfAdjFFT(logn, w0, w1, g11)
		copy(g11[0:hn], w0)
		copy(g11[hn:n], w1)
	}
	copy(tmp[0:n], g01[0:n])
	copy(g01[0:hn], g00[0:hn])
	copy(g01[hn:n], g11[0:hn])

	left00 := g00[0:hn]
	left01 := g00[hn:n]
	right00 := g11[0:hn]
	right01 := g11[hn:n]
	left11 := g01[0:hn]
	right11 := g01[hn:n]

	{
		w0 := tmp[n : n+hn]
		w1 := tmp[n+hn : 2*n]
		subTmp := tmp[2*n:]
		fndsaFLRPolySplitFFT(logn, w0, w1, t1)
		s.ffsampFFTInner(logn-1, w0, w1, right00, right01, right11, subTmp)
		fndsaFLRPolyMergeFFT(logn, subTmp[:n], w0, w1)
	}

	{
		l10 := tmp[0:n]
		w := tmp[n : 2*n]
		z1 := tmp[2*n : 3*n]
		copy(w, t1[0:n])
		fndsaFLRPolySub(logn, w, z1)
		copy(t1[0:n], z1)
		fndsaFLRPolyMulFFT(logn, l10, w)
		fndsaFLRPolyAdd(logn, t0, l10)
	}

	{
		w0 := tmp[0:hn]
		w1 := tmp[hn : 2*hn]
		subTmp := tmp[2*n:]
		fndsaFLRPolySplitFFT(logn, w0, w1, t0)
		s.ffsampFFTInner(logn-1, w0, w1, left00, left01, left11, subTmp)
		fndsaFLRPolyMergeFFT(logn, t0, w0, w1)
	}
}
