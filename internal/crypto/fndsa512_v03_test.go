package crypto

import (
	"bytes"
	"crypto/sha256"
	"crypto/sha3"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"go/ast"
	"go/parser"
	"go/token"
	"path/filepath"
	"testing"
)

// TestFNDSA512ZeroFloatASTAudit parses every fndsa512_*.go file and verifies
// that zero floating-point types, float literals, or math float helpers exist.
func TestFNDSA512ZeroFloatASTAudit(t *testing.T) {
	matches, err := filepath.Glob("fndsa512_*.go")
	if err != nil {
		t.Fatalf("glob fndsa512_*.go: %v", err)
	}
	if len(matches) < 5 {
		t.Fatalf("expected at least 5 fndsa512_*.go files, got %v", matches)
	}

	forbiddenIdents := map[string]bool{
		"float32":    true,
		"float64":    true,
		"complex64":  true,
		"complex128": true,
	}

	fset := token.NewFileSet()
	for _, path := range matches {
		fileAST, err := parser.ParseFile(fset, path, nil, 0)
		if err != nil {
			t.Fatalf("parse %s: %v", path, err)
		}
		for _, imp := range fileAST.Imports {
			if imp.Path.Value == `"math"` {
				t.Fatalf("%s imports forbidden package math", path)
			}
		}
		ast.Inspect(fileAST, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.BasicLit:
				if x.Kind == token.FLOAT || x.Kind == token.IMAG {
					pos := fset.Position(x.Pos())
					t.Errorf("forbidden float/imag literal %s at %s", x.Value, pos)
				}
			case *ast.Ident:
				if forbiddenIdents[x.Name] {
					pos := fset.Position(x.Pos())
					t.Errorf("forbidden floating-point identifier %s at %s", x.Name, pos)
				}
			}
			return true
		})
	}
}

// fndsaTestSHAKE256x4 reproduces fn_dsa_sign::tests::SHAKE256x4 used in FLR::test_spec.
type fndsaTestSHAKE256x4 struct {
	sh  [4]sha3.SHAKE
	buf [4 * 136]byte
	ptr int
}

func newFNDSATestSHAKE256x4(seed []byte) fndsaTestSHAKE256x4 {
	var r fndsaTestSHAKE256x4
	for i := 0; i < 4; i++ {
		_, _ = r.sh[i].Write(seed)
		_, _ = r.sh[i].Write([]byte{byte(i)})
	}
	r.ptr = len(r.buf)
	return r
}

func (r *fndsaTestSHAKE256x4) refill() {
	r.ptr = 0
	for i := 0; i < (4*136)/32; i++ {
		for j := 0; j < 4; j++ {
			k := 32*i + 8*j
			_, _ = r.sh[j].Read(r.buf[k : k+8])
		}
	}
}

func (r *fndsaTestSHAKE256x4) nextU16() uint16 {
	if r.ptr >= len(r.buf)-1 {
		r.refill()
	}
	x := binary.LittleEndian.Uint16(r.buf[r.ptr : r.ptr+2])
	r.ptr += 2
	return x
}

func (r *fndsaTestSHAKE256x4) randU64() uint64 {
	var x uint64
	for i := 0; i < 4; i++ {
		x = (x << 16) | uint64(r.nextU16())
	}
	return x
}

func (r *fndsaTestSHAKE256x4) randFP() fndsaFLR {
	m := r.randU64()
	e := (((m >> 52) & 0x7FF) % 161) + 943
	m = (m & 0x800FFFFFFFFFFFFF) | (e << 52)
	return fndsaFLR(m)
}

// TestFNDSA512FLREmulatedSpecHash verifies our pure-integer IEEE-754 binary64
// emulation (fndsaFLR) against the 65,536-round reference hash from fn-dsa-sign 0.3.0.
func TestFNDSA512FLREmulatedSpecHash(t *testing.T) {
	var sh sha3.SHAKE
	injectFLR := func(v fndsaFLR) {
		var b [8]byte
		binary.LittleEndian.PutUint64(b[:], uint64(v))
		_, _ = sh.Write(b[:])
	}
	injectI64 := func(v int64) {
		var b [8]byte
		binary.LittleEndian.PutUint64(b[:], uint64(v))
		_, _ = sh.Write(b[:])
	}

	zero := fndsaFLRZero
	nzero := zero.neg()
	injectFLR(zero)
	injectFLR(nzero)
	injectFLR(zero.half())
	injectFLR(zero.double())
	injectFLR(zero.add(zero))
	injectFLR(zero.add(nzero))
	injectFLR(nzero.add(zero))
	injectFLR(nzero.add(nzero))
	injectFLR(zero.sub(zero))
	injectFLR(zero.sub(nzero))
	injectFLR(nzero.sub(zero))
	injectFLR(nzero.sub(nzero))

	for e := int32(-60); e <= 60; e++ {
		for i := int64(-5); i <= 5; i++ {
			a := fndsaFLRFromI64((int64(1) << 53) + i)
			injectFLR(a)
			for j := int64(-5); j <= 5; j++ {
				b := fndsaFLRScaled((int64(1)<<53)+j, e)
				injectFLR(b)
				injectFLR(a.add(b))
				aNeg := a.neg()
				injectFLR(aNeg.add(b))
				bNeg := b.neg()
				injectFLR(aNeg.add(bNeg))
				injectFLR(a.add(bNeg))
			}
		}
	}

	rng := newFNDSATestSHAKE256x4([]byte("fpemu"))
	for ctr := 1; ctr <= 65536; ctr++ {
		j := int64(rng.randU64()) >> uint(ctr&63)
		a := fndsaFLRFromI64(j)
		injectFLR(a)

		sc := (int32(rng.nextU16()) & 0xFF) - 128
		injectFLR(fndsaFLRScaled(j, sc))

		j = int64(rng.randU64())
		a = fndsaFLRScaled(j, -8)
		injectI64(a.rint())

		a = fndsaFLRScaled(j, -52)
		injectI64(a.trunc())
		injectI64(a.floor())

		a = rng.randFP()
		b := rng.randFP()

		injectFLR(a.add(b))
		injectFLR(b.add(a))
		injectFLR(a.add(zero))
		injectFLR(zero.add(a))
		injectFLR(a.add(a.neg()))
		injectFLR(a.neg().add(a))

		injectFLR(a.sub(b))
		injectFLR(b.sub(a))
		injectFLR(a.sub(zero))
		injectFLR(zero.sub(a))
		injectFLR(a.sub(a))

		injectFLR(a.neg())
		injectFLR(a.half())
		injectFLR(a.double())

		injectFLR(a.mul(b))
		injectFLR(b.mul(a))
		injectFLR(a.mul(zero))
		injectFLR(zero.mul(a))

		injectFLR(a.div(b))
		injectFLR(a.abs().sqrt())
	}

	var got [32]byte
	_, _ = sh.Read(got[:])
	const wantHex = "54ada30bdb43e1f14465d944f2a665ca7eaa6e9678e9d035b0fcb8167efe9871"
	if gotHex := hex.EncodeToString(got[:]); gotHex != wantHex {
		t.Fatalf("FLR spec hash mismatch:\n got: %s\nwant: %s", gotHex, wantHex)
	}
}

type fndsaNotARealRNG struct {
	buf []byte
	ptr int
}

func (r *fndsaNotARealRNG) nextU8() uint8 {
	if r.ptr >= len(r.buf) {
		panic("fndsaNotARealRNG exhausted")
	}
	x := r.buf[r.ptr]
	r.ptr++
	return x
}

func (r *fndsaNotARealRNG) nextU64() uint64 {
	var x uint64
	for i := 0; i < 8; i++ {
		x = (x << 8) | uint64(r.nextU8())
	}
	return x
}

// TestFNDSA512SamplerAndGaussVectors verifies gauss::sample_f(9) and sampler::next(9)
// against official fn-dsa-kgen 0.3.0 and fn-dsa-sign 0.3.0 unit test vectors.
func TestFNDSA512SamplerAndGaussVectors(t *testing.T) {
	// 1. gauss.rs sample_tv(9) (non-shake256x4)
	rng := newFNDSASHAKE256PRNG([]byte{9})
	var f [fndsa512N]int8
	fndsaSampleF(9, &rng, f[:])
	var rawF [fndsa512N]byte
	for i := 0; i < fndsa512N; i++ {
		rawF[i] = byte(f[i])
	}
	const wantSampleF9 = "04010403fcff0603fafa00fefdfbfe030100f801fd0700fb0408030704f604fbfd01fff905ffffff0303ff05030501fe03fe0601fef6fffcfdfb070102ff0dfc04fc0205fc0200fd02ff01fb00fffbfcfefafa0401fbfd0808fe0200040008fdfefef7fbf9fcf901ff000100030107ff03000103fdfc0701fe03fa01fa0603fefcfe01fffc0403fe04fc03030001050303fefc01f9fe04fdfefd06f901fc03fbfe000200fc03fe0106fc0507fe0301fefdf904ff00f8f8fe03020001f8fa00fffe0404fdfdfdfffd03fefc00fffa0504fffdfbfffefdfdff04fc0700fe0201fefc0000ff00ff00f804f700ffffff01fef9fe02ff000103fc010803fffcff010100f9ff02000703030002fffbfafafffefffcfb01f9030002fbfbfd030400fe01030afc00fffc00fa0400fefdfa01fdfe000101fefd0afef9fd01fefd02fbfbfbfffdfc00fdfaff02fe01ff04fc0304fcfbf80004fe030c00fdfffdfafc00fc03090507fe060402fffffef9010202fc0702fe02feff08fffd0002fd0205fffafefb0100000701fafffe030600fc030008020302fffb0602010400fffe03000505f9f802fe02fd030300070805f900fffb06fffefdfc02fa0006fc00fbfcf802f60201fff9fb01ff040bfdfe00f8ff0405fd01f7fbfafd0401010002fdfd0800020301f904f8fe01020607fd07fa02fafffc010107fef9ff0102fffcfd03fe0203"
	if got := hex.EncodeToString(rawF[:]); got != wantSampleF9 {
		t.Fatalf("sample_f(9) mismatch:\n got: %s\nwant: %s", got, wantSampleF9)
	}

	// 2. sampler.rs 3 reference points for logn = 9
	cases := []struct {
		hexRnd string
		mu     fndsaFLR
		isigma fndsaFLR
		want   int32
	}{
		{
			hexRnd: "C5442FF043D66E910FD1EAC64EA5450A22941ECADC6C",
			mu:     fndsaFLRScaled(-6467219134421412, -46),
			isigma: fndsaFLRScaled(5286538515094332, -53),
			want:   -92,
		},
		{
			hexRnd: "DA0F8D8444D1A772F465C26F98BBBB4BEE7DB8EFD9B3",
			mu:     fndsaFLRScaled(-4685187520230944, -49),
			isigma: fndsaFLRScaled(5286538515094332, -53),
			want:   -8,
		},
		{
			hexRnd: "41B4F5209665C74DAE00DCA8168A7BB516B319C10CB41DED26CD52AED7702CECA7334E0547BCC3C163DDCE0B",
			mu:     fndsaFLRScaled(-6381343956910445, -49),
			isigma: fndsaFLRScaled(5287211078925528, -53),
			want:   -12,
		},
	}

	for idx, tc := range cases {
		rndBytes, err := hex.DecodeString(tc.hexRnd)
		if err != nil {
			t.Fatalf("case %d hex decode: %v", idx, err)
		}
		prng := &fndsaNotARealRNG{buf: rndBytes}
		samp := fndsaSampler{customPRNG: prng, logn: 9}
		got := samp.next(tc.mu, tc.isigma)
		if got != tc.want {
			t.Fatalf("sampler case %d: got %d, want %d", idx, got, tc.want)
		}
		if prng.ptr != len(rndBytes) {
			t.Fatalf("sampler case %d consumed %d/%d bytes", idx, prng.ptr, len(rndBytes))
		}
	}
}

// TestFNDSA512KeygenReferenceKAT512 reproduces all 5 KAT_KG512 vectors from
// fn-dsa-kgen 0.3.0 (non-shake256x4) and checks f*G - g*F = 12289 mod (X^512 + 1).
func TestFNDSA512KeygenReferenceKAT512(t *testing.T) {
	katKG512 := [5]string{
		"e5b8d48e5ce74c62e3e0ccd40f7ce5762d3a329d5b85bfbb3af88d31bdceb3e6",
		"2771383de7a38daef285c71494fb0ab438be6a03843b7936901b831d0e846f3a",
		"4850f28b3cc310a01abdd6091ffcb1012102da51146bf47fb4045c9527daf22f",
		"7e2db5bed6b3d656b12bb33b7432fc4929bf56c69cf73db9b5ed56c29472d775",
		"8e4dd3c29b862bf392dfe1a97ef89991faef86987b6d8dca2140af316b47b260",
	}

	var f, g, bigF, bigG [fndsa512N]int8
	var t16 [fndsa512N]uint16
	var t32 [6 * fndsa512N]uint32
	var tfx [5 * fndsa512N]fndsaFXR
	var th [4 * fndsa512N]byte
	var r [2 * fndsa512N]int32

	for i, wantHex := range katKG512 {
		seed := []byte{'t', 'e', 's', 't', byte('0' + i)}
		fndsaKeygenFromSeedBytes(9, seed, f[:], g[:], bigF[:], bigG[:], t16[:], t32[:], tfx[:])

		for j := 0; j < fndsa512N; j++ {
			th[j] = byte(f[j])
			th[j+fndsa512N] = byte(g[j])
			th[j+2*fndsa512N] = byte(bigF[j])
			th[j+3*fndsa512N] = byte(bigG[j])
		}
		sum := sha256.Sum256(th[:])
		if gotHex := hex.EncodeToString(sum[:]); gotHex != wantHex {
			t.Fatalf("KAT_KG512[%d] mismatch:\n got: %s\nwant: %s", i, gotHex, wantHex)
		}

		// Verify NTRU equation: f*G - g*F == 12289 mod (X^512 + 1).
		clear(r[:])
		for a := 0; a < fndsa512N; a++ {
			xf := int32(f[a])
			xg := int32(g[a])
			for b := 0; b < fndsa512N; b++ {
				r[a+b] += xf*int32(bigG[b]) - xg*int32(bigF[b])
			}
		}
		for a := 0; a < fndsa512N; a++ {
			r[a] -= r[a+fndsa512N]
		}
		if r[0] != 12289 {
			t.Fatalf("KAT_KG512[%d] NTRU constant term = %d, want 12289", i, r[0])
		}
		for a := 1; a < fndsa512N; a++ {
			if r[a] != 0 {
				t.Fatalf("KAT_KG512[%d] NTRU coeff[%d] = %d, want 0", i, a, r[a])
			}
		}
	}
}

// fndsaFakeRng2 implements fn_dsa::tests::FakeRng2 (96-byte blocks of SHAKE256(seed || ctr_le32)).
type fndsaFakeRng2 struct {
	seed []byte
	buf  [96]byte
	ptr  int
	ctr  uint32
}

func newFNDSAFakeRng2(seed []byte) *fndsaFakeRng2 {
	s := make([]byte, len(seed))
	copy(s, seed)
	return &fndsaFakeRng2{
		seed: s,
		ptr:  96,
		ctr:  0,
	}
}

func (r *fndsaFakeRng2) Read(dest []byte) (int, error) {
	j := 0
	ptr := r.ptr
	for j < len(dest) {
		if ptr == len(r.buf) {
			var sh sha3.SHAKE
			_, _ = sh.Write(r.seed)
			var ctrLE [4]byte
			binary.LittleEndian.PutUint32(ctrLE[:], r.ctr)
			_, _ = sh.Write(ctrLE[:])
			_, _ = sh.Read(r.buf[:])
			r.ctr++
			ptr = 0
		}
		clen := len(dest) - j
		if rem := len(r.buf) - ptr; clen > rem {
			clen = rem
		}
		copy(dest[j:j+clen], r.buf[ptr:ptr+clen])
		ptr += clen
		j += clen
	}
	r.ptr = ptr
	return len(dest), nil
}

// TestFNDSA512OfficialV030KAT7All10Vectors reproduces all 10 official fn-dsa 0.3.0
// KAT[7] (logn = 9, non-shake256x4 default mode) SHA3-256(sk || vk || sig) vectors bit-for-bit.
func TestFNDSA512OfficialV030KAT7All10Vectors(t *testing.T) {
	kat7 := [10]string{
		"53748d0bda7a655b160d1237687f606fc6d85a768af7e52accb320cdc02fea56",
		"566ff306b9e7a8509252fcbd315faa1c7d9a99e90a6e5a1e211dca0492fd2422",
		"3927502da6d66d09c71baad0fb307e767287bca9defd3e5658093758dd6f4eb6",
		"7d00e218c02ca8e2b0b475c67f06b544d74b24a0c79e775066f6d35b85bba168",
		"5c7e80b3b95bbb04272cf6cb5482f98c5f48303119be7c1864fda7d183cf8dd2",
		"8f8238dc09555fb6a06505af7d08ea909829bab3443c651791e91444d4f9ea29",
		"27dc1593aea3529c25112b536ba38bf7ff26796f7199aff8597db61c013316c4",
		"92770a08ede1e89721661b8812879ab2c1cae3ffe66056fa23e2ac4cc984998b",
		"31e9907ba30080033d48535b1ecbc3e25e6b6b450fb1b310935e8b278654700e",
		"779fb106eb89f09e1d09a7c3c3295d8b63fa93ca3e59de9a9adcc1eb3f392c0c",
	}

	hashIDRaw := []byte{0x00}
	hashIDSHA3_256 := []byte{0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x08}
	domain := []byte("domain")
	msg := []byte("message")

	for num := uint32(0); num < 10; num++ {
		seed1 := [6]byte{0x00, byte(FNDSA512LogN), byte(num), byte(num >> 8), byte(num >> 16), byte(num >> 24)}
		var rng1 sha3.SHAKE
		_, _ = rng1.Write(seed1[:])
		var kgSeed [FNDSA512SeedSize]byte
		_, _ = rng1.Read(kgSeed[:])

		seed2 := [6]byte{0x01, byte(FNDSA512LogN), byte(num), byte(num >> 8), byte(num >> 16), byte(num >> 24)}
		rng2 := newFNDSAFakeRng2(seed2[:])

		rawPub, rawPriv := KeygenFNDSA512FromSeed(kgSeed)

		sk, err := ParseFNDSA512SigningKey(rawPriv[:])
		if err != nil {
			t.Fatalf("KAT[7][%d] ParseFNDSA512SigningKey: %v", num, err)
		}
		if skPub := sk.PublicKeyBytes(); skPub != rawPub {
			t.Fatalf("KAT[7][%d] sk.PublicKeyBytes() mismatch with KeygenFNDSA512FromSeed pub", num)
		}

		vk, err := ParseFNDSA512PublicKey(rawPub[:])
		if err != nil {
			t.Fatalf("KAT[7][%d] ParseFNDSA512PublicKey: %v", num, err)
		}

		var sig [FNDSA512SigSize]byte
		if (num & 1) == 0 {
			sig, err = sk.SignWithRNG(rng2, domain, hashIDRaw, msg)
			if err != nil {
				t.Fatalf("KAT[7][%d] SignWithRNG(RAW): %v", num, err)
			}
			if !vk.VerifyRaw(domain, msg, sig[:]) {
				t.Fatalf("KAT[7][%d] vk.VerifyRaw failed", num)
			}
			if !vk.VerifyWithHashID(domain, hashIDRaw, msg, sig[:]) {
				t.Fatalf("KAT[7][%d] vk.VerifyWithHashID(RAW) failed", num)
			}
			if !VerifyFNDSA512(rawPub[:], msg, sig[:], "domain") {
				t.Fatalf("KAT[7][%d] VerifyFNDSA512 failed", num)
			}
		} else {
			hv := sha3.Sum256(msg)
			sig, err = sk.SignWithRNG(rng2, domain, hashIDSHA3_256, hv[:])
			if err != nil {
				t.Fatalf("KAT[7][%d] SignWithRNG(SHA3-256): %v", num, err)
			}
			if !vk.VerifyWithHashID(domain, hashIDSHA3_256, hv[:], sig[:]) {
				t.Fatalf("KAT[7][%d] vk.VerifyWithHashID(SHA3-256) failed", num)
			}
			if vk.VerifyRaw(domain, hv[:], sig[:]) {
				t.Fatalf("KAT[7][%d] pre-hashed SHA3-256 signature unexpectedly verified as RAW", num)
			}
		}
		sk.Zeroize()

		h := sha3.New256()
		_, _ = h.Write(rawPriv[:])
		_, _ = h.Write(rawPub[:])
		_, _ = h.Write(sig[:])
		gotDigest := h.Sum(nil)
		gotHex := hex.EncodeToString(gotDigest)
		if gotHex != kat7[num] {
			t.Fatalf("KAT[7][%d] SHA3-256(sk || vk || sig) mismatch:\n got: %s\nwant: %s", num, gotHex, kat7[num])
		}
	}
}

// TestFNDSA512ZeroAllocsVerify verifies that signature verification performs 0 heap allocations.
func TestFNDSA512ZeroAllocsVerify(t *testing.T) {
	var leaf [32]byte
	for i := range leaf {
		leaf[i] = byte(i + 1)
	}
	seed := DeriveFNDSA512KeygenSeed(leaf)
	rawPub, rawPriv := KeygenFNDSA512FromSeed(seed)

	domainStr := "zenon-consensus:momentum:v1"
	domain := []byte(domainStr)
	msg := []byte("benchmark-zero-alloc-message-payload")

	sig, err := SignFNDSA512Deterministic(rawPriv[:], msg, domainStr)
	if err != nil {
		t.Fatalf("SignFNDSA512Deterministic: %v", err)
	}
	vk, err := ParseFNDSA512PublicKey(rawPub[:])
	if err != nil {
		t.Fatalf("ParseFNDSA512PublicKey: %v", err)
	}

	rawHashID := []byte{0x00}
	pubSlice := rawPub[:]
	sigSlice := sig[:]

	allocsRaw := testing.AllocsPerRun(200, func() {
		if !vk.VerifyRaw(domain, msg, sigSlice) {
			t.Fatal("VerifyRaw returned false")
		}
	})
	if allocsRaw != 0 {
		t.Fatalf("vk.VerifyRaw allocated %v objects/run, want 0", allocsRaw)
	}

	allocsWithHashID := testing.AllocsPerRun(200, func() {
		if !vk.VerifyWithHashID(domain, rawHashID, msg, sigSlice) {
			t.Fatal("VerifyWithHashID returned false")
		}
	})
	if allocsWithHashID != 0 {
		t.Fatalf("vk.VerifyWithHashID allocated %v objects/run, want 0", allocsWithHashID)
	}

	allocsOneShot := testing.AllocsPerRun(200, func() {
		if !VerifyFNDSA512(pubSlice, msg, sigSlice, domainStr) {
			t.Fatal("VerifyFNDSA512 returned false")
		}
	})
	if allocsOneShot != 0 {
		t.Fatalf("VerifyFNDSA512 allocated %v objects/run, want 0", allocsOneShot)
	}
}

// TestFNDSA512DeterministicAndSeedDerivation verifies DeriveFNDSA512KeygenSeed,
// SignFNDSA512Deterministic repeatability/domain-separation, and FNDSA512SigningKey.Zeroize.
func TestFNDSA512DeterministicAndSeedDerivation(t *testing.T) {
	var leaf1 [32]byte
	for i := range leaf1 {
		leaf1[i] = byte(0xA0 + i)
	}
	seed1 := DeriveFNDSA512KeygenSeed(leaf1)
	wantSeed1 := sha3.Sum256(append([]byte("zenon-fndsa512-keygen:v1"), leaf1[:]...))
	if seed1 != wantSeed1 {
		t.Fatalf("DeriveFNDSA512KeygenSeed mismatch:\n got: %x\nwant: %x", seed1, wantSeed1)
	}

	leaf2 := leaf1
	leaf2[31] ^= 0x01
	if seed2 := DeriveFNDSA512KeygenSeed(leaf2); seed2 == seed1 {
		t.Fatal("DeriveFNDSA512KeygenSeed produced identical seed for distinct leaf keys")
	}

	pub, priv := KeygenFNDSA512FromSeed(seed1)
	msg := []byte("deterministic-signing-message")
	ctx := "zenon:tx:v1"

	sig1, err := SignFNDSA512Deterministic(priv[:], msg, ctx)
	if err != nil {
		t.Fatalf("SignFNDSA512Deterministic #1: %v", err)
	}
	sig2, err := SignFNDSA512Deterministic(priv[:], msg, ctx)
	if err != nil {
		t.Fatalf("SignFNDSA512Deterministic #2: %v", err)
	}
	if sig1 != sig2 {
		t.Fatal("SignFNDSA512Deterministic is not deterministic across calls")
	}
	if !VerifyFNDSA512(pub[:], msg, sig1[:], ctx) {
		t.Fatal("VerifyFNDSA512 rejected valid deterministic signature")
	}

	sigOtherCtx, err := SignFNDSA512Deterministic(priv[:], msg, "zenon:tx:v2")
	if err != nil {
		t.Fatalf("SignFNDSA512Deterministic other ctx: %v", err)
	}
	if sigOtherCtx == sig1 {
		t.Fatal("SignFNDSA512Deterministic produced identical signature for different domainCtx")
	}

	sigOtherMsg, err := SignFNDSA512Deterministic(priv[:], []byte("deterministic-signing-messagf"), ctx)
	if err != nil {
		t.Fatalf("SignFNDSA512Deterministic other msg: %v", err)
	}
	if sigOtherMsg == sig1 {
		t.Fatal("SignFNDSA512Deterministic produced identical signature for different message")
	}

	// Verify Zeroize wipes secret material and disables further signing.
	sk, err := ParseFNDSA512SigningKey(priv[:])
	if err != nil {
		t.Fatalf("ParseFNDSA512SigningKey: %v", err)
	}
	sk.Zeroize()
	if sk.valid {
		t.Fatal("sk.valid still true after Zeroize")
	}
	var zeroPub [FNDSA512PubKeySize]byte
	if sk.PublicKeyBytes() != zeroPub {
		t.Fatal("sk.PublicKeyBytes() non-zero after Zeroize")
	}
	for i, v := range sk.f {
		if v != 0 {
			t.Fatalf("sk.f[%d] = %d after Zeroize", i, v)
		}
	}
	for i, v := range sk.basis {
		if v != 0 {
			t.Fatalf("sk.basis[%d] = %d after Zeroize", i, v)
		}
	}
	var dummyRNG sha3.SHAKE
	if _, err := sk.SignWithRNG(&dummyRNG, []byte(ctx), []byte{0x00}, msg); !errors.Is(err, ErrInvalidFNDSA512PrivateKey) {
		t.Fatalf("SignWithRNG on zeroized key: got err=%v, want ErrInvalidFNDSA512PrivateKey", err)
	}
}

// encodeModQ14Raw packs 512 14-bit limbs into 896 bytes without reducing mod 12289,
// allowing negative tests of non-canonical limbs in [12289, 16383].
func encodeModQ14Raw(h *[fndsa512N]uint16, out []byte) {
	j := 0
	for i := 0; i < fndsa512N>>2; i++ {
		x0 := uint64(h[4*i+0] & 0x3FFF)
		x1 := uint64(h[4*i+1] & 0x3FFF)
		x2 := uint64(h[4*i+2] & 0x3FFF)
		x3 := uint64(h[4*i+3] & 0x3FFF)
		x := (x0 << 42) | (x1 << 28) | (x2 << 14) | x3
		var tmp [8]byte
		binary.BigEndian.PutUint64(tmp[:], x)
		copy(out[j:j+7], tmp[1:8])
		j += 7
	}
}

// TestFNDSA512StrictMalformedAndTamperRejection tests strict rejection of malformed headers,
// non-canonical modq >= 12289 limbs, -0 Golomb-Rice encoding, non-zero trailing padding bits
// in comp_decode & trim_i8_decode, mutated signatures/messages/contexts, forbidden 0xFF hash ID,
// and exact norm boundary tampering (34034726 vs 34034727).
func TestFNDSA512StrictMalformedAndTamperRejection(t *testing.T) {
	var seed [32]byte
	seed[0] = 0x42
	rawPub, rawPriv := KeygenFNDSA512FromSeed(seed)
	vk, err := ParseFNDSA512PublicKey(rawPub[:])
	if err != nil {
		t.Fatalf("ParseFNDSA512PublicKey: %v", err)
	}
	sk, err := ParseFNDSA512SigningKey(rawPriv[:])
	if err != nil {
		t.Fatalf("ParseFNDSA512SigningKey: %v", err)
	}
	defer sk.Zeroize()

	ctxStr := "zenon-domain"
	ctx := []byte(ctxStr)
	msg := []byte("strict-validation-message")
	sig, err := SignFNDSA512Deterministic(rawPriv[:], msg, ctxStr)
	if err != nil {
		t.Fatalf("SignFNDSA512Deterministic: %v", err)
	}
	if !vk.VerifyRaw(ctx, msg, sig[:]) {
		t.Fatal("baseline signature failed VerifyRaw")
	}

	// 1. Malformed headers & wrong sizes.
	t.Run("MalformedHeadersAndLengths", func(t *testing.T) {
		if _, err := ParseFNDSA512PublicKey(nil); !errors.Is(err, ErrInvalidFNDSA512PublicKey) {
			t.Fatalf("nil pubkey: got %v", err)
		}
		if _, err := ParseFNDSA512PublicKey(rawPub[:FNDSA512PubKeySize-1]); !errors.Is(err, ErrInvalidFNDSA512PublicKey) {
			t.Fatalf("short pubkey: got %v", err)
		}
		if _, err := ParseFNDSA512PublicKey(append(rawPub[:], 0x00)); !errors.Is(err, ErrInvalidFNDSA512PublicKey) {
			t.Fatalf("long pubkey: got %v", err)
		}
		for _, badHdr := range []byte{0x00, 0x08, 0x0A, 0x19, 0x59, 0x89, 0xFF} {
			badPub := rawPub
			badPub[0] = badHdr
			if _, err := ParseFNDSA512PublicKey(badPub[:]); !errors.Is(err, ErrInvalidFNDSA512PublicKey) {
				t.Fatalf("pubkey header 0x%02x accepted: err=%v", badHdr, err)
			}
			if VerifyFNDSA512(badPub[:], msg, sig[:], ctxStr) {
				t.Fatalf("VerifyFNDSA512 accepted pubkey header 0x%02x", badHdr)
			}
		}

		if _, err := ParseFNDSA512SigningKey(nil); !errors.Is(err, ErrInvalidFNDSA512PrivateKey) {
			t.Fatalf("nil privkey: got %v", err)
		}
		if _, err := ParseFNDSA512SigningKey(rawPriv[:FNDSA512PrivKeySize-1]); !errors.Is(err, ErrInvalidFNDSA512PrivateKey) {
			t.Fatalf("short privkey: got %v", err)
		}
		if _, err := ParseFNDSA512SigningKey(append(rawPriv[:], 0x00)); !errors.Is(err, ErrInvalidFNDSA512PrivateKey) {
			t.Fatalf("long privkey: got %v", err)
		}
		for _, badHdr := range []byte{0x00, 0x09, 0x49, 0x58, 0x5A, 0x79, 0xFF} {
			badPriv := rawPriv
			badPriv[0] = badHdr
			if _, err := ParseFNDSA512SigningKey(badPriv[:]); !errors.Is(err, ErrInvalidFNDSA512PrivateKey) {
				t.Fatalf("privkey header 0x%02x accepted: err=%v", badHdr, err)
			}
		}

		if vk.VerifyRaw(ctx, msg, nil) || vk.VerifyRaw(ctx, msg, sig[:FNDSA512SigSize-1]) || vk.VerifyRaw(ctx, msg, append(sig[:], 0x00)) {
			t.Fatal("VerifyRaw accepted wrong-length signature")
		}
		for _, badHdr := range []byte{0x00, 0x09, 0x29, 0x38, 0x3A, 0x79, 0xB9, 0xFF} {
			badSig := sig
			badSig[0] = badHdr
			if vk.VerifyRaw(ctx, msg, badSig[:]) {
				t.Fatalf("VerifyRaw accepted signature header 0x%02x", badHdr)
			}
		}

		var zeroVK FNDSA512VerifyingKey
		var nilVK *FNDSA512VerifyingKey
		if zeroVK.VerifyRaw(ctx, msg, sig[:]) || nilVK.VerifyRaw(ctx, msg, sig[:]) {
			t.Fatal("uninitialized or nil FNDSA512VerifyingKey accepted signature")
		}
	})

	// 2. Non-canonical modq >= 12289 public key limbs across first group and later groups.
	t.Run("NonCanonicalModQLimbs", func(t *testing.T) {
		var h [fndsa512N]uint16
		if _, ok := fndsaModQDecode(rawPub[1:], h[:]); !ok {
			t.Fatal("fndsaModQDecode failed on valid pubkey")
		}
		for _, idx := range []int{0, 1, 2, 3, 4, 5, 255, 508, 511} {
			for _, badLimb := range []uint16{12289, 12290, 16383} {
				hBad := h
				hBad[idx] = badLimb
				var badPub [FNDSA512PubKeySize]byte
				badPub[0] = byte(FNDSA512LogN)
				encodeModQ14Raw(&hBad, badPub[1:])
				if _, err := ParseFNDSA512PublicKey(badPub[:]); !errors.Is(err, ErrInvalidFNDSA512PublicKey) {
					t.Fatalf("non-canonical limb %d at index %d was accepted: err=%v", badLimb, idx, err)
				}
			}
		}
	})

	// 3. "-0" Golomb-Rice encoding and |s2[i]| > 2047 rejection.
	t.Run("NegativeZeroAndOverflowGolombRice", func(t *testing.T) {
		var s2 [fndsa512N]int16
		if !fndsaCompDecode(sig[41:], s2[:]) {
			t.Fatal("fndsaCompDecode failed on valid signature")
		}

		// Force s2[0] = 0, re-encode cleanly, then flip sign bit of s2[0] (top bit of byte 41) to create "-0".
		s2ZeroFirst := s2
		s2ZeroFirst[0] = 0
		var negZeroSig [FNDSA512SigSize]byte
		negZeroSig[0] = 0x39
		copy(negZeroSig[1:41], sig[1:41])
		if !fndsaCompEncode(s2ZeroFirst[:], negZeroSig[41:]) {
			t.Fatal("fndsaCompEncode failed with s2[0]=0")
		}
		// For s2[0] = +0, the first 9 bits written are: sign=0 (bit 7 of byte 0), low7=0000000 (bits 6..0 of byte 0), stop=1 (bit 7 of byte 1).
		// Setting bit 7 of byte 0 turns +0 into -0 without changing bit length!
		negZeroSig[41] |= 0x80
		var decoded [fndsa512N]int16
		if fndsaCompDecode(negZeroSig[41:], decoded[:]) {
			t.Fatal("fndsaCompDecode accepted -0 Golomb-Rice encoding")
		}
		if vk.VerifyRaw(ctx, msg, negZeroSig[:]) {
			t.Fatal("vk.VerifyRaw accepted -0 Golomb-Rice encoding")
		}

		// Also craft an out-of-range |s2[0]| = 2048 encoding: sign=0, low7=0, followed by 16 zero bits (16*128 = 2048 > 2047) and stop bit 1.
		var ovBuf [FNDSA512SigSize - 41]byte
		ovBuf[0] = 0x00 // sign=0, m=0
		ovBuf[1] = 0x00 // 8 unary zeros -> m = 1024
		ovBuf[2] = 0x00 // 8 unary zeros -> m = 2048 (> 2047!)
		ovBuf[3] = 0x80 // stop bit 1
		if fndsaCompDecode(ovBuf[:], decoded[:]) {
			t.Fatal("fndsaCompDecode accepted |s2[0]| = 2048 > 2047")
		}
	})

	// 4. Non-zero trailing padding bits in comp_decode & trim_i8_decode, plus invalid private key polynomials.
	t.Run("NonZeroTrailingPaddingAndInvalidPrivKey", func(t *testing.T) {
		// Find the last non-zero byte of sig[41:], and test flipping trailing zero bits/bytes.
		// First, test flipping the final byte of sig (guaranteed trailing padding if unused, or corrupts last coeff).
		// Let's construct an all-zero s2 vector: 512 * 9 bits = 4608 bits = 576 bytes exact, leaving bytes 576..624 (49 bytes) as trailing padding!
		var zeroS2 [fndsa512N]int16
		var compBuf [FNDSA512SigSize - 41]byte
		if !fndsaCompEncode(zeroS2[:], compBuf[:]) {
			t.Fatal("fndsaCompEncode failed on zeroS2")
		}
		var decS2 [fndsa512N]int16
		if !fndsaCompDecode(compBuf[:], decS2[:]) {
			t.Fatal("fndsaCompDecode failed on zeroS2")
		}
		// Byte 576..624 are trailing padding bytes; setting any bit must fail.
		for _, byteIdx := range []int{576, 600, 624} {
			badComp := compBuf
			badComp[byteIdx] = 0x01
			if fndsaCompDecode(badComp[:], decS2[:]) {
				t.Fatalf("fndsaCompDecode accepted non-zero trailing padding byte at %d", byteIdx)
			}
		}

		// Now make s2[0] = 128 so total bits = 4608 + 1 = 4609 bits = 576 bytes + 1 bit, leaving 7 unused low bits in byte 576!
		oneShiftS2 := zeroS2
		oneShiftS2[0] = 128
		if !fndsaCompEncode(oneShiftS2[:], compBuf[:]) {
			t.Fatal("fndsaCompEncode failed on oneShiftS2")
		}
		if !fndsaCompDecode(compBuf[:], decS2[:]) {
			t.Fatal("fndsaCompDecode failed on oneShiftS2")
		}
		for bit := uint(0); bit < 7; bit++ {
			badComp := compBuf
			badComp[576] |= byte(1 << bit)
			if fndsaCompDecode(badComp[:], decS2[:]) {
				t.Fatalf("fndsaCompDecode accepted non-zero intra-byte trailing padding bit %d", bit)
			}
			var badSig [FNDSA512SigSize]byte
			badSig[0] = 0x39
			copy(badSig[1:41], sig[1:41])
			copy(badSig[41:], badComp[:])
			if vk.VerifyRaw(ctx, msg, badSig[:]) {
				t.Fatalf("vk.VerifyRaw accepted non-zero intra-byte trailing padding bit %d", bit)
			}
		}

		// Test trim_i8_decode non-zero trailing padding bits when (n * nbits) % 8 != 0:
		// n = 3, nbits = 6 -> 18 bits -> 3 bytes, low 6 bits of byte 2 are unused padding.
		srcI8 := [3]int8{1, -2, 3}
		var trimBuf [3]byte
		if nEnc := fndsaTrimI8Encode(srcI8[:], 6, trimBuf[:]); nEnc != 3 {
			t.Fatalf("fndsaTrimI8Encode returned %d, want 3", nEnc)
		}
		var dstI8 [3]int8
		if _, ok := fndsaTrimI8Decode(trimBuf[:], dstI8[:], 6); !ok || dstI8 != srcI8 {
			t.Fatal("fndsaTrimI8Decode failed on valid 3x6-bit buffer")
		}
		for bit := uint(0); bit < 6; bit++ {
			badTrim := trimBuf
			badTrim[2] |= byte(1 << bit)
			if _, ok := fndsaTrimI8Decode(badTrim[:], dstI8[:], 6); ok {
				t.Fatalf("fndsaTrimI8Decode accepted non-zero trailing padding bit %d", bit)
			}
		}

		// Test forbidden -2^(nbits-1) values in ParseFNDSA512SigningKey:
		// -32 (0b100000) in 6-bit f (byte offset 1), -32 in 6-bit g (byte offset 385), -128 (0x80) in 8-bit F (byte offset 769).
		badPrivF := rawPriv
		badPrivF[1] = (badPrivF[1] & 0x03) | 0x80 // first 6 bits = 100000 (-32)
		badPrivF[1] &= 0x83
		if _, err := ParseFNDSA512SigningKey(badPrivF[:]); !errors.Is(err, ErrInvalidFNDSA512PrivateKey) {
			t.Fatalf("ParseFNDSA512SigningKey accepted -32 in f: err=%v", err)
		}

		badPrivG := rawPriv
		badPrivG[1+384] = (badPrivG[1+384] & 0x03) | 0x80 // first 6 bits of g = 100000 (-32)
		badPrivG[1+384] &= 0x83
		if _, err := ParseFNDSA512SigningKey(badPrivG[:]); !errors.Is(err, ErrInvalidFNDSA512PrivateKey) {
			t.Fatalf("ParseFNDSA512SigningKey accepted -32 in g: err=%v", err)
		}

		badPrivBigF := rawPriv
		badPrivBigF[1+384+384] = 0x80 // first 8 bits of F = -128
		if _, err := ParseFNDSA512SigningKey(badPrivBigF[:]); !errors.Is(err, ErrInvalidFNDSA512PrivateKey) {
			t.Fatalf("ParseFNDSA512SigningKey accepted -128 in F: err=%v", err)
		}

		// Non-invertible f = 0 mod q -> rejected.
		zeroFPriv := rawPriv
		clear(zeroFPriv[1 : 1+384])
		if _, err := ParseFNDSA512SigningKey(zeroFPriv[:]); !errors.Is(err, ErrInvalidFNDSA512PrivateKey) {
			t.Fatalf("ParseFNDSA512SigningKey accepted non-invertible f=0: err=%v", err)
		}

		// Perturb F[0] so recomputed G = g*F/f mod q leaves [-127, +127] -> rejected.
		badGPriv := rawPriv
		badGPriv[1+384+384] ^= 0x01
		if _, err := ParseFNDSA512SigningKey(badGPriv[:]); !errors.Is(err, ErrInvalidFNDSA512PrivateKey) {
			t.Fatalf("ParseFNDSA512SigningKey accepted corrupted F yielding out-of-range G: err=%v", err)
		}
	})

	// 5. Mutated signature/nonce/message/context, domainCtx > 255, and forbidden 0xFF hash ID.
	t.Run("MutationAndContextAndHashIDBounds", func(t *testing.T) {
		// Mutate nonce byte
		badNonceSig := sig
		badNonceSig[15] ^= 0x01
		if vk.VerifyRaw(ctx, msg, badNonceSig[:]) {
			t.Fatal("VerifyRaw accepted mutated nonce")
		}

		// Mutate compressed s2 byte
		badS2Sig := sig
		badS2Sig[100] ^= 0x01
		if vk.VerifyRaw(ctx, msg, badS2Sig[:]) {
			t.Fatal("VerifyRaw accepted mutated s2 payload")
		}

		// Mutate message
		badMsg := append([]byte(nil), msg...)
		badMsg[0] ^= 0x01
		if vk.VerifyRaw(ctx, badMsg, sig[:]) {
			t.Fatal("VerifyRaw accepted mutated message")
		}

		// Mutate domain context
		if vk.VerifyRaw([]byte("zenon-domaio"), msg, sig[:]) || vk.VerifyRaw(nil, msg, sig[:]) {
			t.Fatal("VerifyRaw accepted wrong domain context")
		}

		// Oversized domain context (> 255 bytes)
		longCtx := bytes.Repeat([]byte{'x'}, 256)
		if vk.VerifyRaw(longCtx, msg, sig[:]) {
			t.Fatal("VerifyRaw accepted 256-byte domainCtx")
		}
		if vk.VerifyWithHashID(longCtx, []byte{0x00}, msg, sig[:]) {
			t.Fatal("VerifyWithHashID accepted 256-byte domainCtx")
		}
		if VerifyFNDSA512(rawPub[:], msg, sig[:], string(longCtx)) {
			t.Fatal("VerifyFNDSA512 accepted 256-byte domainCtx")
		}
		var rng sha3.SHAKE
		if _, err := sk.SignWithRNG(&rng, longCtx, []byte{0x00}, msg); !errors.Is(err, ErrInvalidFNDSA512Context) {
			t.Fatalf("SignWithRNG with 256-byte domainCtx: got %v, want ErrInvalidFNDSA512Context", err)
		}
		if _, err := SignFNDSA512Deterministic(rawPriv[:], msg, string(longCtx)); !errors.Is(err, ErrInvalidFNDSA512Context) {
			t.Fatalf("SignFNDSA512Deterministic with 256-byte domainCtx: got %v, want ErrInvalidFNDSA512Context", err)
		}

		// Forbidden HASH_ID_ORIGINAL_FALCON ([0xFF]) and malformed OIDs
		badHashIDs := [][]byte{
			nil,
			{},
			{0xFF}, // HASH_ID_ORIGINAL_FALCON strictly disallowed!
			{0x01},
			{0x06, 0x00},
			{0x06, 0x02, 0x2A},
			{0x06, 0x02, 0x2A, 0x80}, // invalid DER OID: trailing byte has continuation bit 0x80 set
		}
		for _, badID := range badHashIDs {
			if vk.VerifyWithHashID(ctx, badID, msg, sig[:]) {
				t.Fatalf("VerifyWithHashID accepted invalid hashID %x", badID)
			}
			if _, err := sk.SignWithRNG(&rng, ctx, badID, msg); !errors.Is(err, ErrInvalidFNDSA512Context) {
				t.Fatalf("SignWithRNG accepted invalid hashID %x: err=%v", badID, err)
			}
		}
	})

	// 6. Exact squared-norm boundary test: norm1 + norm2 == 34034726 (valid) vs 34034727 (rejected).
	t.Run("ExactNormBoundaryTampering", func(t *testing.T) {
		// Use a valid verifying key with constant polynomial h(X) = 64 (h[0] = 64, h[1..511] = 0).
		// Then s1 = c - 64*s2 (mod q), with no cross-terms between coordinates!
		var hConst [fndsa512N]uint16
		hConst[0] = 64
		var synthPub [FNDSA512PubKeySize]byte
		synthPub[0] = byte(FNDSA512LogN)
		_ = fndsaModQEncode(hConst[:], synthPub[1:])
		synthVK, err := ParseFNDSA512PublicKey(synthPub[:])
		if err != nil {
			t.Fatalf("ParseFNDSA512PublicKey(h=64): %v", err)
		}

		var nonce [fndsa512NonceSize]byte
		for i := range nonce {
			nonce[i] = byte(0x70 + i)
		}
		var c [fndsa512N]uint16
		fndsaHashToPoint(nonce[:], &synthVK.hashedKey, ctx, nil, true, msg, &c)

		// Center c[i] in [-6144, +6144] and pick baseline s2[i] = round(c_i / 64).
		var centeredC [fndsa512N]int32
		var baseS2 [fndsa512N]int16
		var curNorm uint64
		coeffTerm := func(ci int32, s2v int16) uint64 {
			r := (ci - 64*int32(s2v)) % int32(fndsaQ)
			if r > 6144 {
				r -= int32(fndsaQ)
			} else if r < -6144 {
				r += int32(fndsaQ)
			}
			return uint64(r*r) + uint64(int32(s2v)*int32(s2v))
		}

		for i := 0; i < fndsa512N; i++ {
			ci := int32(c[i])
			if ci > 6144 {
				ci -= int32(fndsaQ)
			}
			centeredC[i] = ci
			// Nearest multiple of 64
			var q int32
			if ci >= 0 {
				q = (ci + 32) / 64
			} else {
				q = (ci - 32) / 64
			}
			baseS2[i] = int16(q)
			curNorm += coeffTerm(ci, baseS2[i])
		}
		if curNorm >= uint64(fndsaSQBeta512) {
			t.Fatalf("unexpectedly large baseline norm %d", curNorm)
		}

		// Greedily raise curNorm using coordinates 0..460 until within ~40,000 of fndsaSQBeta512
		// (stepping toward 0 so |workS2[i]| stays < 128 and Golomb-Rice encoding always fits in 625 bytes),
		// then use bounded subset-sum DP over coordinates 460..511 to hit exact 34034726 and 34034727!
		workS2 := baseS2
		for i := 0; i < 460; i++ {
			dir := int16(1)
			if workS2[i] > 0 {
				dir = -1
			}
			for step := 0; step < 6; step++ {
				cand := workS2[i] + dir
				oldT := coeffTerm(centeredC[i], workS2[i])
				newT := coeffTerm(centeredC[i], cand)
				if newT > oldT && curNorm+(newT-oldT)+40000 <= uint64(fndsaSQBeta512) {
					curNorm += newT - oldT
					workS2[i] = cand
				}
			}
		}

		remExact := int(uint64(fndsaSQBeta512) - curNorm)
		maxDelta := remExact + 16
		type dpStep struct {
			prevSum int
			coord   int
			newVal  int16
		}
		reachable := make([]bool, maxDelta+1)
		parent := make([]dpStep, maxDelta+1)
		reachable[0] = true

		for i := 460; i < fndsa512N; i++ {
			baseT := coeffTerm(centeredC[i], workS2[i])
			var opts [4]struct {
				delta int
				val   int16
			}
			nOpts := 0
			for _, d := range []int16{-2, -1, 1, 2} {
				cand := workS2[i] + d
				nt := coeffTerm(centeredC[i], cand)
				if nt > baseT {
					diff := int(nt - baseT)
					if diff <= maxDelta {
						opts[nOpts] = struct {
							delta int
							val   int16
						}{delta: diff, val: cand}
						nOpts++
					}
				}
			}
			for s := maxDelta; s >= 0; s-- {
				if !reachable[s] {
					continue
				}
				for k := 0; k < nOpts; k++ {
					ns := s + opts[k].delta
					if ns <= maxDelta && !reachable[ns] {
						reachable[ns] = true
						parent[ns] = dpStep{prevSum: s, coord: i, newVal: opts[k].val}
					}
				}
			}
		}

		if !reachable[remExact] || !reachable[remExact+1] {
			t.Fatalf("subset-sum did not reach exact boundary: reachable[%d]=%v, reachable[%d]=%v",
				remExact, reachable[remExact], remExact+1, reachable[remExact+1])
		}

		buildSigForTarget := func(targetDelta int) ([FNDSA512SigSize]byte, uint64) {
			s2Vec := workS2
			cur := targetDelta
			for cur > 0 {
				st := parent[cur]
				s2Vec[st.coord] = st.newVal
				cur = st.prevSum
			}
			var total uint64
			for i := 0; i < fndsa512N; i++ {
				total += coeffTerm(centeredC[i], s2Vec[i])
			}
			var outSig [FNDSA512SigSize]byte
			outSig[0] = 0x39
			copy(outSig[1:41], nonce[:])
			if !fndsaCompEncode(s2Vec[:], outSig[41:]) {
				t.Fatalf("fndsaCompEncode failed at norm %d", total)
			}
			return outSig, total
		}

		exactSig, exactNorm := buildSigForTarget(remExact)
		if exactNorm != uint64(fndsaSQBeta512) {
			t.Fatalf("exactNorm = %d, want %d", exactNorm, fndsaSQBeta512)
		}
		if !synthVK.VerifyRaw(ctx, msg, exactSig[:]) {
			t.Fatalf("VerifyRaw rejected signature at exact norm bound %d", exactNorm)
		}

		overSig, overNorm := buildSigForTarget(remExact + 1)
		if overNorm != uint64(fndsaSQBeta512)+1 {
			t.Fatalf("overNorm = %d, want %d", overNorm, fndsaSQBeta512+1)
		}
		if synthVK.VerifyRaw(ctx, msg, overSig[:]) {
			t.Fatalf("VerifyRaw accepted signature exceeding norm bound (%d > %d)", overNorm, fndsaSQBeta512)
		}
	})
}
