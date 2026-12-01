package crypto

import (
	"crypto/ed25519"
	"encoding/hex"
	"math/big"
	"testing"
)

func TestVerifyEd25519SafeNoPanic(t *testing.T) {
	t.Parallel()

	seed := make([]byte, 32)
	for i := range seed {
		seed[i] = byte(i + 1)
	}
	pub, priv, err := Ed25519KeyPairFromSeed(seed)
	if err != nil {
		t.Fatalf("Ed25519KeyPairFromSeed: %v", err)
	}
	msg := []byte("zenon network of momentum")
	sig, err := SignEd25519(priv, msg)
	if err != nil {
		t.Fatalf("SignEd25519: %v", err)
	}

	if !VerifyEd25519(pub, msg, sig[:]) {
		t.Fatal("VerifyEd25519 rejected valid signature")
	}
	if VerifyEd25519(pub, []byte("wrong"), sig[:]) {
		t.Fatal("VerifyEd25519 accepted wrong message")
	}

	badSig := sig
	badSig[0] ^= 0x01
	if VerifyEd25519(pub, msg, badSig[:]) {
		t.Fatal("VerifyEd25519 accepted tampered signature")
	}

	// PR #350: malformed pubkey / signature lengths must return false without panicking.
	badPubs := [][]byte{nil, {}, make([]byte, 1), make([]byte, 31), make([]byte, 33), make([]byte, 64)}
	for _, bp := range badPubs {
		if VerifyEd25519(bp, msg, sig[:]) {
			t.Fatalf("VerifyEd25519 accepted bad pubkey len=%d", len(bp))
		}
	}
	badSigs := [][]byte{nil, {}, make([]byte, 1), make([]byte, 63), make([]byte, 65)}
	for _, bs := range badSigs {
		if VerifyEd25519(pub, msg, bs) {
			t.Fatalf("VerifyEd25519 accepted bad sig len=%d", len(bs))
		}
	}

	if _, err := SignEd25519(make([]byte, 32), msg); err != ErrInvalidEd25519PrivateKey {
		t.Fatalf("SignEd25519 bad key err = %v, want %v", err, ErrInvalidEd25519PrivateKey)
	}
	if _, _, err := Ed25519KeyPairFromSeed(make([]byte, 16)); err != ErrInvalidEd25519Seed {
		t.Fatalf("Ed25519KeyPairFromSeed bad seed err = %v, want %v", err, ErrInvalidEd25519Seed)
	}
}

func TestEd25519FieldConstantsAndArithmetic(t *testing.T) {
	t.Parallel()

	// Verify 121666 * d == -121665 mod (2^255 - 19).
	c121666 := fe25519{121666, 0, 0, 0, 0}
	c121665 := fe25519{121665, 0, 0, 0, 0}
	lhs := fe25519Mul(c121666, ed25519D)
	rhs := fe25519Neg(c121665)
	if !lhs.equal(rhs) {
		t.Fatalf("121666*d != -121665 mod p")
	}

	// Verify sqrt(-1)^2 == -1 mod (2^255 - 19).
	sq := fe25519Sqr(ed25519SqrtM1)
	if !sq.equal(fe25519Neg(fe25519One)) {
		t.Fatalf("sqrt(-1)^2 != -1 mod p")
	}

	// Cross-check fe25519Add/Sub/Mul against math/big.
	pBig := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 255), big.NewInt(19))
	feToBig := func(f fe25519) *big.Int {
		f = fe25519ReduceCanonical(f)
		res := big.NewInt(0)
		for i := 4; i >= 0; i-- {
			res.Lsh(res, 51)
			res.Add(res, new(big.Int).SetUint64(f[i]))
		}
		return res
	}
	for i := 1; i <= 50; i++ {
		var ab, bb [32]byte
		h1 := SHA3256([]byte{byte(i), 0x01})
		h2 := SHA3256([]byte{byte(i), 0x02})
		copy(ab[:], h1[:])
		copy(bb[:], h2[:])
		ab[31] &= 0x7f
		bb[31] &= 0x7f

		a := fe25519FromLE32(ab)
		b := fe25519FromLE32(bb)
		aBig := feToBig(a)
		bBig := feToBig(b)

		wantAdd := new(big.Int).Mod(new(big.Int).Add(aBig, bBig), pBig)
		if got := feToBig(fe25519Add(a, b)); got.Cmp(wantAdd) != 0 {
			t.Fatalf("add mismatch iter %d", i)
		}
		wantSub := new(big.Int).Mod(new(big.Int).Sub(aBig, bBig), pBig)
		if got := feToBig(fe25519Sub(a, b)); got.Cmp(wantSub) != 0 {
			t.Fatalf("sub mismatch iter %d", i)
		}
		wantMul := new(big.Int).Mod(new(big.Int).Mul(aBig, bBig), pBig)
		if got := feToBig(fe25519Mul(a, b)); got.Cmp(wantMul) != 0 {
			t.Fatalf("mul mismatch iter %d", i)
		}
	}
}

func TestEd25519PointLockAll8TorsionPointsRejected(t *testing.T) {
	t.Parallel()

	// All 8 small-order torsion points on Ed25519 (orders 1, 2, 4, 4, 8, 8, 8, 8).
	torsion := []struct {
		name  string
		hex32 string
		order int
	}{
		{"order1_identity", "0100000000000000000000000000000000000000000000000000000000000000", 1},
		{"order1_identity_sign1_setbytes", "0100000000000000000000000000000000000000000000000000000000000080", 1},
		{"order1_noncanonical_p_plus_1", "eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f", 1},
		{"order2", "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f", 2},
		{"order2_sign1_setbytes", "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff", 2},
		{"order4_pos", "0000000000000000000000000000000000000000000000000000000000000000", 4},
		{"order4_neg", "0000000000000000000000000000000000000000000000000000000000000080", 4},
		{"order8_a", "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a", 8},
		{"order8_b", "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa", 8},
		{"order8_c", "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05", 8},
		{"order8_d", "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc85", 8},
	}

	for _, tc := range torsion {
		b, err := hex.DecodeString(tc.hex32)
		if err != nil {
			t.Fatal(err)
		}
		pt, err := DecompressEd25519Point(b)
		if err != nil {
			t.Fatalf("%s: DecompressEd25519Point failed: %v", tc.name, err)
		}

		// Verify exact order behavior via doublings.
		switch tc.order {
		case 1:
			if !pt.IsIdentity() {
				t.Fatalf("%s: expected identity", tc.name)
			}
		case 2:
			if pt.IsIdentity() || !pt.Double().IsIdentity() {
				t.Fatalf("%s: expected exact order 2", tc.name)
			}
		case 4:
			p2 := pt.Double()
			if pt.IsIdentity() || p2.IsIdentity() || !p2.Double().IsIdentity() {
				t.Fatalf("%s: expected exact order 4", tc.name)
			}
		case 8:
			p2 := pt.Double()
			p4 := p2.Double()
			if pt.IsIdentity() || p2.IsIdentity() || p4.IsIdentity() || !p4.Double().IsIdentity() {
				t.Fatalf("%s: expected exact order 8", tc.name)
			}
		}

		if err := ValidateEd25519PointLock(b); err != ErrEd25519SmallOrder {
			t.Fatalf("%s: ValidateEd25519PointLock = %v, want %v", tc.name, err, ErrEd25519SmallOrder)
		}
	}
}

func TestEd25519PointLockValidAndNonCanonicalModP(t *testing.T) {
	t.Parallel()

	// Ed25519 basepoint B (y = 4/5 mod p).
	baseB, _ := hex.DecodeString("5866666666666666666666666666666666666666666666666666666666666666")
	ptB, err := DecompressEd25519Point(baseB)
	if err != nil {
		t.Fatalf("DecompressEd25519Point(baseB) = %v", err)
	}
	// Verify curve equation -x^2 + y^2 == 1 + d*x^2*y^2 and T == X*Y.
	x2 := fe25519Sqr(ptB.X)
	y2 := fe25519Sqr(ptB.Y)
	lhs := fe25519Sub(y2, x2)
	rhs := fe25519Add(fe25519One, fe25519Mul(ed25519D, fe25519Mul(x2, y2)))
	if !lhs.equal(rhs) || !ptB.T.equal(fe25519Mul(ptB.X, ptB.Y)) {
		t.Fatal("baseB failed Twisted Edwards curve equation check")
	}
	if err := ValidateEd25519PointLock(baseB); err != nil {
		t.Fatalf("ValidateEd25519PointLock(baseB) = %v, want nil", err)
	}

	// Verify 50 valid Ed25519 public keys generated from seeds pass ValidateEd25519PointLock.
	for i := 0; i < 50; i++ {
		seed := SHA3256([]byte("ed25519-lock-seed"), []byte{byte(i)})
		priv := ed25519.NewKeyFromSeed(seed[:])
		pub := priv[32:]
		if err := ValidateEd25519PointLock(pub); err != nil {
			t.Fatalf("valid Ed25519 pubkey %d rejected: %v", i, err)
		}
	}

	// Verify non-canonical y_raw in [p, 2^255-1] matching Point.SetBytes reduction (y = y_raw mod p):
	// Find a y in [2..18] that lies on the curve with large order, then encode y_raw = y + p.
	foundNonCanonLarge := false
	for yVal := byte(2); yVal < 19; yVal++ {
		var canon [32]byte
		canon[0] = yVal
		if err := ValidateEd25519PointLock(canon[:]); err == nil {
			// Construct y_raw = p + yVal = 2^255 - 19 + yVal.
			var nonCanon [32]byte
			for i := 0; i < 31; i++ {
				nonCanon[i] = 0xff
			}
			nonCanon[31] = 0x7f
			nonCanon[0] = byte(256 - 19 + int(yVal))
			if err := ValidateEd25519PointLock(nonCanon[:]); err != nil {
				t.Fatalf("non-canonical y_raw = p + %d failed ValidateEd25519PointLock: %v", yVal, err)
			}
			foundNonCanonLarge = true
			break
		}
	}
	if !foundNonCanonLarge {
		t.Fatal("failed to find a large-order Ed25519 point with y < 19 for non-canonical test")
	}

	// Verify invalid lengths and off-curve y values are rejected.
	if err := ValidateEd25519PointLock(make([]byte, 31)); err != ErrInvalidEd25519Point {
		t.Fatalf("len 31 err = %v, want %v", err, ErrInvalidEd25519Point)
	}
	if err := ValidateEd25519PointLock(make([]byte, 33)); err != ErrInvalidEd25519Point {
		t.Fatalf("len 33 err = %v, want %v", err, ErrInvalidEd25519Point)
	}

	foundOffCurve := false
	for yVal := byte(2); yVal < 50; yVal++ {
		var b [32]byte
		b[0] = yVal
		if _, err := DecompressEd25519Point(b[:]); err == ErrInvalidEd25519Point {
			foundOffCurve = true
			break
		}
	}
	if !foundOffCurve {
		t.Fatal("failed to encounter an off-curve Ed25519 y coordinate")
	}
}
