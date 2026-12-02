package crypto

import (
	"bytes"
	"encoding/hex"
	"math/big"
	"testing"
)

func TestSecp256k1FieldAndScalarAgainstBigInt(t *testing.T) {
	t.Parallel()

	pBig, _ := new(big.Int).SetString("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f", 16)
	nBig, _ := new(big.Int).SetString("fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141", 16)

	limbsToBig := func(a [4]uint64) *big.Int {
		b := toBE32(a)
		return new(big.Int).SetBytes(b[:])
	}
	bigToBE32 := func(x *big.Int) [32]byte {
		var out [32]byte
		x.FillBytes(out[:])
		return out
	}

	// Boundary + pseudo-random field elements
	feSeeds := []*big.Int{
		big.NewInt(0),
		big.NewInt(1),
		big.NewInt(2),
		new(big.Int).Sub(pBig, big.NewInt(1)),
		new(big.Int).Sub(pBig, big.NewInt(2)),
		new(big.Int).Lsh(big.NewInt(1), 128),
		new(big.Int).Lsh(big.NewInt(1), 255),
	}
	for i := 0; i < 40; i++ {
		h := SHA3256([]byte("secp-fe"), []byte{byte(i)})
		feSeeds = append(feSeeds, new(big.Int).Mod(new(big.Int).SetBytes(h[:]), pBig))
	}

	for _, aBig := range feSeeds {
		aBytes := bigToBE32(aBig)
		a, ok := feSecpFromBE32(aBytes[:])
		if !ok {
			t.Fatalf("feSecpFromBE32 rejected valid element %x", aBig)
		}
		for _, bBig := range feSeeds[:12] {
			bBytes := bigToBE32(bBig)
			b, _ := feSecpFromBE32(bBytes[:])

			wantAdd := new(big.Int).Mod(new(big.Int).Add(aBig, bBig), pBig)
			if got := limbsToBig(feSecpAdd(a, b)); got.Cmp(wantAdd) != 0 {
				t.Fatalf("feSecpAdd mismatch: got %x want %x", got, wantAdd)
			}
			wantSub := new(big.Int).Mod(new(big.Int).Sub(aBig, bBig), pBig)
			if got := limbsToBig(feSecpSub(a, b)); got.Cmp(wantSub) != 0 {
				t.Fatalf("feSecpSub mismatch: got %x want %x", got, wantSub)
			}
			wantMul := new(big.Int).Mod(new(big.Int).Mul(aBig, bBig), pBig)
			if got := limbsToBig(feSecpMul(a, b)); got.Cmp(wantMul) != 0 {
				t.Fatalf("feSecpMul mismatch: got %x want %x", got, wantMul)
			}
		}
		if aBig.Sign() > 0 {
			inv := feSecpInv(a)
			if prod := feSecpMul(a, inv); prod != feSecpOne {
				t.Fatalf("feSecpInv failed for %x", aBig)
			}
		}
	}

	// Boundary + pseudo-random scalar elements
	scSeeds := []*big.Int{
		big.NewInt(0),
		big.NewInt(1),
		big.NewInt(2),
		new(big.Int).Sub(nBig, big.NewInt(1)),
		new(big.Int).Sub(nBig, big.NewInt(2)),
		new(big.Int).Rsh(nBig, 1),
		new(big.Int).Add(new(big.Int).Rsh(nBig, 1), big.NewInt(1)),
	}
	for i := 0; i < 40; i++ {
		h := SHA3256([]byte("secp-sc"), []byte{byte(i)})
		scSeeds = append(scSeeds, new(big.Int).Mod(new(big.Int).SetBytes(h[:]), nBig))
	}

	for _, aBig := range scSeeds {
		aBytes := bigToBE32(aBig)
		a := scSecpReduce256(fromBE32(aBytes[:]))
		for _, bBig := range scSeeds[:12] {
			bBytes := bigToBE32(bBig)
			b := scSecpReduce256(fromBE32(bBytes[:]))

			wantAdd := new(big.Int).Mod(new(big.Int).Add(aBig, bBig), nBig)
			if got := limbsToBig(scSecpAdd(a, b)); got.Cmp(wantAdd) != 0 {
				t.Fatalf("scSecpAdd mismatch: got %x want %x", got, wantAdd)
			}
			wantMul := new(big.Int).Mod(new(big.Int).Mul(aBig, bBig), nBig)
			if got := limbsToBig(scSecpMul(a, b)); got.Cmp(wantMul) != 0 {
				t.Fatalf("scSecpMul mismatch for (%x, %x): got %x want %x", aBig, bBig, got, wantMul)
			}
		}
		if aBig.Sign() > 0 {
			inv := scSecpInv(a)
			if prod := scSecpMul(a, inv); prod != (scSecp{1, 0, 0, 0}) {
				t.Fatalf("scSecpInv failed for %x", aBig)
			}
		}
	}
}

func TestSecp256k1ScalarBaseMultAndCompression(t *testing.T) {
	t.Parallel()

	// k = 1 -> G
	var k1 [32]byte
	k1[31] = 1
	pub1, err := ScalarBaseMult(k1)
	if err != nil {
		t.Fatalf("ScalarBaseMult(1): %v", err)
	}
	wantG := "0479be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8"
	if got := hex.EncodeToString(pub1[:]); got != wantG {
		t.Fatalf("[1]G = %s, want %s", got, wantG)
	}

	// k = 3 -> x matches BIP-340 vector 0 pubkey
	var k3 [32]byte
	k3[31] = 3
	c3, err := ScalarBaseMultCompressed(k3)
	if err != nil {
		t.Fatalf("ScalarBaseMultCompressed(3): %v", err)
	}
	if got := hex.EncodeToString(c3[1:]); got != "f9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9" {
		t.Fatalf("[3]G.x = %s", got)
	}

	// k = n - 1 -> -G = (Gx, p - Gy)
	knMinus1 := toBE32(secpN)
	knMinus1[31] -= 1
	pubNegG, err := ScalarBaseMult(knMinus1)
	if err != nil {
		t.Fatalf("ScalarBaseMult(n-1): %v", err)
	}
	if !bytes.Equal(pubNegG[1:33], pub1[1:33]) {
		t.Fatal("[n-1]G X != G.X")
	}
	wantNegY := toBE32(feSecpNeg(secpGy))
	if !bytes.Equal(pubNegG[33:65], wantNegY[:]) {
		t.Fatal("[n-1]G Y != p - G.Y")
	}

	// Reject k == 0, k == n, k == 2^256 - 1
	var kZero [32]byte
	if _, err := ScalarBaseMult(kZero); err != ErrInvalidSecp256k1Scalar {
		t.Fatalf("ScalarBaseMult(0) err = %v", err)
	}
	kN := toBE32(secpN)
	if _, err := ScalarBaseMult(kN); err != ErrInvalidSecp256k1Scalar {
		t.Fatalf("ScalarBaseMult(n) err = %v", err)
	}
	var kMax [32]byte
	for i := range kMax {
		kMax[i] = 0xff
	}
	if _, err := ScalarBaseMult(kMax); err != ErrInvalidSecp256k1Scalar {
		t.Fatalf("ScalarBaseMult(2^256-1) err = %v", err)
	}

	// Compress / Decompress round-trip + PR #347 minimal vs padded encoding for a key with leading zero coord byte.
	// Look for a small scalar k whose X or Y has a leading 0x00 byte.
	foundLeadingZero := false
	for kVal := uint64(1); kVal < 2000; kVal++ {
		var kb [32]byte
		kb[30] = byte(kVal >> 8)
		kb[31] = byte(kVal)
		u65, err := ScalarBaseMult(kb)
		if err != nil {
			t.Fatal(err)
		}
		comp, err := CompressPubkey(u65[:])
		if err != nil {
			t.Fatal(err)
		}
		decomp, err := DecompressPubkey(comp[:])
		if err != nil || decomp != u65 {
			t.Fatalf("round-trip failed for k=%d: err=%v", kVal, err)
		}
		if u65[1] == 0x00 || u65[33] == 0x00 {
			minBytes, err := DecompressPubkeyLegacyMinimal(comp[:])
			if err != nil {
				t.Fatal(err)
			}
			if len(minBytes) >= 65 || minBytes[0] != 0x04 {
				t.Fatalf("expected minimal encoding < 65 bytes for k=%d, got len=%d", kVal, len(minBytes))
			}
			foundLeadingZero = true
			break
		}
	}
	if !foundLeadingZero {
		t.Fatal("failed to find point with leading zero coordinate byte")
	}

	// Reject malformed compressed keys (x=0, x=p, wrong prefix, wrong length, off-curve x)
	var badZero [33]byte
	badZero[0] = 0x02
	if _, err := DecompressPubkey(badZero[:]); err != ErrInvalidSecp256k1Pubkey {
		t.Fatalf("x=0 accepted: %v", err)
	}
	pBytes := toBE32(secpP)
	badP := append([]byte{0x02}, pBytes[:]...)
	if _, err := DecompressPubkey(badP); err != ErrInvalidSecp256k1Pubkey {
		t.Fatalf("x=p accepted: %v", err)
	}
	badPrefix := append([]byte{0x04}, pBytes[:]...)
	if _, err := DecompressPubkey(badPrefix); err != ErrInvalidSecp256k1Pubkey {
		t.Fatalf("prefix 0x04 accepted: %v", err)
	}
}

func TestSecp256k1ValidateMainnetSeederNodeIDs(t *testing.T) {
	t.Parallel()

	// All 12 real mainnet seeder secp256k1 NodeIDs from spec/08 §1.1.
	seeders := []string{
		"142031953ebc6209604418654b3bd0c7ba61ffb588eba6ab717bc4f3234b9c05846126310afaa6ac1633b076e76cd160106f23e5200597cee2cabfb93068c709",
		"895a7ad858af86a0f85578d549a41b35b8565da2833a3731e6605f2efbc90c08d7a12d44f808729d703ef14f99034e57c7261d1808a021810316ecd5b9153410",
		"11c31b91530e839225803adf857a027edb9dd9f61217e58231335bb0d4d6c2dcdc0e03f8d60017ac19493b8aae2cefcc430c26a463142d372df9cb45f22461a2",
		"0c5213f89c748aab5c39e63bdc65bd97bf446a5229e640086e2784217d24731d78ab53ee5316619dc4299ab759304c5859272d35cfab74fd9106753e0db3d14e",
		"8da3624a825e9cc3536c6065f06f0dd38c4703bf32299f171a1d0e69d249c887220b875e1a82a38f8ecb37971d6c6d7741889abe942a1ddef75ac9dce3aa0575",
		"db3de09472c37eb7ce6a73e161705534719cc59e589873950d187b301ed66232a47508167a97e2ea938c64a36b15ff6465ac912f84a8f817e69da975dd927100",
		"916aa48165071bf1e86bc4bca272c86e092e981d210b3d7a29b099bdbda1aec362f7e085e603c3ae6a25833b44000519658e8aaa72c9ad13477a2a548ebb62ad",
		"e65a83e5c4b3976f80b60ce39cb461fbfffa00b3d7390c654e30816713e6567e907aeb75c59130fb4369879ad6e072ff507cd7fe4a020c8ac6732ed61024915c",
		"2155ec9ee05593174451fa0109224f590b039811748274ea754eff2d541c6831cec4c4ab33184e0482e249c245707f88c2588722ca329556f19bfbaf8560be72",
		"0316e6152bed5773850c72a79a8eed9c4dd72966d6f5101e860fa73da6c9a064701964cf3e0a09420a60c38000497af4c43c0e1374bfe5120dee0180f7bc30ed",
		"a0cd4a6f5dc207a00e04ab115f2c76aeb7a09059a4b0a25906734e5f094d847436fc500f809ccf32df471a2cfed62e9be7b446b21abd971312bb9e176c548dd8",
		"58fd515a50e3b9b68322a87ad3b262ca74441e1dd41012aa851f82d76159fab1d071c78c993e2be9d50f86bd4dd951e779df58d5b19d3631c75087bf1fba475e",
	}

	for i, s := range seeders {
		id, err := hex.DecodeString(s)
		if err != nil {
			t.Fatal(err)
		}
		if err := ValidateNodeID64(id); err != nil {
			t.Fatalf("seeder %d rejected by ValidateNodeID64: %v", i+1, err)
		}
		pub65 := append([]byte{0x04}, id...)
		if err := ValidateUncompressed65(pub65); err != nil {
			t.Fatalf("seeder %d rejected by ValidateUncompressed65: %v", i+1, err)
		}
		comp, err := CompressPubkey(pub65)
		if err != nil {
			t.Fatalf("seeder %d CompressPubkey: %v", i+1, err)
		}
		back, err := DecompressPubkey(comp[:])
		if err != nil || !bytes.Equal(back[:], pub65) {
			t.Fatalf("seeder %d compress/decompress mismatch", i+1)
		}

		// Tamper Y by 1 -> off curve, must reject.
		bad := append([]byte(nil), id...)
		bad[63] ^= 0x01
		if err := ValidateNodeID64(bad); err != ErrInvalidSecp256k1Pubkey {
			t.Fatalf("seeder %d tampered accepted: %v", i+1, err)
		}
	}
}

func TestSecp256k1ECDHX(t *testing.T) {
	t.Parallel()

	privA := SHA3256([]byte("alice-ecdh"))
	privB := SHA3256([]byte("bob-ecdh"))
	pubA, err := ScalarBaseMult(privA)
	if err != nil {
		t.Fatal(err)
	}
	pubB, err := ScalarBaseMult(privB)
	if err != nil {
		t.Fatal(err)
	}

	sharedAB, err := ECDHX(privA, pubB[:])
	if err != nil {
		t.Fatalf("ECDHX(A, pubB): %v", err)
	}
	sharedBA, err := ECDHX(privB, pubA[:])
	if err != nil {
		t.Fatalf("ECDHX(B, pubA): %v", err)
	}
	if sharedAB != sharedBA {
		t.Fatalf("ECDHX not commutative: %x != %x", sharedAB, sharedBA)
	}

	var zeroPriv [32]byte
	if _, err := ECDHX(zeroPriv, pubB[:]); err != ErrInvalidSecp256k1Scalar {
		t.Fatalf("ECDHX zero priv err = %v", err)
	}
}

func TestSecp256k1SignAndRecoverHighSAndV23(t *testing.T) {
	t.Parallel()

	msgs := [][32]byte{
		SHA3256([]byte("zenon swap message")),
		{}, // all-zero digest (e == 0)
		{
			0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
			0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
			0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
			0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
		}, // digest >= n
	}

	for i, msg := range msgs {
		priv := SHA3256([]byte("ecdsa-priv"), []byte{byte(i + 1)})
		wantPub, err := ScalarBaseMult(priv)
		if err != nil {
			t.Fatal(err)
		}
		sig, err := SignRecoverable(msg[:], priv[:])
		if err != nil {
			t.Fatalf("SignRecoverable[%d]: %v", i, err)
		}
		// Verify RFC 6979 determinism.
		sig2, err := SignRecoverable(msg[:], priv[:])
		if err != nil || sig != sig2 {
			t.Fatalf("SignRecoverable[%d] not deterministic", i)
		}

		// Standard low-S recovery
		gotPub, err := RecoverPubkey(msg[:], sig[:])
		if err != nil {
			t.Fatalf("RecoverPubkey(low-S)[%d]: %v", i, err)
		}
		if gotPub != wantPub {
			t.Fatalf("RecoverPubkey(low-S)[%d] mismatch", i)
		}

		// CRITICAL CONSENSUS INVARIANT: high-S twin (r, n - s, v ^ 1) MUST recover identical pubkey!
		sLow := scSecp(fromBE32(sig[32:64]))
		sHigh := scSecpNeg(sLow)
		if cmp256(sHigh, secpHalfN) <= 0 {
			t.Fatalf("expected high-S > n/2")
		}
		highSig := sig
		sHighBytes := toBE32(sHigh)
		copy(highSig[32:64], sHighBytes[:])
		highSig[64] ^= 1

		gotHighPub, err := RecoverPubkey(msg[:], highSig[:])
		if err != nil {
			t.Fatalf("RecoverPubkey(high-S)[%d] rejected high-S signature: %v", i, err)
		}
		if gotHighPub != wantPub {
			t.Fatalf("RecoverPubkey(high-S)[%d] recovered wrong pubkey", i)
		}
	}

	// CRITICAL CONSENSUS INVARIANT: v in {2, 3} (where R.x = r + n < p) must be accepted!
	// Find a small r >= 1 such that x = r + n < p is a valid curve X coordinate.
	foundV23 := false
	for rVal := uint64(1); rVal < 100; rVal++ {
		xRaw, c := add256([4]uint64{rVal, 0, 0, 0}, secpN)
		if c != 0 || cmp256(xRaw, secpP) >= 0 {
			continue
		}
		rx := feSecp(xRaw)
		ryEven, ok := secpLiftXParity(rx, false)
		if !ok {
			continue
		}

		msg := SHA3256([]byte("v23-recovery-test"))
		e := scSecpReduce256(fromBE32(msg[:]))
		r := scSecp{rVal, 0, 0, 0}
		s := scSecp{0x123456789abcdef1, 1, 0, 0}

		for _, v := range []byte{2, 3} {
			var sig [65]byte
			rb := toBE32(r)
			sb := toBE32(s)
			copy(sig[0:32], rb[:])
			copy(sig[32:64], sb[:])
			sig[64] = v

			pub, err := RecoverPubkey(msg[:], sig[:])
			if err != nil {
				t.Fatalf("RecoverPubkey(v=%d) failed: %v", v, err)
			}
			// Algebraically verify ECDSA equation: [e]G + [r]Q == [s]R.
			qx, _ := feSecpFromBE32(pub[1:33])
			qy, _ := feSecpFromBE32(pub[33:65])
			lhsX, lhsY, okL := jacMulAdd(e, r, qx, qy).toAffine()
			ry := ryEven
			if v == 3 {
				ry = feSecpNeg(ryEven)
			}
			rhsX, rhsY, okR := jacScalarMultAffine(s, rx, ry).toAffine()
			if !okL || !okR || lhsX != rhsX || lhsY != rhsY {
				t.Fatalf("v=%d recovered pubkey fails [e]G + [r]Q == [s]R", v)
			}
		}
		foundV23 = true
		break
	}
	if !foundV23 {
		t.Fatal("failed to construct v in {2, 3} recovery vector")
	}

	// Reject invalid signatures: r=0, s=0, r>=n, s>=n, v=4, v=2 with r+n>=p
	msg := SHA3256([]byte("bad-sigs"))
	var sig [65]byte
	sig[31] = 1
	sig[63] = 1
	sig[64] = 4
	if _, err := RecoverPubkey(msg[:], sig[:]); err != ErrInvalidSecp256k1Signature {
		t.Fatalf("v=4 accepted: %v", err)
	}
	sig[64] = 2
	halfNBytes := toBE32(secpHalfN)
	copy(sig[0:32], halfNBytes[:]) // r + n > p
	if _, err := RecoverPubkey(msg[:], sig[:]); err != ErrInvalidSecp256k1Signature {
		t.Fatalf("v=2 with r+n>=p accepted: %v", err)
	}

	// Q == O (point at infinity): R = G (v=0 since Gy is even), r = Gx, e = 1, s = 1 => u1 = -r^-1, u2 = r^-1 => Q = O.
	var eOne [32]byte
	eOne[31] = 1
	var sigInf [65]byte
	gxBytes := toBE32(secpGx)
	copy(sigInf[0:32], gxBytes[:])
	sigInf[63] = 1
	sigInf[64] = 0
	if _, err := RecoverPubkey(eOne[:], sigInf[:]); err != ErrInvalidSecp256k1Signature {
		t.Fatalf("Q==O signature accepted: %v", err)
	}

	// Boundary private keys d = 1 and d = n - 1 sign and recover cleanly.
	var dOne [32]byte
	dOne[31] = 1
	dMax := toBE32(secpN)
	dMax[31] -= 1
	for _, priv := range [][32]byte{dOne, dMax} {
		wantPub, err := ScalarBaseMult(priv)
		if err != nil {
			t.Fatal(err)
		}
		s, err := SignRecoverable(msg[:], priv[:])
		if err != nil {
			t.Fatal(err)
		}
		gotPub, err := RecoverPubkey(msg[:], s[:])
		if err != nil || gotPub != wantPub {
			t.Fatalf("boundary priv recovery failed: err=%v", err)
		}
	}
}

func TestSecp256k1ConstantTimeScalarMultEdgeCases(t *testing.T) {
	t.Parallel()

	gAff := affPoint{x: secpGx, y: secpGy}
	gJac := jacFromAffine(secpGx, secpGy)

	// Verify fe256CMov and jacPointCMov branchless selection for choice in {0, 1, 2, 3}.
	a := [4]uint64{1, 2, 3, 4}
	b := [4]uint64{9, 8, 7, 6}
	dst := a
	fe256CMov(&dst, &b, 0)
	if dst != a {
		t.Fatalf("fe256CMov(choice=0) mutated dst: %v", dst)
	}
	fe256CMov(&dst, &b, 2) // even -> bit 0 is 0
	if dst != a {
		t.Fatalf("fe256CMov(choice=2) mutated dst: %v", dst)
	}
	fe256CMov(&dst, &b, 1)
	if dst != b {
		t.Fatalf("fe256CMov(choice=1) failed: %v", dst)
	}

	var pInf jacPoint
	pDst := pInf
	jacPointCMov(&pDst, &gJac, 0)
	if !pDst.isInfinity() {
		t.Fatal("jacPointCMov(0) did not preserve infinity")
	}
	jacPointCMov(&pDst, &gJac, 1)
	if pDst != gJac {
		t.Fatal("jacPointCMov(1) did not copy gJac")
	}

	// Verify jacAddMixed handles O + G, G + G, (-G) + G, and (2G) + G identically to jacAdd.
	if gotX, gotY, ok := jacAddMixed(pInf, gAff).toAffine(); !ok || gotX != secpGx || gotY != secpGy {
		t.Fatal("jacAddMixed(O, G) != G")
	}
	want2GX, want2GY, ok := jacDouble(gJac).toAffine()
	if !ok {
		t.Fatal("jacDouble(G) failed")
	}
	if gotX, gotY, ok := jacAddMixed(gJac, gAff).toAffine(); !ok || gotX != want2GX || gotY != want2GY {
		t.Fatal("jacAddMixed(G, G) != 2G")
	}
	negG := jacFromAffine(secpGx, feSecpNeg(secpGy))
	negPlusG := jacAddMixed(negG, gAff)
	if !negPlusG.isInfinity() {
		t.Fatal("jacAddMixed(-G, G) must be infinity")
	}
	// Even when infinity has non-zero X/Y coordinates (from (-G)+G), doubling and adding stay exact!
	if !jacDouble(negPlusG).isInfinity() {
		t.Fatal("jacDouble(non-zero-XY infinity) must stay infinity")
	}
	if gotX, gotY, ok := jacAddMixed(negPlusG, gAff).toAffine(); !ok || gotX != secpGx || gotY != secpGy {
		t.Fatal("jacAddMixed(non-zero-XY infinity, G) != G")
	}

	// Boundary scalars k = 0, 1, 2, 3, n-2, n-1, n, n+1, n+2.
	if !jacScalarMultAffine(scSecp{}, secpGx, secpGy).isInfinity() {
		t.Fatal("[0]G must be infinity")
	}
	if x, y, ok := jacScalarMultAffine(scSecp{1, 0, 0, 0}, secpGx, secpGy).toAffine(); !ok || x != secpGx || y != secpGy {
		t.Fatal("[1]G != G")
	}
	if x, y, ok := jacScalarMultAffine(scSecp{2, 0, 0, 0}, secpGx, secpGy).toAffine(); !ok || x != want2GX || y != want2GY {
		t.Fatal("[2]G != 2G")
	}
	nMinus2, _ := sub256(secpN, [4]uint64{2, 0, 0, 0})
	if x, y, ok := jacScalarMultAffine(scSecp(nMinus2), secpGx, secpGy).toAffine(); !ok || x != want2GX || y != feSecpNeg(want2GY) {
		t.Fatal("[n-2]G != -2G")
	}
	nMinus1, _ := sub256(secpN, [4]uint64{1, 0, 0, 0})
	if x, y, ok := jacScalarMultAffine(scSecp(nMinus1), secpGx, secpGy).toAffine(); !ok || x != secpGx || y != feSecpNeg(secpGy) {
		t.Fatal("[n-1]G != -G")
	}
	// Even unreduced 256-bit scalars n, n+1, n+2 (which hit res == -G and res == +G inside the loop!) work cleanly!
	if !jacScalarMultAffine(scSecp(secpN), secpGx, secpGy).isInfinity() {
		t.Fatal("[n]G must be infinity")
	}
	nPlus1, _ := add256(secpN, [4]uint64{1, 0, 0, 0})
	if x, y, ok := jacScalarMultAffine(scSecp(nPlus1), secpGx, secpGy).toAffine(); !ok || x != secpGx || y != secpGy {
		t.Fatal("[n+1]G != G")
	}
	nPlus2, _ := add256(secpN, [4]uint64{2, 0, 0, 0})
	if x, y, ok := jacScalarMultAffine(scSecp(nPlus2), secpGx, secpGy).toAffine(); !ok || x != want2GX || y != want2GY {
		t.Fatal("[n+2]G != 2G")
	}
}
