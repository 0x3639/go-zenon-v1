package crypto

import (
	"bytes"
	"crypto/sha3"
	"encoding/hex"
	"strings"
	"testing"
)

func TestAssertMLDSAReadyGoldenKATs(t *testing.T) {
	AssertMLDSAReady()
}

func TestSLHDSA128sNISTAndRustCryptoKATs(t *testing.T) {
	// Official NIST ACVP FIPS 205 SLH-DSA-SHAKE-128s KeyGen tcId=11:
	seed11, err := hex.DecodeString(
		"C151951F3811029239B74ADD24C506AF" +
			"DD30363E156E6FE936EC6ED0231FEB5C" +
			"529FFE86200D1F32C2B60D0CD909F190",
	)
	if err != nil {
		t.Fatal(err)
	}
	pk11, sk11, err := SLHDSA128sKeyPairFromSeed(seed11)
	if err != nil {
		t.Fatalf("SLHDSA128sKeyPairFromSeed: %v", err)
	}
	const wantPK11 = "529ffe86200d1f32c2b60d0cd909f1900761f9b727afa724b47223016bb5b2ba"
	if got := hex.EncodeToString(pk11[:]); got != wantPK11 {
		t.Fatalf("ACVP tcId=11 pk mismatch:\n got  %s\n want %s", got, wantPK11)
	}
	if !bytes.Equal(sk11[32:64], pk11[:]) {
		t.Fatal("sk11[32:64] does not match pk11")
	}

	// Cross-language Go vs RustCrypto slh-dsa 0.2.0 Shake128s deterministic signature KAT:
	seed1, err := hex.DecodeString(
		"173D04C938C1C36BF289C3C022D04B14" +
			"63AE23C41AA546DA589774AC20B745C4" +
			"0D794777914C99766827F0F09CA972BE",
	)
	if err != nil {
		t.Fatal(err)
	}
	pk1, sk1, err := SLHDSA128sKeyPairFromSeed(seed1)
	if err != nil {
		t.Fatal(err)
	}
	const wantPK1 = "0d794777914c99766827f0f09ca972be826e97bcb01b787bc6b5a7bbe37eb4a8"
	if got := hex.EncodeToString(pk1[:]); got != wantPK1 {
		t.Fatalf("Shake128s pk1 mismatch: got %s, want %s", got, wantPK1)
	}

	msg := []byte("zenon-slhdsa-kat-msg")
	sig1, err := SignSLHDSA128sDeterministic(sk1[:], msg, DomainAccountBlockV2)
	if err != nil {
		t.Fatalf("SignSLHDSA128sDeterministic: %v", err)
	}
	const wantSigSHA3 = "5794141dd8926d8069e906dd34e3d9771ae2e5a4a93411e24d5b6eb49d5365ba"
	sigSum := sha3.Sum256(sig1[:])
	if got := hex.EncodeToString(sigSum[:]); got != wantSigSHA3 {
		t.Fatalf("Shake128s deterministic sig SHA3-256 mismatch:\n got  %s\n want %s", got, wantSigSHA3)
	}

	if !VerifySLHDSA128s(pk1[:], msg, sig1[:], DomainAccountBlockV2) {
		t.Fatal("valid SLH-DSA-SHAKE-128s signature rejected")
	}
	if VerifySLHDSA128s(pk1[:], msg, sig1[:], DomainMomentumV3) {
		t.Fatal("SLH-DSA-SHAKE-128s signature accepted under wrong domain context")
	}
	if VerifySLHDSA128s(pk11[:], msg, sig1[:], DomainAccountBlockV2) {
		t.Fatal("SLH-DSA-SHAKE-128s signature accepted under wrong public key")
	}
	tampered := sig1
	tampered[len(tampered)/2] ^= 0x01
	if VerifySLHDSA128s(pk1[:], msg, tampered[:], DomainAccountBlockV2) {
		t.Fatal("tampered SLH-DSA-SHAKE-128s signature accepted")
	}

	// Corrupted SK.root must fail closed during signing.
	badSK := sk1
	badSK[63] ^= 0xff
	if _, err := SignSLHDSA128sDeterministic(badSK[:], msg, DomainAccountBlockV2); err == nil {
		t.Fatal("expected SignSLHDSA128sDeterministic to fail closed on corrupted SK.root")
	}

	// Official NIST ACVP SLH-DSA-sigGen-FIPS205 SLH-DSA-SHAKE-128s deterministic vector (tgId=25, tcId=219):
	acvpDetSK, _ := hex.DecodeString("65E036B9CE7A7B60C1CA96B00AF30FC0ED79F3324EFD25D4665B20E8FB36176EDFDCF04A4DBFE61DFDBA85189788F2327BA882A7DD5BF6A6BD736230BC401190")
	acvpDetPK, _ := hex.DecodeString("DFDCF04A4DBFE61DFDBA85189788F2327BA882A7DD5BF6A6BD736230BC401190")
	acvpDetMsg := []byte{0xEA}
	acvpDetSig, err := SignSLHDSA128sDeterministic(acvpDetSK, acvpDetMsg, "")
	if err != nil {
		t.Fatalf("ACVP tcId=219 SignSLHDSA128sDeterministic: %v", err)
	}
	const wantACVPDetSHA3 = "54dea0eeab4f114cad95bf8a847743fb123c245c2d398f26828c9f953ff8a9d2"
	acvpDetSum := sha3.Sum256(acvpDetSig[:])
	if got := hex.EncodeToString(acvpDetSum[:]); got != wantACVPDetSHA3 {
		t.Fatalf("ACVP tcId=219 sig SHA3-256 mismatch:\n got  %s\n want %s", got, wantACVPDetSHA3)
	}
	if !VerifySLHDSA128s(acvpDetPK, acvpDetMsg, acvpDetSig[:], "") {
		t.Fatal("ACVP tcId=219 signature failed VerifySLHDSA128s")
	}

	// Official NIST ACVP SLH-DSA-sigGen-FIPS205 SLH-DSA-SHAKE-128s hedged + context vector (tgId=61, tcId=528):
	acvpHedgedSK, _ := hex.DecodeString("A8B0CFD6D52209A8858FF9E22443736F9CD2DC2037D6BCA117C81381CBF7CD3F4CE4C2BC080C57B25894BBD01AAA6FBD8C564FC8012D271C952E7F5DD33865E4")
	acvpHedgedPK, _ := hex.DecodeString("4CE4C2BC080C57B25894BBD01AAA6FBD8C564FC8012D271C952E7F5DD33865E4")
	acvpHedgedCtxBytes, _ := hex.DecodeString("74232EC81159B15621D57F412F6DF81BB99C1FFC3770FB925EE319C688672A2128866A1B81952B33CFC3141FF169CD21F01CCDABB95EA3DF3EAF5D3D8C801935F471ABFC8EE9378647D95BDA4F3A42BB20A647A29C1F92D483F804B81B730C2A9D635A3325EEC737BE69CB4C3327D7426879B099ABB7984EA5D0EB5520F5F012258E01267DAA35D13FF25A356E37A46F4D24AE0C8632B99F8AD7DE5BBF072A199F3984D7962567178636CC64572226832BAB5C4A0F8F4CA966")
	acvpAddRndBytes, _ := hex.DecodeString("13D28BA4235F0BE9072993668098361C")
	var acvpAddRnd [SLHDSA128sN]byte
	copy(acvpAddRnd[:], acvpAddRndBytes)
	acvpHedgedMsg := []byte{0x97}
	acvpHedgedSig, err := SignSLHDSA128sHedged(acvpHedgedSK, acvpHedgedMsg, string(acvpHedgedCtxBytes), acvpAddRnd)
	if err != nil {
		t.Fatalf("ACVP tcId=528 SignSLHDSA128sHedged: %v", err)
	}
	const wantACVPHedgedSHA3 = "15a127ab7c08775b619e91d08969b76063fb0058bf861dbb73399e153ede1670"
	acvpHedgedSum := sha3.Sum256(acvpHedgedSig[:])
	if got := hex.EncodeToString(acvpHedgedSum[:]); got != wantACVPHedgedSHA3 {
		t.Fatalf("ACVP tcId=528 sig SHA3-256 mismatch:\n got  %s\n want %s", got, wantACVPHedgedSHA3)
	}
	if !VerifySLHDSA128s(acvpHedgedPK, acvpHedgedMsg, acvpHedgedSig[:], string(acvpHedgedCtxBytes)) {
		t.Fatal("ACVP tcId=528 signature failed VerifySLHDSA128s")
	}
}

func TestBoundSigningDigestAllSuitesAndAntiStripping(t *testing.T) {
	var edSeed, mldsaSeed, fndsaLeaf [32]byte
	for i := 0; i < 32; i++ {
		edSeed[i] = byte(0x10 + i)
		mldsaSeed[i] = byte(0x40 + i)
		fndsaLeaf[i] = byte(0x70 + i)
	}
	slhSeed := DeriveSLHDSA128sKeygenSeed(edSeed)
	fndsaSeed := DeriveFNDSA512KeygenSeed(fndsaLeaf)

	edKP, err := NewEd25519PQKeyPair(edSeed[:])
	if err != nil {
		t.Fatal(err)
	}
	mldsaKP, err := NewMLDSA44PQKeyPair(mldsaSeed[:])
	if err != nil {
		t.Fatal(err)
	}
	fndsaKP, err := NewFNDSA512PQKeyPair(fndsaSeed)
	if err != nil {
		t.Fatal(err)
	}
	slhKP, err := NewSLHDSA128sPQKeyPair(slhSeed[:])
	if err != nil {
		t.Fatal(err)
	}
	hybridKP, err := NewHybridEdMLDSA44KeyPair(edSeed[:], mldsaSeed[:])
	if err != nil {
		t.Fatal(err)
	}

	msg32 := sha3.Sum256([]byte("zenon-phase1-bound-suite-test"))
	for _, kp := range []*PQKeyPair{edKP, mldsaKP, fndsaKP, slhKP, hybridKP} {
		pubWire := kp.PublicKeyWire()
		sigWire, err := kp.SignBoundDeterministic(DomainAccountBlockV2, msg32[:])
		if err != nil {
			t.Fatalf("alg 0x%02x SignBoundDeterministic: %v", kp.AlgID(), err)
		}
		if !VerifyPQBound(DomainAccountBlockV2, pubWire, msg32[:], sigWire) {
			t.Fatalf("alg 0x%02x valid signature failed VerifyPQBound", kp.AlgID())
		}
		// Wrong domain must reject.
		if VerifyPQBound(DomainMomentumV3, pubWire, msg32[:], sigWire) {
			t.Fatalf("alg 0x%02x accepted under wrong domain", kp.AlgID())
		}
		// Wrong message must reject.
		badMsg := msg32
		badMsg[0] ^= 0x80
		if VerifyPQBound(DomainAccountBlockV2, pubWire, badMsg[:], sigWire) {
			t.Fatalf("alg 0x%02x accepted under mutated message", kp.AlgID())
		}

		// Hedged SignBound must also verify cleanly (N-3).
		hedgedSig, err := kp.SignBound(DomainAccountBlockV2, msg32[:])
		if err != nil {
			t.Fatalf("alg 0x%02x SignBound (hedged): %v", kp.AlgID(), err)
		}
		if !VerifyPQBound(DomainAccountBlockV2, pubWire, msg32[:], hedgedSig) {
			t.Fatalf("alg 0x%02x hedged signature failed VerifyPQBound", kp.AlgID())
		}
	}

	// R4-01 Anti-Stripping Test 1: Strip 0x81 hybrid signature down to 0x00 Ed25519 half.
	hybridSig, err := hybridKP.SignBoundDeterministic(DomainAccountBlockV2, msg32[:])
	if err != nil {
		t.Fatal(err)
	}
	strippedEdSig := append([]byte{AlgEd25519}, hybridSig[1:1+Ed25519SigSize]...)
	if VerifyPQBound(DomainAccountBlockV2, edKP.PublicKeyWire(), msg32[:], strippedEdSig) {
		t.Fatal("SECURITY FAILURE (R4-01): 0x81 hybrid signature stripped to 0x00 Ed25519 verified!")
	}

	// R4-01 Anti-Stripping Test 2: Strip 0x81 hybrid signature down to 0x01 ML-DSA-44 half.
	strippedMLDSASig := append([]byte{AlgMLDSA44}, hybridSig[1+Ed25519SigSize:]...)
	if VerifyPQBound(DomainAccountBlockV2, mldsaKP.PublicKeyWire(), msg32[:], strippedMLDSASig) {
		t.Fatal("SECURITY FAILURE (R4-01): 0x81 hybrid signature stripped to 0x01 ML-DSA-44 verified!")
	}

	// R4-01 Anti-Splicing Ransomware Test 3: Splice standalone 0x00 sig + attacker 0x01 sig into 0x81.
	edSigOnly, err := edKP.SignBoundDeterministic(DomainAccountBlockV2, msg32[:])
	if err != nil {
		t.Fatal(err)
	}
	mldsaSigOnly, err := mldsaKP.SignBoundDeterministic(DomainAccountBlockV2, msg32[:])
	if err != nil {
		t.Fatal(err)
	}
	splicedHybridSig := make([]byte, WireHybridSigSize)
	splicedHybridSig[0] = AlgHybridEdMLDSA44
	copy(splicedHybridSig[1:1+Ed25519SigSize], edSigOnly[1:])
	copy(splicedHybridSig[1+Ed25519SigSize:], mldsaSigOnly[1:])
	if VerifyPQBound(DomainAccountBlockV2, hybridKP.PublicKeyWire(), msg32[:], splicedHybridSig) {
		t.Fatal("SECURITY FAILURE (R4-01): spliced 0x00+0x01 -> 0x81 signature verified!")
	}

	// Post-sunset UpgradeHybridToPureMLDSA44 half-verifier semantics (L-1: non-malleable zero Ed25519 slot).
	parsedHybrid, err := ParsePQPublicKey(hybridKP.PublicKeyWire())
	if err != nil {
		t.Fatal(err)
	}
	if parsedHybrid.ApproxBytes() != 4288 {
		t.Fatalf("unexpected 0x81 ApproxBytes: got %d, want 4288", parsedHybrid.ApproxBytes())
	}
	parsedMLDSA, err := ParsePQPublicKey(mldsaKP.PublicKeyWire())
	if err != nil {
		t.Fatal(err)
	}
	if parsedMLDSA.ApproxBytes() != 4224 {
		t.Fatalf("unexpected 0x01 ApproxBytes: got %d, want 4224", parsedMLDSA.ApproxBytes())
	}

	// Non-zero Ed25519 bytes must be rejected by VerifyHybridMLDSAHalfBound (no 64B malleability).
	if parsedHybrid.VerifyHybridMLDSAHalfBound(DomainAccountBlockV2, msg32[:], hybridSig) {
		t.Fatal("VerifyHybridMLDSAHalfBound accepted non-zero Ed25519 slot")
	}
	canonicalHalfSig := make([]byte, len(hybridSig))
	copy(canonicalHalfSig, hybridSig)
	clear(canonicalHalfSig[1 : 1+Ed25519SigSize])
	if parsedHybrid.VerifyBound(DomainAccountBlockV2, msg32[:], canonicalHalfSig) {
		t.Fatal("0x81 VerifyBound accepted zeroed Ed25519 half")
	}
	if !parsedHybrid.VerifyHybridMLDSAHalfBound(DomainAccountBlockV2, msg32[:], canonicalHalfSig) {
		t.Fatal("VerifyHybridMLDSAHalfBound rejected canonical zero-prefixed ML-DSA-44 half over 0x81 bound digest")
	}
	for i := 1; i < 1+Ed25519SigSize; i++ {
		canonicalHalfSig[i] = 0x01
		if parsedHybrid.VerifyHybridMLDSAHalfBound(DomainAccountBlockV2, msg32[:], canonicalHalfSig) {
			t.Fatalf("VerifyHybridMLDSAHalfBound accepted non-zero byte at Ed25519 slot index %d", i)
		}
		canonicalHalfSig[i] = 0x00
	}
	badPQHybridSig := make([]byte, len(canonicalHalfSig))
	copy(badPQHybridSig, canonicalHalfSig)
	badPQHybridSig[len(badPQHybridSig)-10] ^= 0xff // corrupt ML-DSA-44 half
	if parsedHybrid.VerifyHybridMLDSAHalfBound(DomainAccountBlockV2, msg32[:], badPQHybridSig) {
		t.Fatal("VerifyHybridMLDSAHalfBound accepted corrupted ML-DSA-44 half")
	}

	// L-2: ParsePQPublicKey must reject off-curve, non-canonical, and small-order Ed25519 keys for 0x00 and 0x81.
	badEdKeys := [][32]byte{
		{0x01}, // identity point (0, 1) — small order 1
		{0x01, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x80}, // negative zero (x=0, sign=1)
		{0x02}, // y = 2 — off curve
		{0xec, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
			0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f}, // y = p - 1 = -1 (order 2 torsion point)
		{0xed, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
			0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f}, // y = p (non-canonical >= 2^255 - 19)
	}
	validHybridWire := hybridKP.PublicKeyWire()
	for idx, badEd := range badEdKeys {
		edWire := append([]byte{AlgEd25519}, badEd[:]...)
		if _, err := ParsePQPublicKey(edWire); err == nil {
			t.Fatalf("ParsePQPublicKey(0x00) accepted invalid Ed25519 key #%d", idx)
		}
		hybWire := make([]byte, len(validHybridWire))
		copy(hybWire, validHybridWire)
		copy(hybWire[1:1+Ed25519PubKeySize], badEd[:])
		if _, err := ParsePQPublicKey(hybWire); err == nil {
			t.Fatalf("ParsePQPublicKey(0x81) accepted invalid Ed25519 half #%d", idx)
		}
	}
}

func TestBoundSigningDigestDomainAndInputGuards(t *testing.T) {
	var seed [32]byte
	kp, err := NewMLDSA44PQKeyPair(seed[:])
	if err != nil {
		t.Fatal(err)
	}
	pubWire := kp.PublicKeyWire()
	var msg32 [32]byte

	// Empty, >255, NUL-containing, control-char, and non-ASCII contexts must fail closed (N-4).
	for _, badCtx := range []string{"", "zenon\x00ab", "zenon\nab", "zenon\x7fab", "zenon-\xc3\xa9", strings.Repeat("a", 256)} {
		if _, err := BoundSigningDigest(badCtx, pubWire, msg32[:]); err == nil {
			t.Fatalf("expected BoundSigningDigest to reject invalid context %q", badCtx)
		}
	}
	// Empty / truncated pubWire or non-32B msg must fail closed without panicking.
	if _, err := BoundSigningDigest(DomainAccountBlockV2, nil, msg32[:]); err == nil {
		t.Fatal("expected error on nil pubWire")
	}
	if _, err := BoundSigningDigest(DomainAccountBlockV2, []byte{AlgXMSSShake22}, msg32[:]); err == nil {
		t.Fatal("expected error on unsupported user alg 0x04")
	}
	if _, err := BoundSigningDigest(DomainAccountBlockV2, pubWire, msg32[:31]); err == nil {
		t.Fatal("expected error on 31-byte message")
	}
}

func TestSLIP0010PQDerivationAndIsolation(t *testing.T) {
	bip39Seed := bytes.Repeat([]byte{0x42}, 64)

	classic, err := DeriveZenonKey(bip39Seed, 0)
	if err != nil {
		t.Fatal(err)
	}
	for _, algID := range []uint8{AlgMLDSA44, AlgFNDSA512, AlgSLHDSA128s} {
		pqKey, err := DeriveZenonPQKey(bip39Seed, algID, 0)
		if err != nil {
			t.Fatalf("DeriveZenonPQKey(0x%02x): %v", algID, err)
		}
		if pqKey.Key == classic.Key {
			t.Fatalf("PQ key 0x%02x collided with classical SLIP-0010 key", algID)
		}
		// Match explicit string path m/44'/73404'/1'/<alg>'/0'.
		var path string
		switch algID {
		case AlgMLDSA44:
			path = "m/44'/73404'/1'/1'/0'"
		case AlgFNDSA512:
			path = "m/44'/73404'/1'/2'/0'"
		case AlgSLHDSA128s:
			path = "m/44'/73404'/1'/3'/0'"
		}
		byPath, err := DeriveSLIP0010PQPath(bip39Seed, path)
		if err != nil {
			t.Fatalf("DeriveSLIP0010PQPath(%s): %v", path, err)
		}
		if pqKey != byPath {
			t.Fatalf("DeriveZenonPQKey != DeriveSLIP0010PQPath for 0x%02x", algID)
		}

		kp, err := DerivePQKeyPairFromSLIP0010(bip39Seed, algID, 0)
		if err != nil {
			t.Fatalf("DerivePQKeyPairFromSLIP0010(0x%02x): %v", algID, err)
		}
		msg := sha3.Sum256([]byte("slip0010-pq-test"))
		sig, err := kp.SignBoundDeterministic(DomainAuthPopV3, msg[:])
		if err != nil {
			t.Fatal(err)
		}
		if !VerifyPQBound(DomainAuthPopV3, kp.PublicKeyWire(), msg[:], sig) {
			t.Fatalf("VerifyPQBound failed for SLIP-0010 derived 0x%02x keypair", algID)
		}
		kp.Zeroize()
	}

	if _, err := DeriveZenonPQKey(bip39Seed, AlgEd25519, 0); err == nil {
		t.Fatal("expected DeriveZenonPQKey to reject AlgEd25519")
	}
	if _, err := DeriveSLIP0010PQPath(bip39Seed, "m/44'/73404'/1'/1/0'"); err == nil {
		t.Fatal("expected DeriveSLIP0010PQPath to reject non-hardened segment")
	}
}

func FuzzParsePQPublicKeyAndVerifyBound(f *testing.F) {
	var seed [32]byte
	kp, _ := NewMLDSA44PQKeyPair(seed[:])
	msg := sha3.Sum256([]byte("fuzz-seed"))
	sig, _ := kp.SignBoundDeterministic(DomainAccountBlockV2, msg[:])
	f.Add(DomainAccountBlockV2, kp.PublicKeyWire(), msg[:], sig)
	f.Add("", []byte{}, []byte{}, []byte{})
	f.Add("zenon\x00bad", []byte{0x81, 1, 2}, make([]byte, 32), []byte{0x81})

	f.Fuzz(func(t *testing.T, ctx string, pubWire, msgBytes, sigWire []byte) {
		_ = VerifyPQBound(ctx, pubWire, msgBytes, sigWire)
	})
}
