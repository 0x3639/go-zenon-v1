package fuzz_test

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"crypto/mlkem"
	"crypto/sha3"
	"encoding/json"
	"net"
	"os"
	"path/filepath"
	"testing"
	"time"

	lp2pcrypto "github.com/libp2p/go-libp2p/core/crypto"
	"github.com/libp2p/go-libp2p/core/peer"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/crypto/zkverify"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/p2p/libp2p/tlspq"
	pillarprod "github.com/0x3639/go-zenon-v1/internal/pillar"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/rpc"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/storage/smt"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/auth_registry"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/plasma"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/spork"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/token"
	"github.com/0x3639/go-zenon-v1/internal/vm/supervisor"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
	"github.com/0x3639/go-zenon-v1/internal/wallet"
	"github.com/0x3639/go-zenon-v1/internal/wallet/pokos"
)

func seedAccountBlockV2() *nom.AccountBlock {
	var seed [32]byte
	seed[0] = 0x51
	kp, err := crypto.NewMLDSA44PQKeyPair(seed[:])
	if err != nil {
		panic(err)
	}
	addr, err := types.DerivePQAddressFromWire(kp.PublicKeyWire())
	if err != nil {
		panic(err)
	}
	b := &nom.AccountBlock{
		Version:              2,
		ChainIdentifier:      1,
		BlockType:            nom.BlockTypeUserSend,
		Height:               1,
		MomentumAcknowledged: types.HashHeight{Hash: types.Hash{0x02}, Height: 2},
		Address:              addr,
		ToAddress:            types.PlasmaContract,
		TokenStandard:        types.ZnnTokenStandard,
		Amount:               common.FromUint64(100_000_000),
		FusedPlasma:          100_000,
		BasePlasma:           84_946,
		TotalPlasma:          100_000,
		Data:                 []byte{0x5a, 0xc9, 0x42, 0xe8},
		PublicKey:            kp.PublicKeyWire(),
	}
	b.Hash = b.ComputeHash()
	sig, err := kp.SignBound(crypto.DomainAccountBlockV2, b.Hash[:])
	if err != nil {
		panic(err)
	}
	b.Signature = sig
	return b
}

func seedMomentumV3() *nom.Momentum {
	var seed [32]byte
	seed[0] = 0x62
	kp, err := crypto.NewMLDSA44PQKeyPair(seed[:])
	if err != nil {
		panic(err)
	}
	ab2 := seedAccountBlockV2()
	m := &nom.Momentum{
		Version:         3,
		ChainIdentifier: 1,
		PreviousHash:    types.Hash{0xcc},
		Height:          3,
		TimestampUnix:   1_700_000_020,
		Content:         nom.NewMomentumContent([]*nom.AccountBlock{ab2}),
		ChangesHash:     types.Hash{0xdd},
		StateRoot:       types.Hash{0xee},
		PublicKey:       kp.PublicKeyWire(),
		NextFusionPrice: 1_000,
		NextWorkPrice:   1_000,
	}
	m.Hash = m.ComputeHash()
	sig, err := kp.SignBound(crypto.DomainMomentumV3, m.Hash[:])
	if err != nil {
		panic(err)
	}
	m.Signature = sig
	return m
}

func nonZeroFlipMask(b []byte) (int, byte) {
	if len(b) == 0 {
		return 0, 1
	}
	var sum int
	var mask byte
	for i, v := range b {
		sum = (sum*31 + int(v) + i) & 0x7fffffff
		mask ^= v
	}
	if mask == 0 {
		mask = 0x01
	}
	return sum, mask
}

// -----------------------------------------------------------------------------
// 13. AccountBlock v2, Momentum v3 & [0x11] Witness Sidecar RLP/Proto/JSON Fuzz
// -----------------------------------------------------------------------------

func FuzzPQAccountBlockV2MomentumV3RLPAndProto(f *testing.F) {
	ab2 := seedAccountBlockV2()
	m3 := seedMomentumV3()

	if rlpAB, err := ab2.EncodeRLP(); err == nil {
		f.Add(rlpAB)
	}
	if pbAB, err := ab2.SerializeProto(); err == nil {
		f.Add(pbAB)
	}
	if scAB, err := nom.EncodeWitnessSidecar(ab2); err == nil {
		f.Add(scAB)
	}
	if rlpM3, err := m3.EncodeRLP(); err == nil {
		f.Add(rlpM3)
	}
	if pbM3, err := m3.SerializeProto(); err == nil {
		f.Add(pbM3)
	}
	if jAB, err := json.Marshal(ab2); err == nil {
		f.Add(jAB)
	}
	f.Add([]byte{})
	f.Add([]byte{0x01, 0xff, 0xff, 0xff, 0xff})

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) > 256*1024 {
			data = data[:256*1024]
		}
		if blk, err := nom.DecodeAccountBlockRLP(data); err == nil && blk != nil {
			_ = nom.ValidateAccountBlockWitnessCaps(blk)
			_, _ = pow.WitnessPlasma(blk)
			reRLP, rErr := blk.EncodeRLP()
			if rErr != nil {
				t.Fatalf("re-encode decoded AccountBlock RLP failed: %v", rErr)
			}
			blk2, dErr := nom.DecodeAccountBlockRLP(reRLP)
			if dErr != nil || blk2 == nil || blk2.ComputeHash() != blk.ComputeHash() {
				t.Fatalf("AccountBlock RLP round-trip hash mismatch: err=%v", dErr)
			}
		}
		if blk, err := nom.DeserializeAccountBlockProto(data); err == nil && blk != nil {
			_ = nom.ValidateAccountBlockWitnessCaps(blk)
			rePB, sErr := blk.SerializeProto()
			if sErr != nil {
				t.Fatalf("re-serialize decoded AccountBlock Proto failed: %v", sErr)
			}
			blk2, dErr := nom.DeserializeAccountBlockProto(rePB)
			if dErr != nil || blk2 == nil || blk2.ComputeHash() != blk.ComputeHash() {
				t.Fatalf("AccountBlock Proto round-trip hash mismatch: err=%v", dErr)
			}
		}
		if mom, err := nom.DecodeMomentumRLP(data); err == nil && mom != nil {
			reRLP, rErr := mom.EncodeRLP()
			if rErr != nil {
				t.Fatalf("re-encode decoded Momentum RLP failed: %v", rErr)
			}
			mom2, dErr := nom.DecodeMomentumRLP(reRLP)
			if dErr != nil || mom2 == nil || mom2.ComputeHash() != mom.ComputeHash() {
				t.Fatalf("Momentum RLP round-trip hash mismatch: err=%v", dErr)
			}
		}
		if mom, err := nom.DeserializeMomentumProto(data); err == nil && mom != nil {
			rePB, sErr := mom.SerializeProto()
			if sErr != nil {
				t.Fatalf("re-serialize decoded Momentum Proto failed: %v", sErr)
			}
			mom2, dErr := nom.DeserializeMomentumProto(rePB)
			if dErr != nil || mom2 == nil || mom2.ComputeHash() != mom.ComputeHash() {
				t.Fatalf("Momentum Proto round-trip hash mismatch: err=%v", dErr)
			}
		}
		if sc, err := nom.DecodeWitnessSidecar(data); err == nil {
			tmp := &nom.AccountBlock{
				Version:       2,
				PublicKey:     sc.PublicKey,
				Signature:     sc.Signature,
				ProofWitness:  sc.ProofWitness,
				EquiXSolution: sc.EquiXSolution,
			}
			if reSC, eErr := nom.EncodeWitnessSidecar(tmp); eErr == nil {
				sc2, dErr := nom.DecodeWitnessSidecar(reSC)
				if dErr != nil ||
					!bytes.Equal(sc2.PublicKey, sc.PublicKey) ||
					!bytes.Equal(sc2.Signature, sc.Signature) ||
					!bytes.Equal(sc2.ProofWitness, sc.ProofWitness) ||
					!bytes.Equal(sc2.EquiXSolution, sc.EquiXSolution) {
					t.Fatalf("WitnessSidecar round-trip mismatch: err=%v", dErr)
				}
			}
		}
		_, _ = rpc.ParseIncomingAccountBlockJSON(json.RawMessage(data))

		// Fail-closed caps invariant: over-ceiling ProofWitness MUST be rejected!
		badCap := ab2.Copy()
		badCap.ProofWitness = make([]byte, crypto.MaxSingleProofWitnessBytes+1)
		if nom.ValidateAccountBlockWitnessCaps(badCap) == nil {
			t.Fatal("ValidateAccountBlockWitnessCaps accepted ProofWitness > MaxSingleProofWitnessBytes")
		}
	})
}

// -----------------------------------------------------------------------------
// 14. Equi-X / HashX Client-Puzzle PoW Verifier Fuzz (Fail-Open Guarded)
// -----------------------------------------------------------------------------

func FuzzEquiXVerify(f *testing.F) {
	validAddr := types.Address{types.PQUserAddrByte, 0x11, 0x22}
	validPrev := types.Hash{0xaa, 0xbb}
	validDiff := uint64(3) << 16
	validNonce, validSolSlice, err := pow.MineEquiXPoW(context.Background(), 1, validAddr, validPrev, validDiff)
	if err != nil {
		f.Fatalf("MineEquiXPoW seed: %v", err)
	}
	validChal := pow.DeriveEquiXChallenge(1, validAddr, validPrev, validNonce)
	var validSol [crypto.EquiXSolutionSize]byte
	copy(validSol[:], validSolSlice)

	f.Add(validChal[:], validSolSlice, validDiff)
	f.Add(make([]byte, 32), make([]byte, 16), uint64(0))
	f.Add([]byte("short"), []byte{0xff}, uint64(100))

	f.Fuzz(func(t *testing.T, challenge, solBytes []byte, difficulty uint64) {
		if len(challenge) > 256 {
			challenge = challenge[:256]
		}
		// 1. Positive + fail-open check against valid mined Equi-X puzzle:
		//    valid seed MUST pass, and domain/index-order mutations MUST fail closed!
		if pow.EquiXVerify(validChal[:], validSol) != pow.EquiXOK || !pow.CheckEquiXEffort(validChal, validSol, validDiff) {
			t.Fatal("valid mined Equi-X solution failed verification")
		}
		idxSeed, flipMask := nonZeroFlipMask(append(append([]byte(nil), challenge...), solBytes...))
		tamperedChal := validChal
		tamperedChal[idxSeed%len(tamperedChal)] ^= flipMask
		// Non-canonical index swap (breaking strict tree index ordering) MUST ALWAYS fail EquiXVerify!
		nonCanonSol := validSol
		nonCanonSol[0], nonCanonSol[2] = nonCanonSol[2], nonCanonSol[0]
		if bytes.Equal(nonCanonSol[:2], nonCanonSol[2:4]) {
			nonCanonSol[0] ^= 0xff
		}
		if pow.EquiXVerify(validChal[:], nonCanonSol) == pow.EquiXOK {
			t.Fatal("EquiXVerify failed open on non-canonical / disordered solution indices")
		}
		// Wrong-length EquiXSolution MUST ALWAYS fail CheckAccountBlockPoW when Difficulty > 0!
		shortBlk := &nom.AccountBlock{
			Version:         2,
			ChainIdentifier: 1,
			Address:         validAddr,
			PreviousHash:    validPrev,
			Nonce:           validNonce,
			Difficulty:      validDiff,
			EquiXSolution:   validSolSlice[:15],
		}
		if pow.CheckAccountBlockPoW(shortBlk, false) {
			t.Fatal("CheckAccountBlockPoW failed open on 15-byte EquiXSolution")
		}
		// MaxUint64 effort threshold MUST fail CheckEquiXEffort unless Stage-2 hash == 0!
		if pow.CheckEquiXEffort(tamperedChal, nonCanonSol, ^uint64(0)) {
			t.Fatal("CheckEquiXEffort failed open on tampered non-canonical input at MaxUint64 difficulty")
		}

		// 2. Arbitrary fuzzed inputs: cross-check consistency between EquiXVerify & CheckAccountBlockPoW!
		var sol [crypto.EquiXSolutionSize]byte
		copy(sol[:], solBytes)
		stage1OK := pow.EquiXVerify(challenge, sol) == pow.EquiXOK
		if len(challenge) != 32 && stage1OK {
			t.Fatalf("EquiXVerify accepted non-32-byte challenge (len=%d)", len(challenge))
		}
		var c32 [32]byte
		copy(c32[:], challenge)
		_ = pow.CheckEquiXEffort(c32, sol, difficulty)

		blk := &nom.AccountBlock{
			Version:         2,
			ChainIdentifier: 1,
			Address:         validAddr,
			PreviousHash:    validPrev,
			Difficulty:      difficulty,
			EquiXSolution:   solBytes,
		}
		blkOK := pow.CheckAccountBlockPoW(blk, false)
		if difficulty > 0 && len(solBytes) != crypto.EquiXSolutionSize && blkOK {
			t.Fatalf("CheckAccountBlockPoW accepted wrong EquiXSolution length %d at difficulty %d", len(solBytes), difficulty)
		}
		if difficulty == 0 && len(solBytes) != 0 && blkOK {
			t.Fatalf("CheckAccountBlockPoW accepted non-empty EquiXSolution at difficulty 0")
		}
	})
}

// -----------------------------------------------------------------------------
// 15. Post-Quantum Signature Wire Parsers & BoundSigningDigest Fuzz (Fail-Open Guarded)
// -----------------------------------------------------------------------------

func FuzzPQSignatureSuitesAndBoundDigest(f *testing.F) {
	var s32 [32]byte
	s32[0] = 0x19
	var s48 [48]byte
	s48[0] = 0x29

	type validSuiteFixture struct {
		kp     *crypto.PQKeyPair
		pubKey *crypto.ParsedPQPublicKey
		sig    []byte
	}
	msg := bytes.Repeat([]byte{0x42}, 32)
	var fixtures []validSuiteFixture
	rawKPs := []*crypto.PQKeyPair{}
	if kp, err := crypto.NewEd25519PQKeyPair(s32[:]); err == nil {
		rawKPs = append(rawKPs, kp)
	}
	if kp, err := crypto.NewMLDSA44PQKeyPair(s32[:]); err == nil {
		rawKPs = append(rawKPs, kp)
	}
	if kp, err := crypto.NewFNDSA512PQKeyPair(crypto.DeriveFNDSA512KeygenSeed(s32)); err == nil {
		rawKPs = append(rawKPs, kp)
	}
	if kp, err := crypto.NewSLHDSA128sPQKeyPair(s48[:]); err == nil {
		rawKPs = append(rawKPs, kp)
	}
	if kp, err := crypto.NewHybridEdMLDSA44KeyPair(s32[:], s32[:]); err == nil {
		rawKPs = append(rawKPs, kp)
	}
	for _, kp := range rawKPs {
		sig, err := kp.SignBoundDeterministic(crypto.DomainAccountBlockV2, msg)
		if err != nil {
			f.Fatalf("SignBoundDeterministic(0x%02x): %v", kp.AlgID(), err)
		}
		parsed, err := crypto.ParsePQPublicKey(kp.PublicKeyWire())
		if err != nil {
			f.Fatalf("ParsePQPublicKey(0x%02x): %v", kp.AlgID(), err)
		}
		fixtures = append(fixtures, validSuiteFixture{kp: kp, pubKey: parsed, sig: sig})
		f.Add(crypto.DomainAccountBlockV2, kp.PublicKeyWire(), msg, sig)
	}
	f.Add("", []byte{}, []byte{}, []byte{})
	f.Add("bad\x00domain", []byte{0x81, 0x01}, msg, []byte{0x81, 0x02})

	f.Fuzz(func(t *testing.T, domain string, pubWire, msgBytes, sigWire []byte) {
		if len(pubWire) > 16*1024 {
			pubWire = pubWire[:16*1024]
		}
		if len(sigWire) > 16*1024 {
			sigWire = sigWire[:16*1024]
		}

		// 1. Positive + fail-open tamper checks on valid suite fixtures:
		idx, mask := nonZeroFlipMask(append(append([]byte(domain), pubWire...), sigWire...))
		fx := fixtures[idx%len(fixtures)]
		if !fx.pubKey.VerifyBound(crypto.DomainAccountBlockV2, msg, fx.sig) {
			t.Fatalf("valid suite 0x%02x fixture failed VerifyBound", fx.kp.AlgID())
		}
		badSig := append([]byte(nil), fx.sig...)
		badSig[1+(idx%(len(badSig)-1))] ^= mask
		if fx.pubKey.VerifyBound(crypto.DomainAccountBlockV2, msg, badSig) {
			t.Fatalf("VerifyBound(0x%02x) failed open on bit-flipped signature", fx.kp.AlgID())
		}
		badMsg := append([]byte(nil), msg...)
		badMsg[idx%len(badMsg)] ^= mask
		if fx.pubKey.VerifyBound(crypto.DomainAccountBlockV2, badMsg, fx.sig) {
			t.Fatalf("VerifyBound(0x%02x) failed open on bit-flipped message", fx.kp.AlgID())
		}
		if fx.pubKey.VerifyBound(crypto.DomainMomentumV3, msg, fx.sig) {
			t.Fatalf("VerifyBound(0x%02x) failed open on cross-domain replay", fx.kp.AlgID())
		}

		// 2. Arbitrary fuzzed inputs + consistency checks:
		_, pkValidErr := crypto.ValidatePublicKeyWire(pubWire)
		_, sigValidErr := crypto.ValidateSignatureWire(sigWire)
		_, _ = crypto.BoundSigningDigest(domain, pubWire, msgBytes)
		_, _ = types.DerivePQAddressFromWire(pubWire)
		if parsed, err := crypto.ParsePQPublicKey(pubWire); err == nil && parsed != nil {
			if pkValidErr != nil {
				t.Fatalf("ParsePQPublicKey succeeded when ValidatePublicKeyWire failed: %v", pkValidErr)
			}
			ok := parsed.VerifyBound(domain, msgBytes, sigWire)
			if ok && (sigValidErr != nil || len(msgBytes) != 32 || len(domain) == 0 || len(sigWire) == 0 || sigWire[0] != pubWire[0]) {
				t.Fatalf("VerifyBound accepted malformed inputs (domain=%q msgLen=%d sigErr=%v)", domain, len(msgBytes), sigValidErr)
			}
		}
	})
}

// -----------------------------------------------------------------------------
// 16. KoalaBear^8 WHIR-SHA3-v1 STARK Verifier Fuzz (Real 32-Bit Golden Seed + Fail-Open Guarded)
// -----------------------------------------------------------------------------

func FuzzWHIRStarkV1Verifier(f *testing.F) {
	vkeyCommit := zkverify.VKeyCommitmentRPoKoSV1()

	var seed [32]byte
	for i := 0; i < 32; i++ {
		seed[i] = byte(i + 1)
	}
	edPub := ed25519.NewKeyFromSeed(seed[:]).Public().(ed25519.PublicKey)
	targetAddr := types.PubKeyToAddress(edPub)
	var pubKeyA [32]byte
	copy(pubKeyA[:], edPub)

	goldenPI := zkverify.PoKoSPublicInputs{
		GenesisHash:     sha3.Sum256([]byte("zenon-genesis-test")),
		ChainIdentifier: 1,
		TargetAddress:   targetAddr,
		HasExposedPK:    1,
		ExpectedPubKeyA: pubKeyA,
		PopDigest:       sha3.Sum256([]byte("zenon-auth-pop:v3-test")),
	}
	goldenRawPI, err := zkverify.EncodePoKoSPublicInputs(goldenPI)
	if err != nil {
		f.Fatalf("EncodePoKoSPublicInputs: %v", err)
	}
	goldenPIDigest, err := zkverify.ComputePoKoSPublicInputsDigest(goldenPI)
	if err != nil {
		f.Fatalf("ComputePoKoSPublicInputsDigest: %v", err)
	}
	goldenProof, err := os.ReadFile(filepath.Join("..", "..", "internal", "crypto", "zkverify", "testdata", "r_pokos_v1_golden_32bit.bin"))
	if err != nil || len(goldenProof) == 0 {
		f.Fatalf("load golden 32-bit WHIR STARK proof: %v", err)
	}
	var checkArena [zkverify.VerifierArenaBytes]byte
	if !zkverify.VerifyWHIRStarkV1(&checkArena, vkeyCommit, goldenPIDigest, goldenProof) {
		f.Fatal("golden 32-bit WHIR STARK proof failed initial sanity verification")
	}
	// Run deterministic fail-open checks on the 122 KiB golden proof once at setup
	// so fail-open VerifyWHIRStarkV1 mutants die immediately without throttling per-exec
	// fuzz throughput (R2-L10).
	badSetupDigest := goldenPIDigest
	badSetupDigest[0] ^= 0x01
	if zkverify.VerifyWHIRStarkV1(&checkArena, vkeyCommit, badSetupDigest, goldenProof) {
		f.Fatal("VerifyWHIRStarkV1 failed open on mutated publicInputsDigest")
	}
	badSetupVK := vkeyCommit
	badSetupVK[0] ^= 0x01
	if zkverify.VerifyWHIRStarkV1(&checkArena, badSetupVK, goldenPIDigest, goldenProof) {
		f.Fatal("VerifyWHIRStarkV1 failed open on mutated vkeyCommitment")
	}
	for _, off := range []int{0, 1, 64, len(goldenProof) / 2, len(goldenProof) - 1} {
		corrupt := append([]byte(nil), goldenProof...)
		corrupt[off] ^= 0x01
		if zkverify.VerifyWHIRStarkV1(&checkArena, vkeyCommit, goldenPIDigest, corrupt) {
			f.Fatalf("VerifyWHIRStarkV1 failed open on golden proof byte corruption at %d", off)
		}
	}

	// Seed the real 122 KiB 32-bit-ground WHIR-SHA3-v1 proof so coverage-guided fuzzing
	// reaches deep Merkle, OOD, folding, and grinding checks at full speed!
	f.Add(goldenPIDigest[:], goldenRawPI[:], goldenProof)
	f.Add(append(append([]byte(nil), goldenPIDigest[:]...), 0xaa, 0xbb, 0xcc, 0xdd), goldenRawPI[:], goldenProof)
	f.Add(make([]byte, 32), []byte{}, []byte{})
	f.Add([]byte{1}, bytes.Repeat([]byte{0xff}, 125), bytes.Repeat([]byte{0x10}, 512))

	f.Fuzz(func(t *testing.T, digestBytes, rawPIBytes, proofWire []byte) {
		if len(proofWire) > crypto.MaxSingleProofWitnessBytes+64 {
			proofWire = proofWire[:crypto.MaxSingleProofWitnessBytes+64]
		}
		var arena [zkverify.VerifierArenaBytes]byte

		// Public-inputs codec round-trip + arbitrary fuzzed proof verification:
		if decPI, ok := zkverify.DecodePoKoSPublicInputs(rawPIBytes); ok {
			reRaw, eErr := zkverify.EncodePoKoSPublicInputs(decPI)
			if eErr != nil || !bytes.Equal(reRaw[:], rawPIBytes) {
				t.Fatalf("PoKoSPublicInputs canonical round-trip mismatch: err=%v", eErr)
			}
			_, _ = zkverify.ComputePoKoSPublicInputsDigest(decPI)
		}
		var pid [32]byte
		copy(pid[:], digestBytes)
		ok := zkverify.VerifyWHIRStarkV1(&arena, vkeyCommit, pid, proofWire)
		if ok && (pid != goldenPIDigest || !bytes.Equal(proofWire, goldenProof)) {
			t.Fatalf("VerifyWHIRStarkV1 accepted non-golden proof/digest (len=%d)", len(proofWire))
		}
	})
}

// -----------------------------------------------------------------------------
// 17. smt-v1 Compact Proof Codec & Inclusion / Non-Inclusion Verifier Fuzz (Fail-Open Guarded)
// -----------------------------------------------------------------------------

func FuzzSMTV1ProofCodecAndVerify(f *testing.F) {
	mem := storage.NewMemEngine()
	tree, err := smt.OpenTree(mem, smt.TreeOptions{})
	if err != nil {
		f.Fatalf("OpenTree: %v", err)
	}
	k1 := []byte{0x04, 0x01, 0x02, 0x03}
	v1 := []byte("committed-znn-balance-1")
	k2 := []byte{0x08, 0x10, 0x20, 0x30}
	v2 := []byte("committed-znn-balance-2")
	absentKey := []byte{0x09, 0xde, 0xad, 0xbe, 0xef}
	excludedKey := []byte{0x01, 0xaa}

	if _, err := tree.BuildFromLogicalReader(storage.NewMemEngine(), 2); err != nil {
		f.Fatalf("BuildFromLogicalReader: %v", err)
	}
	treeRoot, err := tree.ApplyMutations(3, []smt.Mutation{
		{Key: k1, Value: v1},
		{Key: k2, Value: v2},
	})
	if err != nil {
		f.Fatalf("ApplyMutations: %v", err)
	}
	incProof, _, incOK, _, err := tree.Prove(k1)
	if err != nil || !incOK {
		f.Fatalf("tree.Prove(k1): ok=%v err=%v", incOK, err)
	}
	incProofBytes, err := smt.EncodeSMTProof(incProof)
	if err != nil {
		f.Fatalf("EncodeSMTProof(inc): %v", err)
	}
	nonIncProof, _, nonIncOK, _, err := tree.Prove(absentKey)
	if err != nil || nonIncOK {
		f.Fatalf("tree.Prove(absentKey): ok=%v err=%v", nonIncOK, err)
	}
	nonIncProofBytes, err := smt.EncodeSMTProof(nonIncProof)
	if err != nil {
		f.Fatalf("EncodeSMTProof(nonInc): %v", err)
	}

	f.Add(treeRoot[:], k1, v1, incProofBytes)
	f.Add(treeRoot[:], absentKey, []byte{}, nonIncProofBytes)
	f.Add(bytes.Repeat([]byte{0x11}, 32), excludedKey, []byte{}, bytes.Repeat([]byte{0xff}, 64))
	f.Add([]byte{}, []byte{}, []byte{}, []byte{})

	f.Fuzz(func(t *testing.T, rootBytes, key, value, rawProof []byte) {
		if len(rawProof) > smt.MaxSMTProofBytes+128 {
			rawProof = rawProof[:smt.MaxSMTProofBytes+128]
		}
		if len(key) > 1024 {
			key = key[:1024]
		}
		if len(value) > 4096 {
			value = value[:4096]
		}

		// 1. Positive + fail-open tamper checks on real 2-leaf smt-v1 proofs:
		if !smt.VerifySMTInclusionBytes(treeRoot, k1, v1, incProofBytes) {
			t.Fatal("valid smt-v1 inclusion proof failed verification")
		}
		if !smt.VerifySMTNonInclusionBytes(treeRoot, absentKey, nonIncProofBytes) {
			t.Fatal("valid smt-v1 non-inclusion proof failed verification")
		}
		idx, mask := nonZeroFlipMask(append(append([]byte(nil), rootBytes...), key...))
		badRoot := treeRoot
		badRoot[idx%32] ^= mask
		if smt.VerifySMTInclusionBytes(badRoot, k1, v1, incProofBytes) {
			t.Fatal("VerifySMTInclusionBytes failed open on mutated StateRoot")
		}
		badVal := append([]byte(nil), v1...)
		badVal[idx%len(badVal)] ^= mask
		if smt.VerifySMTInclusionBytes(treeRoot, k1, badVal, incProofBytes) {
			t.Fatal("VerifySMTInclusionBytes failed open on mutated value")
		}
		if smt.VerifySMTNonInclusionBytes(treeRoot, k1, incProofBytes) {
			t.Fatal("VerifySMTNonInclusionBytes failed open on included key/proof")
		}
		if smt.VerifySMTInclusionBytes(treeRoot, excludedKey, v1, incProofBytes) ||
			smt.VerifySMTNonInclusionBytes(treeRoot, excludedKey, nonIncProofBytes) ||
			smt.VerifySMTNonInclusion(smt.EmptyHash, excludedKey, smt.SMTProof{}) {
			t.Fatal("smt-v1 verifier failed open on excluded non-committed key [0x01]")
		}

		// 2. Arbitrary fuzzed inputs + canonical codec round-trip check:
		var root types.Hash
		copy(root[:], rootBytes)
		committed := smt.IsSMTV1CommittedKey(key)
		if p, err := smt.DecodeSMTProof(rawProof); err == nil {
			if vErr := p.Validate(); vErr != nil {
				t.Fatalf("DecodeSMTProof returned invalid SMTProof: %v", vErr)
			}
			reEnc, eErr := smt.EncodeSMTProof(p)
			if eErr != nil || !bytes.Equal(reEnc, rawProof) {
				t.Fatalf("SMTProof canonical round-trip mismatch: err=%v", eErr)
			}
			inc := smt.VerifySMTInclusion(root, key, value, p)
			nonInc := smt.VerifySMTNonInclusion(root, key, p)
			if !committed && (inc || nonInc) {
				t.Fatalf("smt-v1 verifier accepted non-committed key %x", key)
			}
			if inc && nonInc {
				t.Fatalf("smt-v1 verifier simultaneously accepted inclusion AND non-inclusion for key %x", key)
			}
		}
		_ = smt.VerifySMTInclusionBytes(root, key, value, rawProof)
		_ = smt.VerifySMTNonInclusionBytes(root, key, rawProof)
	})
}

// -----------------------------------------------------------------------------
// 18. AuthRegistryContract (#14) & PillarContract PQ Methods ValidateSend Fuzz (Fail-Open Guarded)
// -----------------------------------------------------------------------------

func FuzzAuthRegistryAndPillarPQValidateSend(f *testing.F) {
	params, err := common.AlphanetParams().With(func(c *common.ProtocolParamsConfig) {
		c.Phase1ASporksEnabled = true
	})
	if err != nil {
		f.Fatal(err)
	}
	reg := supervisor.NewFullRegistry(params)

	targets := []types.Address{
		types.AuthRegistryContract,
		types.PillarContract,
	}

	var s32 [32]byte
	s32[0] = 0x88
	edKP, _ := crypto.NewEd25519PQKeyPair(s32[:])
	mlKP, _ := crypto.NewMLDSA44PQKeyPair(s32[:])
	mlPubRaw := mlKP.PublicKeyWire()[1:]
	mlDummySig := make([]byte, crypto.WireMLDSA44SigSize)
	mlDummySig[0] = crypto.AlgMLDSA44

	var kemSeed [mlkem.SeedSize]byte
	kemSeed[0] = 0x55
	dk, err := mlkem.NewDecapsulationKey768(kemSeed[:])
	if err != nil {
		f.Fatal(err)
	}
	kemPub := dk.EncapsulationKey().Bytes()
	validSender := types.Address{0x00, 0x77}
	dagRoot := bytes.Repeat([]byte{0xaa}, 32)
	qcRoot := bytes.Repeat([]byte{0xbb}, 32)
	popDig := pillar.BuildConsensusKeysPopDigest(1, validSender, crypto.AlgMLDSA44, mlPubRaw, dagRoot, qcRoot, kemPub, mlPubRaw)
	validCKPopSig, err := mlKP.SignBoundDeterministic(pillar.DomainPillarConsensusKeysV1, popDig[:])
	if err != nil {
		f.Fatal(err)
	}
	validCKData := mustPack(pillar.ABI().PackMethod("SetConsensusKeys", uint8(crypto.AlgMLDSA44), mlPubRaw, dagRoot, qcRoot, kemPub, mlPubRaw, validCKPopSig))
	badZeroVerData := mustPack(pillar.ABI().PackMethod("SetMaxProtocolVersion", uint16(0)))
	badEdRotateData := mustPack(auth_registry.ABI().PackMethod("RotateKey", uint8(crypto.AlgEd25519), uint64(0), edKP.PublicKeyWire()[1:], make([]byte, 65)))

	seeds := []struct {
		tIdx uint8
		data []byte
	}{
		{0, mustPack(auth_registry.ABI().PackMethod("RotateKey", uint8(crypto.AlgMLDSA44), uint64(0), mlPubRaw, mlDummySig))},
		{0, mustPack(auth_registry.ABI().PackMethod("PrecommitKey", types.Address{types.PQUserAddrByte, 1}, uint8(crypto.AlgMLDSA44), mlPubRaw, mlDummySig))},
		{0, mustPack(auth_registry.ABI().PackMethod("RescueWithPoKoS", types.Address{0x00, 1}, uint8(crypto.AlgMLDSA44), mlPubRaw, mlDummySig))},
		{0, mustPack(auth_registry.ABI().PackMethod("UpgradeHybridToPureMLDSA44", uint64(1), mlDummySig))},
		{0, mustPack(auth_registry.ABI().PackMethod("RecordExposedEd25519Key", edKP.PublicKeyWire()[1:]))},
		{1, mustPack(pillar.ABI().PackMethod("SetMaxProtocolVersion", uint16(2)))},
		{1, validCKData},
		{1, mustPack(pillar.ABI().PackMethod("TransferStakeAddress", "PillarOne", types.Address{types.PQUserAddrByte, 2}))},
	}
	for _, s := range seeds {
		f.Add(s.tIdx, uint8(3), uint8(0), uint64(0), s.data)
	}
	f.Add(uint8(0), uint8(0), uint8(1), uint64(100), []byte{})

	pqMask := uint64(0x1f | common.SporkBitStateRoot | common.SporkBitPQAccounts)
	masks := []uint64{
		0x1f,
		0x1f | common.SporkBitStateRoot,
		pqMask,
		pqMask | common.SporkBitLegacyCryptoSunset,
	}

	f.Fuzz(func(t *testing.T, targetIdx, maskIdx, senderClass uint8, amount uint64, data []byte) {
		if len(data) > 32*1024 {
			data = data[:32*1024]
		}
		// 1. Positive + fail-open checks on SetConsensusKeys, SetMaxProtocolVersion(0), and RotateKey(Ed25519):
		ckMethod, _ := reg.GetMethod(pqMask, types.PillarContract, validCKData)
		validCKBlk := &nom.AccountBlock{
			Version: 2, ChainIdentifier: 1, BlockType: nom.BlockTypeUserSend,
			Address: validSender, ToAddress: types.PillarContract, TokenStandard: types.ZnnTokenStandard,
			Amount: common.ZeroUint256(), Data: append([]byte(nil), validCKData...), Height: 1,
		}
		if err := ckMethod.ValidateSendBlock(validCKBlk); err != nil {
			t.Fatalf("valid SetConsensusKeys failed ValidateSendBlock: %v", err)
		}
		wrongSenderBlk := validCKBlk.Copy()
		wrongSenderBlk.Address[19] ^= 0x01
		if ckMethod.ValidateSendBlock(wrongSenderBlk) == nil {
			t.Fatal("SetConsensusKeys ValidateSendBlock failed open on wrong PoP-bound sender")
		}
		verMethod, _ := reg.GetMethod(pqMask, types.PillarContract, badZeroVerData)
		if verMethod.ValidateSendBlock(&nom.AccountBlock{
			Version: 2, ChainIdentifier: 1, BlockType: nom.BlockTypeUserSend,
			Address: validSender, ToAddress: types.PillarContract, TokenStandard: types.ZnnTokenStandard,
			Data: append([]byte(nil), badZeroVerData...), Height: 1,
		}) == nil {
			t.Fatal("SetMaxProtocolVersion(0) failed open")
		}
		rotMethod, _ := reg.GetMethod(pqMask, types.AuthRegistryContract, badEdRotateData)
		if rotMethod.ValidateSendBlock(&nom.AccountBlock{
			Version: 2, ChainIdentifier: 1, BlockType: nom.BlockTypeUserSend,
			Address: validSender, ToAddress: types.AuthRegistryContract, TokenStandard: types.ZnnTokenStandard,
			Data: append([]byte(nil), badEdRotateData...), Height: 1,
		}) == nil {
			t.Fatal("AuthRegistry.RotateKey(AlgEd25519) failed open")
		}

		// 2. Arbitrary fuzzed inputs + non-zero Amount fail-closed invariant (all PQ AuthRegistry/Pillar methods require 0 ZNN!):
		target := targets[int(targetIdx)%len(targets)]
		mask := masks[int(maskIdx)%len(masks)]
		m, err := reg.GetMethod(mask, target, data)
		if err != nil || m == nil {
			return
		}
		var sender types.Address
		if senderClass%2 == 1 {
			sender[0] = types.PQUserAddrByte
		}
		sender[19] = 0x55
		blk := &nom.AccountBlock{
			Version:         2,
			ChainIdentifier: 1,
			BlockType:       nom.BlockTypeUserSend,
			Address:         sender,
			ToAddress:       target,
			TokenStandard:   types.ZnnTokenStandard,
			Amount:          common.FromUint64(amount),
			Data:            append([]byte(nil), data...),
			Height:          1,
		}
		vErr := m.ValidateSendBlock(blk)
		if vErr == nil && target == types.AuthRegistryContract && amount != 0 {
			t.Fatalf("AuthRegistry method %s failed open on non-zero Amount=%d", m.Name(), amount)
		}
	})
}

// -----------------------------------------------------------------------------
// 19. /znn/tls-pq/1.0.0 Identity Bijection & Inbound Handshake Fuzz (Fail-Open Guarded)
// -----------------------------------------------------------------------------

func FuzzTLSPQIdentityAndHandshake(f *testing.F) {
	var seed [32]byte
	seed[0] = 0xa9
	pqPriv, err := p2p.PQPrivateKeyFromSeed(seed[:])
	if err != nil {
		f.Fatal(err)
	}
	lpPriv, err := tlspq.PQPrivKeyToLibp2p(pqPriv)
	if err != nil {
		f.Fatal(err)
	}
	pubRaw := pqPriv.PublicKeyBytes()
	pubProto, _ := lp2pcrypto.MarshalPublicKey(lpPriv.GetPublic())
	nid := pqPriv.NodeID()

	tr, err := tlspq.NewTransport(tlspq.TransportConfig{
		PQKey:         pqPriv,
		HostPrivKey:   lpPriv,
		RequirePurePQ: true,
	})
	if err != nil {
		f.Fatal(err)
	}

	f.Add(pubRaw, pubProto, nid[:], []byte{0x16, 0x03, 0x01, 0x00, 0x05, 0x01, 0x00, 0x00, 0x01, 0x00})
	f.Add([]byte{}, []byte{}, []byte{}, []byte{})

	f.Fuzz(func(t *testing.T, rawPub, protoBytes, nidBytes, wireBytes []byte) {
		if len(rawPub) > 8192 {
			rawPub = rawPub[:8192]
		}
		if len(protoBytes) > 8192 {
			protoBytes = protoBytes[:8192]
		}
		if len(wireBytes) > 8192 {
			wireBytes = wireBytes[:8192]
		}

		// 1. Positive bijection + fail-open check on non-PQ NodeID tag (D-6):
		pidValid, pErr := tlspq.PeerIDFromPQNodeID(nid)
		if pErr != nil {
			t.Fatalf("PeerIDFromPQNodeID(valid): %v", pErr)
		}
		roundNID, nErr := tlspq.PQNodeIDFromPeerID(pidValid)
		if nErr != nil || roundNID != nid {
			t.Fatalf("PQNodeID <-> PeerID bijection broken: got %s err=%v", roundNID.Hex(), nErr)
		}
		var badTagNID p2p.NodeID
		copy(badTagNID[:32], nid[:32]) // zero tail != PQNodeIDTag
		if _, badErr := tlspq.PeerIDFromPQNodeID(badTagNID); badErr == nil {
			t.Fatal("PeerIDFromPQNodeID failed open on classical / untagged 64-byte NodeID")
		}

		// 2. Arbitrary fuzzed inputs:
		if pk, err := tlspq.UnmarshalMLDSA44PublicKey(rawPub); err == nil && pk != nil {
			if len(rawPub) != crypto.MLDSA44PubKeySize {
				t.Fatalf("UnmarshalMLDSA44PublicKey accepted wrong key length %d", len(rawPub))
			}
		}
		_, _ = tlspq.PeerIDFromMLDSAPubKey(rawPub)
		if pk, err := lp2pcrypto.UnmarshalPublicKey(protoBytes); err == nil && pk != nil {
			if pid, pErr := peer.IDFromPublicKey(pk); pErr == nil {
				_, _ = tlspq.PQNodeIDFromPeerID(pid)
			}
		}
		var id p2p.NodeID
		copy(id[:], nidBytes)
		if pid, err := tlspq.PeerIDFromPQNodeID(id); err == nil {
			gotID, rErr := tlspq.PQNodeIDFromPeerID(pid)
			if rErr != nil || gotID != id {
				t.Fatalf("PeerIDFromPQNodeID -> PQNodeIDFromPeerID round-trip mismatch: err=%v", rErr)
			}
		}

		// Feed arbitrary bytes into SecureInbound over an in-memory net.Pipe to ensure
		// fail-closed TLS 1.3 + length-prefixed auth frame rejection: raw fuzz bytes
		// without a real ML-KEM-768 + ML-DSA-44 TLS 1.3 peer MUST ALWAYS fail!
		c1, c2 := net.Pipe()
		done := make(chan struct{})
		go func() {
			defer close(done)
			_ = c1.SetWriteDeadline(time.Now().Add(40 * time.Millisecond))
			_, _ = c1.Write(wireBytes)
			_ = c1.Close()
		}()
		ctx, cancel := context.WithTimeout(context.Background(), 40*time.Millisecond)
		secConn, hsErr := tr.SecureInbound(ctx, c2, "")
		cancel()
		if hsErr == nil || secConn != nil {
			if secConn != nil {
				_ = secConn.Close()
			}
			t.Fatal("SecureInbound failed open on non-handshake fuzz bytes")
		}
		_ = c2.Close()
		<-done
	})
}

// -----------------------------------------------------------------------------
// 20. KeyFile v1 / v2 JSON, Header Validation & AES-256-GCM / Argon2id Decrypt Fuzz
// -----------------------------------------------------------------------------

func FuzzKeyFileV2DecodeAndDecrypt(f *testing.F) {
	const goldenPW = "zenon-pq-fuzz-pw!"
	ent := bytes.Repeat([]byte{0x42}, 16)
	pqSeed := bytes.Repeat([]byte{0x99}, wallet.PQSeedBytes)

	bipKS, err := wallet.NewKeyStoreFromEntropy(ent)
	if err != nil {
		f.Fatalf("NewKeyStoreFromEntropy: %v", err)
	}
	defer bipKS.Zeroize()

	pqKS, err := wallet.NewKeyStoreFromPQSeed(pqSeed, crypto.AlgMLDSA44)
	if err != nil {
		f.Fatalf("NewKeyStoreFromPQSeed: %v", err)
	}
	defer pqKS.Zeroize()

	kfV1, err := bipKS.EncryptAt(goldenPW, 1_700_000_000)
	if err != nil {
		f.Fatalf("EncryptAt v1: %v", err)
	}
	kfV2ML, err := bipKS.EncryptV2At(goldenPW, crypto.AlgMLDSA44, 1_700_000_001)
	if err != nil {
		f.Fatalf("EncryptV2At bip39 ML-DSA: %v", err)
	}
	kfV2Hyb, err := bipKS.EncryptV2At(goldenPW, crypto.AlgHybridEdMLDSA44, 1_700_000_002)
	if err != nil {
		f.Fatalf("EncryptV2At bip39 Hybrid: %v", err)
	}
	kfV2PQ256, err := pqKS.EncryptV2At(goldenPW, crypto.AlgMLDSA44, 1_700_000_003)
	if err != nil {
		f.Fatalf("EncryptV2At pq-seed-256: %v", err)
	}

	// Deterministic positive + fail-open tamper checks run once at setup so
	// broken AAD / MAC / downgrade checks fail immediately without throttling fuzz speed.
	for _, kf := range []*wallet.KeyFile{kfV1, kfV2ML, kfV2Hyb, kfV2PQ256} {
		dec, dErr := kf.Decrypt(goldenPW)
		if dErr != nil || dec == nil || dec.BaseAddress != kf.BaseAddress {
			f.Fatalf("golden KeyFile v%d failed Decrypt: err=%v", kf.Version, dErr)
		}
		dec.Zeroize()

		if bad, bErr := kf.Decrypt(goldenPW + "x"); bErr == nil {
			bad.Zeroize()
			f.Fatalf("KeyFile v%d decrypted with wrong password", kf.Version)
		}
		// Bit-flip CipherData -> must fail AES-GCM tag!
		tamperCT := *kf
		tamperCT.Crypto.CipherData = append([]byte(nil), kf.Crypto.CipherData...)
		tamperCT.Crypto.CipherData[0] ^= 0x01
		if bad, bErr := tamperCT.Decrypt(goldenPW); bErr == nil {
			bad.Zeroize()
			f.Fatalf("KeyFile v%d decrypted with bit-flipped CipherData", kf.Version)
		}
		// Bit-flip Nonce -> must fail AES-GCM!
		tamperNonce := *kf
		tamperNonce.Crypto.Nonce = append([]byte(nil), kf.Crypto.Nonce...)
		tamperNonce.Crypto.Nonce[0] ^= 0x80
		if bad, bErr := tamperNonce.Decrypt(goldenPW); bErr == nil {
			bad.Zeroize()
			f.Fatalf("KeyFile v%d decrypted with bit-flipped Nonce", kf.Version)
		}
		if kf.Version == wallet.KeyFileVersionV2 {
			// Tamper AAD-bound BaseAddress -> must fail AES-GCM!
			tamperAddr := *kf
			tamperAddr.BaseAddress[19] ^= 0x01
			if bad, bErr := tamperAddr.Decrypt(goldenPW); bErr == nil {
				bad.Zeroize()
				f.Fatal("KeyFile v2 decrypted with tampered BaseAddress (AAD mismatch)")
			}
			// Tamper AAD-bound DefaultAlgID -> must fail AES-GCM!
			altAlg := uint8(crypto.AlgFNDSA512)
			tamperAlg := *kf
			tamperAlg.DefaultAlgID = &altAlg
			if bad, bErr := tamperAlg.Decrypt(goldenPW); bErr == nil {
				bad.Zeroize()
				f.Fatal("KeyFile v2 decrypted with tampered DefaultAlgID (AAD mismatch)")
			}
			// Version downgrade 2 -> 1 must fail ValidateHeader or Decrypt!
			downgrade := *kf
			downgrade.Version = wallet.KeyFileVersion
			downgrade.DefaultAlgID = nil
			downgrade.SeedMode = ""
			if bad, bErr := downgrade.Decrypt(goldenPW); bErr == nil {
				bad.Zeroize()
				f.Fatal("KeyFile v2 succeeded after version 2->1 downgrade")
			}
		}
	}

	rawV1, _ := json.Marshal(kfV1)
	rawV2ML, _ := json.Marshal(kfV2ML)
	rawV2Hyb, _ := json.Marshal(kfV2Hyb)
	rawV2PQ, _ := json.Marshal(kfV2PQ256)
	goldenSet := [][]byte{rawV1, rawV2ML, rawV2Hyb, rawV2PQ}

	for _, r := range goldenSet {
		f.Add(r, goldenPW)
		f.Add(r, "wrong-password")
	}
	f.Add([]byte(`{}`), "")
	f.Add([]byte(`{"version":2,"defaultAlgId":255,"seedMode":"pq-seed-256"}`), "pw")
	f.Add([]byte(`{"version":2,"defaultAlgId":129,"seedMode":"pq-seed-256","crypto":{"cipherName":"aes-256-gcm","kdf":"argon2.IDKey","cipherData":"0x00112233445566778899aabbccddeeff","nonce":"0x00112233445566778899aabb","argon2Params":{"salt":"0x00112233445566778899aabbccddeeff"}}}`), "pw")
	f.Add([]byte(`"0xdeadbeef"`), "")
	f.Add([]byte(`"not-hex"`), "")

	f.Fuzz(func(t *testing.T, rawJSON []byte, password string) {
		if len(rawJSON) > 64*1024 {
			rawJSON = rawJSON[:64*1024]
		}
		if len(password) > 256 {
			password = password[:256]
		}

		// Exercise HexBytes JSON codec on arbitrary bytes.
		var hb wallet.HexBytes
		if err := json.Unmarshal(rawJSON, &hb); err == nil && hb != nil {
			if re, mErr := json.Marshal(hb); mErr == nil {
				var hb2 wallet.HexBytes
				if uErr := json.Unmarshal(re, &hb2); uErr != nil || !bytes.Equal(hb, hb2) {
					t.Fatalf("HexBytes JSON round-trip mismatch: err=%v", uErr)
				}
			}
		}

		var kf wallet.KeyFile
		if err := json.Unmarshal(rawJSON, &kf); err != nil {
			return
		}
		if err := kf.ValidateHeader(); err != nil {
			return
		}

		// Header invariants once ValidateHeader passes:
		if kf.Crypto.CipherName != wallet.KeyFileCipherName || kf.Crypto.KDF != wallet.KeyFileKDF {
			t.Fatalf("ValidateHeader accepted unsupported cipher/kdf: %s/%s", kf.Crypto.CipherName, kf.Crypto.KDF)
		}
		if len(kf.Crypto.Nonce) != wallet.GCMNonceLen || len(kf.Crypto.Argon2Params.Salt) != wallet.Argon2SaltLen || len(kf.Crypto.CipherData) < wallet.GCMTagLen {
			t.Fatalf("ValidateHeader accepted invalid crypto lengths: nonce=%d salt=%d ct=%d",
				len(kf.Crypto.Nonce), len(kf.Crypto.Argon2Params.Salt), len(kf.Crypto.CipherData))
		}
		switch kf.Version {
		case wallet.KeyFileVersion:
			if kf.DefaultAlgID != nil || kf.SeedMode != "" {
				t.Fatal("ValidateHeader accepted v1 KeyFile with v2 metadata")
			}
		case wallet.KeyFileVersionV2:
			if kf.DefaultAlgID == nil {
				t.Fatal("ValidateHeader accepted v2 KeyFile without DefaultAlgID")
			}
			if kf.SeedMode == wallet.SeedModePQ256 && !crypto.IsPurePQAlg(*kf.DefaultAlgID) {
				t.Fatalf("ValidateHeader accepted pq-seed-256 with non-pure-PQ alg 0x%02x", *kf.DefaultAlgID)
			}
		default:
			t.Fatalf("ValidateHeader accepted unsupported version %d", kf.Version)
		}

		// Re-marshal / re-unmarshal stability check.
		reJSON, err := json.Marshal(&kf)
		if err != nil {
			t.Fatalf("re-marshal valid KeyFile failed: %v", err)
		}
		var kf2 wallet.KeyFile
		if err := json.Unmarshal(reJSON, &kf2); err != nil || kf2.ValidateHeader() != nil {
			t.Fatalf("re-unmarshal valid KeyFile failed: err=%v", err)
		}

		// Full Argon2id + AES-256-GCM Decrypt path on valid headers:
		ks, err := kf.Decrypt(password)
		if err == nil {
			defer ks.Zeroize()
			if ks.BaseAddress != kf.BaseAddress {
				t.Fatalf("Decrypt returned mismatched BaseAddress %s != %s", ks.BaseAddress, kf.BaseAddress)
			}
			for _, g := range goldenSet {
				if bytes.Equal(rawJSON, g) && password != goldenPW {
					t.Fatalf("Decrypt accepted wrong password %q for golden KeyFile", password)
				}
			}
		}
	})
}

// -----------------------------------------------------------------------------
// 21. Stateful PQ AuthRegistry, D-0 Pillar Stake & MomentumPool Rollback/SMT Fuzz
// -----------------------------------------------------------------------------

func FuzzStatefulPQAuthRegistryAndReorg(f *testing.F) {
	params, err := common.AlphanetParams().With(func(c *common.ProtocolParamsConfig) {
		c.Phase1ASporksEnabled = true
	})
	if err != nil {
		f.Fatal(err)
	}
	genTs := uint64(params.Config().GenesisTimestampSec)

	makeKS := func(tag byte) *wallet.KeyStore {
		h := crypto.SHA3256([]byte("stateful-pq-fuzz-ks:"), []byte{tag})
		ks, kErr := wallet.NewKeyStoreFromEntropy(h[:16])
		if kErr != nil {
			f.Fatalf("NewKeyStoreFromEntropy(%d): %v", tag, kErr)
		}
		return ks
	}

	prodKS := makeKS(0x01)
	acctAKS := makeKS(0x02)
	acctBKS := makeKS(0x03)
	pqCKS := makeKS(0x04)
	hybDKS := makeKS(0x05)
	coldEKS := makeKS(0x06)

	prodKP, _ := prodKS.DeriveForIndexPath(0)
	acctAEd, _ := acctAKS.DeriveForIndexPath(0)
	acctAMLCore, _ := acctAKS.DerivePQForIndex(crypto.AlgMLDSA44, 0)
	acctAML, _ := wallet.NewPQKeyPairForAddress(acctAEd.Address, acctAMLCore.Key)
	acctAFNCore, _ := acctAKS.DerivePQForIndex(crypto.AlgFNDSA512, 0)
	acctAFN, _ := wallet.NewPQKeyPairForAddress(acctAEd.Address, acctAFNCore.Key)

	acctBEd, _ := acctBKS.DeriveForIndexPath(0)
	acctBMLCore, _ := acctBKS.DerivePQForIndex(crypto.AlgMLDSA44, 0)
	acctBML, _ := wallet.NewPQKeyPairForAddress(acctBEd.Address, acctBMLCore.Key)
	acctBFNCore, _ := acctBKS.DerivePQForIndex(crypto.AlgFNDSA512, 0)
	acctBFN, _ := wallet.NewPQKeyPairForAddress(acctBEd.Address, acctBFNCore.Key)

	pqC, _ := pqCKS.DerivePQForIndex(crypto.AlgMLDSA44, 0)
	hybD, _ := hybDKS.DeriveHybridForIndex(0)
	hybDPureCore, _ := hybD.Key.ExtractPureMLDSA44KeyPair()
	hybDPure, _ := wallet.NewPQKeyPairForAddress(hybD.Address, hybDPureCore)
	coldE, _ := coldEKS.DerivePQForIndex(crypto.AlgFNDSA512, 0)

	contractKey := func(contract types.Address, sub []byte) []byte {
		k := make([]byte, 1+types.AddressSize+1+len(sub))
		k[0] = chain.PrefixMomentumAccountStore
		copy(k[1:], contract[:])
		k[1+types.AddressSize] = chain.PrefixAccountContractStorage
		copy(k[1+types.AddressSize+1:], sub)
		return k
	}
	balKeyFor := func(addr types.Address) []byte {
		k := make([]byte, 1+types.AddressSize+1+types.ZTSSize)
		k[0] = chain.PrefixMomentumAccountStore
		copy(k[1:], addr[:])
		k[1+types.AddressSize] = chain.PrefixAccountBalance
		copy(k[1+types.AddressSize+1:], types.ZnnTokenStandard[:])
		return k
	}

	buildGenesisPatch := func() *storage.Patch {
		p := storage.NewPatch()
		znnRaw, _ := token.ABI().PackVariable("tokenInfo",
			types.TokenContract, "Zenon", "ZNN", "zenon.network",
			common.FromUint64(10_000_000_000), common.FromUint64(100_000_000_000),
			uint8(8), true, true, true,
		)
		qsrRaw, _ := token.ABI().PackVariable("tokenInfo",
			types.TokenContract, "Quasar", "QSR", "zenon.network",
			common.FromUint64(50_000_000_000), common.FromUint64(500_000_000_000),
			uint8(8), true, true, true,
		)
		zk := token.TokenInfoKey(types.ZnnTokenStandard)
		qk := token.TokenInfoKey(types.QsrTokenStandard)
		p.Put(contractKey(types.TokenContract, zk[:]), znnRaw)
		p.Put(contractKey(types.TokenContract, qk[:]), qsrRaw)

		for _, spID := range []types.SporkId{
			types.AcceleratorSpork,
			types.HtlcSpork,
			types.BridgeAndLiquiditySpork,
			types.EmbeddedRefundSpork,
			types.DynamicPlasmaSpork,
			types.EpochRewardTermsSpork,
			types.PtlcSpork,
			types.Libp2pSpork,
			types.StateRootSpork,
			types.PQAccountsSpork,
		} {
			spRaw, _ := spork.ABI().PackVariable("sporkInfo", types.Hash(spID), "spork", "spork", true, uint64(0))
			sk := spork.SporkInfoKey(spID)
			p.Put(contractKey(types.SporkContract, sk[:]), spRaw)
		}

		for _, addr := range []types.Address{acctAEd.Address, acctBEd.Address, pqC.Address, hybD.Address, coldE.Address} {
			b32 := common.FromUint64(5_000_000_000).ToBytes32()
			p.Put(balKeyFor(addr), b32[:])
			mirror := make([]byte, 1+types.AddressSize)
			mirror[0] = chain.PrefixMomentumZnnBalance
			copy(mirror[1:], addr[:])
			p.Put(mirror, b32[:])

			fusedRaw, _ := plasma.ABI().PackVariable("fusedAmount", common.FromUint64(5_000_000_000_000))
			fak := plasma.FusedAmountKey(addr)
			p.Put(contractKey(types.PlasmaContract, fak[:]), fusedRaw)
		}

		for _, pSpec := range []struct {
			name string
			addr types.Address
		}{
			{"Pillar1", acctAEd.Address},
			{"Pillar2", acctBEd.Address},
		} {
			piRaw, _ := pillar.ABI().PackVariable("pillarInfo",
				pSpec.name, pSpec.addr, pSpec.addr, pSpec.addr,
				common.FromUint64(15_000*100_000_000), int64(genTs), int64(0),
				uint8(0), uint8(100), uint8(1),
			)
			pik := pillar.PillarInfoKey(pSpec.name)
			p.Put(contractKey(types.PillarContract, pik[:]), piRaw)
			snRaw, _ := pillar.ABI().PackVariable("stakePillarName", pSpec.name)
			snk := pillar.StakePillarNameKey(pSpec.addr)
			p.Put(contractKey(types.PillarContract, snk[:]), snRaw)
			pnRaw, _ := pillar.ABI().PackVariable("producingPillarName", pSpec.name)
			pnk := pillar.ProducingPillarNameKey(pSpec.addr)
			p.Put(contractKey(types.PillarContract, pnk[:]), pnRaw)
		}
		return p
	}

	// Deterministic corpus covering precommit, rotate, hybrid upgrade, exposure, D-0 transfer + conflict, commit, and multi-height rollback!
	f.Add([]byte{0x00, 0x06, 0x06, 0x04, 0x14, 0x06, 0x06, 0x07, 0x01, 0x06, 0x06, 0x02, 0x06, 0x06, 0x17})
	f.Add([]byte{0x01, 0x06, 0x06, 0x11, 0x06, 0x06, 0x03, 0x05, 0x06, 0x06, 0x07, 0x06})
	f.Add([]byte{0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x06, 0x07})
	f.Add([]byte{})

	trackedAddrs := []types.Address{acctAEd.Address, acctBEd.Address, pqC.Address, hybD.Address, coldE.Address}
	balKeyA := balKeyFor(acctAEd.Address)

	f.Fuzz(func(t *testing.T, ops []byte) {
		if len(ops) > 16 {
			ops = ops[:16]
		}
		ctx := context.Background()

		nomStore, err := storage.NewVersionedStore(storage.NewMemEngine(), storage.DefaultVersionedOptions())
		if err != nil {
			t.Fatalf("NewVersionedStore: %v", err)
		}
		defer func() { _ = nomStore.Close() }()
		cc, err := cache.NewChainCache(storage.NewMemEngine())
		if err != nil {
			t.Fatalf("NewChainCache: %v", err)
		}
		defer func() { _ = cc.Close() }()

		ap := chain.NewAccountPool(nomStore)
		mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{
			NomStore:    nomStore,
			ChainCache:  cc,
			AccountPool: ap,
			Params:      params,
		})
		if err != nil {
			t.Fatalf("NewMomentumPool: %v", err)
		}
		defer func() { _ = mp.Close() }()

		genPatch := buildGenesisPatch()
		genMom := &nom.Momentum{
			Version:         1,
			ChainIdentifier: params.ChainIdentifier(),
			Height:          1,
			TimestampUnix:   genTs,
			ChangesHash:     genPatch.PatchHash(),
			PublicKey:       prodKP.PublicKeyV1(),
		}
		genMom.Hash = genMom.ComputeHash()
		sig1, _ := prodKP.SignV1(genMom.Hash[:])
		genMom.Signature = sig1
		if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
			Detailed: &nom.DetailedMomentum{Momentum: genMom},
			Changes:  genPatch,
		}); err != nil {
			t.Fatalf("commit genesis: %v", err)
		}

		view1 := nomStore.AcquireView()
		emptyPatch2 := storage.NewPatch()
		stagedSMT, sr2, err := mp.StateTree().StageFromLogicalReaderAndPatch(view1, emptyPatch2)
		view1.Release()
		if err != nil {
			t.Fatalf("StageFromLogicalReaderAndPatch: %v", err)
		}
		mom2 := &nom.Momentum{
			Version:         3,
			ChainIdentifier: params.ChainIdentifier(),
			PreviousHash:    genMom.Hash,
			Height:          2,
			TimestampUnix:   genTs + 10,
			ChangesHash:     types.ZeroHash,
			NextFusionPrice: pow.MinResourcePrice,
			NextWorkPrice:   pow.MinResourcePrice,
			StateRoot:       sr2,
			PublicKey:       prodKP.PublicKeyV1(),
		}
		mom2.Hash = mom2.ComputeHash()
		sig2, _ := prodKP.SignV1(mom2.Hash[:])
		mom2.Signature = sig2
		if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
			Detailed:  &nom.DetailedMomentum{Momentum: mom2},
			Changes:   emptyPatch2,
			StagedSMT: stagedSMT,
		}); err != nil {
			t.Fatalf("commit momentum 2: %v", err)
		}

		sup := supervisor.NewSupervisor(supervisor.SupervisorConfig{
			Params:     params,
			Registry:   supervisor.NewFullRegistry(params),
			ChainCache: cc,
		})
		mvm := supervisor.NewMomentumVM(sup)
		ar, err := pillarprod.NewAutoReceiver(pillarprod.AutoReceiverConfig{
			MomentumPool: mp,
			AccountPool:  ap,
			Supervisor:   sup,
		})
		if err != nil {
			t.Fatalf("NewAutoReceiver: %v", err)
		}
		cs := pillarprod.NewContentSelector(pillarprod.ContentSelectorConfig{
			MomentumPool: mp,
			AccountPool:  ap,
			MomentumVM:   mvm,
			Params:       params,
		})

		readPillarInfo := func(ms *chain.MomentumStore, name string) (pillar.PillarInfo, bool) {
			k := chain.NomPillarInfoKey(name)
			raw, closer, gErr := ms.KVReader().Get(k[:])
			if gErr != nil {
				return pillar.PillarInfo{}, false
			}
			var pi pillar.PillarInfo
			uErr := pillar.ABI().UnpackVariable(&pi, "pillarInfo", raw)
			if closer != nil {
				_ = closer.Close()
			}
			if uErr != nil {
				t.Fatalf("unpack %s: %v", name, uErr)
			}
			return pi, true
		}

		nextAccountState := func(addr types.Address) (uint64, types.Hash) {
			as, rel := ap.GetFrontierAccountStore(addr)
			defer rel()
			if front, fErr := as.Frontier(); fErr == nil && front != nil {
				return front.Height + 1, front.Hash
			}
			return 1, types.ZeroHash
		}

		type heightSnap struct {
			root   types.Hash
			nonces map[types.Address]uint64
		}
		snaps := map[uint64]heightSnap{}

		captureAndCheckInvariants := func(expectExact *heightSnap) {
			ms, rel := mp.GetFrontierMomentumStore()
			defer rel()
			fm, fErr := ms.Frontier()
			if fErr != nil || fm == nil {
				t.Fatalf("Frontier: %v", fErr)
			}
			// Invariant 1: smt-v1 root matches Momentum v3 StateRoot!
			if fm.Version >= 3 {
				treeRoot := mp.StateTree().Root()
				if treeRoot != fm.StateRoot {
					t.Fatalf("smt-v1 root drift at h=%d: tree=%s momentum=%s", fm.Height, treeRoot, fm.StateRoot)
				}
				proof, val, ok, _, pErr := mp.StateTree().Prove(balKeyA)
				if pErr != nil || !ok || !smt.VerifySMTInclusion(fm.StateRoot, balKeyA, val, proof) {
					t.Fatalf("smt-v1 proof invalid at h=%d: ok=%v err=%v", fm.Height, ok, pErr)
				}
				if expectExact != nil && treeRoot != expectExact.root {
					t.Fatalf("post-rollback smt-v1 root mismatch at h=%d: got=%s want=%s", fm.Height, treeRoot, expectExact.root)
				}
			}

			// Invariant 2: D-0 Pillar StakeAddress uniqueness!
			p1Info, ok1 := readPillarInfo(ms, "Pillar1")
			p2Info, ok2 := readPillarInfo(ms, "Pillar2")
			if ok1 && ok2 && p1Info.StakeAddress == p2Info.StakeAddress {
				t.Fatalf("D-0 invariant violated at h=%d: Pillar1 and Pillar2 share StakeAddress %s", fm.Height, p1Info.StakeAddress)
			}

			// Invariant 3: AuthRecord validity & exact rollback restoration of RotationNonce!
			nonces := make(map[types.Address]uint64, len(trackedAddrs))
			for _, addr := range trackedAddrs {
				rec, hasRec, rErr := ms.EffectiveAuthRecordAt(addr, fm.Height+1)
				if rErr != nil {
					t.Fatalf("EffectiveAuthRecordAt(%s, %d): %v", addr, fm.Height+1, rErr)
				}
				if hasRec {
					if rec.ActiveAlgId == crypto.AlgEd25519 || rec.ActivePubKeyHash == types.ZeroHash {
						t.Fatalf("invalid AuthRecord for %s at h=%d: %+v", addr, fm.Height, rec)
					}
					nonces[addr] = rec.RotationNonce
				}
				if expectExact != nil && nonces[addr] != expectExact.nonces[addr] {
					t.Fatalf("post-rollback RotationNonce mismatch for %s at h=%d: got=%d want=%d",
						addr, fm.Height, nonces[addr], expectExact.nonces[addr])
				}
			}
			snaps[fm.Height] = heightSnap{root: fm.StateRoot, nonces: nonces}
		}

		activeSignerFor := func(addr types.Address) (wallet.BlockSigner, uint64, types.Hash) {
			ms, rel := mp.GetFrontierMomentumStore()
			defer rel()
			fm, _ := ms.Frontier()
			rec, hasRec, _ := ms.EffectiveAuthRecordAt(addr, fm.Height+1)
			var nonce uint64
			var prevHash types.Hash
			if hasRec {
				nonce = rec.RotationNonce
				prevHash = rec.ActivePubKeyHash
			}
			switch addr {
			case acctAEd.Address:
				if hasRec && rec.ActiveAlgId == crypto.AlgMLDSA44 {
					return acctAML, nonce, prevHash
				}
				if hasRec && rec.ActiveAlgId == crypto.AlgFNDSA512 {
					return acctAFN, nonce, prevHash
				}
				return acctAEd, nonce, prevHash
			case acctBEd.Address:
				if hasRec && rec.ActiveAlgId == crypto.AlgMLDSA44 {
					return acctBML, nonce, prevHash
				}
				if hasRec && rec.ActiveAlgId == crypto.AlgFNDSA512 {
					return acctBFN, nonce, prevHash
				}
				return acctBEd, nonce, prevHash
			case pqC.Address:
				return pqC, nonce, prevHash
			case hybD.Address:
				if hasRec && rec.ActiveAlgId == crypto.AlgMLDSA44 {
					return hybDPure, nonce, prevHash
				}
				return hybD, nonce, prevHash
			default:
				return coldE, nonce, prevHash
			}
		}

		submitSend := func(sender wallet.BlockSigner, to types.Address, data []byte) {
			ms, rel := mp.GetFrontierMomentumStore()
			fm, _ := ms.Frontier()
			sporkMask := ms.SporkMask()
			rel()

			vctx := verifier.NewPoolContext(mp, ap, params)
			nextH, prevHash := nextAccountState(sender.SignerAddress())
			blk := &nom.AccountBlock{
				Version:              2,
				ChainIdentifier:      params.ChainIdentifier(),
				BlockType:            nom.BlockTypeUserSend,
				PreviousHash:         prevHash,
				Height:               nextH,
				MomentumAcknowledged: types.HashHeight{Hash: fm.Hash, Height: fm.Height},
				Address:              sender.SignerAddress(),
				ToAddress:            to,
				Amount:               common.ZeroUint256(),
				TokenStandard:        types.ZeroTokenStandard,
				Data:                 data,
				PublicKey:            sender.PublicKeyWire(),
			}
			if wantSigLen, ok := crypto.ExpectedWireSigSize(sender.AlgID()); ok {
				dummy := make([]byte, wantSigLen)
				dummy[0] = sender.AlgID()
				blk.Signature = dummy
			}
			basePlasma, bErr := pow.GetBasePlasmaForAccountBlock(blk, sporkMask)
			if bErr != nil {
				return
			}
			blk.BasePlasma = basePlasma
			blk.FusedPlasma = basePlasma
			blk.TotalPlasma = basePlasma
			blk.Hash = blk.ComputeHash()
			_, sigW, sErr := wallet.SignAccountBlockHashV2(sender, blk.Hash)
			if sErr != nil {
				return
			}
			blk.Signature = sigW

			ms2, rel2 := mp.GetFrontierMomentumStore()
			defer rel2()
			tx, aErr := sup.ApplyBlock(vctx, blk, supervisor.ApplyOptions{
				StrictPoW:            true,
				ContractReceiveRules: true,
				External:             true,
				MomentumStore:        ms2,
				StoreLoader:          mp.GetMomentumStoreAt,
			})
			if aErr != nil {
				return
			}
			_ = ap.AddAccountBlockTransaction(tx, true, pow.MinResourcePrice, pow.MinResourcePrice)
		}

		nextSlotTs := genTs + 20
		sealNext := func() {
			if _, gErr := ar.GenerateRoundRobin(ctx, 32); gErr != nil {
				t.Fatalf("GenerateRoundRobin: %v", gErr)
			}
			built, bErr := cs.SelectAndBuildMomentum(ctx, pillarprod.BuildRequest{
				ProducerKey:   prodKP,
				SlotStartTime: time.Unix(int64(nextSlotTs), 0),
				NowUnix:       nextSlotTs,
			})
			nextSlotTs += 10
			if bErr != nil {
				t.Fatalf("SelectAndBuildMomentum: %v", bErr)
			}
			if err := mp.AddMomentumTransaction(built.Tx); err != nil {
				t.Fatalf("AddMomentumTransaction: %v", err)
			}
			captureAndCheckInvariants(nil)
		}

		captureAndCheckInvariants(nil)

		for _, op := range ops {
			mutCorrupt := (op & 0x08) != 0
			altTarget := (op & 0x10) != 0
			switch op & 0x07 {
			case 0: // AuthRegistry.PrecommitKey on coldE
				senderAddr := acctAEd.Address
				if altTarget {
					senderAddr = pqC.Address
				}
				sender, _, _ := activeSignerFor(senderAddr)
				nextH, _ := nextAccountState(senderAddr)
				_, coldNonce, _ := activeSignerFor(coldE.Address)
				pubRaw, popSig, _, err := pokos.SignAuthPop(coldE, pokos.AuthPopInput{
					ChainIdentifier:       params.ChainIdentifier(),
					GenesisMomentumHash:   genMom.Hash,
					OpByte:                pokos.OpPrecommitKey,
					TargetAddress:         coldE.Address,
					SenderAddress:         senderAddr,
					SenderHeight:          nextH,
					ExpectedRotationNonce: coldNonce,
					PrevActivePubKeyHash:  types.ZeroHash,
				})
				if err == nil {
					if mutCorrupt && len(popSig) > 1 {
						popSig[1] ^= 0x01
					}
					if cd, pErr := auth_registry.ABI().PackMethod("PrecommitKey", coldE.Address, crypto.AlgFNDSA512, pubRaw, popSig); pErr == nil {
						submitSend(sender, types.AuthRegistryContract, cd)
					}
				}

			case 1: // AuthRegistry.RotateKey on acctA or acctB
				targetAddr := acctAEd.Address
				destA, destB := acctAML, acctAFN
				if altTarget {
					targetAddr = acctBEd.Address
					destA, destB = acctBML, acctBFN
				}
				sender, rotNonce, prevHash := activeSignerFor(targetAddr)
				destPQ := destA
				if sender.AlgID() == crypto.AlgMLDSA44 {
					destPQ = destB
				}
				nextH, _ := nextAccountState(targetAddr)
				useNonce := rotNonce
				if mutCorrupt {
					useNonce = rotNonce + 1
				}
				pubRaw, popSig, _, err := pokos.SignAuthPop(destPQ, pokos.AuthPopInput{
					ChainIdentifier:       params.ChainIdentifier(),
					GenesisMomentumHash:   genMom.Hash,
					OpByte:                pokos.OpRotateKey,
					TargetAddress:         targetAddr,
					SenderAddress:         targetAddr,
					SenderHeight:          nextH,
					ExpectedRotationNonce: useNonce,
					PrevActivePubKeyHash:  prevHash,
				})
				if err == nil {
					if cd, pErr := auth_registry.ABI().PackMethod("RotateKey", destPQ.AlgID(), useNonce, pubRaw, popSig); pErr == nil {
						submitSend(sender, types.AuthRegistryContract, cd)
					}
				}

			case 2: // AuthRegistry.UpgradeHybridToPureMLDSA44 on hybD
				sender, rotNonce, prevHash := activeSignerFor(hybD.Address)
				nextH, _ := nextAccountState(hybD.Address)
				popSig, _, err := pokos.SignUpgradeHybridPop(hybD, pokos.AuthPopInput{
					ChainIdentifier:       params.ChainIdentifier(),
					GenesisMomentumHash:   genMom.Hash,
					OpByte:                pokos.OpUpgradeHybrid,
					TargetAddress:         hybD.Address,
					SenderAddress:         hybD.Address,
					SenderHeight:          nextH,
					ExpectedRotationNonce: rotNonce,
					PrevActivePubKeyHash:  prevHash,
				})
				if err == nil {
					if mutCorrupt && len(popSig) > 1 {
						popSig[1] ^= 0x02
					}
					if cd, pErr := auth_registry.ABI().PackMethod("UpgradeHybridToPureMLDSA44", rotNonce, popSig); pErr == nil {
						submitSend(sender, types.AuthRegistryContract, cd)
					}
				}

			case 3: // AuthRegistry.RecordExposedEd25519Key
				sender, _, _ := activeSignerFor(pqC.Address)
				pub := append([]byte(nil), acctBEd.Public...)
				if mutCorrupt {
					pub[0] ^= 0xff
				}
				if cd, pErr := auth_registry.ABI().PackMethod("RecordExposedEd25519Key", pub); pErr == nil {
					submitSend(sender, types.AuthRegistryContract, cd)
				}

			case 4: // Pillar.TransferStakeAddress (D-0 unique active stake stress!)
				pName := "Pillar1"
				curStakeAddr := acctAEd.Address
				if altTarget {
					pName = "Pillar2"
					curStakeAddr = acctBEd.Address
				}
				ms, rel := mp.GetFrontierMomentumStore()
				if pi, okP := readPillarInfo(ms, pName); okP {
					curStakeAddr = pi.StakeAddress
				}
				rel()
				destStake := coldE.Address
				if mutCorrupt {
					destStake = pqC.Address
				}
				sender, _, _ := activeSignerFor(curStakeAddr)
				if cd, pErr := pillar.ABI().PackMethod("TransferStakeAddress", pName, destStake); pErr == nil {
					submitSend(sender, types.PillarContract, cd)
				}

			case 5: // Pillar.SetMaxProtocolVersion
				senderAddr := acctAEd.Address
				if altTarget {
					senderAddr = acctBEd.Address
				}
				sender, _, _ := activeSignerFor(senderAddr)
				ver := uint16(3)
				if mutCorrupt {
					ver = 0
				}
				if cd, pErr := pillar.ABI().PackMethod("SetMaxProtocolVersion", ver); pErr == nil {
					submitSend(sender, types.PillarContract, cd)
				}

			case 6: // Seal next Momentum v3
				sealNext()

			case 7: // RollbackTo 1..3 heights (clamped >= 2) & verify exact smt-v1 + state restoration!
				curFM, _ := mp.Frontier()
				curH := uint64(0)
				if curFM != nil {
					curH = curFM.Height
				}
				if curH > 2 {
					drop := uint64(1 + (op>>4)%3)
					targetH := uint64(2)
					if curH > 2+drop {
						targetH = curH - drop
					}
					if rbErr := mp.RollbackTo(targetH); rbErr != nil {
						t.Fatalf("RollbackTo(%d from %d): %v", targetH, curH, rbErr)
					}
					// Clear any stale entries above targetH from snaps map before verifying.
					for h := range snaps {
						if h > targetH {
							delete(snaps, h)
						}
					}
					snap := snaps[targetH]
					captureAndCheckInvariants(&snap)
					// Advance nextSlotTs safely past rolled-back frontier timestamp.
					ms, rel := mp.GetFrontierMomentumStore()
					if fm, _ := ms.Frontier(); fm != nil && nextSlotTs <= fm.TimestampUnix {
						nextSlotTs = fm.TimestampUnix + 10
					}
					rel()
				}
			}
		}

		// Always finalize with two momentum seals so trailing sends + ContractReceives execute and verify!
		sealNext()
		sealNext()
	})
}
