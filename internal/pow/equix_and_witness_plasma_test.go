package pow

import (
	"bytes"
	"context"
	"crypto/sha3"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

func TestHashXUpstreamReferenceKATVectors(t *testing.T) {
	t.Parallel()

	// Official upstream tevador/hashx src/tests.c counter-mode vectors (note C
	// sizeof("...") includes the trailing NUL terminator byte!).
	seed1 := append([]byte("This is a test"), 0x00)
	seed2 := append([]byte("Lorem ipsum dolor sit amet"), 0x00)

	var ctx HashXContext
	if !ctx.Make(seed1) {
		t.Fatal("HashXContext.Make(seed1) failed")
	}
	if got := hex.EncodeToString(func() []byte { h := ctx.Exec32(123456); return h[:] }()); got != "aebdd50aa67c93afb82a4c534603b65e46decd584c55161c526ebc099415ccf1" {
		t.Fatalf("HashX(seed1, 123456) = %s, want aebdd50aa67c93afb82a4c534603b65e46decd584c55161c526ebc099415ccf1", got)
	}
	if got := hex.EncodeToString(func() []byte { h := ctx.Exec32(0); return h[:] }()); got != "2b2f54567dcbea98fdb5d5e5ce9a65983c4a4e35ab1464b1efb61e83b7074bb2" {
		t.Fatalf("HashX(seed1, 0) = %s, want 2b2f54567dcbea98fdb5d5e5ce9a65983c4a4e35ab1464b1efb61e83b7074bb2", got)
	}
	// ExecU64 must match load64(Exec32[0:8]).
	full0 := ctx.Exec32(0)
	if u64 := ctx.ExecU64(0); u64 != binary.LittleEndian.Uint64(full0[0:8]) {
		t.Fatalf("ExecU64(0) = %#x, want %#x", u64, binary.LittleEndian.Uint64(full0[0:8]))
	}

	if !ctx.Make(seed2) {
		t.Fatal("HashXContext.Make(seed2) failed")
	}
	if got := hex.EncodeToString(func() []byte { h := ctx.Exec32(123456); return h[:] }()); got != "ab3d155bf4bbb0aa3a71b7801089826186e44300e6932e6ffd287cf302bbb0ba" {
		t.Fatalf("HashX(seed2, 123456) = %s, want ab3d155bf4bbb0aa3a71b7801089826186e44300e6932e6ffd287cf302bbb0ba", got)
	}
	if got := hex.EncodeToString(func() []byte { h := ctx.Exec32(987654321123456789); return h[:] }()); got != "8dfef0497c323274a60d1d93292b68d9a0496379ba407b4341cf868a14d30113" {
		t.Fatalf("HashX(seed2, 987654321123456789) = %s, want 8dfef0497c323274a60d1d93292b68d9a0496379ba407b4341cf868a14d30113", got)
	}
}

func TestEquiXSolveVerifyAll40320PermutationsAndLatency(t *testing.T) {
	// Match upstream tevador/equix src/tests.c: find first little-endian 4-byte nonce with >= 1 solution,
	// verify canonical order, partial-sum rejection, and uniqueness across all 8! = 40,320 permutations!
	heap := NewEquiXSolverHeap()
	var challenge [4]byte
	var sols [][EquiXSolutionSize]byte
	for n := uint32(0); n < 20; n++ {
		binary.LittleEndian.PutUint32(challenge[:], n)
		sols = EquiXSolve(challenge[:], heap)
		if len(sols) > 0 {
			break
		}
	}
	if len(sols) == 0 {
		t.Fatal("EquiXSolve found no solutions across nonces 0..19")
	}
	sol := sols[0]
	if res := EquiXVerify(challenge[:], sol); res != EquiXOK {
		t.Fatalf("EquiXVerify(sol[0]) = %v, want EquiXOK", res)
	}

	// Swap idx[0] <-> idx[1] => EquiXErrOrder (unless equal, in which case swap halves).
	idx := decodeEquiXIndices(sol)
	if idx[0] != idx[1] {
		swapped := idx
		swapped[0], swapped[1] = swapped[1], swapped[0]
		if res := EquiXVerify(challenge[:], encodeEquiXIndices(swapped)); res != EquiXErrOrder {
			t.Fatalf("swapped leaf order got %v, want EquiXErrOrder", res)
		}
	}
	swappedHalves := [8]uint16{idx[4], idx[5], idx[6], idx[7], idx[0], idx[1], idx[2], idx[3]}
	if res := EquiXVerify(challenge[:], encodeEquiXIndices(swappedHalves)); res != EquiXErrOrder {
		t.Fatalf("swapped tree halves got %v, want EquiXErrOrder", res)
	}
	swappedCross := idx
	swappedCross[1], swappedCross[2] = swappedCross[2], swappedCross[1]
	if res := EquiXVerify(challenge[:], encodeEquiXIndices(swappedCross)); res == EquiXOK {
		t.Fatal("cross-subtree swap unexpectedly verified EquiXOK")
	}

	// Verify ALL 40,320 permutations of idx[0..7]: if all 8 indices are distinct,
	// EXACTLY ONE permutation out of 40,320 passes EquiXOK!
	seenIdx := make(map[uint16]bool, 8)
	allDistinct := true
	for _, v := range idx {
		if seenIdx[v] {
			allDistinct = false
		}
		seenIdx[v] = true
	}
	if allDistinct {
		var validPermCount int
		var ctx HashXContext
		if !ctx.Make(challenge[:]) {
			t.Fatal("ctx.Make failed")
		}
		perm := idx
		var permute func(start int)
		permute = func(start int) {
			if start == EquiXNumIdx-1 {
				raw := encodeEquiXIndices(perm)
				if equixVerifyOrderBytes(raw) && equixVerifyInternal(&ctx, perm) == EquiXOK {
					validPermCount++
				}
				return
			}
			for i := start; i < EquiXNumIdx; i++ {
				perm[start], perm[i] = perm[i], perm[start]
				permute(start + 1)
				perm[start], perm[i] = perm[i], perm[start]
			}
		}
		permute(0)
		if validPermCount != 1 {
			t.Fatalf("valid permutations out of 40,320 = %d, want 1", validPermCount)
		}
	}

	// Zero-allocation & verification latency budget check.
	allocs := testing.AllocsPerRun(50, func() {
		if EquiXVerify(challenge[:], sol) != EquiXOK {
			t.Fatal("EquiXVerify failed")
		}
	})
	if allocs != 0 {
		t.Fatalf("EquiXVerify allocs/op = %v, want 0", allocs)
	}

	const runs = 200
	start := time.Now()
	for i := 0; i < runs; i++ {
		_ = EquiXVerify(challenge[:], sol)
	}
	avg := time.Since(start) / runs
	t.Logf("EquiXVerify pure-Go average latency: %v (0 allocs)", avg)

	// Pin EquiXErrFinalSum (result code 4: Stage-1 & Stage-2 collisions and tree order pass,
	// but 60-bit root sum != 0 mod 2^60) by splicing the left 4-leaf subtree of one valid
	// solution with the left 4-leaf subtree of a second distinct valid solution on the same seed.
	var twoSolSeed [4]byte
	var twoSols [][EquiXSolutionSize]byte
	for n := uint32(0); n < 50; n++ {
		binary.LittleEndian.PutUint32(twoSolSeed[:], n)
		twoSols = EquiXSolve(twoSolSeed[:], heap)
		if len(twoSols) >= 2 {
			break
		}
	}
	if len(twoSols) < 2 {
		t.Fatal("expected a seed in 0..49 with >= 2 Equi-X solutions")
	}
	idxA := decodeEquiXIndices(twoSols[0])
	idxB := decodeEquiXIndices(twoSols[1])
	var spliced [EquiXNumIdx]uint16
	leftHalf := [4]uint16{idxA[0], idxA[1], idxA[2], idxA[3]}
	rightHalf := [4]uint16{idxB[0], idxB[1], idxB[2], idxB[3]}
	if leftHalf == rightHalf {
		rightHalf = [4]uint16{idxB[4], idxB[5], idxB[6], idxB[7]}
	}
	spliced = [EquiXNumIdx]uint16{
		leftHalf[0], leftHalf[1], leftHalf[2], leftHalf[3],
		rightHalf[0], rightHalf[1], rightHalf[2], rightHalf[3],
	}
	if !treeCmp4(&spliced) {
		spliced = [EquiXNumIdx]uint16{
			rightHalf[0], rightHalf[1], rightHalf[2], rightHalf[3],
			leftHalf[0], leftHalf[1], leftHalf[2], leftHalf[3],
		}
	}
	if res := EquiXVerify(twoSolSeed[:], encodeEquiXIndices(spliced)); res != EquiXErrFinalSum {
		t.Fatalf("spliced 30-bit subtrees EquiXVerify = %v, want EquiXErrFinalSum", res)
	}

	// Pin HashX compiler seed rejection (EquiXErrChallenge): scan 0..50,000 for the first
	// little-endian 4-byte seed rejected by HashX compiler constraints.
	var rejectedSeed [4]byte
	foundRejected := false
	for n := uint32(0); n < 50_000; n++ {
		binary.LittleEndian.PutUint32(rejectedSeed[:], n)
		var probe HashXContext
		if !probe.Make(rejectedSeed[:]) {
			foundRejected = true
			break
		}
	}
	if !foundRejected {
		t.Fatal("expected at least one HashX-rejected seed in 0..49,999")
	}
	if res := EquiXVerify(rejectedSeed[:], [EquiXSolutionSize]byte{}); res != EquiXErrChallenge {
		t.Fatalf("EquiXVerify(rejectedSeed) = %v, want EquiXErrChallenge", res)
	}
	if gotSols := EquiXSolve(rejectedSeed[:], heap); len(gotSols) != 0 {
		t.Fatalf("EquiXSolve(rejectedSeed) = %d solutions, want 0", len(gotSols))
	}
}

func TestMineAndCheckTwoStageEquiXPoW(t *testing.T) {
	t.Parallel()

	addr := types.Address{types.PQUserAddrByte, 0x11, 0x22, 0x33}
	prev := types.Hash{0xaa, 0xbb, 0xcc}

	// Difficulty == 0: empty EquiXSolution passes; non-empty rejected.
	zeroBlk := &nom.AccountBlock{
		Version:         2,
		ChainIdentifier: 1,
		BlockType:       nom.BlockTypeUserSend,
		Address:         addr,
		PreviousHash:    prev,
		Difficulty:      0,
	}
	if !CheckEquiXPoW(zeroBlk) || !CheckAccountBlockPoW(zeroBlk, false) {
		t.Fatal("Difficulty=0 with empty EquiXSolution must pass CheckEquiXPoW")
	}
	zeroBlk.EquiXSolution = make([]byte, EquiXSolutionSize)
	if CheckEquiXPoW(zeroBlk) {
		t.Fatal("Difficulty=0 with 16B EquiXSolution must fail CheckEquiXPoW")
	}

	// Mine real Two-Stage Equi-X PoW with non-trivial Stage-2 effort target (effectiveTarget = 3).
	diff := uint64(3) << 16
	nonce, solSlice, err := MineEquiXPoW(context.Background(), 1, addr, prev, diff)
	if err != nil {
		t.Fatalf("MineEquiXPoW: %v", err)
	}
	if len(solSlice) != EquiXSolutionSize {
		t.Fatalf("mined EquiXSolution len = %d, want 16", len(solSlice))
	}

	powBlk := &nom.AccountBlock{
		Version:         2,
		ChainIdentifier: 1,
		BlockType:       nom.BlockTypeUserSend,
		Address:         addr,
		PreviousHash:    prev,
		Difficulty:      diff,
		Nonce:           nonce,
		EquiXSolution:   solSlice,
	}
	if !CheckEquiXPoW(powBlk) || !CheckAccountBlockPoW(powBlk, false) {
		t.Fatal("mined Two-Stage Equi-X block failed CheckEquiXPoW")
	}

	// Domain-binding tamper checks: changing ChainIdentifier, Address, PreviousHash, Nonce,
	// or inflating Difficulty past MaxUint64 effort threshold must fail!
	for _, mutate := range []func(*nom.AccountBlock){
		func(b *nom.AccountBlock) { b.ChainIdentifier = 2 },
		func(b *nom.AccountBlock) { b.Address[5] ^= 0xff },
		func(b *nom.AccountBlock) { b.PreviousHash[0] ^= 0xff },
		func(b *nom.AccountBlock) { b.Nonce.Data[0] ^= 0x01 },
		func(b *nom.AccountBlock) { b.EquiXSolution[0] ^= 0x01 },
		func(b *nom.AccountBlock) { b.EquiXSolution = b.EquiXSolution[:15] },
		func(b *nom.AccountBlock) { b.EquiXSolution = append(append([]byte(nil), b.EquiXSolution...), 0x00) },
		func(b *nom.AccountBlock) { b.Difficulty = ^uint64(0) },
	} {
		bad := powBlk.Copy()
		mutate(bad)
		if CheckEquiXPoW(bad) || CheckAccountBlockPoW(bad, false) {
			t.Fatal("mutated AccountBlock v2 unexpectedly passed CheckEquiXPoW")
		}
	}

	// Pin exact >> 16 effort shift boundary in CheckEquiXEffort.
	var solArr [EquiXSolutionSize]byte
	copy(solArr[:], solSlice)
	chal := DeriveEquiXChallenge(1, addr, prev, nonce)
	var eBuf [len(DomainEquiXEffortV2) + 32 + EquiXSolutionSize]byte
	off := copy(eBuf[:], DomainEquiXEffortV2)
	off += copy(eBuf[off:], chal[:])
	copy(eBuf[off:], solArr[:])
	eDigest := sha3.Sum256(eBuf[:])
	effortWord := binary.BigEndian.Uint64(eDigest[0:8])
	if effortWord > 1 {
		maxTarget := (^uint64(0)) / effortWord
		if maxTarget > 0 && maxTarget < (1<<47) {
			passDiff := (maxTarget << 16) | 0xffff
			failDiff := (maxTarget + 1) << 16
			if !CheckEquiXEffort(chal, solArr, passDiff) {
				t.Fatalf("CheckEquiXEffort failed at exact upper boundary passDiff=%#x", passDiff)
			}
			if CheckEquiXEffort(chal, solArr, failDiff) {
				t.Fatalf("CheckEquiXEffort passed past upper boundary failDiff=%#x", failDiff)
			}
		}
	}
}

func TestWitnessPlasmaScheduleMonotonicityAndSpork64Selectors(t *testing.T) {
	t.Parallel()

	user := types.Address{types.PQUserAddrByte, 0x42}
	dest := types.Address{types.PQUserAddrByte, 0x99}
	pqMask := uint64(SporkBitPQAccounts | SporkBitDynamicPlasma) // downward-closes SporkBitStateRoot too!

	if norm := NormalizeSporkMask(uint64(SporkBitLegacyCryptoSunset)); norm != uint64(SporkBitLegacyCryptoSunset|SporkBitPQAccounts|SporkBitStateRoot) {
		t.Fatalf("NormalizeSporkMask(LegacyCryptoSunset) = %#x", norm)
	}
	if norm := NormalizeSporkMask(uint64(SporkBitBitcoinAndEdge)); norm != uint64(SporkBitBitcoinAndEdge|SporkBitProofFirstZeno|SporkBitPQAccounts|SporkBitStateRoot) {
		t.Fatalf("NormalizeSporkMask(BitcoinAndEdge) = %#x", norm)
	}

	makeSig := func(alg uint8, n int) []byte {
		b := make([]byte, n)
		b[0] = alg
		return b
	}
	makePK := func(alg uint8, n int) []byte {
		b := make([]byte, n)
		b[0] = alg
		return b
	}
	makeProof := func(n int) []byte {
		b := make([]byte, n)
		b[0] = crypto.AlgProofWHIRSha3V1
		return b
	}

	// Verify exact table values from dynamic-plasma-and-dos.md §2!
	tableCases := []struct {
		name string
		blk  *nom.AccountBlock
		want uint64
	}{
		{
			name: "FN-DSA-512 Repeat (667B)",
			blk: &nom.AccountBlock{
				Version:   2,
				BlockType: nom.BlockTypeUserSend,
				Address:   user,
				ToAddress: dest,
				Signature: makeSig(crypto.AlgFNDSA512, crypto.WireFNDSA512SigSize),
			},
			want: 31_757,
		},
		{
			name: "FN-DSA-512 First Reveal (1565B)",
			blk: &nom.AccountBlock{
				Version:   2,
				BlockType: nom.BlockTypeUserSend,
				Address:   user,
				ToAddress: dest,
				PublicKey: makePK(crypto.AlgFNDSA512, crypto.WireFNDSA512PubSize),
				Signature: makeSig(crypto.AlgFNDSA512, crypto.WireFNDSA512SigSize),
			},
			want: 47_023,
		},
		{
			name: "ML-DSA-44 Repeat (2421B)",
			blk: &nom.AccountBlock{
				Version:   2,
				BlockType: nom.BlockTypeUserSend,
				Address:   user,
				ToAddress: dest,
				Signature: makeSig(crypto.AlgMLDSA44, crypto.WireMLDSA44SigSize),
			},
			want: 62_625,
		},
		{
			name: "ML-DSA-44 First Reveal (3734B)",
			blk: &nom.AccountBlock{
				Version:   2,
				BlockType: nom.BlockTypeUserSend,
				Address:   user,
				ToAddress: dest,
				PublicKey: makePK(crypto.AlgMLDSA44, crypto.WireMLDSA44PubSize),
				Signature: makeSig(crypto.AlgMLDSA44, crypto.WireMLDSA44SigSize),
			},
			want: 84_946,
		},
		{
			name: "SLH-DSA-SHAKE-128s Repeat (7857B)",
			blk: &nom.AccountBlock{
				Version:   2,
				BlockType: nom.BlockTypeUserReceive, // verify UserReceive ALSO pays WitnessPlasma!
				Address:   user,
				Signature: makeSig(crypto.AlgSLHDSA128s, crypto.WireSLHDSA128sSigSize),
			},
			want: 194_937,
		},
		{
			name: "ML-DSA-44 Repeat + EquiX (+272 plasma H14)",
			blk: &nom.AccountBlock{
				Version:       2,
				BlockType:     nom.BlockTypeUserSend,
				Address:       user,
				ToAddress:     dest,
				Difficulty:    1 << 16,
				Signature:     makeSig(crypto.AlgMLDSA44, crypto.WireMLDSA44SigSize),
				EquiXSolution: bytes.Repeat([]byte{0x01}, EquiXSolutionSize),
			},
			want: 62_625 + 16*ABWitnessBytePlasma, // +272 = 62,897
		},
		{
			name: "Hybrid 0x81 First Reveal (1345B PK + 2485B Sig)",
			blk: &nom.AccountBlock{
				Version:   2,
				BlockType: nom.BlockTypeUserSend,
				Address:   user,
				ToAddress: dest,
				PublicKey: makePK(crypto.AlgHybridEdMLDSA44, crypto.WireHybridPubSize),
				Signature: makeSig(crypto.AlgHybridEdMLDSA44, crypto.WireHybridSigSize),
			},
			want: 87_628, // 21,000 + 3,150 + (3,830 - 96)*17
		},
	}

	for _, tc := range tableCases {
		got, err := GetBasePlasmaForAccountBlock(tc.blk, pqMask)
		if err != nil {
			t.Fatalf("%s: GetBasePlasmaForAccountBlock err = %v", tc.name, err)
		}
		if got != tc.want {
			t.Fatalf("%s: plasma = %d, want %d", tc.name, got, tc.want)
		}
		// L-3: v2 user blocks MUST pay identical WitnessPlasma even when evaluated
		// against a pre-Spork#10 H_ack mask (0x1f), while v1 blocks never pay WitnessPlasma!
		if !types.IsEmbeddedAddress(tc.blk.ToAddress) {
			gotPreMask, err := GetBasePlasmaForAccountBlock(tc.blk, 0x1f)
			if err != nil || gotPreMask != tc.want {
				t.Fatalf("%s: pre-Spork#10 H_ack mask plasma = (%d, %v), want (%d, nil)", tc.name, gotPreMask, err, tc.want)
			}
			v1Copy := tc.blk.Copy()
			v1Copy.Version = 1
			gotV1, err := GetBasePlasmaForAccountBlock(v1Copy, pqMask)
			if err != nil || gotV1 != AccountBlockBasePlasma {
				t.Fatalf("%s: v1 block under pqMask = (%d, %v), want (%d, nil)", tc.name, gotV1, err, AccountBlockBasePlasma)
			}
		}
	}

	// Pin exact StarkVerifyPlasmaWHIRSha3V1 (52,500) value + per-suite strict byte monotonicity (M07).
	b1 := &nom.AccountBlock{
		Version:      2,
		BlockType:    nom.BlockTypeUserSend,
		Address:      user,
		ToAddress:    types.AuthRegistryContract,
		Data:         selAuthRescueWithPoKoS[:],
		Signature:    makeSig(crypto.AlgMLDSA44, crypto.WireMLDSA44SigSize),
		ProofWitness: makeProof(1_000),
	}
	b2 := b1.Copy()
	b2.ProofWitness = makeProof(92_160)
	wp1, err := WitnessPlasma(b1)
	if err != nil {
		t.Fatalf("WitnessPlasma(b1): %v", err)
	}
	const wantWP1 uint64 = 111_125 // 2,100 (ML-DSA-44) + 52,500 (WHIR-SHA3-v1) + (2,421 + 1,000 - 96)*17
	if wp1 != wantWP1 {
		t.Fatalf("WitnessPlasma(b1 with STARK) = %d, want %d", wp1, wantWP1)
	}
	wp2, err := WitnessPlasma(b2)
	if err != nil {
		t.Fatalf("WitnessPlasma(b2): %v", err)
	}
	if wp2-wp1 != (92_160-1_000)*ABWitnessBytePlasma {
		t.Fatalf("monotonicity delta = %d, want %d", wp2-wp1, (92_160-1_000)*ABWitnessBytePlasma)
	}

	// Spork #9 Pillar methods & Spork #10 AuthRegistryContract deployment gating.
	for _, sel := range [][4]byte{
		selPillarSetMaxProtocolVersion,
		selPillarSetConsensusKeys,
		selPillarTransferStakeAddress,
	} {
		call := &nom.AccountBlock{
			Version:   1,
			BlockType: nom.BlockTypeUserSend,
			Address:   types.Address{0x00, 1},
			ToAddress: types.PillarContract,
			Data:      sel[:],
		}
		if _, err := GetBasePlasmaForAccountBlock(call, 0x1f); !errors.Is(err, ErrContractMethodNotFound) {
			t.Fatalf("Pillar selector %x pre-Spork#9 err = %v, want ErrContractMethodNotFound", sel, err)
		}
		if got, err := GetBasePlasmaForAccountBlock(call, 0x1f|uint64(SporkBitStateRoot)); err != nil || got != EmbeddedSimplePlasma {
			t.Fatalf("Pillar selector %x post-Spork#9 = (%d, %v), want (%d, nil)", sel, got, err, EmbeddedSimplePlasma)
		}
	}

	for _, sel := range [][4]byte{
		selAuthRotateKey,
		selAuthRescueWithPoKoS,
		selAuthPrecommitKey,
		selAuthUpgradeHybridToPureMLDSA44,
		selAuthRecordExposedEd25519Key,
	} {
		call := &nom.AccountBlock{
			Version:   2,
			BlockType: nom.BlockTypeUserSend,
			Address:   user,
			ToAddress: types.AuthRegistryContract,
			Data:      sel[:],
			Signature: makeSig(crypto.AlgFNDSA512, crypto.WireFNDSA512SigSize),
		}
		if _, err := GetBasePlasmaForAccountBlock(call, 0x1f|uint64(SporkBitStateRoot)); !errors.Is(err, ErrContractDoesntExist) {
			t.Fatalf("AuthRegistry selector %x pre-Spork#10 err = %v, want ErrContractDoesntExist", sel, err)
		}
		got, err := GetBasePlasmaForAccountBlock(call, pqMask)
		want := EmbeddedSimplePlasma + (uint64(crypto.WireFNDSA512SigSize)-WitnessBaselineFreeBytes)*ABWitnessBytePlasma + SigVerifyPlasmaFNDSA512
		if err != nil || got != want {
			t.Fatalf("AuthRegistry selector %x post-Spork#10 = (%d, %v), want (%d, nil)", sel, got, err, want)
		}
	}
}

func FuzzEquiXVerifyZeroPanics(f *testing.F) {
	f.Add(make([]byte, 32), make([]byte, 16))
	f.Fuzz(func(t *testing.T, challenge []byte, solRaw []byte) {
		if len(solRaw) < EquiXSolutionSize {
			return
		}
		var sol [EquiXSolutionSize]byte
		copy(sol[:], solRaw[:EquiXSolutionSize])
		_ = EquiXVerify(challenge, sol)
	})
}
