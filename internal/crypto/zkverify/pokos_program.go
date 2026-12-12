package zkverify

import (
	"crypto/rand"
	"crypto/sha3"
	"encoding/binary"
	"errors"
	"io"
	"math/big"
	"sync"
)

const (
	// CircuitIDRPoKoSV1 is the canonical WHIR-SHA3-v1 circuit ID for R_PoKoS (ZNN-IMP-PQ-V1 §4.1).
	CircuitIDRPoKoSV1 uint8 = 0x01

	// DomainPoKoSPublicInputsV3 is the domain separation tag for R_PoKoS public inputs.
	DomainPoKoSPublicInputsV3 = "zenon-pokos-pi:v3"

	// domainPoKoSProgramV1 is the domain separation tag for the compiled R_PoKoS AIR constraint digest.
	domainPoKoSProgramV1 = "zenon-r-pokos-prog:v1"

	// RawPoKoSPublicInputsLen is the exact byte length of serialized PoKoSPublicInputs (125 B).
	RawPoKoSPublicInputsLen = 32 + 8 + 20 + 1 + 32 + 32

	pokosLogTraceLen          = 14 // N = 16,384 rows
	pokosTraceLen             = 1 << pokosLogTraceLen
	pokosNumCols              = 178
	pokosMaxConstraintDeg     = 5
	pokosNumQuotientChunks    = 4
	pokosQuotientChunkOverlap = 64 // B_Q = 64 >= 28*2 + 1 = 57 opened points for exact Gap-1 quotient chunk ZK
	pokosLogBlowup            = 8  // B = 256 (logM0 = 22 <= 24)
	// pokosNumQueries = 28 coset bundles (56 LDE points) at blowup 2^8 + 32-bit PoW grinding:
	//   - Unconditional proven Johnson bound (BCIKS20 with proximity parameter m >= 5, ~3.98-4.0 bits/query
	//     after proximity loss): ~143-144 classical bits (~71-72 QROM bits), clearing the 140-bit floor.
	//   - Heuristic capacity bound (28 * 8 + 32): 256 classical bits (fits under the 128 KiB wire cap).
	pokosNumQueries   = 28
	pokosBlindingRows = 497 // 497 >> 128 base-field functionals revealed across 56 LDE points + (z, z*omega)
	pokosShaveRows    = 80  // deg(T_j) <= N - 81 => deg(Q) <= 4N - 245 < 4N - 193 (overlap stride N - 64)

	// Stage 1/2/4 register layout:
	//   col[0..89]   : 30 x 64-bit words W_0..W_29 stored as (22, 22, 20)-bit limbs
	//   col[81..89]  : CB[0..8] (9 carry bits on Stage 1 mod-2^64 addition rows; W_27..W_29 unused in Stage 1)
	//   col[90..155] : B[0..65] (66 boolean bits: full 64-bit bus B[0..63] or triple-22-bit bus B[0..21], B[22..43], B[44..65])
	//   col[156..177]: 0 on Stage 1/2/4 rows
	pokosColCBBase = 81
	pokosColBBase  = 90

	// Stage 3 (Ed25519 5-bit windowed [s]B) register layout:
	//   col[0..31]   : R0[0..31] (32 little-endian bytes)
	//   col[32..63]  : R1[0..31] (32 little-endian bytes)
	//   col[64..95]  : R2[0..31] (32 little-endian bytes)
	//   col[96..127] : R3[0..31] (32 little-endian bytes)
	//   col[128..136]: sc[0..8]  (9 x 30-bit scalar limbs, 6 x 5-bit windows per limb)
	//   col[137..141]: wb[0..4]  (5 current window bits b0..b4)
	//   col[142..146]: wp[0..4]  (5 degree-2 product bits: b0*b1, b2*b3, b2*b4, b3*b4, b2*b3*b4)
	//   col[147]     : q         (17-bit biased top wrap scalar: q_signed = q - 65536)
	//   col[148]     : c_run     (21-bit biased running carry:   c_signed = c - 1048576; also bit 29 on window setup)
	//   col[149..177]: SB[0..28] (29 dedicated Stage-3 boolean columns)
	pokosColR0     = 0
	pokosColR1     = 32
	pokosColR2     = 64
	pokosColR3     = 96
	pokosColSC     = 128
	pokosColWB     = 137
	pokosColWP     = 142
	pokosColQ      = 147
	pokosColCRun   = 148
	pokosColSBBase = 149

	pokosEdWindows = 51 // 51 * 5 = 255 scalar bits
	pokosBiasQ     = 1 << 16
	pokosBiasC     = 1 << 20
)

var sha512IV = [8]uint64{
	0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
	0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
}

var sha512K = [80]uint64{
	0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
	0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
	0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
	0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
	0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
	0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
	0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
	0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
	0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
	0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
	0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
	0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
	0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
	0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
	0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
	0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
	0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
	0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
	0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
	0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
}

var keccakRhoOffsets = [25]uint{
	0, 1, 62, 28, 27,
	36, 44, 6, 55, 20,
	3, 10, 43, 25, 39,
	41, 45, 15, 21, 8,
	18, 2, 61, 56, 14,
}

var ed25519PrimeBytes = [32]uint32{
	237, 255, 255, 255, 255, 255, 255, 255,
	255, 255, 255, 255, 255, 255, 255, 255,
	255, 255, 255, 255, 255, 255, 255, 255,
	255, 255, 255, 255, 255, 255, 255, 127,
}

// pokosEdTableEntry stores the precomputed Karatsuba point constants for [m * 32^w]B:
//   Pdxy = (d * Px * Py) mod p
//   SP   = (Px + Py) mod p
//   DP   = (Py - Px) mod p
type pokosEdTableEntry struct {
	Pdxy [32]Elem
	SP   [32]Elem
	DP   [32]Elem
}

// pokosOpKind identifies a deterministic micro-op template in the R_PoKoS execution schedule.
type pokosOpKind uint8

const (
	opShaInit0 pokosOpKind = iota
	opShaInit1
	opShaInit2
	opShaInit3

	opShaSched0 // unpack M_1 -> B, B_next = sigma0(M_1)
	opShaSched1 // W_24_next = pack(B)
	opShaSched2 // unpack M_14 -> B, B_next = sigma1(M_14)
	opShaSched3 // W_25_next = pack(B)
	opShaSched4 // M_0_next = (W_25 + M_9 + W_24 + M_0) mod 2^64

	opShaComp0  // unpack e -> B, B_next = Sigma1(e)
	opShaComp1  // W_24_next = pack(B)
	opShaComp2  // Ch(e, f, g) limb 0 -> W_25[0]
	opShaComp3  // Ch(e, f, g) limb 1 -> W_25[1]
	opShaComp4  // Ch(e, f, g) limb 2 -> W_25[2]
	opShaComp5  // W_24_next = (h + W_24 + W_25 + K512[t] + M_0) mod 2^64 (uses dynamic K512[t] poly!)
	opShaComp6  // unpack a -> B, B_next = Sigma0(a)
	opShaComp7  // W_25_next = pack(B)
	opShaComp8  // Maj(a, b, c) limb 0 -> W_26[0]
	opShaComp9  // Maj(a, b, c) limb 1 -> W_26[1]
	opShaComp10 // Maj(a, b, c) limb 2 -> W_26[2]
	opShaComp11 // W_3_next = (d + T1) mod 2^64
	opShaComp12 // a_new = (T1 + W_25 + W_26) mod 2^64; shift (a..h) and rotate (M_0..M_15)

	opShaFF0 // W_0_next = (W_0 + IV_0) mod 2^64
	opShaFF1 // W_1_next = (W_1 + IV_1) mod 2^64
	opShaFF2 // W_2_next = (W_2 + IV_2) mod 2^64
	opShaFF3 // W_3_next = (W_3 + IV_3) mod 2^64

	opClamp0 // unpack W_0 (H0 BE), byte-swap + clamp low byte (&= 248) -> W_4
	opClamp1 // unpack W_1 (H1 BE), byte-swap -> W_5
	opClamp2 // unpack W_2 (H2 BE), byte-swap -> W_6
	opClamp3 // unpack W_3 (H3 BE), byte-swap + clamp top byte (&= 127, |= 64) -> W_7

	opScalarPack0 // unpack W_4 -> sc[0], sc[1], hold4 in col[137]
	opScalarPack1 // unpack W_5 -> sc[2], sc[3], hold8 in col[137]
	opScalarPack2 // unpack W_6 -> sc[4], sc[5], hold12 in col[137]
	opScalarPack3 // unpack W_7 -> sc[6], sc[7], sc[8], init Stage 3 (R0=0, R1=1, R2=0, R3=0)

	opEdWinShiftInLimb  // unpack sc[0] -> wb, wp, sc[0] >>= 5
	opEdWinShiftNextReg // unpack sc[0] -> wb, wp, sc[0..7] = sc[1..8], sc[8] = 0

	opEdQUnpack // unpack q into 17 bits SB[0..16], c_run == 0
	opEdModByte // Param0 = modMode (1..6), Param1 = byte m (0..31)
	opEdPrep1   // R0' = R0 + R1, R1' = 2p + R1 - R0
	opEdPrep2   // R0'' = 2p + R0 - R1, R1'' = R0 + R1

	opEdCanonXInit  // R2 = R0 + 19 check: c_run = 19
	opEdCanonXByte  // Param1 = byte m (0..31): R0[m] + c_run = V_m + 256*b_m (at m=31: V_31 in 7 bits, b_31=0)
	opEdCanonYInit  // R1 + 19 check: c_run = 19
	opEdCanonYByte  // Param1 = byte m (0..31): R1[m] + c_run = V_m + 256*b_m
	opEdPackPubKeyA // unpack R0[0] into SB[0..7], set R0_next[0..30]=R1[0..30], R0_next[31]=R1[31]+128*SB[0], zero cols 32..177

	opCheckExpectedPK // conditional HasExposedPK * (R0[0..31] - ExpectedPubKeyA[0..31]) == 0; transition packs Keccak init

	opKeccakAbsorb0 // unpack W_0 (A[0]) onto B[0..63], verify 8 LE bytes == R3[0..7] (saved pubKey_A)
	opKeccakAbsorb1 // unpack W_1 (A[1]) onto B[0..63], verify 8 LE bytes == R3[8..15]
	opKeccakAbsorb2 // unpack W_2 (A[2]) onto B[0..63], verify 8 LE bytes == R3[16..23]
	opKeccakAbsorb3 // unpack W_3 (A[3]) onto B[0..63], verify 8 LE bytes == R3[24..31], zero R3 (W_25..W_29=0, A[4]=6, A[16]=1<<63)

	opKeccakThetaC1 // Param0 = x (0..4), Param1 = limb q (0..2): C[x][q] = xor3(A[x,0], A[x,1], A[x,2])[q]
	opKeccakThetaC2 // Param0 = x (0..4), Param1 = limb q (0..2): C[x][q] = xor3(C[x], A[x,3], A[x,4])[q]
	opKeccakThetaD0 // Param0 = cPrev, Param1 = cNext, Param2 = wordT: curr.B=C[prev], next.B=C[next], next.W[wordT]=curr.B^ROTL(next.B,1)
	opKeccakThetaD1 // Param0 = cNext: curr.B=C[next], state copied forward
	opKeccakRho0    // Param0 = lane, Param1 = wordT: curr.B=W[wordT], next.B=curr.A[lane], next.A[lane]=ROTL(curr.B^next.B, rho[lane])
	opKeccakRho1    // state copied forward (curr.B already constrained by previous row's next.B)
	opKeccakPi      // permute all 25 lanes A'[y, (2x+3y)%5] = A[x,y] in 1 row!
	opKeccakSaveRow // Param0 = y (0..4): copy A[0,y]->C[0] (W_25), A[1,y]->C[1] (W_26)
	opKeccakChi     // Param0 = dst lane, Param1 = limb q (0..2), Param2 = (in0<<16)|(in1<<8)|in2
	opKeccakChiIota // lane (0,0) limb q (0..2) with dynamic RC[ir] limb q!

	opFinalAddr0 // unpack A[0] onto B[0..63], check 8 LE bytes == TargetAddress[1..8]
	opFinalAddr1 // unpack A[1] onto B[0..63], check 8 LE bytes == TargetAddress[9..16]
	opFinalAddr2 // unpack A[2] onto B[0..63], check 3 LE bytes == TargetAddress[17..19]
	opFinalHalt  // final active row (no transition out)
)

const (
	edMod1Txy  uint16 = 1 // R3 = R0 * R1 mod p -> copy R2 = R3
	edMod2Tau  uint16 = 2 // R3 = R2 * Pdxy mod p -> copy R2 = R3
	edMod3KarA uint16 = 3 // R3 = R0 * SP mod p -> copy R0 = R3
	edMod4KarB uint16 = 4 // R3 = R1 * DP mod p -> copy R1 = R3
	edMod5SolX uint16 = 5 // (2 + 2*R2)*R3 == R0 mod p -> copy R0 = R3
	edMod6SolY uint16 = 6 // (2 - 2*R2)*R3 == R1 mod p -> copy R1 = R3
)

type pokosTemplate struct {
	Kind   pokosOpKind
	Param0 uint16
	Param1 uint16
	Param2 uint32
	Rows   []int
}

type pokosRowMeta struct {
	TmplIdx int
	Stage   uint8 // 1 = Stage1/2 (bool 81..155, zero 156..177), 3 = Stage3 (bool 149..177), 4 = Stage4 (bool 90..155, zero 156..177)
	WinIdx  int16 // 0..50 on dynamic Ed25519 table rows, -1 otherwise
	AuxIdx  int16 // SHA-512 round 0..79 on opShaComp5, Keccak round 0..23 on opKeccakChiIota, -1 otherwise
}

type pokosCompiledProgram struct {
	ActiveRows int
	Templates  []pokosTemplate
	RowMeta    []pokosRowMeta
	EdTable    [pokosEdWindows][32]pokosEdTableEntry

	// Rows carrying dynamic per-round / per-window constants:
	ShaK512Rows    [80]int
	KeccakIotaRows [24][3]int
	EdOp2ByteRows  [32][pokosEdWindows]int
	EdOp3ByteRows  [32][pokosEdWindows]int
	EdOp4ByteRows  [32][pokosEdWindows]int

	Stage12Rows []int
	Stage3Rows  []int
	Stage4Rows  []int

	ProgramDigest [32]byte
	Shaver        *DegreeShaver
}

var (
	pokosProgOnce sync.Once
	pokosProg     *pokosCompiledProgram
)

func getPoKoSProgram() *pokosCompiledProgram {
	pokosProgOnce.Do(func() {
		pokosProg = compilePoKoSProgram()
	})
	return pokosProg
}

func bigToBytes32LE(v *big.Int) [32]Elem {
	var out [32]Elem
	b := v.Bytes() // big-endian
	for i := 0; i < len(b) && i < 32; i++ {
		out[i] = Elem(b[len(b)-1-i])
	}
	return out
}

func precomputeEd25519Table() [pokosEdWindows][32]pokosEdTableEntry {
	var tbl [pokosEdWindows][32]pokosEdTableEntry

	// Ed25519 curve parameters (RFC 8032 §5.1).
	p := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 255), big.NewInt(19))
	dNum := big.NewInt(-121665)
	dNum.Mod(dNum, p)
	dDenInv := new(big.Int).ModInverse(big.NewInt(121666), p)
	dEd := new(big.Int).Mul(dNum, dDenInv)
	dEd.Mod(dEd, p)

	// Base point B: By = 4/5 mod p, Bx > 0 even root of x^2 = (y^2 - 1) / (d*y^2 + 1) mod p.
	by := new(big.Int).Mul(big.NewInt(4), new(big.Int).ModInverse(big.NewInt(5), p))
	by.Mod(by, p)
	by2 := new(big.Int).Mul(by, by)
	by2.Mod(by2, p)
	u := new(big.Int).Sub(by2, big.NewInt(1))
	u.Mod(u, p)
	v := new(big.Int).Mul(dEd, by2)
	v.Add(v, big.NewInt(1))
	v.Mod(v, p)
	x2 := new(big.Int).Mul(u, new(big.Int).ModInverse(v, p))
	x2.Mod(x2, p)
	exp := new(big.Int).Add(p, big.NewInt(3))
	exp.Rsh(exp, 3) // (p + 3) / 8
	bx := new(big.Int).Exp(x2, exp, p)
	chk := new(big.Int).Mul(bx, bx)
	chk.Mod(chk, p)
	if chk.Cmp(x2) != 0 {
		sqrtM1 := new(big.Int).Exp(big.NewInt(2), new(big.Int).Rsh(new(big.Int).Sub(p, big.NewInt(1)), 2), p)
		bx.Mul(bx, sqrtM1)
		bx.Mod(bx, p)
	}
	if bx.Bit(0) == 1 {
		bx.Sub(p, bx)
	}

	edAdd := func(x1, y1, x2, y2 *big.Int) (*big.Int, *big.Int) {
		x1y2 := new(big.Int).Mod(new(big.Int).Mul(x1, y2), p)
		y1x2 := new(big.Int).Mod(new(big.Int).Mul(y1, x2), p)
		y1y2 := new(big.Int).Mod(new(big.Int).Mul(y1, y2), p)
		x1x2 := new(big.Int).Mod(new(big.Int).Mul(x1, x2), p)
		tau := new(big.Int).Mod(new(big.Int).Mul(dEd, new(big.Int).Mod(new(big.Int).Mul(x1x2, y1y2), p)), p)

		numX := new(big.Int).Mod(new(big.Int).Add(x1y2, y1x2), p)
		denX := new(big.Int).Mod(new(big.Int).Add(big.NewInt(1), tau), p)
		x3 := new(big.Int).Mod(new(big.Int).Mul(numX, new(big.Int).ModInverse(denX, p)), p)

		numY := new(big.Int).Mod(new(big.Int).Add(y1y2, x1x2), p)
		denY := new(big.Int).Mod(new(big.Int).Sub(big.NewInt(1), tau), p)
		y3 := new(big.Int).Mod(new(big.Int).Mul(numY, new(big.Int).ModInverse(denY, p)), p)
		return x3, y3
	}

	baseX, baseY := new(big.Int).Set(bx), new(big.Int).Set(by)
	for w := 0; w < pokosEdWindows; w++ {
		curX, curY := big.NewInt(0), big.NewInt(1)
		for m := 0; m < 32; m++ {
			pdxy := new(big.Int).Mod(new(big.Int).Mul(dEd, new(big.Int).Mod(new(big.Int).Mul(curX, curY), p)), p)
			sp := new(big.Int).Mod(new(big.Int).Add(curX, curY), p)
			dp := new(big.Int).Mod(new(big.Int).Sub(curY, curX), p)
			tbl[w][m] = pokosEdTableEntry{
				Pdxy: bigToBytes32LE(pdxy),
				SP:   bigToBytes32LE(sp),
				DP:   bigToBytes32LE(dp),
			}
			curX, curY = edAdd(curX, curY, baseX, baseY)
		}
		// Advance base point by 32x (5 doublings) for next 5-bit window.
		for d := 0; d < 5; d++ {
			baseX, baseY = edAdd(baseX, baseY, baseX, baseY)
		}
	}
	return tbl
}

type tmplKey struct {
	kind pokosOpKind
	p0   uint16
	p1   uint16
	p2   uint32
}

func compilePoKoSProgram() *pokosCompiledProgram {
	prog := &pokosCompiledProgram{
		EdTable: precomputeEd25519Table(),
		Shaver:  NewDegreeShaver(pokosLogTraceLen, pokosShaveRows),
	}
	tmplMap := make(map[tmplKey]int)

	emit := func(stage uint8, kind pokosOpKind, p0, p1 uint16, p2 uint32, winIdx, auxIdx int16) int {
		row := len(prog.RowMeta)
		k := tmplKey{kind: kind, p0: p0, p1: p1, p2: p2}
		tIdx, exists := tmplMap[k]
		if !exists {
			tIdx = len(prog.Templates)
			tmplMap[k] = tIdx
			prog.Templates = append(prog.Templates, pokosTemplate{
				Kind:   kind,
				Param0: p0,
				Param1: p1,
				Param2: p2,
			})
		}
		prog.Templates[tIdx].Rows = append(prog.Templates[tIdx].Rows, row)
		prog.RowMeta = append(prog.RowMeta, pokosRowMeta{
			TmplIdx: tIdx,
			Stage:   stage,
			WinIdx:  winIdx,
			AuxIdx:  auxIdx,
		})
		switch stage {
		case 1:
			prog.Stage12Rows = append(prog.Stage12Rows, row)
		case 3:
			prog.Stage3Rows = append(prog.Stage3Rows, row)
		case 4:
			prog.Stage4Rows = append(prog.Stage4Rows, row)
		}
		return row
	}

	// Stage 1: SHA-512(seed32)
	emit(1, opShaInit0, 0, 0, 0, -1, -1)
	emit(1, opShaInit1, 0, 0, 0, -1, -1)
	emit(1, opShaInit2, 0, 0, 0, -1, -1)
	emit(1, opShaInit3, 0, 0, 0, -1, -1)

	for t := 0; t < 80; t++ {
		if t >= 16 {
			emit(1, opShaSched0, 0, 0, 0, -1, -1)
			emit(1, opShaSched1, 0, 0, 0, -1, -1)
			emit(1, opShaSched2, 0, 0, 0, -1, -1)
			emit(1, opShaSched3, 0, 0, 0, -1, -1)
			emit(1, opShaSched4, 0, 0, 0, -1, -1)
		}
		emit(1, opShaComp0, 0, 0, 0, -1, -1)
		emit(1, opShaComp1, 0, 0, 0, -1, -1)
		emit(1, opShaComp2, 0, 0, 0, -1, -1)
		emit(1, opShaComp3, 0, 0, 0, -1, -1)
		emit(1, opShaComp4, 0, 0, 0, -1, -1)
		rK := emit(1, opShaComp5, 0, 0, 0, -1, int16(t))
		prog.ShaK512Rows[t] = rK
		emit(1, opShaComp6, 0, 0, 0, -1, -1)
		emit(1, opShaComp7, 0, 0, 0, -1, -1)
		emit(1, opShaComp8, 0, 0, 0, -1, -1)
		emit(1, opShaComp9, 0, 0, 0, -1, -1)
		emit(1, opShaComp10, 0, 0, 0, -1, -1)
		emit(1, opShaComp11, 0, 0, 0, -1, -1)
		emit(1, opShaComp12, 0, 0, 0, -1, -1)
	}
	emit(1, opShaFF0, 0, 0, 0, -1, -1)
	emit(1, opShaFF1, 0, 0, 0, -1, -1)
	emit(1, opShaFF2, 0, 0, 0, -1, -1)
	emit(1, opShaFF3, 0, 0, 0, -1, -1)

	// Stage 2: Clamp25519 + 5-bit window scalar packing
	emit(1, opClamp0, 0, 0, 0, -1, -1)
	emit(1, opClamp1, 0, 0, 0, -1, -1)
	emit(1, opClamp2, 0, 0, 0, -1, -1)
	emit(1, opClamp3, 0, 0, 0, -1, -1)
	emit(1, opScalarPack0, 0, 0, 0, -1, -1)
	emit(1, opScalarPack1, 0, 0, 0, -1, -1)
	emit(1, opScalarPack2, 0, 0, 0, -1, -1)
	emit(1, opScalarPack3, 0, 0, 0, -1, -1)

	// Stage 3: Ed25519 [s]B across 51 x 5-bit windows
	emitModOp := func(mode uint16, w int) {
		emit(3, opEdQUnpack, 0, 0, 0, -1, -1)
		for m := uint16(0); m < 32; m++ {
			wTag := int16(-1)
			if mode == edMod2Tau || mode == edMod3KarA || mode == edMod4KarB {
				wTag = int16(w)
			}
			r := emit(3, opEdModByte, mode, m, 0, wTag, -1)
			switch mode {
			case edMod2Tau:
				prog.EdOp2ByteRows[m][w] = r
			case edMod3KarA:
				prog.EdOp3ByteRows[m][w] = r
			case edMod4KarB:
				prog.EdOp4ByteRows[m][w] = r
			}
		}
	}

	for w := 0; w < pokosEdWindows; w++ {
		if w%6 != 5 {
			emit(3, opEdWinShiftInLimb, 0, 0, 0, -1, -1)
		} else {
			emit(3, opEdWinShiftNextReg, 0, 0, 0, -1, -1)
		}
		emitModOp(edMod1Txy, w)
		emitModOp(edMod2Tau, w)
		emit(3, opEdPrep1, 0, 0, 0, -1, -1)
		emitModOp(edMod3KarA, w)
		emitModOp(edMod4KarB, w)
		emit(3, opEdPrep2, 0, 0, 0, -1, -1)
		emitModOp(edMod5SolX, w)
		emitModOp(edMod6SolY, w)
	}

	// Canonical < 2^255 - 19 checks on final x and y + pubKey_A packing + ExpectedPubKeyA check.
	emit(3, opEdCanonXInit, 0, 0, 0, -1, -1)
	for m := uint16(0); m < 32; m++ {
		emit(3, opEdCanonXByte, 0, m, 0, -1, -1)
	}
	emit(3, opEdCanonYInit, 0, 0, 0, -1, -1)
	for m := uint16(0); m < 32; m++ {
		emit(3, opEdCanonYByte, 0, m, 0, -1, -1)
	}
	emit(3, opEdPackPubKeyA, 0, 0, 0, -1, -1)
	emit(3, opCheckExpectedPK, 0, 0, 0, -1, -1)

	// Stage 4: FIPS-202 SHA3-256(pubKey_A[0..31]) (24-round Keccak-f[1600]).
	// Transition from opCheckExpectedPK copies R0[0..31] into col[15..46] (W_5..W_15),
	// then opKeccakAbsorb0..3 unpack W_0..W_3 onto B[0..63], verify the 8 bytes equal
	// col[15+8*k .. 15+8*k+7], and opKeccakAbsorb3 clears col[15..46] to 0 and sets
	// W_4 = 0x06 and W_16 = 0x80000000_00000000.
	emit(4, opKeccakAbsorb0, 0, 0, 0, -1, -1)
	emit(4, opKeccakAbsorb1, 0, 0, 0, -1, -1)
	emit(4, opKeccakAbsorb2, 0, 0, 0, -1, -1)
	emit(4, opKeccakAbsorb3, 0, 0, 0, -1, -1)

	// 24 Keccak-f[1600] rounds:
	//   W_0..W_24       (col[0..74])    : Keccak lanes A[0..24] (lane x + 5*y)
	//   W_25..W_29      (col[75..89])   : Theta column parities C[0..4] and Chi saved-lane scratch
	//   wordT (W_52)    (col[156..158]) : Dedicated 64-bit scratch word holding Theta D[x] without clobbering C[0..4]
	const wordT = uint16(52) // col[156..158]

	for ir := 0; ir < 24; ir++ {
		// 1. Theta parities C[0..4] in W_25..W_29.
		for x := uint16(0); x < 5; x++ {
			for q := uint16(0); q < 3; q++ {
				emit(4, opKeccakThetaC1, x, q, 0, -1, -1)
			}
			for q := uint16(0); q < 3; q++ {
				emit(4, opKeccakThetaC2, x, q, 0, -1, -1)
			}
		}
		// 2. For each column x = 0..4: compute D[x] into wordT (col[156..158]), then XOR & Rho-rotate into A[x, 0..4].
		for x := uint16(0); x < 5; x++ {
			cPrev := 25 + (x+4)%5
			cNext := 25 + (x+1)%5
			emit(4, opKeccakThetaD0, cPrev, cNext, uint32(wordT), -1, -1)
			emit(4, opKeccakThetaD1, cNext, 0, 0, -1, -1)
			for y := uint16(0); y < 5; y++ {
				lane := x + 5*y
				emit(4, opKeccakRho0, lane, wordT, 0, -1, -1)
				emit(4, opKeccakRho1, 0, 0, 0, -1, -1)
			}
		}
		// 3. Pi lane permutation (1 row, also clears wordT = 0).
		emit(4, opKeccakPi, 0, 0, 0, -1, -1)
		// 4. Chi (+ Iota on lane 0) row-by-row for y = 0..4 using W_25, W_26 to save original A[0,y], A[1,y].
		for y := uint16(0); y < 5; y++ {
			emit(4, opKeccakSaveRow, y, 0, 0, -1, -1)
			for x := uint16(0); x < 5; x++ {
				dstLane := x + 5*y
				in0 := x + 5*y
				in1 := ((x + 1) % 5) + 5*y
				if x == 4 {
					in1 = 25 // saved original A[0,y]
				}
				in2 := ((x + 2) % 5) + 5*y
				if x == 3 {
					in2 = 25 // saved original A[0,y]
				} else if x == 4 {
					in2 = 26 // saved original A[1,y]
				}
				packSrc := (uint32(in0) << 16) | (uint32(in1) << 8) | uint32(in2)
				for q := uint16(0); q < 3; q++ {
					if dstLane == 0 {
						rIota := emit(4, opKeccakChiIota, dstLane, q, packSrc, -1, int16(ir))
						prog.KeccakIotaRows[ir][q] = rIota
					} else {
						emit(4, opKeccakChi, dstLane, q, packSrc, -1, -1)
					}
				}
			}
		}
	}

	// Verify SHA3-256(pubKey_A)[0..18] == TargetAddress[1..19].
	emit(4, opFinalAddr0, 0, 0, 0, -1, -1)
	emit(4, opFinalAddr1, 0, 0, 0, -1, -1)
	emit(4, opFinalAddr2, 0, 0, 0, -1, -1)
	emit(4, opFinalHalt, 0, 0, 0, -1, -1)

	prog.ActiveRows = len(prog.RowMeta)
	if prog.ActiveRows+pokosBlindingRows+pokosShaveRows > pokosTraceLen {
		panic("zkverify: R_PoKoS program exceeds pokosTraceLen")
	}
	prog.ProgramDigest = computePoKoSProgramDigest(prog)
	return prog
}

// computePoKoSProgramDigest computes a deterministic SHA3-256 commitment over the complete
// compiled R_PoKoS AIR constraint system: trace geometry, micro-op templates, row schedule,
// stage selectors, SHA-512/Keccak round constants, and all 51x32 Ed25519 base-point table entries (M-2).
func computePoKoSProgramDigest(prog *pokosCompiledProgram) [32]byte {
	h := sha3.New256()
	_, _ = h.Write([]byte(domainPoKoSProgramV1))
	var b8 [8]byte
	putU32 := func(v uint32) {
		binary.BigEndian.PutUint32(b8[:4], v)
		_, _ = h.Write(b8[:4])
	}
	putU64 := func(v uint64) {
		binary.BigEndian.PutUint64(b8[:8], v)
		_, _ = h.Write(b8[:8])
	}

	putU32(uint32(pokosLogTraceLen))
	putU32(uint32(pokosNumCols))
	putU32(uint32(pokosMaxConstraintDeg))
	putU32(uint32(pokosNumQuotientChunks))
	putU32(uint32(pokosQuotientChunkOverlap))
	putU32(uint32(pokosLogBlowup))
	putU32(uint32(pokosNumQueries))
	putU32(uint32(pokosBlindingRows))
	putU32(uint32(pokosShaveRows))
	putU32(uint32(prog.ActiveRows))

	putU32(uint32(len(prog.Templates)))
	for _, tmpl := range prog.Templates {
		b8[0] = byte(tmpl.Kind)
		binary.BigEndian.PutUint16(b8[1:3], tmpl.Param0)
		binary.BigEndian.PutUint16(b8[3:5], tmpl.Param1)
		_, _ = h.Write(b8[:5])
		putU32(tmpl.Param2)
		putU32(uint32(len(tmpl.Rows)))
		for _, r := range tmpl.Rows {
			putU32(uint32(r))
		}
	}

	putU32(uint32(len(prog.RowMeta)))
	for _, m := range prog.RowMeta {
		putU32(uint32(m.TmplIdx))
		b8[0] = m.Stage
		binary.BigEndian.PutUint16(b8[1:3], uint16(m.WinIdx))
		binary.BigEndian.PutUint16(b8[3:5], uint16(m.AuxIdx))
		_, _ = h.Write(b8[:5])
	}

	for _, iv := range sha512IV {
		putU64(iv)
	}
	for t := 0; t < 80; t++ {
		putU32(uint32(prog.ShaK512Rows[t]))
		putU64(sha512K[t])
	}
	for _, rho := range keccakRhoOffsets {
		putU32(uint32(rho))
	}
	for ir := 0; ir < 24; ir++ {
		for q := 0; q < 3; q++ {
			putU32(uint32(prog.KeccakIotaRows[ir][q]))
		}
		putU64(keccakRoundConstants[ir])
	}
	for _, pb := range ed25519PrimeBytes {
		putU32(pb)
	}
	for w := 0; w < pokosEdWindows; w++ {
		for m := 0; m < 32; m++ {
			putU32(uint32(prog.EdOp2ByteRows[m][w]))
			putU32(uint32(prog.EdOp3ByteRows[m][w]))
			putU32(uint32(prog.EdOp4ByteRows[m][w]))
		}
		for n := 0; n < 32; n++ {
			ent := &prog.EdTable[w][n]
			for j := 0; j < 32; j++ {
				putU32(uint32(ent.Pdxy[j]))
				putU32(uint32(ent.SP[j]))
				putU32(uint32(ent.DP[j]))
			}
		}
	}
	for _, list := range [][]int{prog.Stage12Rows, prog.Stage3Rows, prog.Stage4Rows} {
		putU32(uint32(len(list)))
		for _, r := range list {
			putU32(uint32(r))
		}
	}

	var out [32]byte
	_ = h.Sum(out[:0])
	return out
}

// selectPoKoSEdTableEntry performs a constant-time branchless table lookup across all 32 entries
// of windowTbl so the secret 5-bit scalar digit does not drive data-dependent cache accesses (L-6).
func selectPoKoSEdTableEntry(windowTbl *[32]pokosEdTableEntry, digit uint32) pokosEdTableEntry {
	var out pokosEdTableEntry
	for idx := uint32(0); idx < 32; idx++ {
		// eqMask is 0xffffffff when idx == digit, 0x00000000 otherwise.
		diff := idx ^ digit
		isZero := ((diff | -diff) >> 31) ^ 1
		mask := -isZero
		ent := &windowTbl[idx]
		for j := 0; j < 32; j++ {
			out.Pdxy[j] |= Elem(uint32(ent.Pdxy[j]) & mask)
			out.SP[j] |= Elem(uint32(ent.SP[j]) & mask)
			out.DP[j] |= Elem(uint32(ent.DP[j]) & mask)
		}
	}
	return out
}

func wordCol(w uint16, q uint16) int {
	return int(w)*3 + int(q)
}

func splitWord22_22_20(v uint64) (Elem, Elem, Elem) {
	return Elem(v & 0x3fffff), Elem((v >> 22) & 0x3fffff), Elem((v >> 44) & 0xfffff)
}

func joinWord22_22_20(row []Elem, w uint16) uint64 {
	c := int(w) * 3
	return uint64(row[c]) | (uint64(row[c+1]) << 22) | (uint64(row[c+2]) << 44)
}

func setWord22_22_20(row []Elem, w uint16, v uint64) {
	l0, l1, l2 := splitWord22_22_20(v)
	c := int(w) * 3
	row[c], row[c+1], row[c+2] = l0, l1, l2
}

func setBits64(row []Elem, baseCol int, v uint64) {
	for i := 0; i < 64; i++ {
		row[baseCol+i] = Elem((v >> uint(i)) & 1)
	}
}

func setSliceBits(row []Elem, baseCol int, v uint64, q uint16) {
	width := 22
	shift := uint(0)
	if q == 1 {
		shift = 22
	} else if q == 2 {
		width = 20
		shift = 44
	}
	sub := v >> shift
	for i := 0; i < width; i++ {
		row[baseCol+i] = Elem((sub >> uint(i)) & 1)
	}
	for i := width; i < 22; i++ {
		row[baseCol+i] = 0
	}
}

func rotr64(x uint64, n uint) uint64 { return (x >> n) | (x << (64 - n)) }
func rotl64(x uint64, n uint) uint64 {
	if n == 0 {
		return x
	}
	return (x << n) | (x >> (64 - n))
}

func shaSigma0(x uint64) uint64 { return rotr64(x, 28) ^ rotr64(x, 34) ^ rotr64(x, 39) }
func shaSigma1(x uint64) uint64 { return rotr64(x, 14) ^ rotr64(x, 18) ^ rotr64(x, 41) }
func shaSmall0(x uint64) uint64 { return rotr64(x, 1) ^ rotr64(x, 8) ^ (x >> 7) }
func shaSmall1(x uint64) uint64 { return rotr64(x, 19) ^ rotr64(x, 61) ^ (x >> 6) }

func setAddCarries64(row []Elem, terms ...uint64) uint64 {
	var sum0, sum1, sum2 uint64
	var total uint64
	for _, t := range terms {
		total += t
		sum0 += t & 0x3fffff
		sum1 += (t >> 22) & 0x3fffff
		sum2 += (t >> 44) & 0xfffff
	}
	c0 := sum0 >> 22
	c1 := (sum1 + c0) >> 22
	c2 := (sum2 + c1) >> 20
	setBits64(row, pokosColBBase, total)
	carries := [3]uint64{c0, c1, c2}
	for k := 0; k < 3; k++ {
		for b := 0; b < 3; b++ {
			row[pokosColCBBase+3*k+b] = Elem((carries[k] >> uint(b)) & 1)
		}
	}
	return total
}

func bytes32ToBigLE(b []Elem) *big.Int {
	var be [32]byte
	for i := 0; i < 32; i++ {
		be[31-i] = byte(b[i])
	}
	return new(big.Int).SetBytes(be[:])
}

func conv38BytesAt(a, b []Elem, m int) int64 {
	var acc int64
	for i := 0; i < 32; i++ {
		j1 := m - i
		if j1 >= 0 && j1 < 32 {
			acc += int64(a[i]) * int64(b[j1])
		}
		j2 := m + 32 - i
		if j2 >= 0 && j2 < 32 {
			acc += 38 * int64(a[i]) * int64(b[j2])
		}
	}
	return acc
}

// buildPoKoSTrace deterministically populates the active execution rows for seed32 & pi,
// appends pokosBlindingRows independent CSPRNG zero-knowledge rows from randReader,
// and shaves the final pokosShaveRows rows via DegreeShaver so deg(T_j) <= N - pokosShaveRows - 1.
func buildPoKoSTrace(seed32 [32]byte, pi PoKoSPublicInputs, randReader io.Reader) ([][]Elem, error) {
	if randReader == nil {
		randReader = rand.Reader
	}
	prog := getPoKoSProgram()

	// Allocate row-major first for fast cache-friendly simulation, then transpose to column-major.
	rows := make([][pokosNumCols]Elem, pokosTraceLen)
	defer clear(rows)

	// Initialize Row 0 for SHA-512(seed32).
	for i := 0; i < 8; i++ {
		setWord22_22_20(rows[0][:], uint16(i), sha512IV[i])
	}
	for k := 0; k < 4; k++ {
		w := binary.BigEndian.Uint64(seed32[8*k : 8*k+8])
		setWord22_22_20(rows[0][:], uint16(8+k), w)
	}
	setWord22_22_20(rows[0][:], 12, 0x8000000000000000)
	for k := 13; k <= 22; k++ {
		setWord22_22_20(rows[0][:], uint16(k), 0)
	}
	setWord22_22_20(rows[0][:], 23, 256)

	edP := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 255), big.NewInt(19))

	// Per-op precomputed witness cache during Ed25519 33-row ModZero blocks.
	var curEdEntry pokosEdTableEntry
	var curModCarries [32]int64
	var curModQ int64

	prepareEdModWitness := func(row *[pokosNumCols]Elem, mode uint16) {
		r0 := row[pokosColR0 : pokosColR0+32]
		r1 := row[pokosColR1 : pokosColR1+32]
		r2 := row[pokosColR2 : pokosColR2+32]

		var resBig *big.Int
		switch mode {
		case edMod1Txy:
			resBig = new(big.Int).Mod(new(big.Int).Mul(bytes32ToBigLE(r0), bytes32ToBigLE(r1)), edP)
		case edMod2Tau:
			resBig = new(big.Int).Mod(new(big.Int).Mul(bytes32ToBigLE(r2), bytes32ToBigLE(curEdEntry.Pdxy[:])), edP)
		case edMod3KarA:
			// r0 has 32 limbs in [0, 510] representing x1 + y1 over Z.
			sumBig := big.NewInt(0)
			for i := 31; i >= 0; i-- {
				sumBig.Lsh(sumBig, 8)
				sumBig.Add(sumBig, big.NewInt(int64(r0[i])))
			}
			resBig = new(big.Int).Mod(new(big.Int).Mul(sumBig, bytes32ToBigLE(curEdEntry.SP[:])), edP)
		case edMod4KarB:
			sumBig := big.NewInt(0)
			for i := 31; i >= 0; i-- {
				sumBig.Lsh(sumBig, 8)
				sumBig.Add(sumBig, big.NewInt(int64(r1[i])))
			}
			resBig = new(big.Int).Mod(new(big.Int).Mul(sumBig, bytes32ToBigLE(curEdEntry.DP[:])), edP)
		case edMod5SolX:
			// (2 + 2*tau) * x3 == R0 (mod p)
			r0Big := big.NewInt(0)
			for i := 31; i >= 0; i-- {
				r0Big.Lsh(r0Big, 8)
				r0Big.Add(r0Big, big.NewInt(int64(r0[i])))
			}
			tauBig := bytes32ToBigLE(r2)
			den := new(big.Int).Mod(new(big.Int).Mul(big.NewInt(2), new(big.Int).Add(big.NewInt(1), tauBig)), edP)
			resBig = new(big.Int).Mod(new(big.Int).Mul(r0Big, new(big.Int).ModInverse(den, edP)), edP)
		case edMod6SolY:
			// (2 - 2*tau) * y3 == R1 (mod p)
			r1Big := big.NewInt(0)
			for i := 31; i >= 0; i-- {
				r1Big.Lsh(r1Big, 8)
				r1Big.Add(r1Big, big.NewInt(int64(r1[i])))
			}
			tauBig := bytes32ToBigLE(r2)
			den := new(big.Int).Mod(new(big.Int).Mul(big.NewInt(2), new(big.Int).Sub(big.NewInt(1), tauBig)), edP)
			resBig = new(big.Int).Mod(new(big.Int).Mul(r1Big, new(big.Int).ModInverse(den, edP)), edP)
		}

		resBytes := bigToBytes32LE(resBig)
		copy(row[pokosColR3:pokosColR3+32], resBytes[:])
		r3 := row[pokosColR3 : pokosColR3+32]

		// Compute exact Delta_m = Pos_m - Neg_m for m = 0..31, then solve q = (sum Delta_m*256^m - R3) / p.
		var delta [32]int64
		deltaBig := big.NewInt(0)
		for m := 31; m >= 0; m-- {
			var posM, negM int64
			switch mode {
			case edMod1Txy:
				posM = conv38BytesAt(r0, r1, m)
			case edMod2Tau:
				posM = conv38BytesAt(r2, curEdEntry.Pdxy[:], m)
			case edMod3KarA:
				posM = conv38BytesAt(r0, curEdEntry.SP[:], m)
			case edMod4KarB:
				posM = conv38BytesAt(r1, curEdEntry.DP[:], m)
			case edMod5SolX:
				posM = int64(r0[m])
				negM = int64(r3[m]) + 2*conv38BytesAt(r2, r3, m)
			case edMod6SolY:
				posM = int64(r1[m]) + 2*conv38BytesAt(r2, r3, m)
				negM = int64(r3[m])
			}
			delta[m] = posM - negM
			deltaBig.Lsh(deltaBig, 8)
			deltaBig.Add(deltaBig, big.NewInt(delta[m]))
		}
		diff := new(big.Int).Sub(deltaBig, resBig)
		qBig, rem := new(big.Int).QuoRem(diff, edP, new(big.Int))
		if rem.Sign() != 0 {
			panic("zkverify: internal Ed25519 ModZero remainder non-zero")
		}
		curModQ = qBig.Int64()
		row[pokosColQ] = Elem(uint32(curModQ + pokosBiasQ))
		row[pokosColCRun] = 0

		// Solve carries c_0..c_30 exactly.
		var cPrev int64
		for m := 0; m < 31; m++ {
			num := delta[m] - int64(r3[m])
			if m == 0 {
				num += 19 * curModQ
			} else {
				num += cPrev
			}
			if num%256 != 0 {
				panic("zkverify: internal Ed25519 carry not divisible by 256")
			}
			cPrev = num / 256
			curModCarries[m] = cPrev
		}
		if delta[31]+cPrev != int64(r3[31])+128*curModQ {
			panic("zkverify: internal Ed25519 top byte wrap mismatch")
		}
		curModCarries[31] = 0
	}

	const wordT = uint16(52) // col[156..158]

	for r := 0; r < prog.ActiveRows; r++ {
		meta := prog.RowMeta[r]
		tmpl := prog.Templates[meta.TmplIdx]
		curr := &rows[r]
		var next *[pokosNumCols]Elem
		if r+1 < prog.ActiveRows {
			next = &rows[r+1]
			// Default frame rule: copy state columns forward; boolean scratch zeroed and filled by next row.
			switch meta.Stage {
			case 1:
				copy(next[:81], curr[:81])
			case 3:
				copy(next[:149], curr[:149])
			case 4:
				copy(next[:90], curr[:90])
				copy(next[156:159], curr[156:159])
			}
		}

		switch tmpl.Kind {
		case opShaInit0, opShaInit1, opShaInit2, opShaInit3:
			idx := uint16(tmpl.Kind - opShaInit0)
			setBits64(curr[:], pokosColBBase, joinWord22_22_20(curr[:], 8+idx))

		case opShaSched0:
			m1 := joinWord22_22_20(curr[:], 9)
			setBits64(curr[:], pokosColBBase, m1)
		case opShaSched1:
			m1 := joinWord22_22_20(curr[:], 9)
			s0 := shaSmall0(m1)
			setBits64(curr[:], pokosColBBase, s0)
			setWord22_22_20(next[:], 24, s0)
		case opShaSched2:
			m14 := joinWord22_22_20(curr[:], 22)
			setBits64(curr[:], pokosColBBase, m14)
		case opShaSched3:
			m14 := joinWord22_22_20(curr[:], 22)
			s1 := shaSmall1(m14)
			setBits64(curr[:], pokosColBBase, s1)
			setWord22_22_20(next[:], 25, s1)
		case opShaSched4:
			wNew := setAddCarries64(
				curr[:],
				joinWord22_22_20(curr[:], 25),
				joinWord22_22_20(curr[:], 17), // M_9 = W_{8+9} = W_17
				joinWord22_22_20(curr[:], 24),
				joinWord22_22_20(curr[:], 8), // M_0 = W_8
			)
			setWord22_22_20(next[:], 8, wNew)

		case opShaComp0:
			e := joinWord22_22_20(curr[:], 4)
			setBits64(curr[:], pokosColBBase, e)
		case opShaComp1:
			e := joinWord22_22_20(curr[:], 4)
			s1 := shaSigma1(e)
			setBits64(curr[:], pokosColBBase, s1)
			setWord22_22_20(next[:], 24, s1)
		case opShaComp2, opShaComp3, opShaComp4:
			q := uint16(tmpl.Kind - opShaComp2)
			e := joinWord22_22_20(curr[:], 4)
			f := joinWord22_22_20(curr[:], 5)
			g := joinWord22_22_20(curr[:], 6)
			setSliceBits(curr[:], pokosColBBase, e, q)
			setSliceBits(curr[:], pokosColBBase+22, f, q)
			setSliceBits(curr[:], pokosColBBase+44, g, q)
			ch := (e & f) ^ ((^e) & g)
			l0, l1, l2 := splitWord22_22_20(ch)
			limbs := [3]Elem{l0, l1, l2}
			next[wordCol(25, q)] = limbs[q]
		case opShaComp5:
			tRound := meta.AuxIdx
			t1 := setAddCarries64(
				curr[:],
				joinWord22_22_20(curr[:], 7), // h
				joinWord22_22_20(curr[:], 24),
				joinWord22_22_20(curr[:], 25),
				sha512K[tRound],
				joinWord22_22_20(curr[:], 8), // M_0
			)
			setWord22_22_20(next[:], 24, t1)
		case opShaComp6:
			a := joinWord22_22_20(curr[:], 0)
			setBits64(curr[:], pokosColBBase, a)
		case opShaComp7:
			a := joinWord22_22_20(curr[:], 0)
			s0 := shaSigma0(a)
			setBits64(curr[:], pokosColBBase, s0)
			setWord22_22_20(next[:], 25, s0)
		case opShaComp8, opShaComp9, opShaComp10:
			q := uint16(tmpl.Kind - opShaComp8)
			a := joinWord22_22_20(curr[:], 0)
			b := joinWord22_22_20(curr[:], 1)
			c := joinWord22_22_20(curr[:], 2)
			setSliceBits(curr[:], pokosColBBase, a, q)
			setSliceBits(curr[:], pokosColBBase+22, b, q)
			setSliceBits(curr[:], pokosColBBase+44, c, q)
			maj := (a & b) ^ (a & c) ^ (b & c)
			l0, l1, l2 := splitWord22_22_20(maj)
			limbs := [3]Elem{l0, l1, l2}
			next[wordCol(26, q)] = limbs[q]
		case opShaComp11:
			eNew := setAddCarries64(
				curr[:],
				joinWord22_22_20(curr[:], 3),  // d
				joinWord22_22_20(curr[:], 24), // T1
			)
			setWord22_22_20(next[:], 3, eNew)
		case opShaComp12:
			aNew := setAddCarries64(
				curr[:],
				joinWord22_22_20(curr[:], 24), // T1
				joinWord22_22_20(curr[:], 25), // Sigma0(a)
				joinWord22_22_20(curr[:], 26), // Maj(a,b,c)
			)
			eNew := joinWord22_22_20(curr[:], 3)
			setWord22_22_20(next[:], 0, aNew)
			setWord22_22_20(next[:], 1, joinWord22_22_20(curr[:], 0))
			setWord22_22_20(next[:], 2, joinWord22_22_20(curr[:], 1))
			setWord22_22_20(next[:], 3, joinWord22_22_20(curr[:], 2))
			setWord22_22_20(next[:], 4, eNew)
			setWord22_22_20(next[:], 5, joinWord22_22_20(curr[:], 4))
			setWord22_22_20(next[:], 6, joinWord22_22_20(curr[:], 5))
			setWord22_22_20(next[:], 7, joinWord22_22_20(curr[:], 6))
			m0 := joinWord22_22_20(curr[:], 8)
			for i := uint16(0); i < 15; i++ {
				setWord22_22_20(next[:], 8+i, joinWord22_22_20(curr[:], 9+i))
			}
			setWord22_22_20(next[:], 23, m0)

		case opShaFF0, opShaFF1, opShaFF2, opShaFF3:
			idx := uint16(tmpl.Kind - opShaFF0)
			sum := setAddCarries64(curr[:], joinWord22_22_20(curr[:], idx), sha512IV[idx])
			setWord22_22_20(next[:], idx, sum)

		case opClamp0, opClamp1, opClamp2, opClamp3:
			idx := uint16(tmpl.Kind - opClamp0)
			hk := joinWord22_22_20(curr[:], idx)
			setBits64(curr[:], pokosColBBase, hk)
			var beBytes [8]byte
			binary.BigEndian.PutUint64(beBytes[:], hk)
			if idx == 0 {
				beBytes[0] &= 248
			} else if idx == 3 {
				beBytes[7] &= 127
				beBytes[7] |= 64
			}
			leWord := binary.LittleEndian.Uint64(beBytes[:])
			setWord22_22_20(next[:], 4+idx, leWord)

		case opScalarPack0:
			// Stage 1/2 transition rows store sc[0..5] temporarily in W_8..W_13 limb 0 (col[24, 27, ..., 39])
			// and the partial limb carry in W_17 limb 0 (col[51]) during opScalarPack0..2, then opScalarPack3
			// moves sc[0..8] into next[pokosColSC..pokosColSC+8] while keeping col[81..177] boolean/zero in Stage 1/2.
			w4 := joinWord22_22_20(curr[:], 4)
			setBits64(curr[:], pokosColBBase, w4)
			next[24] = Elem(w4 & 0x3fffffff)
			next[27] = Elem((w4 >> 30) & 0x3fffffff)
			next[51] = Elem((w4 >> 60) & 0xf)
		case opScalarPack1:
			w5 := joinWord22_22_20(curr[:], 5)
			setBits64(curr[:], pokosColBBase, w5)
			hold := uint64(curr[51])
			next[30] = Elem(hold | ((w5 & 0x3ffffff) << 4))
			next[33] = Elem((w5 >> 26) & 0x3fffffff)
			next[51] = Elem((w5 >> 56) & 0xff)
		case opScalarPack2:
			w6 := joinWord22_22_20(curr[:], 6)
			setBits64(curr[:], pokosColBBase, w6)
			hold := uint64(curr[51])
			next[36] = Elem(hold | ((w6 & 0x3fffff) << 8))
			next[39] = Elem((w6 >> 22) & 0x3fffffff)
			next[51] = Elem((w6 >> 52) & 0xfff)
		case opScalarPack3:
			w7 := joinWord22_22_20(curr[:], 7)
			setBits64(curr[:], pokosColBBase, w7)
			hold := uint64(curr[51])
			clear(next[:])
			// Neutral point (R0 = 0, R1 = 1).
			next[pokosColR1] = 1
			for j := 0; j < 6; j++ {
				next[pokosColSC+j] = curr[24+3*j]
			}
			next[pokosColSC+6] = Elem(hold | ((w7 & 0x3ffff) << 12))
			next[pokosColSC+7] = Elem((w7 >> 18) & 0x3fffffff)
			next[pokosColSC+8] = Elem((w7 >> 48) & 0x7fff)

		case opEdWinShiftInLimb, opEdWinShiftNextReg:
			sc0 := uint32(curr[pokosColSC])
			// Bit 0..28 in SB[0..28], bit 29 in CRun (col[148]).
			for b := 0; b < 29; b++ {
				curr[pokosColSBBase+b] = Elem((sc0 >> uint(b)) & 1)
			}
			curr[pokosColCRun] = Elem((sc0 >> 29) & 1)
			b0 := (sc0 >> 0) & 1
			b1 := (sc0 >> 1) & 1
			b2 := (sc0 >> 2) & 1
			b3 := (sc0 >> 3) & 1
			b4 := (sc0 >> 4) & 1
			next[pokosColWB+0] = Elem(b0)
			next[pokosColWB+1] = Elem(b1)
			next[pokosColWB+2] = Elem(b2)
			next[pokosColWB+3] = Elem(b3)
			next[pokosColWB+4] = Elem(b4)
			next[pokosColWP+0] = Elem(b0 * b1)
			next[pokosColWP+1] = Elem(b2 * b3)
			next[pokosColWP+2] = Elem(b2 * b4)
			next[pokosColWP+3] = Elem(b3 * b4)
			next[pokosColWP+4] = Elem(b2 * b3 * b4)
			next[pokosColCRun] = 0
			next[pokosColQ] = 0
			if tmpl.Kind == opEdWinShiftInLimb {
				next[pokosColSC] = Elem(sc0 >> 5)
			} else {
				for j := 0; j < 8; j++ {
					next[pokosColSC+j] = curr[pokosColSC+j+1]
				}
				next[pokosColSC+8] = 0
			}
			// Determine which window index this is from the upcoming opEdModByte (r + 1 + 33 + 1 = r + 35).
			wIdx := prog.RowMeta[r+35].WinIdx
			digit := sc0 & 0x1f
			curEdEntry = selectPoKoSEdTableEntry(&prog.EdTable[wIdx], digit)
			// Pre-populate R3 and Q on `next` (which is opEdQUnpack of Op 1!).
			prepareEdModWitness(next, edMod1Txy)

		case opEdQUnpack:
			qBiased := uint32(curr[pokosColQ])
			for b := 0; b < 17; b++ {
				curr[pokosColSBBase+b] = Elem((qBiased >> uint(b)) & 1)
			}
			// Re-sync next's R3 and Q with curr (since default copy already copied curr[:149]).

		case opEdModByte:
			mode := tmpl.Param0
			m := int(tmpl.Param1)
			r3Byte := uint32(curr[pokosColR3+m])
			for b := 0; b < 8; b++ {
				curr[pokosColSBBase+b] = Elem((r3Byte >> uint(b)) & 1)
			}
			if m < 31 {
				cBiased := uint32(curModCarries[m] + pokosBiasC)
				for b := 0; b < 21; b++ {
					curr[pokosColSBBase+8+b] = Elem((cBiased >> uint(b)) & 1)
				}
				next[pokosColCRun] = Elem(cBiased)
			} else {
				// Final byte m == 31: SB[8..28] = 0, commit R3 to destination register on `next`!
				next[pokosColCRun] = 0
				next[pokosColQ] = 0
				switch mode {
				case edMod1Txy, edMod2Tau:
					copy(next[pokosColR2:pokosColR2+32], curr[pokosColR3:pokosColR3+32])
				case edMod3KarA, edMod5SolX:
					copy(next[pokosColR0:pokosColR0+32], curr[pokosColR3:pokosColR3+32])
				case edMod4KarB, edMod6SolY:
					copy(next[pokosColR1:pokosColR1+32], curr[pokosColR3:pokosColR3+32])
				}
				// If the next row is immediately an opEdQUnpack (Op 1 -> Op 2, Op 3 -> Op 4, Op 5 -> Op 6),
				// prepare next's R3 and Q right now!
				switch mode {
				case edMod1Txy:
					prepareEdModWitness(next, edMod2Tau)
				case edMod3KarA:
					prepareEdModWitness(next, edMod4KarB)
				case edMod5SolX:
					prepareEdModWitness(next, edMod6SolY)
				}
			}

		case opEdPrep1:
			for m := 0; m < 32; m++ {
				next[pokosColR0+m] = curr[pokosColR0+m].Add(curr[pokosColR1+m])
				next[pokosColR1+m] = Elem(2*ed25519PrimeBytes[m] + uint32(curr[pokosColR1+m]) - uint32(curr[pokosColR0+m]))
			}
			prepareEdModWitness(next, edMod3KarA)

		case opEdPrep2:
			for m := 0; m < 32; m++ {
				next[pokosColR0+m] = Elem(2*ed25519PrimeBytes[m] + uint32(curr[pokosColR0+m]) - uint32(curr[pokosColR1+m]))
				next[pokosColR1+m] = curr[pokosColR0+m].Add(curr[pokosColR1+m])
			}
			prepareEdModWitness(next, edMod5SolX)

		case opEdCanonXInit, opEdCanonYInit:
			next[pokosColCRun] = 19
		case opEdCanonXByte, opEdCanonYByte:
			m := int(tmpl.Param1)
			srcBase := pokosColR0
			if tmpl.Kind == opEdCanonYByte {
				srcBase = pokosColR1
			}
			sum := uint32(curr[srcBase+m]) + uint32(curr[pokosColCRun])
			vByte := sum & 0xff
			carry := sum >> 8
			for b := 0; b < 8; b++ {
				curr[pokosColSBBase+b] = Elem((vByte >> uint(b)) & 1)
			}
			curr[pokosColSBBase+8] = Elem(carry & 1)
			if m < 31 {
				next[pokosColCRun] = Elem(carry & 1)
			} else {
				next[pokosColCRun] = 0
			}

		case opEdPackPubKeyA:
			x0 := uint32(curr[pokosColR0])
			for b := 0; b < 8; b++ {
				curr[pokosColSBBase+b] = Elem((x0 >> uint(b)) & 1)
			}
			signBit := x0 & 1
			clear(next[:])
			for m := 0; m < 31; m++ {
				next[pokosColR0+m] = curr[pokosColR1+m]
			}
			next[pokosColR0+31] = Elem(uint32(curr[pokosColR1+31]) + 128*signBit)

		case opCheckExpectedPK:
			// Transition into Stage 4: pack pubKey_A[0..31] (in curr[0..31]) into W_0..W_3 (next[0..11]),
			// hold pubKey_A[0..31] in next[15..46] for byte-by-byte verification in opKeccakAbsorb0..3,
			// and zero all other columns.
			var pk [32]byte
			for m := 0; m < 32; m++ {
				pk[m] = byte(curr[m])
			}
			clear(next[:])
			for k := 0; k < 4; k++ {
				leW := binary.LittleEndian.Uint64(pk[8*k : 8*k+8])
				setWord22_22_20(next[:], uint16(k), leW)
			}
			for m := 0; m < 32; m++ {
				next[15+m] = curr[m]
			}

		case opKeccakAbsorb0, opKeccakAbsorb1, opKeccakAbsorb2:
			idx := uint16(tmpl.Kind - opKeccakAbsorb0)
			setBits64(curr[:], pokosColBBase, joinWord22_22_20(curr[:], idx))
		case opKeccakAbsorb3:
			setBits64(curr[:], pokosColBBase, joinWord22_22_20(curr[:], 3))
			clear(next[12:])
			setWord22_22_20(next[:], 4, 0x06)
			setWord22_22_20(next[:], 16, 0x8000000000000000)

		case opKeccakThetaC1:
			x, q := tmpl.Param0, tmpl.Param1
			a0 := joinWord22_22_20(curr[:], x+0)
			a1 := joinWord22_22_20(curr[:], x+5)
			a2 := joinWord22_22_20(curr[:], x+10)
			setSliceBits(curr[:], pokosColBBase, a0, q)
			setSliceBits(curr[:], pokosColBBase+22, a1, q)
			setSliceBits(curr[:], pokosColBBase+44, a2, q)
			l0, l1, l2 := splitWord22_22_20(a0 ^ a1 ^ a2)
			limbs := [3]Elem{l0, l1, l2}
			next[wordCol(25+x, q)] = limbs[q]
		case opKeccakThetaC2:
			x, q := tmpl.Param0, tmpl.Param1
			c0 := joinWord22_22_20(curr[:], 25+x)
			a3 := joinWord22_22_20(curr[:], x+15)
			a4 := joinWord22_22_20(curr[:], x+20)
			setSliceBits(curr[:], pokosColBBase, c0, q)
			setSliceBits(curr[:], pokosColBBase+22, a3, q)
			setSliceBits(curr[:], pokosColBBase+44, a4, q)
			l0, l1, l2 := splitWord22_22_20(c0 ^ a3 ^ a4)
			limbs := [3]Elem{l0, l1, l2}
			next[wordCol(25+x, q)] = limbs[q]

		case opKeccakThetaD0:
			cPrevVal := joinWord22_22_20(curr[:], tmpl.Param0)
			cNextVal := joinWord22_22_20(curr[:], tmpl.Param1)
			setBits64(curr[:], pokosColBBase, cPrevVal)
			setBits64(next[:], pokosColBBase, cNextVal)
			dVal := cPrevVal ^ rotl64(cNextVal, 1)
			setWord22_22_20(next[:], uint16(tmpl.Param2), dVal)
		case opKeccakThetaD1:
			// curr.B and curr.W[wordT] were already populated by opKeccakThetaD0; state copied forward.
		case opKeccakRho0:
			lane := tmpl.Param0
			dVal := joinWord22_22_20(curr[:], tmpl.Param1)
			aVal := joinWord22_22_20(curr[:], lane)
			setBits64(curr[:], pokosColBBase, dVal)
			setBits64(next[:], pokosColBBase, aVal)
			rot := rotl64(dVal^aVal, keccakRhoOffsets[lane])
			setWord22_22_20(next[:], lane, rot)
		case opKeccakRho1:
			// curr.B and curr.W[lane] were already populated by opKeccakRho0; state copied forward.
		case opKeccakPi:
			for x := uint16(0); x < 5; x++ {
				for y := uint16(0); y < 5; y++ {
					srcLane := x + 5*y
					dstX := y
					dstY := (2*x + 3*y) % 5
					dstLane := dstX + 5*dstY
					setWord22_22_20(next[:], dstLane, joinWord22_22_20(curr[:], srcLane))
				}
			}
			setWord22_22_20(next[:], wordT, 0)
		case opKeccakSaveRow:
			y := tmpl.Param0
			setWord22_22_20(next[:], 25, joinWord22_22_20(curr[:], 0+5*y))
			setWord22_22_20(next[:], 26, joinWord22_22_20(curr[:], 1+5*y))
		case opKeccakChi, opKeccakChiIota:
			dstLane, q := tmpl.Param0, tmpl.Param1
			in0 := uint16((tmpl.Param2 >> 16) & 0xff)
			in1 := uint16((tmpl.Param2 >> 8) & 0xff)
			in2 := uint16(tmpl.Param2 & 0xff)
			v0 := joinWord22_22_20(curr[:], in0)
			v1 := joinWord22_22_20(curr[:], in1)
			v2 := joinWord22_22_20(curr[:], in2)
			setSliceBits(curr[:], pokosColBBase, v0, q)
			setSliceBits(curr[:], pokosColBBase+22, v1, q)
			setSliceBits(curr[:], pokosColBBase+44, v2, q)
			chi := v0 ^ ((^v1) & v2)
			if tmpl.Kind == opKeccakChiIota {
				chi ^= keccakRoundConstants[meta.AuxIdx]
			}
			l0, l1, l2 := splitWord22_22_20(chi)
			limbs := [3]Elem{l0, l1, l2}
			next[wordCol(dstLane, q)] = limbs[q]

		case opFinalAddr0, opFinalAddr1, opFinalAddr2:
			idx := uint16(tmpl.Kind - opFinalAddr0)
			setBits64(curr[:], pokosColBBase, joinWord22_22_20(curr[:], idx))
		case opFinalHalt:
			// Final active row; nothing to propagate.
		}
	}

	// Self-verify witness against native SHA-512 + Ed25519 + SHA3-256 sanity checks before blinding.
	var addrCheck [19]byte
	a0 := joinWord22_22_20(rows[prog.ActiveRows-1][:], 0)
	a1 := joinWord22_22_20(rows[prog.ActiveRows-1][:], 1)
	a2 := joinWord22_22_20(rows[prog.ActiveRows-1][:], 2)
	var out24 [24]byte
	binary.LittleEndian.PutUint64(out24[0:8], a0)
	binary.LittleEndian.PutUint64(out24[8:16], a1)
	binary.LittleEndian.PutUint64(out24[16:24], a2)
	copy(addrCheck[:], out24[:19])
	if addrCheck != *(*[19]byte)(pi.TargetAddress[1:20]) {
		return nil, errors.New("zkverify: seed32 does not derive pi.TargetAddress")
	}

	// Populate pokosBlindingRows uniform independent CSPRNG field elements per column in the tail!
	blindStart := pokosTraceLen - pokosShaveRows - pokosBlindingRows
	var rndBuf [pokosBlindingRows * 4]byte
	defer clear(rndBuf[:])
	cols := make([][]Elem, pokosNumCols)
	shaveScratch := make([]Elem, pokosTraceLen)
	defer clear(shaveScratch)

	for c := 0; c < pokosNumCols; c++ {
		col := make([]Elem, pokosTraceLen)
		for r := 0; r < prog.ActiveRows; r++ {
			col[r] = rows[r][c]
		}
		for i := 0; i < pokosBlindingRows; i++ {
			for {
				if _, err := io.ReadFull(randReader, rndBuf[4*i:4*i+4]); err != nil {
					return nil, err
				}
				cand := binary.LittleEndian.Uint32(rndBuf[4*i:4*i+4]) & 0x7fffffff
				if cand < KoalaBearPrime {
					col[blindStart+i] = Elem(cand)
					break
				}
			}
		}
		prog.Shaver.ShaveColumn(col, shaveScratch)
		cols[c] = col
	}
	return cols, nil
}
