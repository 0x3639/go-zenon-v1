package zkverify

import (
	"crypto/rand"
	"crypto/sha3"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"io"
	"sync"
)

// PoKoSPublicInputs holds the canonical public inputs for R_PoKoS (circuitId = 0x01, ZNN-IMP-PQ-V1 §4.1).
//
// Security Ceiling Note (L-9):
//   - When HasExposedPK == 0x01 (EXPOSED), R_PoKoS binds the full 32-byte ExpectedPubKeyA (256-bit
//     classical / ~128-bit Grover preimage target on seed32 -> SHA-512 -> [s]B == ExpectedPubKeyA).
//   - When HasExposedPK == 0x00 (UNEXPOSED), legacy Zenon 0x00 addresses retain only 19 bytes (152 bits)
//     of SHA3-256(pubKey_A), imposing an inherent 2^152 classical / ~2^76 Grover preimage ceiling from
//     the legacy address format itself. Consensus validation (AuthRegistryContract) MUST enforce
//     HasExposedPK == 0x01 whenever TargetAddress's Ed25519 public key has ever appeared on chain.
type PoKoSPublicInputs struct {
	GenesisHash     [32]byte
	ChainIdentifier uint64
	TargetAddress   [20]byte // TargetAddress[0] MUST be 0x00 (legacy Ed25519 user address class)
	HasExposedPK    uint8    // 0x00 (UNEXPOSED) or 0x01 (EXPOSED)
	ExpectedPubKeyA [32]byte // [32]byte{0} iff HasExposedPK == 0x00; exact 32B Ed25519 PK iff 0x01
	PopDigest       [32]byte // SHA3-256 of exact 179B zenon-auth-pop:v3 preimage
}

// ValidatePoKoSPublicInputs checks structural validity of PoKoSPublicInputs.
func ValidatePoKoSPublicInputs(pi PoKoSPublicInputs) bool {
	if pi.TargetAddress[0] != 0x00 {
		return false
	}
	switch pi.HasExposedPK {
	case 0x00:
		return pi.ExpectedPubKeyA == ([32]byte{})
	case 0x01:
		return true
	default:
		return false
	}
}

// EncodePoKoSPublicInputs serializes PoKoSPublicInputs into its exact 125-byte canonical preimage.
func EncodePoKoSPublicInputs(pi PoKoSPublicInputs) ([RawPoKoSPublicInputsLen]byte, error) {
	var out [RawPoKoSPublicInputsLen]byte
	if !ValidatePoKoSPublicInputs(pi) {
		return out, ErrInvalidPublicInputs
	}
	copy(out[0:32], pi.GenesisHash[:])
	binary.BigEndian.PutUint64(out[32:40], pi.ChainIdentifier)
	copy(out[40:60], pi.TargetAddress[:])
	out[60] = pi.HasExposedPK
	copy(out[61:93], pi.ExpectedPubKeyA[:])
	copy(out[93:125], pi.PopDigest[:])
	return out, nil
}

// DecodePoKoSPublicInputs parses and validates a 125-byte raw R_PoKoS public-input slice (0 allocs).
func DecodePoKoSPublicInputs(raw []byte) (PoKoSPublicInputs, bool) {
	var pi PoKoSPublicInputs
	if len(raw) != RawPoKoSPublicInputsLen {
		return pi, false
	}
	copy(pi.GenesisHash[:], raw[0:32])
	pi.ChainIdentifier = binary.BigEndian.Uint64(raw[32:40])
	copy(pi.TargetAddress[:], raw[40:60])
	pi.HasExposedPK = raw[60]
	copy(pi.ExpectedPubKeyA[:], raw[61:93])
	copy(pi.PopDigest[:], raw[93:125])
	if !ValidatePoKoSPublicInputs(pi) {
		return PoKoSPublicInputs{}, false
	}
	return pi, true
}

func validateRawPoKoSPublicInputs(raw []byte) bool {
	_, ok := DecodePoKoSPublicInputs(raw)
	return ok
}

// ComputePoKoSPublicInputsDigest computes SHA3-256("zenon-pokos-pi:v3" || rawPI[125]).
func ComputePoKoSPublicInputsDigest(pi PoKoSPublicInputs) ([32]byte, error) {
	raw, err := EncodePoKoSPublicInputs(pi)
	if err != nil {
		return [32]byte{}, err
	}
	h := sha3.New256()
	_, _ = h.Write([]byte(DomainPoKoSPublicInputsV3))
	_, _ = h.Write(raw[:])
	var out [32]byte
	_ = h.Sum(out[:0])
	return out, nil
}

var (
	vkeyRPoKoSOnce   sync.Once
	vkeyRPoKoSDesc   *VKDescriptor
	vkeyRPoKoSCommit [32]byte
)

func newPoKoSVKDescriptor(grindingBits uint8) *VKDescriptor {
	prog := getPoKoSProgram()
	return &VKDescriptor{
		CircuitID:            CircuitIDRPoKoSV1,
		LogTraceLen:          pokosLogTraceLen,
		NumCols:              pokosNumCols,
		MaxConstraintDeg:     pokosMaxConstraintDeg,
		NumQuotientChunks:    pokosNumQuotientChunks,
		QuotientChunkOverlap: pokosQuotientChunkOverlap,
		LogBlowup:            pokosLogBlowup,
		NumQueries:           pokosNumQueries,
		GrindingBits:         grindingBits,
		FoldingFactors:       []uint8{1, 3, 3},
		PublicInputDomain:    DomainPoKoSPublicInputsV3,
		RawPublicInputsLen:   RawPoKoSPublicInputsLen,
		AIRTag:               "zenon-r-pokos-ed25519-sha512-sha3:v1",
		ConstraintSystemHash: prog.ProgramDigest,
		ValidatePublicInputs: validateRawPoKoSPublicInputs,
		EvalAIR:              evalPoKoSAIR,
		EvalAIRCoset:         evalPoKoSAIRCoset,
	}
}

// ExpectedVKeyCommitmentRPoKoSV1Hex pins the canonical consensus 32-byte commitment for VKeyRPoKoSV1
// (including the full compiled R_PoKoS constraint-system digest, M-2).
const ExpectedVKeyCommitmentRPoKoSV1Hex = "6351ebabcddf45393dd35a6e8cdfeb1e1a93249567ccc499af88fc78d1bebf3c"

// ExpectedPoKoSConstraintCount and ExpectedPoKoSGateSemanticsDigestHex pin the exact gate-equation
// semantics of evalPoKoSConstraintsCore / evalPoKoSConstraintsExt at startup (LOW-1), ensuring any
// modification to pokos_eval.go fails closed immediately even if schedule tables are unchanged.
const (
	ExpectedPoKoSConstraintCount        = 58147
	ExpectedPoKoSGateSemanticsDigestHex = "062c2aee1f7f3557db2d1d46802b07b7f0c301df44a26399ee956a8e2988d13f"
)

// computePoKoSGateSemanticsDigest evaluates both the base-field constraint vector and full KoalaBear^8
// aggregated constraint polynomial at deterministic SHAKE256-derived probe points across HasExposedPK in {0, 1}.
func computePoKoSGateSemanticsDigest(prog *pokosCompiledProgram) (int, [32]byte) {
	sh := sha3.NewSHAKE256()
	_, _ = sh.Write([]byte("zenon-r-pokos-gate-sem:v1"))
	rng := newBufferedFieldRNG(sh)

	mustElem := func() Elem {
		e, _ := rng.nextElem()
		return e
	}
	mustExt := func() ExtElem {
		e, _ := rng.nextExtElem()
		return e
	}

	numTmpls := len(prog.Templates)
	currBase := make([]ExtElem, pokosNumCols)
	nextBase := make([]ExtElem, pokosNumCols)
	currExt := make([]ExtElem, pokosNumCols)
	nextExt := make([]ExtElem, pokosNumCols)
	for c := 0; c < pokosNumCols; c++ {
		currBase[c] = ExtFromBase(mustElem())
		nextBase[c] = ExtFromBase(mustElem())
		currExt[c] = mustExt()
		nextExt[c] = mustExt()
	}
	selsBase := make([]ExtElem, numTmpls)
	selsExt := make([]ExtElem, numTmpls)
	for t := 0; t < numTmpls; t++ {
		selsBase[t] = ExtFromBase(mustElem())
		selsExt[t] = mustExt()
	}
	var preBase, preExt pokosEvalPrecomp
	preBase.SelStage12 = ExtFromBase(mustElem())
	preBase.SelStage3 = ExtFromBase(mustElem())
	preBase.SelStage4 = ExtFromBase(mustElem())
	preExt.SelStage12 = mustExt()
	preExt.SelStage3 = mustExt()
	preExt.SelStage4 = mustExt()
	for q := 0; q < 3; q++ {
		preBase.ShaK512Limbs[q] = ExtFromBase(mustElem())
		preExt.ShaK512Limbs[q] = mustExt()
	}
	for b := 0; b < 7; b++ {
		preBase.KeccakIotaBits[b] = ExtFromBase(mustElem())
		preExt.KeccakIotaBits[b] = mustExt()
	}
	for w := 0; w < pokosEdWindows; w++ {
		preBase.WinOp2[w] = ExtFromBase(mustElem())
		preBase.WinOp3[w] = ExtFromBase(mustElem())
		preBase.WinOp4[w] = ExtFromBase(mustElem())
		preExt.WinOp2[w] = mustExt()
		preExt.WinOp3[w] = mustExt()
		preExt.WinOp4[w] = mustExt()
	}
	alpha := mustExt()

	var pi0, pi1 PoKoSPublicInputs
	_ = rng.readBytes(pi0.TargetAddress[1:])
	pi1 = pi0
	pi1.HasExposedPK = 1
	_ = rng.readBytes(pi1.ExpectedPubKeyA[:])

	_, baseVec := evalPoKoSConstraintsCore(prog, currBase, nextBase, selsBase, &preBase, alpha, pi1, make([]Elem, 0, ExpectedPoKoSConstraintCount))
	accExt0 := evalPoKoSConstraintsExt(prog, currExt, nextExt, selsExt, &preExt, alpha, pi0)
	accExt1 := evalPoKoSConstraintsExt(prog, currExt, nextExt, selsExt, &preExt, alpha, pi1)

	h := sha3.New256()
	_, _ = h.Write([]byte("zenon-r-pokos-gate-digest:v1"))
	var b32 [32]byte
	binary.BigEndian.PutUint32(b32[:4], uint32(len(baseVec)))
	_, _ = h.Write(b32[:4])
	for _, v := range baseVec {
		binary.LittleEndian.PutUint32(b32[:4], uint32(v))
		_, _ = h.Write(b32[:4])
	}
	EncodeExtElemLE(b32[:], accExt0)
	_, _ = h.Write(b32[:])
	EncodeExtElemLE(b32[:], accExt1)
	_, _ = h.Write(b32[:])

	var out [32]byte
	_ = h.Sum(out[:0])
	return len(baseVec), out
}

func initPoKoSVK() {
	vkeyRPoKoSOnce.Do(func() {
		prog := getPoKoSProgram()
		cCount, gateDigest := computePoKoSGateSemanticsDigest(prog)
		if cCount != ExpectedPoKoSConstraintCount {
			panic("zkverify: R_PoKoS constraint count drifted from ExpectedPoKoSConstraintCount")
		}
		if ExpectedPoKoSGateSemanticsDigestHex != "" && hex.EncodeToString(gateDigest[:]) != ExpectedPoKoSGateSemanticsDigestHex {
			panic("zkverify: R_PoKoS gate semantics drifted from pinned ExpectedPoKoSGateSemanticsDigestHex: got " + hex.EncodeToString(gateDigest[:]))
		}
		desc := newPoKoSVKDescriptor(MinConsensusGrindingBits)
		commit, err := RegisterVKDescriptor(desc)
		if err != nil && !errors.Is(err, ErrDuplicateVKCommitment) {
			panic("zkverify: failed to register VKeyRPoKoSV1: " + err.Error())
		}
		if errors.Is(err, ErrDuplicateVKCommitment) {
			commit, _ = ComputeVKeyCommitment(desc)
		}
		if ExpectedVKeyCommitmentRPoKoSV1Hex != "" && hex.EncodeToString(commit[:]) != ExpectedVKeyCommitmentRPoKoSV1Hex {
			panic("zkverify: VKeyRPoKoSV1 commitment drifted from pinned ExpectedVKeyCommitmentRPoKoSV1Hex: got " + hex.EncodeToString(commit[:]))
		}
		vkeyRPoKoSDesc = desc
		vkeyRPoKoSCommit = commit
	})
}

func init() {
	initPoKoSVK()
}

// VKeyRPoKoSV1 returns a defensive copy of the consensus R_PoKoS VKDescriptor (GrindingBits = 32).
func VKeyRPoKoSV1() *VKDescriptor {
	initPoKoSVK()
	return cloneVKDescriptor(vkeyRPoKoSDesc)
}

// VKeyCommitmentRPoKoSV1 returns the canonical 32-byte commitment for VKeyRPoKoSV1.
func VKeyCommitmentRPoKoSV1() [32]byte {
	initPoKoSVK()
	return vkeyRPoKoSCommit
}

// ProvePoKoSV1 generates a full 32-bit-ground, statistical-zero-knowledge WHIR-SHA3-v1 / DEEP-FRI
// proof for R_PoKoS. Note (L-6, NIT-5): witness generation runs exclusively on the local client/wallet
// side (never on consensus validators), uses constant-time branchless EdTable window selection, and
// zeroizes primary row/column/polynomial/salt buffers on exit (Go math/big temporaries used during
// Stage-3 mod-(2^255-19) witness division remain GC-managed in the local client process).
func ProvePoKoSV1(seed32 [32]byte, pi PoKoSPublicInputs) ([]byte, error) {
	initPoKoSVK()
	return provePoKoSWithVK(seed32, pi, vkeyRPoKoSDesc, vkeyRPoKoSCommit, rand.Reader)
}

func provePoKoSWithVK(
	seed32 [32]byte,
	pi PoKoSPublicInputs,
	vk *VKDescriptor,
	vkeyCommit [32]byte,
	randReader io.Reader,
) ([]byte, error) {
	rawPI, err := EncodePoKoSPublicInputs(pi)
	if err != nil {
		return nil, err
	}
	traceCols, err := buildPoKoSTrace(seed32, pi, randReader)
	if err != nil {
		return nil, err
	}
	defer func() {
		for i := range traceCols {
			clear(traceCols[i])
		}
	}()
	return proveWHIRStarkV1WithRand(vk, vkeyCommit, rawPI[:], traceCols, randReader)
}

// pokosEvalPrecomp holds pre-evaluated selector and dynamic-constant polynomials at a single evaluation point.
type pokosEvalPrecomp struct {
	SelStage12 ExtElem
	SelStage3  ExtElem
	SelStage4  ExtElem

	ShaK512Limbs   [3]ExtElem // dynamic SHA-512 round constant limbs on opShaComp5
	KeccakIotaBits [7]ExtElem // dynamic Keccak RC[ir] bits {0, 1, 3, 7, 15, 31, 63} on opKeccakChiIota

	WinOp2 [pokosEdWindows]ExtElem
	WinOp3 [pokosEdWindows]ExtElem
	WinOp4 [pokosEdWindows]ExtElem
}

// evalPoKoSAIR evaluates the aggregated R_PoKoS AIR polynomial C(z) at OOD point z with 0 heap allocations.
func evalPoKoSAIR(
	z ExtElem,
	traceCurr []ExtElem,
	traceNext []ExtElem,
	alpha ExtElem,
	rawPublicInputs []byte,
	scratchBuf []byte,
) (ExtElem, bool) {
	if len(traceCurr) != pokosNumCols || len(traceNext) != pokosNumCols {
		return ExtElem{}, false
	}
	pi, ok := DecodePoKoSPublicInputs(rawPublicInputs)
	if !ok {
		return ExtElem{}, false
	}
	prog := getPoKoSProgram()

	var kb KummerBarycentric
	if !InitKummerBarycentric(&kb, z, pokosLogTraceLen) {
		return ExtElem{}, false
	}

	arena := NewArenaAlloc(scratchBuf)
	numActive := prog.ActiveRows
	mz, ok := arena.AllocElems(numActive)
	if !ok {
		return ExtElem{}, false
	}
	scratch, ok := arena.AllocElems(numActive)
	if !ok {
		return ExtElem{}, false
	}

	x := Elem(1)
	for r := 0; r < numActive; r++ {
		mz[r] = kb.EvalMz(x)
		x = x.Mul(kb.Omega)
	}
	// Invert mz in-place (BatchInvBase supports dst aliasing src!).
	if !BatchInvBase(mz, mz, scratch) {
		return ExtElem{}, false
	}
	// Reuse scratch to store x_r = omega^r for O(1) random row access.
	xPows := scratch
	x = Elem(1)
	for r := 0; r < numActive; r++ {
		xPows[r] = x
		x = x.Mul(kb.Omega)
	}

	// Allocate template selectors inside arena (freed on return by VerifyWHIRStarkV1).
	numTmpls := len(prog.Templates)
	tmplSels, ok := arena.AllocExtElems(numTmpls)
	if !ok {
		return ExtElem{}, false
	}
	var pre pokosEvalPrecomp

	// Helper summing L_r(z) over a list of rows using base-field Kummer accumulation (8 ScaleBase ops total!).
	sumLagrangeRows := func(rowList []int) ExtElem {
		var sums [8]Elem
		for _, r := range rowList {
			xr := xPows[r]
			cur := xr.Mul(mz[r])
			for d := 0; d < 8; d++ {
				sums[d] = sums[d].Add(cur)
				cur = cur.Mul(xr)
			}
		}
		var acc ExtElem
		for d := 0; d < 8; d++ {
			acc = acc.Add(kb.Adj[d].ScaleBase(sums[d]))
		}
		return kb.ScaleZHN.Mul(acc)
	}

	sumWeightedRows := func(rows []int, weights func(idx int) Elem) ExtElem {
		var sums [8]Elem
		for idx, r := range rows {
			w := weights(idx)
			if w == 0 {
				continue
			}
			xr := xPows[r]
			cur := xr.Mul(mz[r]).Mul(w)
			for d := 0; d < 8; d++ {
				sums[d] = sums[d].Add(cur)
				cur = cur.Mul(xr)
			}
		}
		var acc ExtElem
		for d := 0; d < 8; d++ {
			acc = acc.Add(kb.Adj[d].ScaleBase(sums[d]))
		}
		return kb.ScaleZHN.Mul(acc)
	}

	for t := 0; t < numTmpls; t++ {
		tmplSels[t] = sumLagrangeRows(prog.Templates[t].Rows)
	}
	pre.SelStage12 = sumLagrangeRows(prog.Stage12Rows)
	pre.SelStage3 = sumLagrangeRows(prog.Stage3Rows)
	pre.SelStage4 = sumLagrangeRows(prog.Stage4Rows)

	// SHA-512 dynamic round constants K512[0..79].
	kRows := prog.ShaK512Rows[:]
	for q := 0; q < 3; q++ {
		qIdx := q
		pre.ShaK512Limbs[q] = sumWeightedRows(kRows, func(t int) Elem {
			l0, l1, l2 := splitWord22_22_20(sha512K[t])
			return [3]Elem{l0, l1, l2}[qIdx]
		})
	}

	// Keccak Iota dynamic round constant bits {0, 1, 3, 7, 15, 31, 63} across RC[0..23].
	rcBitPositions := [7]struct {
		q   int
		bit uint
	}{
		{0, 0}, {0, 1}, {0, 3}, {0, 7}, {0, 15},
		{1, 31},
		{2, 63},
	}
	for bIdx, spec := range rcBitPositions {
		var iRows [24]int
		for ir := 0; ir < 24; ir++ {
			iRows[ir] = prog.KeccakIotaRows[ir][spec.q]
		}
		bitPos := spec.bit
		pre.KeccakIotaBits[bIdx] = sumWeightedRows(iRows[:], func(ir int) Elem {
			return Elem((keccakRoundConstants[ir] >> bitPos) & 1)
		})
	}

	// Ed25519 window selector sums WinSelOp2[w], WinSelOp3[w], WinSelOp4[w] for w = 0..50.
	// Note: accumulate in base-field [51][8]Elem first so all 32x32 table entries evaluate in F_p!
	var kOp2, kOp3, kOp4 [pokosEdWindows][8]Elem
	for w := 0; w < pokosEdWindows; w++ {
		for m := 0; m < 32; m++ {
			r2 := prog.EdOp2ByteRows[m][w]
			xr2 := xPows[r2]
			c2 := xr2.Mul(mz[r2])
			r3 := prog.EdOp3ByteRows[m][w]
			xr3 := xPows[r3]
			c3 := xr3.Mul(mz[r3])
			r4 := prog.EdOp4ByteRows[m][w]
			xr4 := xPows[r4]
			c4 := xr4.Mul(mz[r4])
			for d := 0; d < 8; d++ {
				kOp2[w][d] = kOp2[w][d].Add(c2)
				kOp3[w][d] = kOp3[w][d].Add(c3)
				kOp4[w][d] = kOp4[w][d].Add(c4)
				c2 = c2.Mul(xr2)
				c3 = c3.Mul(xr3)
				c4 = c4.Mul(xr4)
			}
		}
	}
	for w := 0; w < pokosEdWindows; w++ {
		var a2, a3, a4 ExtElem
		for d := 0; d < 8; d++ {
			a2 = a2.Add(kb.Adj[d].ScaleBase(kOp2[w][d]))
			a3 = a3.Add(kb.Adj[d].ScaleBase(kOp3[w][d]))
			a4 = a4.Add(kb.Adj[d].ScaleBase(kOp4[w][d]))
		}
		pre.WinOp2[w] = kb.ScaleZHN.Mul(a2)
		pre.WinOp3[w] = kb.ScaleZHN.Mul(a3)
		pre.WinOp4[w] = kb.ScaleZHN.Mul(a4)
	}

	return evalPoKoSConstraintsExt(prog, traceCurr, traceNext, tmplSels, &pre, alpha, pi), true
}
