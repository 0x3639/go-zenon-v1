package zkverify

import (
	"crypto/rand"
	"crypto/sha3"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"math/bits"
	"runtime"
	"sync"
	"sync/atomic"
	"unsafe"
)

// Protocol & Security Note (H-1, M-1):
// Under Zenon wire tag AlgProofWHIRSha3V1 (0x10), this package implements a pure-SHA3-256,
// coset-bundled, statistical-zero-knowledge DEEP-FRI STARK over KoalaBear^8 (F_p[u]/(u^8 - 3),
// p = 2^31 - 2^24 + 1):
//   - Single query set deduplicated across multi-factor folding rounds (coset-bundled DEEP-FRI,
//     not sumcheck/domain-resetting WHIR).
//   - Soundness accounting distinguishes the unconditional proven BCIKS20 Johnson proximity-gap
//     regime (~0.5 * LogBlowup bits/query + GrindingBits; ~143-144 classical / ~71-72 QROM bits at
//     28 queries, blowup 2^8, 32-bit PoW, proximity parameter m >= 5) from the heuristic capacity
//     regime (LogBlowup bits/query, whose general proximity-gaps conjecture up to 1 - rho was disproved
//     in late 2025).
//   - Statistical zero-knowledge in the random-oracle model is achieved simultaneously when the caller
//     supplies per-column random trace blinding rows (e.g. pokosBlindingRows = 497 in R_PoKoS) together
//     with ProveWHIRStarkV1's built-in:
//     (1) overlap-randomized quotient chunking (QuotientChunkOverlap >= NumQueries*2^k_0 + 1),
//     (2) independent uniform degree-<N DEEP masking polynomial M(X) in KoalaBear^8[X], and
//     (3) 128-bit (16-byte) per-leaf CSPRNG salts across TraceRoot, QuotientRoot, and FoldRoots.
const (
	// AlgProofWHIRSha3V1 is the wire algorithm identifier for WHIR-SHA3-v1 / DEEP-FRI proofs (ZNN-IMP-PQ-V1 §4.1).
	AlgProofWHIRSha3V1 uint8 = 0x10

	// MaxSingleProofWitnessBytes is the hard consensus wire size cap per proof (128 KiB).
	MaxSingleProofWitnessBytes = 131_072

	// MerkleLeafSaltBytes is the per-leaf CSPRNG salt length (128 bits) appended to every Merkle leaf for ZK.
	MerkleLeafSaltBytes = 16

	// MaxFoldingRounds is the maximum number of FRI folding rounds permitted in a VKDescriptor.
	MaxFoldingRounds = 6

	// MaxTotalMerkleQueries is the hard cap on cumulative leaf openings across all Merkle trees in a proof.
	MaxTotalMerkleQueries = 256

	// MaxSHA3KeccakPermutations is the hard DoS cap on cumulative Keccak-f[1600] permutations in VerifyWHIRStarkV1.
	MaxSHA3KeccakPermutations = 8_000

	// MinConsensusGrindingBits is the minimum Fiat-Shamir PoW grinding difficulty for consensus VKs.
	MinConsensusGrindingBits = 32

	// MinConsensusCapacityQueryBits is the minimum heuristic capacity query bits (NumQueries * LogBlowup) for consensus VKs.
	MinConsensusCapacityQueryBits = 224

	// MinConsensusProvenJohnsonBits is the minimum unconditional Johnson-bound classical bits
	// (NumQueries * (LogBlowup / 2) + GrindingBits) for consensus VKs.
	MinConsensusProvenJohnsonBits = 140

	// VerifierArenaBytes is the fixed caller-allocated scratch buffer size (256 KiB) for 0-alloc verification.
	VerifierArenaBytes = 262_144
)

const (
	domainWHIRVKeyV1       = "zenon-whir-vk:v1"
	domainWHIRTranscriptV1 = "zenon-whir-fs:v1"
	domainWHIRAbsorbV1     = "zenon-whir-ab:v1"
	domainWHIRSqueezeV1    = "zenon-whir-sq:v1"
	domainWHIRRatchetV1    = "zenon-whir-rt:v1"
	domainWHIRPoWV1        = "zenon-whir-pow:v1"

	fsTagTraceRoot    byte = 0x01
	fsTagQuotientRoot byte = 0x02
	fsTagOODEvals     byte = 0x03
	fsTagFoldRoot     byte = 0x04
	fsTagFinalPoly    byte = 0x05
	fsTagPoWNonce     byte = 0x06
	fsTagAlpha        byte = 0x11
	fsTagOODPointZ    byte = 0x12
	fsTagDEEPGamma    byte = 0x13
	fsTagFoldBetaBase byte = 0x20
	fsTagQueryIndices byte = 0x30
)

var (
	ErrInvalidVKDescriptor     = errors.New("zkverify: invalid VKDescriptor parameters")
	ErrGrindingBelowMinimum    = errors.New("zkverify: consensus VKDescriptor requires GrindingBits >= 32")
	ErrSoundnessBelowMinimum   = errors.New("zkverify: consensus VKDescriptor query soundness below floor")
	ErrMissingConstraintHash   = errors.New("zkverify: consensus VKDescriptor requires non-zero ConstraintSystemHash")
	ErrQuotientOverlapTooSmall = errors.New("zkverify: consensus multi-chunk VKDescriptor requires QuotientChunkOverlap >= opened points")
	ErrDuplicateVKCommitment   = errors.New("zkverify: duplicate VKDescriptor commitment")
	ErrInvalidPublicInputs     = errors.New("zkverify: public inputs failed structural validation")
	ErrInvalidTraceShape       = errors.New("zkverify: trace dimensions do not match VKDescriptor")
	ErrAIRQuotientNotExact     = errors.New("zkverify: trace violates AIR constraints (non-zero quotient remainder)")
	ErrProofExceedsSizeCap     = errors.New("zkverify: proof wire exceeds MaxSingleProofWitnessBytes")
)

// ArenaAlloc is a 0-heap-allocation bump allocator backed by a caller-supplied scratch byte slice.
// Every typed slice allocation aligns the underlying runtime address to an 8-byte boundary so Go's
// race detector / checkptr instrumentation passes even when the caller's byte slice is misaligned.
type ArenaAlloc struct {
	buf []byte
	off int
}

// NewArenaAlloc wraps a pre-allocated byte slice in a stack-only ArenaAlloc.
func NewArenaAlloc(buf []byte) ArenaAlloc {
	return ArenaAlloc{buf: buf, off: 0}
}

func newArenaAlloc(buf *[VerifierArenaBytes]byte) ArenaAlloc {
	return ArenaAlloc{buf: buf[:], off: 0}
}

func (a *ArenaAlloc) align8() bool {
	if len(a.buf) == 0 {
		return a.off == 0
	}
	base := uintptr(unsafe.Pointer(&a.buf[0]))
	rem := int((base + uintptr(a.off)) & 7)
	if rem != 0 {
		pad := 8 - rem
		if a.off+pad > len(a.buf) {
			return false
		}
		a.off += pad
	}
	return true
}

// RemainingSlice returns the unallocated tail of the underlying arena without escaping a *ArenaAlloc.
func (a *ArenaAlloc) RemainingSlice() []byte {
	return a.buf[a.off:]
}

// Mark returns the current arena offset for stack-like scoped scratch reuse.
func (a *ArenaAlloc) Mark() int {
	return a.off
}

// Reset rewinds the bump offset to a previous Mark().
func (a *ArenaAlloc) Reset(mark int) {
	if mark >= 0 && mark <= a.off {
		a.off = mark
	}
}

// AllocBytes carves n zeroed bytes out of the arena.
func (a *ArenaAlloc) AllocBytes(n int) ([]byte, bool) {
	if n < 0 || a.off+n > len(a.buf) {
		return nil, false
	}
	if n == 0 {
		return nil, true
	}
	s := a.buf[a.off : a.off+n]
	a.off += n
	clear(s)
	return s, true
}

// AllocUint32 carves n zeroed, 8-byte-aligned uint32s out of the arena.
func (a *ArenaAlloc) AllocUint32(n int) ([]uint32, bool) {
	if n < 0 || !a.align8() {
		return nil, false
	}
	if n == 0 {
		return nil, true
	}
	byteLen := n * 4
	if a.off+byteLen > len(a.buf) {
		return nil, false
	}
	ptr := (*uint32)(unsafe.Pointer(&a.buf[a.off]))
	a.off += byteLen
	s := unsafe.Slice(ptr, n)
	clear(s)
	return s, true
}

// AllocElems carves n zeroed, 8-byte-aligned KoalaBear base-field Elems out of the arena.
func (a *ArenaAlloc) AllocElems(n int) ([]Elem, bool) {
	if n < 0 || !a.align8() {
		return nil, false
	}
	if n == 0 {
		return nil, true
	}
	byteLen := n * 4
	if a.off+byteLen > len(a.buf) {
		return nil, false
	}
	ptr := (*Elem)(unsafe.Pointer(&a.buf[a.off]))
	a.off += byteLen
	s := unsafe.Slice(ptr, n)
	clear(s)
	return s, true
}

// AllocExtElems carves n zeroed, 8-byte-aligned KoalaBear^8 ExtElems out of the arena.
func (a *ArenaAlloc) AllocExtElems(n int) ([]ExtElem, bool) {
	if n < 0 || !a.align8() {
		return nil, false
	}
	if n == 0 {
		return nil, true
	}
	byteLen := n * 32
	if a.off+byteLen > len(a.buf) {
		return nil, false
	}
	ptr := (*ExtElem)(unsafe.Pointer(&a.buf[a.off]))
	a.off += byteLen
	s := unsafe.Slice(ptr, n)
	clear(s)
	return s, true
}

// AllocHashes32 carves n zeroed [32]byte slots out of the arena.
func (a *ArenaAlloc) AllocHashes32(n int) ([][32]byte, bool) {
	if n < 0 || !a.align8() {
		return nil, false
	}
	if n == 0 {
		return nil, true
	}
	byteLen := n * 32
	if a.off+byteLen > len(a.buf) {
		return nil, false
	}
	ptr := (*[32]byte)(unsafe.Pointer(&a.buf[a.off]))
	a.off += byteLen
	s := unsafe.Slice(ptr, n)
	clear(s)
	return s, true
}

// AIREvalFunc evaluates the aggregated AIR constraint polynomial C(z) = sum_i alpha^i * C_i(z)
// at OOD point z in KoalaBear^8 \ (H U D_LDE), given traceCurr[j] = T_j(z), traceNext[j] = T_j(z*omega),
// constraint challenge alpha, validated rawPublicInputs, and a caller-owned 0-alloc scratch byte slice.
type AIREvalFunc func(
	z ExtElem,
	traceCurr []ExtElem,
	traceNext []ExtElem,
	alpha ExtElem,
	rawPublicInputs []byte,
	scratch []byte,
) (ExtElem, bool)

// AIRCosetEvalFunc is an optional prover-side fast-path that evaluates C(x_j) on the disjoint shifted
// sub-coset D_quot = {KoalaBearCosetShift * g_{L*N}^j : j = 0 .. L*N - 1}, where traceLDENat[col] holds
// natural-order evaluations on D_LDE of size M = N << LogBlowup (so x_j corresponds to traceLDENat[col][j*stride]
// and x_j*omega corresponds to traceLDENat[col][((j+L)%(L*N))*stride]).
// If nil on a VKDescriptor, ProveWHIRStarkV1 falls back automatically to EvalAIR at ExtFromBase(x_j).
type AIRCosetEvalFunc func(
	quotSize int,
	stride int,
	stepNext int,
	traceLDENat [][]Elem,
	alpha ExtElem,
	rawPublicInputs []byte,
	out []ExtElem,
) bool

// VKDescriptor defines a circuit-agnostic WHIR-SHA3-v1 / DEEP-FRI verification key and deterministic 0-alloc AIR callback.
type VKDescriptor struct {
	CircuitID            uint8
	LogTraceLen          uint8
	NumCols              uint16
	MaxConstraintDeg     uint16
	NumQuotientChunks    uint16
	QuotientChunkOverlap uint16
	LogBlowup            uint8
	NumQueries           uint16
	GrindingBits         uint8
	FoldingFactors       []uint8
	PublicInputDomain    string
	RawPublicInputsLen   uint32
	AIRTag               string
	ConstraintSystemHash [32]byte
	ValidatePublicInputs func(rawPI []byte) bool
	EvalAIR              AIREvalFunc
	EvalAIRCoset         AIRCosetEvalFunc
}

func validateVKDescriptor(vk *VKDescriptor, requireConsensus bool) error {
	if vk == nil || vk.EvalAIR == nil {
		return ErrInvalidVKDescriptor
	}
	if requireConsensus && vk.GrindingBits < MinConsensusGrindingBits {
		return ErrGrindingBelowMinimum
	}
	if vk.GrindingBits > 64 {
		return ErrInvalidVKDescriptor
	}
	if vk.LogTraceLen < 2 || vk.LogBlowup < 1 {
		return ErrInvalidVKDescriptor
	}
	n := 1 << uint(vk.LogTraceLen)
	if int(vk.QuotientChunkOverlap)*2 > n {
		return ErrInvalidVKDescriptor
	}
	logM0 := int(vk.LogTraceLen) + int(vk.LogBlowup)
	if logM0 > KoalaBearTwoAdicity {
		return ErrInvalidVKDescriptor
	}
	if vk.NumCols == 0 || vk.NumQuotientChunks == 0 || vk.MaxConstraintDeg == 0 {
		return ErrInvalidVKDescriptor
	}
	if int(vk.NumQuotientChunks)+1 < int(vk.MaxConstraintDeg) {
		// With degree shaving by at least 1, degree-D_max constraints produce deg(Q) < (D_max-1)*N
		// or D_max*N without shaving; require NumQuotientChunks >= MaxConstraintDeg - 1 and >= 1.
		return ErrInvalidVKDescriptor
	}
	if vk.NumQueries == 0 {
		return ErrInvalidVKDescriptor
	}
	if len(vk.FoldingFactors) == 0 || len(vk.FoldingFactors) > MaxFoldingRounds {
		return ErrInvalidVKDescriptor
	}
	sumFold := 0
	for _, fk := range vk.FoldingFactors {
		if fk < 1 || fk > 4 {
			return ErrInvalidVKDescriptor
		}
		sumFold += int(fk)
	}
	if sumFold > int(vk.LogTraceLen) {
		return ErrInvalidVKDescriptor
	}
	// Ensure M_1 = M_0 >> FoldingFactors[0] is at least 2 * NumQueries so unique query sampling terminates quickly.
	m1 := uint32(1) << uint(logM0-int(vk.FoldingFactors[0]))
	if uint32(vk.NumQueries)*2 > m1 {
		return ErrInvalidVKDescriptor
	}
	// At least TraceRoot + QuotientRoot are queried at NumQueries each; reject obviously impossible query counts.
	if int(vk.NumQueries)*2 > MaxTotalMerkleQueries {
		return ErrInvalidVKDescriptor
	}
	if len(vk.PublicInputDomain) > 0xffff || len(vk.AIRTag) == 0 || len(vk.AIRTag) > 0xffff {
		return ErrInvalidVKDescriptor
	}
	if vk.RawPublicInputsLen > MaxSingleProofWitnessBytes {
		return ErrInvalidVKDescriptor
	}
	if requireConsensus {
		capBits := int(vk.NumQueries) * int(vk.LogBlowup)
		johnsonBits := int(vk.NumQueries)*(int(vk.LogBlowup)/2) + int(vk.GrindingBits)
		if capBits < MinConsensusCapacityQueryBits || johnsonBits < MinConsensusProvenJohnsonBits {
			return ErrSoundnessBelowMinimum
		}
		if vk.ConstraintSystemHash == ([32]byte{}) {
			return ErrMissingConstraintHash
		}
		openedPoints := int(vk.NumQueries)*(1<<vk.FoldingFactors[0]) + 1
		if vk.NumQuotientChunks > 1 && int(vk.QuotientChunkOverlap) < openedPoints {
			return ErrQuotientOverlapTooSmall
		}
	}
	return nil
}

// CanonicalVKBytes serializes the committed VKDescriptor parameters (including QuotientChunkOverlap
// and ConstraintSystemHash) with explicit fixed-width big-endian length prefixes for every
// variable-length field so the encoding is strictly injective and prefix-free.
func CanonicalVKBytes(vk *VKDescriptor) []byte {
	out := make([]byte, 0, 68+len(vk.FoldingFactors)+len(vk.PublicInputDomain)+len(vk.AIRTag))
	var tmp [4]byte
	out = append(out, vk.CircuitID, vk.LogTraceLen)
	binary.BigEndian.PutUint16(tmp[:2], vk.NumCols)
	out = append(out, tmp[:2]...)
	binary.BigEndian.PutUint16(tmp[:2], vk.MaxConstraintDeg)
	out = append(out, tmp[:2]...)
	binary.BigEndian.PutUint16(tmp[:2], vk.NumQuotientChunks)
	out = append(out, tmp[:2]...)
	binary.BigEndian.PutUint16(tmp[:2], vk.QuotientChunkOverlap)
	out = append(out, tmp[:2]...)
	out = append(out, vk.LogBlowup)
	binary.BigEndian.PutUint16(tmp[:2], vk.NumQueries)
	out = append(out, tmp[:2]...)
	out = append(out, vk.GrindingBits)

	out = append(out, uint8(len(vk.FoldingFactors)))
	out = append(out, vk.FoldingFactors...)

	binary.BigEndian.PutUint16(tmp[:2], uint16(len(vk.PublicInputDomain)))
	out = append(out, tmp[:2]...)
	out = append(out, vk.PublicInputDomain...)

	binary.BigEndian.PutUint32(tmp[:4], vk.RawPublicInputsLen)
	out = append(out, tmp[:4]...)

	binary.BigEndian.PutUint16(tmp[:2], uint16(len(vk.AIRTag)))
	out = append(out, tmp[:2]...)
	out = append(out, vk.AIRTag...)

	out = append(out, vk.ConstraintSystemHash[:]...)
	return out
}

// ComputeVKeyCommitment computes SHA3-256("zenon-whir-vk:v1" || canonicalVKBytes).
func ComputeVKeyCommitment(vk *VKDescriptor) ([32]byte, error) {
	if err := validateVKDescriptor(vk, false); err != nil {
		return [32]byte{}, err
	}
	h := sha3.New256()
	_, _ = h.Write([]byte(domainWHIRVKeyV1))
	_, _ = h.Write(CanonicalVKBytes(vk))
	var out [32]byte
	_ = h.Sum(out[:0])
	return out, nil
}

func cloneVKDescriptor(vk *VKDescriptor) *VKDescriptor {
	cp := *vk
	cp.FoldingFactors = append([]uint8(nil), vk.FoldingFactors...)
	return &cp
}

var (
	vkRegistryMu sync.RWMutex
	vkRegistry   = make(map[[32]byte]*VKDescriptor)
)

// RegisterVKDescriptor validates and registers a consensus VKDescriptor, strictly enforcing
// GrindingBits >= 32, query soundness floors, non-zero ConstraintSystemHash, and ZK quotient overlap.
func RegisterVKDescriptor(vk *VKDescriptor) ([32]byte, error) {
	if err := validateVKDescriptor(vk, true); err != nil {
		return [32]byte{}, err
	}
	commit, err := ComputeVKeyCommitment(vk)
	if err != nil {
		return [32]byte{}, err
	}
	vkRegistryMu.Lock()
	defer vkRegistryMu.Unlock()
	if _, exists := vkRegistry[commit]; exists {
		return [32]byte{}, ErrDuplicateVKCommitment
	}
	vkRegistry[commit] = cloneVKDescriptor(vk)
	return commit, nil
}

// LookupVKDescriptor looks up a registered VKDescriptor by its 32-byte commitment (0 heap allocations).
func LookupVKDescriptor(commitment [32]byte) (*VKDescriptor, bool) {
	vkRegistryMu.RLock()
	vk, ok := vkRegistry[commitment]
	vkRegistryMu.RUnlock()
	return vk, ok
}

// whirTranscript is a stack-only, 0-heap-alloc Fiat-Shamir transcript backed by sha3CounterSponge
// so every transcript, public-input, PoW, and Merkle hash permutation is counted against maxPerms.
type whirTranscript struct {
	state     [32]byte
	permCount *int
	maxPerms  int
}

func initWHIRTranscript(
	vkeyCommitment [32]byte,
	publicInputsDigest [32]byte,
	permCount *int,
	maxPerms int,
) (whirTranscript, bool) {
	var tr whirTranscript
	tr.permCount = permCount
	tr.maxPerms = maxPerms
	s := newSHA3CounterSponge(permCount, maxPerms)
	if !s.write([]byte(domainWHIRTranscriptV1)) {
		return tr, false
	}
	if !s.writeByte(AlgProofWHIRSha3V1) {
		return tr, false
	}
	if !s.write(vkeyCommitment[:]) {
		return tr, false
	}
	if !s.write(publicInputsDigest[:]) {
		return tr, false
	}
	st, ok := s.finalize()
	if !ok {
		return tr, false
	}
	tr.state = st
	return tr, true
}

func (tr *whirTranscript) absorb(tag byte, data []byte) bool {
	s := newSHA3CounterSponge(tr.permCount, tr.maxPerms)
	if !s.write([]byte(domainWHIRAbsorbV1)) {
		return false
	}
	if !s.write(tr.state[:]) {
		return false
	}
	if !s.writeByte(tag) {
		return false
	}
	var lenBuf [4]byte
	binary.BigEndian.PutUint32(lenBuf[:], uint32(len(data)))
	if !s.write(lenBuf[:]) {
		return false
	}
	if !s.write(data) {
		return false
	}
	st, ok := s.finalize()
	if !ok {
		return false
	}
	tr.state = st
	return true
}

func (tr *whirTranscript) squeezeBlock(tag byte, counter uint32) ([32]byte, bool) {
	s := newSHA3CounterSponge(tr.permCount, tr.maxPerms)
	if !s.write([]byte(domainWHIRSqueezeV1)) {
		return [32]byte{}, false
	}
	if !s.write(tr.state[:]) {
		return [32]byte{}, false
	}
	if !s.writeByte(tag) {
		return [32]byte{}, false
	}
	var cntBuf [4]byte
	binary.LittleEndian.PutUint32(cntBuf[:], counter)
	if !s.write(cntBuf[:]) {
		return [32]byte{}, false
	}
	return s.finalize()
}

// squeezeExtElem samples a uniform non-zero ExtElem via unbiased 31-bit rejection sampling and ratchets state.
func (tr *whirTranscript) squeezeExtElem(tag byte) (ExtElem, bool) {
	var out ExtElem
	counter := uint32(0)
	for {
		limbIdx := 0
		for limbIdx < 8 {
			blk, ok := tr.squeezeBlock(tag, counter)
			if !ok {
				return ExtElem{}, false
			}
			counter++
			for j := 0; j < 8 && limbIdx < 8; j++ {
				cand := binary.LittleEndian.Uint32(blk[4*j:4*j+4]) & 0x7fffffff
				if cand < KoalaBearPrime {
					out[limbIdx] = Elem(cand)
					limbIdx++
				}
			}
		}
		if !out.IsZero() {
			break
		}
	}
	// Ratchet transcript state with the squeezed challenge.
	var enc [32]byte
	EncodeExtElemLE(enc[:], out)
	s := newSHA3CounterSponge(tr.permCount, tr.maxPerms)
	if !s.write([]byte(domainWHIRRatchetV1)) ||
		!s.write(tr.state[:]) ||
		!s.writeByte(tag) ||
		!s.write(enc[:]) {
		return ExtElem{}, false
	}
	st, ok := s.finalize()
	if !ok {
		return ExtElem{}, false
	}
	tr.state = st
	return out, true
}

// verifyAndAbsorbPoW checks the Fiat-Shamir PoW grinding puzzle over tr.state and absorbs (nonce || grindHash).
func (tr *whirTranscript) verifyAndAbsorbPoW(nonceBytes []byte, grindingBits uint8) bool {
	if len(nonceBytes) != 8 {
		return false
	}
	nonce := binary.BigEndian.Uint64(nonceBytes)
	if grindingBits == 0 && nonce != 0 {
		return false
	}
	s := newSHA3CounterSponge(tr.permCount, tr.maxPerms)
	if !s.write([]byte(domainWHIRPoWV1)) ||
		!s.write(tr.state[:]) ||
		!s.write(nonceBytes) {
		return false
	}
	grindHash, ok := s.finalize()
	if !ok {
		return false
	}
	if !checkPoWHashLeadingZeros(grindHash, grindingBits) {
		return false
	}
	var absorbBuf [40]byte
	copy(absorbBuf[0:8], nonceBytes)
	copy(absorbBuf[8:40], grindHash[:])
	return tr.absorb(fsTagPoWNonce, absorbBuf[:])
}

func checkPoWHashLeadingZeros(grindHash [32]byte, grindingBits uint8) bool {
	if grindingBits == 0 {
		return true
	}
	if grindingBits == 32 {
		return binary.BigEndian.Uint32(grindHash[0:4]) == 0
	}
	if grindingBits <= 64 {
		return bits.LeadingZeros64(binary.BigEndian.Uint64(grindHash[0:8])) >= int(grindingBits)
	}
	return false
}

// squeezeSortedUniqueQueryIndices samples len(dst) distinct uniform indices in [0, numLeaves)
// (where numLeaves is a power of two) and insertion-sorts them strictly ascending in-place (0 allocs).
func (tr *whirTranscript) squeezeSortedUniqueQueryIndices(dst []uint32, numLeaves uint32) bool {
	if numLeaves == 0 || (numLeaves&(numLeaves-1)) != 0 || uint32(len(dst)) > numLeaves {
		return false
	}
	mask := numLeaves - 1
	count := 0
	counter := uint32(0)
	for count < len(dst) {
		blk, ok := tr.squeezeBlock(fsTagQueryIndices, counter)
		if !ok {
			return false
		}
		counter++
		for j := 0; j < 8 && count < len(dst); j++ {
			cand := binary.LittleEndian.Uint32(blk[4*j:4*j+4]) & mask
			// Insertion-check into sorted prefix dst[:count].
			dup := false
			pos := count
			for p := 0; p < count; p++ {
				if dst[p] == cand {
					dup = true
					break
				}
				if dst[p] > cand {
					pos = p
					break
				}
			}
			if dup {
				continue
			}
			copy(dst[pos+1:count+1], dst[pos:count])
			dst[pos] = cand
			count++
		}
	}
	return true
}

// dedupShiftedIndices computes unique sorted parent bundle indices dst = unique(src >> shift) in-place (0 allocs).
func dedupShiftedIndices(dst, src []uint32, shift uint8) int {
	if len(src) == 0 {
		return 0
	}
	outLen := 0
	for i, idx := range src {
		parent := idx >> shift
		if i == 0 || parent != dst[outLen-1] {
			dst[outLen] = parent
			outLen++
		}
	}
	return outLen
}

// foldCosetBundle folds F = 1<<k bit-reversed coset evaluations vals[0..F-1] at
// x_{(b<<k)|c} = xBase * zeta_F^{bitRev_k(c)} into f_{next}(xBase^F) using challenge beta (0 allocs).
func foldCosetBundle(vals []ExtElem, k uint8, xBaseInv Elem, beta ExtElem) ExtElem {
	f := 1 << k
	if f == 2 {
		// Fast unrolled radix-2 butterfly:
		// a0 = (v0 + v1)/2, a1 = (v0 - v1)/2, result = a0 + a1 * (beta * xBaseInv).
		const inv2 = Elem((KoalaBearPrime + 1) / 2)
		a0 := vals[0].Add(vals[1]).ScaleBase(inv2)
		a1 := vals[0].Sub(vals[1]).ScaleBase(inv2)
		zFold := beta.ScaleBase(xBaseInv)
		return a0.Add(a1.Mul(zFold))
	}
	var nat [16]ExtElem
	for c := 0; c < f; c++ {
		u := BitReverse(uint32(c), int(k))
		nat[u] = vals[c]
	}
	INTTExt(nat[:f])
	zFold := beta.ScaleBase(xBaseInv)
	return EvalPolyExt(nat[:f], zFold)
}

// evalPolyExtAtBase evaluates sum_{i=0}^{len(coeffs)-1} coeffs[i] * x^i for base-field x using ScaleBase (0 allocs).
func evalPolyExtAtBase(coeffs []ExtElem, x Elem) ExtElem {
	if len(coeffs) == 0 {
		return ExtZero()
	}
	acc := coeffs[len(coeffs)-1]
	for i := len(coeffs) - 2; i >= 0; i-- {
		acc = acc.ScaleBase(x).Add(coeffs[i])
	}
	return acc
}

// VerifyWHIRStarkV1 verifies a circuit-agnostic KoalaBear^8 WHIR-SHA3-v1 STARK proof with 0 heap allocations.
func VerifyWHIRStarkV1(
	arena *[VerifierArenaBytes]byte,
	vkeyCommitment [32]byte,
	publicInputsDigest [32]byte,
	proofWire []byte,
) bool {
	_, ok := verifyWHIRStarkV1WithStats(arena, vkeyCommitment, publicInputsDigest, proofWire)
	return ok
}

// verifyWHIRStarkV1WithStats executes full verification and returns the exact Keccak-f[1600] permutation count.
func verifyWHIRStarkV1WithStats(
	arena *[VerifierArenaBytes]byte,
	vkeyCommitment [32]byte,
	publicInputsDigest [32]byte,
	proofWire []byte,
) (int, bool) {
	if arena == nil || len(proofWire) < 2 || len(proofWire) > MaxSingleProofWitnessBytes {
		return 0, false
	}
	vk, ok := LookupVKDescriptor(vkeyCommitment)
	if !ok || vk == nil {
		return 0, false
	}

	permCount := 0
	alloc := newArenaAlloc(arena)

	// 1. Header, fixed-offset bounds check, and domain-separated raw public inputs verification.
	if proofWire[0] != AlgProofWHIRSha3V1 || proofWire[1] != vk.CircuitID {
		return permCount, false
	}
	rawPILen := int(vk.RawPublicInputsLen)
	logN := int(vk.LogTraceLen)
	n := 1 << uint(logN)
	logM0 := logN + int(vk.LogBlowup)
	m0 := 1 << uint(logM0)
	w := int(vk.NumCols)
	d := int(vk.NumQuotientChunks)
	dPlusMask := d + 1
	oodBytesLen := (2*w + dPlusMask) * 32

	numRounds := len(vk.FoldingFactors)
	sumFold := 0
	for r := 0; r < numRounds; r++ {
		sumFold += int(vk.FoldingFactors[r])
	}
	dFinal := 1 << uint(logN-sumFold)
	finalBytesLen := dFinal * 32

	minCommitHeaderLen := 2 + rawPILen + 32 + 32 + oodBytesLen + (numRounds-1)*32 + finalBytesLen + 8
	if len(proofWire) < minCommitHeaderLen {
		return permCount, false
	}

	offset := 2
	rawPI := proofWire[offset : offset+rawPILen]
	offset += rawPILen

	piSponge := newSHA3CounterSponge(&permCount, MaxSHA3KeccakPermutations)
	if !piSponge.writeString(vk.PublicInputDomain) || !piSponge.write(rawPI) {
		return permCount, false
	}
	computedPIDigest, ok := piSponge.finalize()
	if !ok || computedPIDigest != publicInputsDigest {
		return permCount, false
	}
	if vk.ValidatePublicInputs != nil && !vk.ValidatePublicInputs(rawPI) {
		return permCount, false
	}

	// 2. Initialize Fiat-Shamir transcript and run all commitment absorptions + 32-bit PoW check FIRST (L-5),
	// before any field exponentiation, ExtElem decoding, AIR evaluation, batch inversion, or Merkle hashing!
	tr, ok := initWHIRTranscript(vkeyCommitment, publicInputsDigest, &permCount, MaxSHA3KeccakPermutations)
	if !ok {
		return permCount, false
	}

	var traceRoot [32]byte
	copy(traceRoot[:], proofWire[offset:offset+32])
	offset += 32
	if !tr.absorb(fsTagTraceRoot, traceRoot[:]) {
		return permCount, false
	}
	alpha, ok := tr.squeezeExtElem(fsTagAlpha)
	if !ok {
		return permCount, false
	}

	var quotientRoot [32]byte
	copy(quotientRoot[:], proofWire[offset:offset+32])
	offset += 32
	if !tr.absorb(fsTagQuotientRoot, quotientRoot[:]) {
		return permCount, false
	}
	z, ok := tr.squeezeExtElem(fsTagOODPointZ)
	if !ok {
		return permCount, false
	}

	oodRawBytes := proofWire[offset : offset+oodBytesLen]
	offset += oodBytesLen
	if !tr.absorb(fsTagOODEvals, oodRawBytes) {
		return permCount, false
	}
	gamma, ok := tr.squeezeExtElem(fsTagDEEPGamma)
	if !ok {
		return permCount, false
	}

	var betas [MaxFoldingRounds]ExtElem
	var foldRoots [MaxFoldingRounds][32]byte
	for r := 0; r < numRounds; r++ {
		beta, valid := tr.squeezeExtElem(fsTagFoldBetaBase + byte(r))
		if !valid {
			return permCount, false
		}
		betas[r] = beta
		if r < numRounds-1 {
			copy(foldRoots[r][:], proofWire[offset:offset+32])
			offset += 32
			if !tr.absorb(fsTagFoldRoot, foldRoots[r][:]) {
				return permCount, false
			}
		}
	}

	finalRawBytes := proofWire[offset : offset+finalBytesLen]
	offset += finalBytesLen
	if !tr.absorb(fsTagFinalPoly, finalRawBytes) {
		return permCount, false
	}

	nonceBytes := proofWire[offset : offset+8]
	offset += 8
	if !tr.verifyAndAbsorbPoW(nonceBytes, vk.GrindingBits) {
		return permCount, false
	}

	// 3. Enforce z not in H U D_LDE (nor z*omega in D_LDE).
	zPowN := z.Pow(uint64(n))
	zhAtZ := zPowN.Sub(ExtOne())
	if zhAtZ.IsZero() {
		return permCount, false
	}
	zPowM0 := zPowN
	for b := uint8(0); b < vk.LogBlowup; b++ {
		zPowM0 = zPowM0.Sqr()
	}
	shiftPowM0 := KoalaBearCosetShift.Pow(uint64(m0))
	if zPowM0 == ExtFromBase(shiftPowM0) {
		return permCount, false
	}

	// 4. Decode canonical OOD evaluations (traceCurr[0..W-1], traceNext[0..W-1], quotAtZ[0..D-1], maskAtZ)
	// and final polynomial coefficients finalCoeffs[0..d_final-1].
	traceCurr, ok := alloc.AllocExtElems(w)
	if !ok {
		return permCount, false
	}
	traceNext, ok := alloc.AllocExtElems(w)
	if !ok {
		return permCount, false
	}
	quotAtZ, ok := alloc.AllocExtElems(d)
	if !ok {
		return permCount, false
	}
	oodPos := 0
	for j := 0; j < w; j++ {
		elem, valid := DecodeExtElemLE(oodRawBytes[oodPos : oodPos+32])
		if !valid {
			return permCount, false
		}
		traceCurr[j] = elem
		oodPos += 32
	}
	for j := 0; j < w; j++ {
		elem, valid := DecodeExtElemLE(oodRawBytes[oodPos : oodPos+32])
		if !valid {
			return permCount, false
		}
		traceNext[j] = elem
		oodPos += 32
	}
	for k := 0; k < d; k++ {
		elem, valid := DecodeExtElemLE(oodRawBytes[oodPos : oodPos+32])
		if !valid {
			return permCount, false
		}
		quotAtZ[k] = elem
		oodPos += 32
	}
	maskAtZ, validMask := DecodeExtElemLE(oodRawBytes[oodPos : oodPos+32])
	if !validMask {
		return permCount, false
	}

	finalCoeffs, ok := alloc.AllocExtElems(dFinal)
	if !ok {
		return permCount, false
	}
	for i := 0; i < dFinal; i++ {
		elem, valid := DecodeExtElemLE(finalRawBytes[i*32 : (i+1)*32])
		if !valid {
			return permCount, false
		}
		finalCoeffs[i] = elem
	}

	// 5. Verify AIR algebraic quotient equation with overlap stride S = N - QuotientChunkOverlap:
	//    C_eval(z) == (z^N - 1) * sum_{k=0}^{D-1} (z^S)^k * quotAtZ[k].
	cEval, ok := vk.EvalAIR(z, traceCurr, traceNext, alpha, rawPI, alloc.RemainingSlice())
	if !ok {
		return permCount, false
	}
	zPowStride := zPowN
	if vk.QuotientChunkOverlap != 0 {
		zPowStride = z.Pow(uint64(n - int(vk.QuotientChunkOverlap)))
	}
	qEval := EvalPolyExt(quotAtZ, zPowStride)
	if cEval != zhAtZ.Mul(qEval) {
		return permCount, false
	}

	// 10. Squeeze NumQueries unique sorted coset indices q0 in [0, M_1) and enforce MaxTotalMerkleQueries.
	k0 := vk.FoldingFactors[0]
	f0 := 1 << k0
	logM1 := logM0 - int(k0)
	m1 := uint32(1) << uint(logM1)
	numQ := int(vk.NumQueries)

	var qIndices [MaxFoldingRounds][]uint32
	q0, ok := alloc.AllocUint32(numQ)
	if !ok || !tr.squeezeSortedUniqueQueryIndices(q0, m1) {
		return permCount, false
	}
	qIndices[0] = q0

	totalMerkleQueries := 2 * numQ // TraceRoot + QuotientRoot
	for r := 1; r < numRounds; r++ {
		qrBuf, valid := alloc.AllocUint32(len(qIndices[r-1]))
		if !valid {
			return permCount, false
		}
		cnt := dedupShiftedIndices(qrBuf, qIndices[r-1], vk.FoldingFactors[r])
		qIndices[r] = qrBuf[:cnt]
		totalMerkleQueries += cnt
	}
	if totalMerkleQueries > MaxTotalMerkleQueries {
		return permCount, false
	}

	// Shared Merkle multiproof verification buffers in arena.
	leafHashes, ok := alloc.AllocHashes32(numQ)
	if !ok {
		return permCount, false
	}
	scratchPos, ok := alloc.AllocUint32(numQ)
	if !ok {
		return permCount, false
	}
	scratchHashes, ok := alloc.AllocHashes32(numQ)
	if !ok {
		return permCount, false
	}

	// 11. Read & verify salted TraceRoot coset-bundled openings (packed 31-bit canonical base elements + 16B salt).
	traceBundleElems := f0 * w
	tracePackedBytesLen := PackedBaseBytesLen(traceBundleElems)
	traceLeafBytesLen := tracePackedBytesLen + MerkleLeafSaltBytes
	traceOpenings, ok := alloc.AllocElems(numQ * traceBundleElems)
	if !ok {
		return permCount, false
	}
	for i := 0; i < numQ; i++ {
		if offset+traceLeafBytesLen > len(proofWire) {
			return permCount, false
		}
		leafSlice := proofWire[offset : offset+traceLeafBytesLen]
		offset += traceLeafBytesLen
		dstElems := traceOpenings[i*traceBundleElems : (i+1)*traceBundleElems]
		if !UnpackBaseElemsCanonical(dstElems, leafSlice[:tracePackedBytesLen]) {
			return permCount, false
		}
		lh, valid := HashMerkleLeaf(leafSlice, &permCount, MaxSHA3KeccakPermutations)
		if !valid {
			return permCount, false
		}
		leafHashes[i] = lh
	}
	consumed, ok := VerifyMerkleMultiProofStream(
		traceRoot,
		m1,
		q0,
		leafHashes[:numQ],
		proofWire[offset:],
		scratchPos,
		scratchHashes,
		&permCount,
		MaxSHA3KeccakPermutations,
	)
	if !ok {
		return permCount, false
	}
	offset += consumed

	// 12. Read & verify salted QuotientRoot coset-bundled openings ((D + 1) canonical ExtElems/pt + 16B salt).
	quotBundleElems := f0 * dPlusMask
	quotDataBytesLen := quotBundleElems * 32
	quotLeafBytesLen := quotDataBytesLen + MerkleLeafSaltBytes
	quotOpenings, ok := alloc.AllocExtElems(numQ * quotBundleElems)
	if !ok {
		return permCount, false
	}
	for i := 0; i < numQ; i++ {
		if offset+quotLeafBytesLen > len(proofWire) {
			return permCount, false
		}
		leafSlice := proofWire[offset : offset+quotLeafBytesLen]
		offset += quotLeafBytesLen
		baseIdx := i * quotBundleElems
		for e := 0; e < quotBundleElems; e++ {
			val, valid := DecodeExtElemLE(leafSlice[e*32 : (e+1)*32])
			if !valid {
				return permCount, false
			}
			quotOpenings[baseIdx+e] = val
		}
		lh, valid := HashMerkleLeaf(leafSlice, &permCount, MaxSHA3KeccakPermutations)
		if !valid {
			return permCount, false
		}
		leafHashes[i] = lh
	}
	consumed, ok = VerifyMerkleMultiProofStream(
		quotientRoot,
		m1,
		q0,
		leafHashes[:numQ],
		proofWire[offset:],
		scratchPos,
		scratchHashes,
		&permCount,
		MaxSHA3KeccakPermutations,
	)
	if !ok {
		return permCount, false
	}
	offset += consumed

	// 13. Evaluate DEEP virtual quotient f_0(x) (including random ZK masking polynomial M(X)) at all numQ * F_0 opened points and fold Round 0 -> f_1.
	gammaPows, ok := alloc.AllocExtElems(2*w + dPlusMask)
	if !ok {
		return permCount, false
	}
	gCur := ExtOne()
	for i := range gammaPows {
		gammaPows[i] = gCur
		gCur = gCur.Mul(gamma)
	}

	var constAtZ, constAtZNext ExtElem
	for j := 0; j < w; j++ {
		constAtZ = constAtZ.Add(gammaPows[j].Mul(traceCurr[j]))
		constAtZNext = constAtZNext.Add(gammaPows[w+j].Mul(traceNext[j]))
	}
	for k := 0; k < d; k++ {
		constAtZ = constAtZ.Add(gammaPows[2*w+k].Mul(quotAtZ[k]))
	}
	constAtZ = constAtZ.Add(gammaPows[2*w+d].Mul(maskAtZ))

	omega, ok := TwoAdicGenerator(logN)
	if !ok {
		return permCount, false
	}
	zNext := z.ScaleBase(omega)
	g0, ok := TwoAdicGenerator(logM0)
	if !ok {
		return permCount, false
	}
	zeta0, ok := TwoAdicGenerator(int(k0))
	if !ok {
		return permCount, false
	}
	s0 := KoalaBearCosetShift
	s0Inv, _ := s0.Inv()
	g0Inv, _ := g0.Inv()

	numEval0 := numQ * f0
	denoms, ok := alloc.AllocExtElems(2 * numEval0)
	if !ok {
		return permCount, false
	}
	invDenoms, ok := alloc.AllocExtElems(2 * numEval0)
	if !ok {
		return permCount, false
	}
	invScratch, ok := alloc.AllocExtElems(2 * numEval0)
	if !ok {
		return permCount, false
	}
	xBasesInv, ok := alloc.AllocElems(numQ)
	if !ok {
		return permCount, false
	}

	for i := 0; i < numQ; i++ {
		b0 := q0[i]
		revB0 := uint64(BitReverse(b0, logM1))
		xBase := s0.Mul(g0.Pow(revB0))
		xBasesInv[i] = s0Inv.Mul(g0Inv.Pow(revB0))
		for c := 0; c < f0; c++ {
			u := uint64(BitReverse(uint32(c), int(k0)))
			x := xBase.Mul(zeta0.Pow(u))
			idx := i*f0 + c
			xExt := ExtFromBase(x)
			denoms[2*idx] = xExt.Sub(z)
			denoms[2*idx+1] = xExt.Sub(zNext)
		}
	}
	if !BatchInvExt(invDenoms, denoms, invScratch) {
		return permCount, false
	}

	curVals, ok := alloc.AllocExtElems(numQ)
	if !ok {
		return permCount, false
	}
	nextVals, ok := alloc.AllocExtElems(numQ)
	if !ok {
		return permCount, false
	}

	var f0Bundle [16]ExtElem
	for i := 0; i < numQ; i++ {
		tBundle := traceOpenings[i*traceBundleElems : (i+1)*traceBundleElems]
		qBundle := quotOpenings[i*quotBundleElems : (i+1)*quotBundleElems]
		for c := 0; c < f0; c++ {
			tRow := tBundle[c*w : (c+1)*w]
			qRow := qBundle[c*dPlusMask : (c+1)*dPlusMask]
			var numZ, numZNext ExtElem
			for j := 0; j < w; j++ {
				tj := tRow[j]
				numZ = numZ.Add(gammaPows[j].ScaleBase(tj))
				numZNext = numZNext.Add(gammaPows[w+j].ScaleBase(tj))
			}
			for k := 0; k < dPlusMask; k++ {
				numZ = numZ.Add(gammaPows[2*w+k].Mul(qRow[k]))
			}
			numZ = numZ.Sub(constAtZ)
			numZNext = numZNext.Sub(constAtZNext)

			idx := i*f0 + c
			f0Bundle[c] = numZ.Mul(invDenoms[2*idx]).Add(numZNext.Mul(invDenoms[2*idx+1]))
		}
		curVals[i] = foldCosetBundle(f0Bundle[:f0], k0, xBasesInv[i], betas[0])
	}

	// 14. Verify intermediate DEEP-FRI folding rounds r = 1 .. R-1 against salted FoldRoots[r-1].
	curShift := s0.Pow(uint64(f0))
	curLogM := logM1
	for r := 1; r < numRounds; r++ {
		kr := vk.FoldingFactors[r]
		fr := 1 << kr
		nextLogM := curLogM - int(kr)
		nextM := uint32(1) << uint(nextLogM)

		gr, valid := TwoAdicGenerator(curLogM)
		if !valid {
			return permCount, false
		}
		curShiftInv, _ := curShift.Inv()
		grInv, _ := gr.Inv()

		prevIdxList := qIndices[r-1]
		parentIdxList := qIndices[r]
		childPtr := 0

		var bundleVals [16]ExtElem
		var bundleLeafBuf [16*32 + MerkleLeafSaltBytes]byte
		dataBytesLen := fr * 32
		leafBytesLen := dataBytesLen + MerkleLeafSaltBytes

		for pIdx, bParent := range parentIdxList {
			for c := 0; c < fr; c++ {
				childIdx := (bParent << kr) | uint32(c)
				if childPtr < len(prevIdxList) && prevIdxList[childPtr] == childIdx {
					bundleVals[c] = curVals[childPtr]
					childPtr++
				} else {
					if offset+32 > len(proofWire) {
						return permCount, false
					}
					val, decOK := DecodeExtElemLE(proofWire[offset : offset+32])
					if !decOK {
						return permCount, false
					}
					offset += 32
					bundleVals[c] = val
				}
				EncodeExtElemLE(bundleLeafBuf[c*32:(c+1)*32], bundleVals[c])
			}
			if offset+MerkleLeafSaltBytes > len(proofWire) {
				return permCount, false
			}
			copy(bundleLeafBuf[dataBytesLen:leafBytesLen], proofWire[offset:offset+MerkleLeafSaltBytes])
			offset += MerkleLeafSaltBytes
			lh, hashOK := HashMerkleLeaf(bundleLeafBuf[:leafBytesLen], &permCount, MaxSHA3KeccakPermutations)
			if !hashOK {
				return permCount, false
			}
			leafHashes[pIdx] = lh

			revParent := uint64(BitReverse(bParent, nextLogM))
			xBaseInv := curShiftInv.Mul(grInv.Pow(revParent))
			nextVals[pIdx] = foldCosetBundle(bundleVals[:fr], kr, xBaseInv, betas[r])
		}
		if childPtr != len(prevIdxList) {
			return permCount, false
		}

		consumed, valid = VerifyMerkleMultiProofStream(
			foldRoots[r-1],
			nextM,
			parentIdxList,
			leafHashes[:len(parentIdxList)],
			proofWire[offset:],
			scratchPos,
			scratchHashes,
			&permCount,
			MaxSHA3KeccakPermutations,
		)
		if !valid {
			return permCount, false
		}
		offset += consumed

		copy(curVals[:len(parentIdxList)], nextVals[:len(parentIdxList)])
		curShift = curShift.Pow(uint64(fr))
		curLogM = nextLogM
	}

	// 15. Verify final round folded evaluations against explicit low-degree polynomial finalCoeffs (deg < d_final).
	gFinal, ok := TwoAdicGenerator(curLogM)
	if !ok {
		return permCount, false
	}
	finalIdxList := qIndices[numRounds-1]
	for u, bFinal := range finalIdxList {
		revB := uint64(BitReverse(bFinal, curLogM))
		y := curShift.Mul(gFinal.Pow(revB))
		expected := evalPolyExtAtBase(finalCoeffs, y)
		if curVals[u] != expected {
			return permCount, false
		}
	}

	// 16. Enforce exact wire consumption (reject any trailing unparsed bytes) and permutation cap.
	if offset != len(proofWire) || permCount > MaxSHA3KeccakPermutations {
		return permCount, false
	}
	return permCount, true
}

// ruffiniDivideExt computes q(X) = (p(X) - p(z)) / (X - z) and returns p(z) for deg(p) < len(p).
// len(qOut) must equal len(p); qOut[len(p)-1] is always ExtZero().
func ruffiniDivideExt(p []ExtElem, z ExtElem, qOut []ExtElem) ExtElem {
	n := len(p)
	if n == 0 {
		return ExtZero()
	}
	qOut[n-1] = ExtZero()
	acc := p[n-1]
	for i := n - 2; i >= 0; i-- {
		qOut[i] = acc
		acc = p[i].Add(acc.Mul(z))
	}
	return acc
}

// merkleMultiProofByteLen computes the exact byte size of ProveMulti(indices) on a tree of numLeaves
// without allocating or copying hashes.
func merkleMultiProofByteLen(numLeaves uint32, indices []uint32, scratchPos []uint32) int {
	copy(scratchPos[:len(indices)], indices)
	height := bits.TrailingZeros32(numLeaves)
	m := len(indices)
	siblings := 0
	for lvl := height; lvl >= 1; lvl-- {
		write := 0
		read := 0
		for read < m {
			idx := scratchPos[read]
			if (idx & 1) == 0 {
				if read+1 < m && scratchPos[read+1] == idx+1 {
					read += 2
				} else {
					siblings++
					read++
				}
			} else {
				siblings++
				read++
			}
			scratchPos[write] = idx >> 1
			write++
		}
		m = write
	}
	return siblings * 32
}

// minePoWNonceParallel mines an 8-byte nonce satisfying grindingBits leading zero bits on
// SHA3-256("zenon-whir-pow:v1" || powChallenge[32] || be_u64(nonce)) across runtime.NumCPU() workers,
// additionally filtering PoW solutions via acceptNonce (if non-nil) so the resulting proofWire never
// exceeds MaxSingleProofWitnessBytes or MaxTotalMerkleQueries.
func minePoWNonceParallel(powChallenge [32]byte, grindingBits uint8, acceptNonce func([8]byte) bool) [8]byte {
	var zeroNonce [8]byte
	if grindingBits == 0 {
		return zeroNonce
	}
	workers := runtime.NumCPU()
	if workers < 1 {
		workers = 1
	}

	var found atomic.Bool
	var winner atomic.Uint64
	var wg sync.WaitGroup
	wg.Add(workers)

	const prefixLen = len(domainWHIRPoWV1) // 17 bytes
	for wID := 0; wID < workers; wID++ {
		start := uint64(wID)
		step := uint64(workers)
		go func(cur, stride uint64) {
			defer wg.Done()
			var buf [prefixLen + 32 + 8]byte
			var candBytes [8]byte
			copy(buf[0:prefixLen], domainWHIRPoWV1)
			copy(buf[prefixLen:prefixLen+32], powChallenge[:])
			localIter := 0
			for {
				if (localIter&0x3ff) == 0 && found.Load() {
					return
				}
				localIter++
				binary.BigEndian.PutUint64(candBytes[:], cur)
				copy(buf[prefixLen+32:], candBytes[:])
				digest := sha3.Sum256(buf[:])
				if checkPoWHashLeadingZeros(digest, grindingBits) {
					if acceptNonce == nil || acceptNonce(candBytes) {
						if found.CompareAndSwap(false, true) {
							winner.Store(cur)
						}
						return
					}
				}
				cur += stride
			}
		}(start, step)
	}
	wg.Wait()

	var out [8]byte
	binary.BigEndian.PutUint64(out[:], winner.Load())
	return out
}

// bufferedFieldRNG buffers CSPRNG reads from an io.Reader for unbiased KoalaBear^8 polynomial masking and leaf salting.
type bufferedFieldRNG struct {
	r   io.Reader
	buf [4096]byte
	pos int
	end int
}

func newBufferedFieldRNG(r io.Reader) *bufferedFieldRNG {
	if r == nil {
		r = rand.Reader
	}
	return &bufferedFieldRNG{r: r}
}

func (g *bufferedFieldRNG) readBytes(dst []byte) error {
	for len(dst) > 0 {
		if g.pos == g.end {
			if len(dst) >= len(g.buf) {
				_, err := io.ReadFull(g.r, dst)
				return err
			}
			if _, err := io.ReadFull(g.r, g.buf[:]); err != nil {
				return err
			}
			g.pos = 0
			g.end = len(g.buf)
		}
		n := copy(dst, g.buf[g.pos:g.end])
		g.pos += n
		dst = dst[n:]
	}
	return nil
}

func (g *bufferedFieldRNG) nextElem() (Elem, error) {
	var raw [4]byte
	for {
		if err := g.readBytes(raw[:]); err != nil {
			return 0, err
		}
		cand := binary.LittleEndian.Uint32(raw[:]) & 0x7fffffff
		if cand < KoalaBearPrime {
			return Elem(cand), nil
		}
	}
}

func (g *bufferedFieldRNG) nextExtElem() (ExtElem, error) {
	var out ExtElem
	for i := 0; i < 8; i++ {
		e, err := g.nextElem()
		if err != nil {
			return ExtElem{}, err
		}
		out[i] = e
	}
	return out, nil
}

// ProveWHIRStarkV1 generates a complete circuit-agnostic KoalaBear^8 WHIR-SHA3-v1 / DEEP-FRI
// proof wire using crypto/rand for quotient chunk randomization, DEEP polynomial masking, and
// 128-bit per-leaf Merkle salts. For full statistical zero-knowledge of the witness trace,
// the caller's traceCols must include sufficient random blinding rows outside active selectors
// (as ProvePoKoSV1 does with pokosBlindingRows = 497).
func ProveWHIRStarkV1(
	vk *VKDescriptor,
	vkeyCommitment [32]byte,
	rawPublicInputs []byte,
	traceCols [][]Elem,
) ([]byte, error) {
	return proveWHIRStarkV1WithRand(vk, vkeyCommitment, rawPublicInputs, traceCols, rand.Reader)
}

func proveWHIRStarkV1WithRand(
	vk *VKDescriptor,
	vkeyCommitment [32]byte,
	rawPublicInputs []byte,
	traceCols [][]Elem,
	randReader io.Reader,
) ([]byte, error) {
	return proveWHIRStarkV1Core(vk, vkeyCommitment, rawPublicInputs, traceCols, randReader, true)
}

func proveWHIRStarkV1Core(
	vk *VKDescriptor,
	vkeyCommitment [32]byte,
	rawPublicInputs []byte,
	traceCols [][]Elem,
	randReader io.Reader,
	enforceSelfChecks bool,
) ([]byte, error) {
	if err := validateVKDescriptor(vk, false); err != nil {
		return nil, err
	}
	if len(rawPublicInputs) != int(vk.RawPublicInputsLen) {
		return nil, ErrInvalidPublicInputs
	}
	if vk.ValidatePublicInputs != nil && !vk.ValidatePublicInputs(rawPublicInputs) {
		return nil, ErrInvalidPublicInputs
	}

	rng := newBufferedFieldRNG(randReader)
	defer clear(rng.buf[:])

	logN := int(vk.LogTraceLen)
	n := 1 << uint(logN)
	w := int(vk.NumCols)
	d := int(vk.NumQuotientChunks)
	dPlusMask := d + 1
	if len(traceCols) != w {
		return nil, ErrInvalidTraceShape
	}
	for j := 0; j < w; j++ {
		if len(traceCols[j]) != n {
			return nil, ErrInvalidTraceShape
		}
	}

	// Compute publicInputsDigest = SHA3-256(PublicInputDomain || rawPublicInputs).
	piHash := sha3.New256()
	_, _ = piHash.Write([]byte(vk.PublicInputDomain))
	_, _ = piHash.Write(rawPublicInputs)
	var publicInputsDigest [32]byte
	_ = piHash.Sum(publicInputsDigest[:0])

	tr, ok := initWHIRTranscript(vkeyCommitment, publicInputsDigest, nil, 0)
	if !ok {
		return nil, errors.New("zkverify: failed to initialize transcript")
	}

	// 1. Interpolate trace polynomials T_j(X) via INTTBase and compute coset LDE on D_LDE (size M_0 = N << LogBlowup).
	// Note (LOW-4): we retain ONLY natural-order traceLDENat (~3.0 GB for R_PoKoS) and index bit-reversed coset slots
	// via BitReverse(brIdx, logM0), avoiding a second 3.0 GB traceLDEBitRev copy and 2.9 GB pre-packed traceLeaves cache.
	logM0 := logN + int(vk.LogBlowup)
	m0 := 1 << uint(logM0)
	traceCoeffs := make([][]Elem, w)
	traceLDENat := make([][]Elem, w)
	defer func() {
		for j := range traceCoeffs {
			clear(traceCoeffs[j])
			clear(traceLDENat[j])
		}
	}()

	var traceWG sync.WaitGroup
	numWorkers := runtime.NumCPU()
	if numWorkers < 1 {
		numWorkers = 1
	}
	colCh := make(chan int, w)
	for j := 0; j < w; j++ {
		traceCoeffs[j] = make([]Elem, n)
		traceLDENat[j] = make([]Elem, m0)
		colCh <- j
	}
	close(colCh)

	workerCnt := numWorkers
	if workerCnt > w {
		workerCnt = w
	}
	traceWG.Add(workerCnt)
	for wid := 0; wid < workerCnt; wid++ {
		go func() {
			defer traceWG.Done()
			for j := range colCh {
				copy(traceCoeffs[j], traceCols[j])
				INTTBase(traceCoeffs[j])
				CosetLDEBase(traceCoeffs[j], KoalaBearCosetShift, int(vk.LogBlowup), traceLDENat[j])
			}
		}()
	}
	traceWG.Wait()

	// 2. Build bit-reversed coset-bundled, 128-bit-salted TraceRoot by streaming leaf hashes (M_1 = M_0 / F_0 leaves).
	k0 := vk.FoldingFactors[0]
	f0 := 1 << k0
	logM1 := logM0 - int(k0)
	m1 := 1 << uint(logM1)
	traceBundleElems := f0 * w
	tracePackedBytesLen := PackedBaseBytesLen(traceBundleElems)
	traceLeafBytesLen := tracePackedBytesLen + MerkleLeafSaltBytes

	traceSalts := make([]byte, m1*MerkleLeafSaltBytes)
	if err := rng.readBytes(traceSalts); err != nil {
		return nil, err
	}
	defer clear(traceSalts)

	traceLeafHashes := make([][32]byte, m1)
	chunkSize := (m1 + numWorkers - 1) / numWorkers
	var leafWG sync.WaitGroup
	for wid := 0; wid < numWorkers; wid++ {
		start := wid * chunkSize
		if start >= m1 {
			break
		}
		end := start + chunkSize
		if end > m1 {
			end = m1
		}
		leafWG.Add(1)
		go func(lo, hi int) {
			defer leafWG.Done()
			elemBuf := make([]Elem, traceBundleElems)
			leaf := make([]byte, traceLeafBytesLen)
			defer clear(elemBuf)
			defer clear(leaf)
			for b0 := lo; b0 < hi; b0++ {
				for c := 0; c < f0; c++ {
					brIdx := (b0 << k0) | c
					natIdx := BitReverse(uint32(brIdx), logM0)
					rowOff := c * w
					for j := 0; j < w; j++ {
						elemBuf[rowOff+j] = traceLDENat[j][natIdx]
					}
				}
				PackBaseElemsCanonical(leaf[:tracePackedBytesLen], elemBuf)
				copy(leaf[tracePackedBytesLen:], traceSalts[b0*MerkleLeafSaltBytes:(b0+1)*MerkleLeafSaltBytes])
				traceLeafHashes[b0] = hashMerkleLeafProver(leaf)
			}
		}(start, end)
	}
	leafWG.Wait()

	traceTree, err := BuildMerkleTreeFromHashes(traceLeafHashes)
	if err != nil {
		return nil, err
	}
	traceRoot := traceTree.Root()
	tr.absorb(fsTagTraceRoot, traceRoot[:])
	alpha, _ := tr.squeezeExtElem(fsTagAlpha)

	// 3. Compute AIR quotient polynomial Q(X) = C(X) / (X^N - 1) on disjoint shifted coset of size L*N >= (D+1)*N.
	logL := bits.Len(uint(d)) // smallest power of two >= d+1: 1 << bits.Len(uint(d))
	lFactor := 1 << uint(logL)
	quotEvalSize := n << uint(logL)
	cEvals := make([]ExtElem, quotEvalSize)

	if logL <= int(vk.LogBlowup) && vk.EvalAIRCoset != nil {
		stride := 1 << uint(int(vk.LogBlowup)-logL)
		if !vk.EvalAIRCoset(quotEvalSize, stride, lFactor, traceLDENat, alpha, rawPublicInputs, cEvals) {
			return nil, errors.New("zkverify: EvalAIRCoset failed")
		}
	} else {
		// Generic circuit-agnostic fallback: evaluate T_j on D_quot (reusing traceLDENat when logL <= LogBlowup)
		// and invoke vk.EvalAIR at each point x_u = shift * g_{L*N}^u.
		var quotTrace [][]Elem
		stride := 1
		if logL <= int(vk.LogBlowup) {
			quotTrace = traceLDENat
			stride = 1 << uint(int(vk.LogBlowup)-logL)
		} else {
			quotTrace = make([][]Elem, w)
			for j := 0; j < w; j++ {
				quotTrace[j] = make([]Elem, quotEvalSize)
				CosetLDEBase(traceCoeffs[j], KoalaBearCosetShift, logL, quotTrace[j])
			}
		}
		gQuot, _ := TwoAdicGenerator(logN + logL)
		var scratchBuf [VerifierArenaBytes]byte
		tCurr := make([]ExtElem, w)
		tNext := make([]ExtElem, w)
		xCur := KoalaBearCosetShift
		for u := 0; u < quotEvalSize; u++ {
			uNext := (u + lFactor) % quotEvalSize
			for j := 0; j < w; j++ {
				tCurr[j] = ExtFromBase(quotTrace[j][u*stride])
				tNext[j] = ExtFromBase(quotTrace[j][uNext*stride])
			}
			val, evalOK := vk.EvalAIR(ExtFromBase(xCur), tCurr, tNext, alpha, rawPublicInputs, scratchBuf[:])
			if !evalOK {
				return nil, errors.New("zkverify: generic EvalAIR failed on quotient coset")
			}
			cEvals[u] = val
			xCur = xCur.Mul(gQuot)
		}
	}

	// Divide C(x_u) by Z_H(x_u) = x_u^N - 1 = 3^N * g_L^(u mod L) - 1 (only L distinct base-field denominators!).
	gL, _ := TwoAdicGenerator(logL)
	shiftPowN := KoalaBearCosetShift.Pow(uint64(n))
	zhInvTable := make([]Elem, lFactor)
	gLPow := Elem(1)
	for r := 0; r < lFactor; r++ {
		zhVal := shiftPowN.Mul(gLPow).Sub(1)
		invVal, invOK := zhVal.Inv()
		if !invOK {
			return nil, errors.New("zkverify: quotient evaluation coset intersects H")
		}
		zhInvTable[r] = invVal
		gLPow = gLPow.Mul(gL)
	}
	maskL := lFactor - 1
	for u := 0; u < quotEvalSize; u++ {
		cEvals[u] = cEvals[u].ScaleBase(zhInvTable[u&maskL])
	}

	// Recover Q(X) coefficients via INTTExt + un-shift by KoalaBearCosetShift^-i, verifying deg(Q) < (D-1)*stride + N!
	INTTExt(cEvals)
	shiftInv, _ := KoalaBearCosetShift.Inv()
	sInvPow := Elem(1)
	for i := 0; i < quotEvalSize; i++ {
		cEvals[i] = cEvals[i].ScaleBase(sInvPow)
		sInvPow = sInvPow.Mul(shiftInv)
	}
	bOverlap := int(vk.QuotientChunkOverlap)
	qStride := n - bOverlap
	maxQCoeffs := (d-1)*qStride + n
	if enforceSelfChecks {
		for i := maxQCoeffs; i < quotEvalSize; i++ {
			if !cEvals[i].IsZero() {
				return nil, fmt.Errorf("%w: non-zero quotient coefficient at degree %d >= %d", ErrAIRQuotientNotExact, i, maxQCoeffs)
			}
		}
	}

	// Split Q(X) into D degree-<N chunk polynomials Q_0..Q_{D-1} with stride S = N - B_Q,
	// randomize chunk boundaries with D-1 independent uniform degree-<B_Q polynomials R_k(X) so
	// sum_{k=0}^{D-1} X^{k*S} Q_k(X) == Q(X) is preserved identically while blinding opened chunks (M-1 Gap 1),
	// and sample an independent uniform degree-<N DEEP masking polynomial M(X) (M-1 Gap 2).
	quotAndMaskCoeffs := make([][]ExtElem, dPlusMask)
	for k := 0; k < d; k++ {
		quotAndMaskCoeffs[k] = make([]ExtElem, n)
		if k < d-1 {
			copy(quotAndMaskCoeffs[k][:qStride], cEvals[k*qStride:(k+1)*qStride])
		} else {
			copy(quotAndMaskCoeffs[k][:n], cEvals[(d-1)*qStride:(d-1)*qStride+n])
		}
	}
	if bOverlap > 0 && d > 1 {
		for k := 0; k < d-1; k++ {
			for m := 0; m < bOverlap; m++ {
				rElem, rndErr := rng.nextExtElem()
				if rndErr != nil {
					return nil, rndErr
				}
				quotAndMaskCoeffs[k][qStride+m] = quotAndMaskCoeffs[k][qStride+m].Add(rElem)
				quotAndMaskCoeffs[k+1][m] = quotAndMaskCoeffs[k+1][m].Sub(rElem)
			}
		}
	}
	maskCoeffs := make([]ExtElem, n)
	for i := 0; i < n; i++ {
		mElem, rndErr := rng.nextExtElem()
		if rndErr != nil {
			return nil, rndErr
		}
		maskCoeffs[i] = mElem
	}
	quotAndMaskCoeffs[d] = maskCoeffs
	defer func() {
		for k := range quotAndMaskCoeffs {
			clear(quotAndMaskCoeffs[k])
		}
	}()

	quotLDEBitRev := make([][]ExtElem, dPlusMask)
	defer func() {
		for k := range quotLDEBitRev {
			clear(quotLDEBitRev[k])
		}
	}()
	var quotWG sync.WaitGroup
	quotWG.Add(dPlusMask)
	for k := 0; k < dPlusMask; k++ {
		quotLDEBitRev[k] = make([]ExtElem, m0)
		go func(chunkIdx int) {
			defer quotWG.Done()
			ldeNat := make([]ExtElem, m0)
			defer clear(ldeNat)
			CosetLDEExt(quotAndMaskCoeffs[chunkIdx], KoalaBearCosetShift, int(vk.LogBlowup), ldeNat)
			for u := 0; u < m0; u++ {
				quotLDEBitRev[chunkIdx][BitReverse(uint32(u), logM0)] = ldeNat[u]
			}
		}(k)
	}
	quotWG.Wait()
	clear(cEvals)
	cEvals = nil

	// Build bit-reversed coset-bundled, 128-bit-salted QuotientRoot by streaming leaf hashes (LOW-4).
	quotSalts := make([]byte, m1*MerkleLeafSaltBytes)
	if err := rng.readBytes(quotSalts); err != nil {
		return nil, err
	}
	defer clear(quotSalts)
	quotBundleElems := f0 * dPlusMask
	quotDataBytesLen := quotBundleElems * 32
	quotLeafBytesLen := quotDataBytesLen + MerkleLeafSaltBytes
	quotLeafHashes := make([][32]byte, m1)
	var qLeafWG sync.WaitGroup
	for wid := 0; wid < numWorkers; wid++ {
		start := wid * chunkSize
		if start >= m1 {
			break
		}
		end := start + chunkSize
		if end > m1 {
			end = m1
		}
		qLeafWG.Add(1)
		go func(lo, hi int) {
			defer qLeafWG.Done()
			leaf := make([]byte, quotLeafBytesLen)
			defer clear(leaf)
			for b0 := lo; b0 < hi; b0++ {
				pos := 0
				for c := 0; c < f0; c++ {
					brIdx := (b0 << k0) | c
					for k := 0; k < dPlusMask; k++ {
						EncodeExtElemLE(leaf[pos:pos+32], quotLDEBitRev[k][brIdx])
						pos += 32
					}
				}
				copy(leaf[quotDataBytesLen:], quotSalts[b0*MerkleLeafSaltBytes:(b0+1)*MerkleLeafSaltBytes])
				quotLeafHashes[b0] = hashMerkleLeafProver(leaf)
			}
		}(start, end)
	}
	qLeafWG.Wait()

	quotTree, err := BuildMerkleTreeFromHashes(quotLeafHashes)
	if err != nil {
		return nil, err
	}
	quotientRoot := quotTree.Root()
	tr.absorb(fsTagQuotientRoot, quotientRoot[:])

	// 4. Squeeze OOD point z and evaluate traceCurr[j] = T_j(z), traceNext[j] = T_j(z*omega), quotAtZ[k] = Q_k(z), maskAtZ = M(z).
	z, _ := tr.squeezeExtElem(fsTagOODPointZ)
	omega, _ := TwoAdicGenerator(logN)
	zNext := z.ScaleBase(omega)

	traceCurr := make([]ExtElem, w)
	traceNext := make([]ExtElem, w)
	quotAtZ := make([]ExtElem, d)

	// Precompute powers z^0..z^{N-1} and (z*omega)^0..(z*omega)^{N-1} once so all W columns evaluate branchlessly via ScaleBase (L-6).
	zPows := make([]ExtElem, n)
	zNextPows := make([]ExtElem, n)
	curZ := ExtOne()
	curZN := ExtOne()
	for i := 0; i < n; i++ {
		zPows[i] = curZ
		zNextPows[i] = curZN
		curZ = curZ.Mul(z)
		curZN = curZN.Mul(zNext)
	}
	for j := 0; j < w; j++ {
		var accC, accN ExtElem
		coeffs := traceCoeffs[j]
		for i := 0; i < n; i++ {
			c := coeffs[i]
			accC = accC.Add(zPows[i].ScaleBase(c))
			accN = accN.Add(zNextPows[i].ScaleBase(c))
		}
		traceCurr[j] = accC
		traceNext[j] = accN
	}
	for k := 0; k < d; k++ {
		quotAtZ[k] = EvalPolyExt(quotAndMaskCoeffs[k], z)
	}
	maskAtZ := EvalPolyExt(maskCoeffs, z)

	// Self-verify AIR quotient identity at z before continuing.
	if enforceSelfChecks {
		var checkBuf [VerifierArenaBytes]byte
		cAtZ, airOK := vk.EvalAIR(z, traceCurr, traceNext, alpha, rawPublicInputs, checkBuf[:])
		zPowN := z.Pow(uint64(n))
		zPowStride := zPowN
		if bOverlap != 0 {
			zPowStride = z.Pow(uint64(qStride))
		}
		if !airOK || cAtZ != zPowN.Sub(ExtOne()).Mul(EvalPolyExt(quotAtZ, zPowStride)) {
			return nil, ErrAIRQuotientNotExact
		}
	}

	oodBytes := make([]byte, (2*w+dPlusMask)*32)
	pos := 0
	for j := 0; j < w; j++ {
		EncodeExtElemLE(oodBytes[pos:pos+32], traceCurr[j])
		pos += 32
	}
	for j := 0; j < w; j++ {
		EncodeExtElemLE(oodBytes[pos:pos+32], traceNext[j])
		pos += 32
	}
	for k := 0; k < d; k++ {
		EncodeExtElemLE(oodBytes[pos:pos+32], quotAtZ[k])
		pos += 32
	}
	EncodeExtElemLE(oodBytes[pos:pos+32], maskAtZ)
	tr.absorb(fsTagOODEvals, oodBytes)

	// 5. Squeeze DEEP gamma and construct exact degree-<N DEEP virtual quotient polynomial f_0(X) via Ruffini division.
	gamma, _ := tr.squeezeExtElem(fsTagDEEPGamma)
	gammaPows := make([]ExtElem, 2*w+dPlusMask)
	gCur := ExtOne()
	for i := range gammaPows {
		gammaPows[i] = gCur
		gCur = gCur.Mul(gamma)
	}

	polyAtZ := make([]ExtElem, n)
	polyAtZNext := make([]ExtElem, n)
	for j := 0; j < w; j++ {
		gj := gammaPows[j]
		gwj := gammaPows[w+j]
		coeffs := traceCoeffs[j]
		for i := 0; i < n; i++ {
			c := coeffs[i]
			polyAtZ[i] = polyAtZ[i].Add(gj.ScaleBase(c))
			polyAtZNext[i] = polyAtZNext[i].Add(gwj.ScaleBase(c))
		}
	}
	for k := 0; k < dPlusMask; k++ {
		gk := gammaPows[2*w+k]
		qCoeffs := quotAndMaskCoeffs[k]
		for i := 0; i < n; i++ {
			polyAtZ[i] = polyAtZ[i].Add(gk.Mul(qCoeffs[i]))
		}
	}

	qDivZ := make([]ExtElem, n)
	qDivZNext := make([]ExtElem, n)
	ruffiniDivideExt(polyAtZ, z, qDivZ)
	ruffiniDivideExt(polyAtZNext, zNext, qDivZNext)

	f0Coeffs := make([]ExtElem, n)
	for i := 0; i < n; i++ {
		f0Coeffs[i] = qDivZ[i].Add(qDivZNext[i])
	}

	// Evaluate f_0(X) on D_LDE and permute to bit-reversed order.
	f0LDENat := make([]ExtElem, m0)
	CosetLDEExt(f0Coeffs, KoalaBearCosetShift, int(vk.LogBlowup), f0LDENat)
	curEvalBitRev := make([]ExtElem, m0)
	for u := 0; u < m0; u++ {
		curEvalBitRev[BitReverse(uint32(u), logM0)] = f0LDENat[u]
	}

	// 6. Execute DEEP-FRI folding rounds r = 0 .. R-1 with 128-bit salted intermediate FoldTrees.
	numRounds := len(vk.FoldingFactors)
	foldTrees := make([]*MerkleTree, numRounds-1)
	foldSalts := make([][]byte, numRounds-1)
	foldEvalArrays := make([][]ExtElem, numRounds) // foldEvalArrays[r] holds bit-reversed f_{r+1} on D_{r+1}

	curShift := KoalaBearCosetShift
	curLogM := logM0
	sumFold := 0
	for r := 0; r < numRounds; r++ {
		kr := vk.FoldingFactors[r]
		fr := 1 << kr
		sumFold += int(kr)
		nextLogM := curLogM - int(kr)
		nextM := 1 << uint(nextLogM)

		beta, _ := tr.squeezeExtElem(fsTagFoldBetaBase + byte(r))
		gr, _ := TwoAdicGenerator(curLogM)
		curShiftInv, _ := curShift.Inv()
		grInv, _ := gr.Inv()

		nextEvalBitRev := make([]ExtElem, nextM)
		for b := 0; b < nextM; b++ {
			revB := uint64(BitReverse(uint32(b), nextLogM))
			xBaseInv := curShiftInv.Mul(grInv.Pow(revB))
			bundle := curEvalBitRev[b<<kr : (b+1)<<kr]
			nextEvalBitRev[b] = foldCosetBundle(bundle, kr, xBaseInv, beta)
		}
		foldEvalArrays[r] = nextEvalBitRev

		if r < numRounds-1 {
			// Bundle nextEvalBitRev by NEXT round's folding factor k_{r+1} into salted FoldTree[r].
			kNext := vk.FoldingFactors[r+1]
			fNext := 1 << kNext
			numBundles := nextM >> kNext
			salts := make([]byte, numBundles*MerkleLeafSaltBytes)
			if err := rng.readBytes(salts); err != nil {
				return nil, err
			}
			foldSalts[r] = salts
			dataLen := fNext * 32
			leafLen := dataLen + MerkleLeafSaltBytes
			leaves := make([][]byte, numBundles)
			backing := make([]byte, numBundles*leafLen)
			for b := 0; b < numBundles; b++ {
				leaf := backing[b*leafLen : (b+1)*leafLen]
				for c := 0; c < fNext; c++ {
					EncodeExtElemLE(leaf[c*32:(c+1)*32], nextEvalBitRev[(b<<kNext)|c])
				}
				copy(leaf[dataLen:], salts[b*MerkleLeafSaltBytes:(b+1)*MerkleLeafSaltBytes])
				leaves[b] = leaf
			}
			tree, treeErr := BuildMerkleTree(leaves)
			if treeErr != nil {
				return nil, treeErr
			}
			foldTrees[r] = tree
			root := tree.Root()
			tr.absorb(fsTagFoldRoot, root[:])
		}

		curEvalBitRev = nextEvalBitRev
		curShift = curShift.Pow(uint64(fr))
		curLogM = nextLogM
	}

	// Recover final explicit polynomial coefficients finalCoeffs[0..d_final-1] on D_R.
	mFinal := 1 << uint(curLogM)
	finalNat := make([]ExtElem, mFinal)
	for b := 0; b < mFinal; b++ {
		finalNat[BitReverse(uint32(b), curLogM)] = curEvalBitRev[b]
	}
	INTTExt(finalNat)
	finalShiftInv, _ := curShift.Inv()
	fInvPow := Elem(1)
	for i := 0; i < mFinal; i++ {
		finalNat[i] = finalNat[i].ScaleBase(fInvPow)
		fInvPow = fInvPow.Mul(finalShiftInv)
	}
	dFinal := 1 << uint(logN-sumFold)
	if enforceSelfChecks {
		for i := dFinal; i < mFinal; i++ {
			if !finalNat[i].IsZero() {
				return nil, fmt.Errorf("zkverify: final folded polynomial degree %d exceeds bound %d", i, dFinal)
			}
		}
	}
	finalBytes := make([]byte, dFinal*32)
	for i := 0; i < dFinal; i++ {
		EncodeExtElemLE(finalBytes[i*32:(i+1)*32], finalNat[i])
	}
	tr.absorb(fsTagFinalPoly, finalBytes)

	// 7. Parallel multi-core Fiat-Shamir PoW grinding over tr.state, filtering any rare outlier
	// query draws whose Merkle multiproofs would exceed MaxSingleProofWitnessBytes or MaxTotalMerkleQueries.
	numQ := int(vk.NumQueries)
	fixedWireBytes := 2 + len(rawPublicInputs) + 32 + 32 + len(oodBytes) + (numRounds-1)*32 + len(finalBytes) + 8 +
		numQ*(traceLeafBytesLen+quotLeafBytesLen)
	prePoWTranscript := tr
	acceptNonce := func(candNonce [8]byte) bool {
		tmpTr := prePoWTranscript
		if !tmpTr.verifyAndAbsorbPoW(candNonce[:], vk.GrindingBits) {
			return false
		}
		var qBuf [MaxFoldingRounds][MaxTotalMerkleQueries]uint32
		var qScratch [MaxTotalMerkleQueries]uint32
		qSlices := [MaxFoldingRounds][]uint32{}
		qSlices[0] = qBuf[0][:numQ]
		if !tmpTr.squeezeSortedUniqueQueryIndices(qSlices[0], uint32(m1)) {
			return false
		}
		totalQueries := 2 * numQ
		for r := 1; r < numRounds; r++ {
			cnt := dedupShiftedIndices(qBuf[r][:], qSlices[r-1], vk.FoldingFactors[r])
			qSlices[r] = qBuf[r][:cnt]
			totalQueries += cnt
		}
		if totalQueries > MaxTotalMerkleQueries {
			return false
		}
		mpTrace := merkleMultiProofByteLen(uint32(m1), qSlices[0], qScratch[:])
		wireBytes := fixedWireBytes + 2*mpTrace
		curLeaves := uint32(m1)
		for r := 1; r < numRounds; r++ {
			kr := vk.FoldingFactors[r]
			fr := 1 << kr
			curLeaves >>= kr
			extraSibVals := (len(qSlices[r])*fr-len(qSlices[r-1]))*32 + len(qSlices[r])*MerkleLeafSaltBytes
			mpFold := merkleMultiProofByteLen(curLeaves, qSlices[r], qScratch[:])
			wireBytes += extraSibVals + mpFold
		}
		return wireBytes <= MaxSingleProofWitnessBytes
	}

	nonceBytes := minePoWNonceParallel(tr.state, vk.GrindingBits, acceptNonce)
	if !tr.verifyAndAbsorbPoW(nonceBytes[:], vk.GrindingBits) {
		return nil, errors.New("zkverify: internal PoW verification failure")
	}

	// 8. Squeeze NumQueries unique sorted indices q0 in [0, M_1) and deduplicate across rounds.
	qIndices := make([][]uint32, numRounds)
	qIndices[0] = make([]uint32, numQ)
	if !tr.squeezeSortedUniqueQueryIndices(qIndices[0], uint32(m1)) {
		return nil, errors.New("zkverify: failed to squeeze query indices")
	}
	for r := 1; r < numRounds; r++ {
		buf := make([]uint32, len(qIndices[r-1]))
		cnt := dedupShiftedIndices(buf, qIndices[r-1], vk.FoldingFactors[r])
		qIndices[r] = buf[:cnt]
	}

	// 9. Assemble canonical WHIR-SHA3-v1 proofWire.
	out := make([]byte, 0, MaxSingleProofWitnessBytes)
	out = append(out, AlgProofWHIRSha3V1, vk.CircuitID)
	out = append(out, rawPublicInputs...)
	out = append(out, traceRoot[:]...)
	out = append(out, quotientRoot[:]...)
	out = append(out, oodBytes...)
	for r := 0; r < numRounds-1; r++ {
		rt := foldTrees[r].Root()
		out = append(out, rt[:]...)
	}
	out = append(out, finalBytes...)
	out = append(out, nonceBytes[:]...)

	// Trace openings (packed on demand for the NumQueries opened cosets, LOW-4) + multiproof.
	openElemBuf := make([]Elem, traceBundleElems)
	openTraceLeaf := make([]byte, traceLeafBytesLen)
	defer clear(openElemBuf)
	defer clear(openTraceLeaf)
	for _, b0 := range qIndices[0] {
		for c := 0; c < f0; c++ {
			brIdx := (int(b0) << k0) | c
			natIdx := BitReverse(uint32(brIdx), logM0)
			rowOff := c * w
			for j := 0; j < w; j++ {
				openElemBuf[rowOff+j] = traceLDENat[j][natIdx]
			}
		}
		PackBaseElemsCanonical(openTraceLeaf[:tracePackedBytesLen], openElemBuf)
		sOff := int(b0) * MerkleLeafSaltBytes
		copy(openTraceLeaf[tracePackedBytesLen:], traceSalts[sOff:sOff+MerkleLeafSaltBytes])
		out = append(out, openTraceLeaf...)
	}
	traceMP, err := traceTree.ProveMulti(qIndices[0])
	if err != nil {
		return nil, err
	}
	out = append(out, traceMP...)

	// Quotient openings (encoded on demand for the NumQueries opened cosets, LOW-4) + multiproof.
	openQuotLeaf := make([]byte, quotLeafBytesLen)
	defer clear(openQuotLeaf)
	for _, b0 := range qIndices[0] {
		qPos := 0
		for c := 0; c < f0; c++ {
			brIdx := (int(b0) << k0) | c
			for k := 0; k < dPlusMask; k++ {
				EncodeExtElemLE(openQuotLeaf[qPos:qPos+32], quotLDEBitRev[k][brIdx])
				qPos += 32
			}
		}
		sOff := int(b0) * MerkleLeafSaltBytes
		copy(openQuotLeaf[quotDataBytesLen:], quotSalts[sOff:sOff+MerkleLeafSaltBytes])
		out = append(out, openQuotLeaf...)
	}
	quotMP, err := quotTree.ProveMulti(qIndices[0])
	if err != nil {
		return nil, err
	}
	out = append(out, quotMP...)

	// Intermediate FoldRoot sibling slot values (omitting slots already computed from child round!) + 16B leaf salt + multiproof.
	var encTmp [32]byte
	for r := 1; r < numRounds; r++ {
		kr := vk.FoldingFactors[r]
		fr := 1 << kr
		prevIdxList := qIndices[r-1]
		parentIdxList := qIndices[r]
		evalArr := foldEvalArrays[r-1]
		salts := foldSalts[r-1]
		childPtr := 0
		for _, bParent := range parentIdxList {
			for c := 0; c < fr; c++ {
				childIdx := (bParent << kr) | uint32(c)
				if childPtr < len(prevIdxList) && prevIdxList[childPtr] == childIdx {
					childPtr++
				} else {
					EncodeExtElemLE(encTmp[:], evalArr[childIdx])
					out = append(out, encTmp[:]...)
				}
			}
			sOff := int(bParent) * MerkleLeafSaltBytes
			out = append(out, salts[sOff:sOff+MerkleLeafSaltBytes]...)
		}
		foldMP, mpErr := foldTrees[r-1].ProveMulti(parentIdxList)
		if mpErr != nil {
			return nil, mpErr
		}
		out = append(out, foldMP...)
	}

	if len(out) > MaxSingleProofWitnessBytes {
		return nil, fmt.Errorf("%w: proof size %d > %d", ErrProofExceedsSizeCap, len(out), MaxSingleProofWitnessBytes)
	}
	return out, nil
}
