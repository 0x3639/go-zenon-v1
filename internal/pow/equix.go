package pow

import (
	"context"
	"crypto/sha3"
	"encoding/binary"
	"errors"
	"math/bits"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// Domain separation tags and puzzle constants for AccountBlock v2 Two-Stage Equi-X
// client Proof-of-Work (ZNN-SPEC-PHASE1-v4 / ZNN-IMP-PQ-V1 §4.4, H14, [E5]).
const (
	DomainEquiXChallengeV2 = "zenon-equix:v2"
	DomainEquiXEffortV2    = "zenon-equix-effort:v2"

	EquiXNumIdx       = 8
	EquiXMaxSols      = 8
	EquiXSolutionSize = crypto.EquiXSolutionSize // 16 bytes (8 x uint16 LE)

	equixStage1Mask uint64 = (1 << 15) - 1
	equixStage2Mask uint64 = (1 << 30) - 1
	equixFullMask   uint64 = (1 << 60) - 1

	equixIndexSpace        = 1 << 16 // 65,536
	equixNumCoarseBuckets  = 256
	equixNumFineBuckets    = 128
	equixCoarseBucketItems = 336
	equixFineBucketItems   = 12
)

// EquiXResult classifies the verification outcome of an Equi-X 16-byte index tree,
// matching upstream tevador/equix equix_result codes 1:1.
type EquiXResult uint8

const (
	EquiXOK            EquiXResult = 0 // Solution is valid
	EquiXErrChallenge  EquiXResult = 1 // Challenge seed fails HashX uniform-complexity constraints (~1 in 10,000)
	EquiXErrOrder      EquiXResult = 2 // 8 indices violate canonical Wagner tree ordering
	EquiXErrPartialSum EquiXResult = 3 // Stage-1 (15-bit) or Stage-2 (30-bit) partial sum non-zero
	EquiXErrFinalSum   EquiXResult = 4 // Final 60-bit root sum non-zero
)

// ErrEquiXSolutionSize indicates an EquiXSolution slice whose length is not 16 bytes.
var ErrEquiXSolutionSize = errors.New("pow: equix solution must be 16 bytes")

// hashxDefaultSalt is the canonical 16-byte Blake2b parameter salt ("HashX v1\x00...")
// used by upstream tevador/hashx & tevador/equix (v1.0.0) and Tor arti/equix.
var hashxDefaultSalt = [16]byte{'H', 'a', 's', 'h', 'X', ' ', 'v', '1', 0, 0, 0, 0, 0, 0, 0, 0}

// DeriveEquiXChallenge computes the non-circular 32-byte Equi-X challenge seed C:
//
//	C = SHA3-256("zenon-equix:v2" || be_u64(chainID) || addr[20] || prevHash[32] || nonce[8])
//
// Zero heap allocations (82-byte stack preimage).
func DeriveEquiXChallenge(chainID uint64, addr types.Address, prevHash types.Hash, nonce nom.Nonce) [32]byte {
	var buf [len(DomainEquiXChallengeV2) + 8 + types.AddressSize + types.HashSize + NonceSize]byte
	off := copy(buf[:], DomainEquiXChallengeV2)
	binary.BigEndian.PutUint64(buf[off:off+8], chainID)
	off += 8
	off += copy(buf[off:], addr[:])
	off += copy(buf[off:], prevHash[:])
	copy(buf[off:], nonce.Data[:])
	return sha3.Sum256(buf[:])
}

// CheckEquiXEffort evaluates the Stage-2 variable-work difficulty predicate:
//
//	effortWord = be_u64(SHA3-256("zenon-equix-effort:v2" || C[32] || sol[16])[0:8])
//	uint128(effortWord) * uint128(max(1, difficulty >> 16)) <= 2^64 - 1
//
// Zero heap allocations, zero division, exact 128-bit unsigned multiplication.
func CheckEquiXEffort(challenge [32]byte, sol [EquiXSolutionSize]byte, difficulty uint64) bool {
	if difficulty == 0 {
		return true
	}
	var buf [len(DomainEquiXEffortV2) + 32 + EquiXSolutionSize]byte
	off := copy(buf[:], DomainEquiXEffortV2)
	off += copy(buf[off:], challenge[:])
	copy(buf[off:], sol[:])
	digest := sha3.Sum256(buf[:])
	effortWord := binary.BigEndian.Uint64(digest[0:8])

	effectiveTarget := difficulty >> 16
	if effectiveTarget == 0 {
		effectiveTarget = 1
	}
	hi, _ := bits.Mul64(effortWord, effectiveTarget)
	return hi == 0
}

// CheckEquiXPoW performs complete Two-Stage Equi-X verification on an AccountBlock v2:
//   - Returns false if block == nil or block.Version < 2.
//   - If block.Difficulty == 0: requires len(block.EquiXSolution) == 0.
//   - If block.Difficulty > 0: requires len(block.EquiXSolution) == 16, canonical
//     index tree order, Stage-2 uint128 effort check, and full HashX Equi-X tree check.
//
// Order and effort are checked before HashX program generation so invalid/low-effort
// spam is rejected in ~180 ns with 0 heap allocations.
func CheckEquiXPoW(block *nom.AccountBlock) bool {
	if block == nil || block.Version < 2 {
		return false
	}
	if block.Difficulty == 0 {
		return len(block.EquiXSolution) == 0
	}
	if len(block.EquiXSolution) != EquiXSolutionSize {
		return false
	}
	var sol [EquiXSolutionSize]byte
	copy(sol[:], block.EquiXSolution)
	if !equixVerifyOrderBytes(sol) {
		return false
	}
	challenge := DeriveEquiXChallenge(block.ChainIdentifier, block.Address, block.PreviousHash, block.Nonce)
	if !CheckEquiXEffort(challenge, sol, block.Difficulty) {
		return false
	}
	var ctx HashXContext
	if !ctx.Make(challenge[:]) {
		return false
	}
	return equixVerifyInternal(&ctx, decodeEquiXIndices(sol)) == EquiXOK
}

// CheckAccountBlockPoW dispatches PoW verification by block.Version:
//   - Version < 2: legacy SHA3-256 nonce target (CheckPoWNonce or CheckPoWNonceLegacy).
//   - Version >= 2: Two-Stage Equi-X PoW (CheckEquiXPoW).
func CheckAccountBlockPoW(block *nom.AccountBlock, allowLegacyPreDPSignedWrap bool) bool {
	if block == nil {
		return false
	}
	if block.Version >= 2 {
		return CheckEquiXPoW(block)
	}
	if allowLegacyPreDPSignedWrap {
		return CheckPoWNonceLegacy(block)
	}
	return CheckPoWNonce(block)
}

// EquiXVerify verifies a 16-byte Equi-X solution (8 little-endian uint16 indices)
// against an arbitrary challenge seed slice, matching tevador/equix equix_verify 1:1.
// Executes in ~10–15 µs on modern ARM64/AMD64 with 0 heap allocations.
func EquiXVerify(challenge []byte, sol [EquiXSolutionSize]byte) EquiXResult {
	if !equixVerifyOrderBytes(sol) {
		return EquiXErrOrder
	}
	var ctx HashXContext
	if !ctx.Make(challenge) {
		return EquiXErrChallenge
	}
	return equixVerifyInternal(&ctx, decodeEquiXIndices(sol))
}

func decodeEquiXIndices(sol [EquiXSolutionSize]byte) [EquiXNumIdx]uint16 {
	return [EquiXNumIdx]uint16{
		binary.LittleEndian.Uint16(sol[0:2]),
		binary.LittleEndian.Uint16(sol[2:4]),
		binary.LittleEndian.Uint16(sol[4:6]),
		binary.LittleEndian.Uint16(sol[6:8]),
		binary.LittleEndian.Uint16(sol[8:10]),
		binary.LittleEndian.Uint16(sol[10:12]),
		binary.LittleEndian.Uint16(sol[12:14]),
		binary.LittleEndian.Uint16(sol[14:16]),
	}
}

func encodeEquiXIndices(idx [EquiXNumIdx]uint16) [EquiXSolutionSize]byte {
	var out [EquiXSolutionSize]byte
	for i := 0; i < EquiXNumIdx; i++ {
		binary.LittleEndian.PutUint16(out[2*i:2*i+2], idx[i])
	}
	return out
}

func treeCmp1(a, b uint16) bool { return a <= b }

func treeCmp2(l0, l1, r0, r1 uint16) bool {
	left := uint32(l0) | (uint32(l1) << 16)
	right := uint32(r0) | (uint32(r1) << 16)
	return left <= right
}

func treeCmp4(idx *[EquiXNumIdx]uint16) bool {
	left := uint64(idx[0]) | (uint64(idx[1]) << 16) | (uint64(idx[2]) << 32) | (uint64(idx[3]) << 48)
	right := uint64(idx[4]) | (uint64(idx[5]) << 16) | (uint64(idx[6]) << 32) | (uint64(idx[7]) << 48)
	return left <= right
}

// equixVerifyOrderBytes checks all 7 canonical Wagner tree ordering inequalities
// directly on the little-endian 16-byte wire representation (matching load32/load64
// in tevador/equix solver.h).
func equixVerifyOrderBytes(sol [EquiXSolutionSize]byte) bool {
	return binary.LittleEndian.Uint64(sol[0:8]) <= binary.LittleEndian.Uint64(sol[8:16]) &&
		binary.LittleEndian.Uint32(sol[0:4]) <= binary.LittleEndian.Uint32(sol[4:8]) &&
		binary.LittleEndian.Uint32(sol[8:12]) <= binary.LittleEndian.Uint32(sol[12:16]) &&
		binary.LittleEndian.Uint16(sol[0:2]) <= binary.LittleEndian.Uint16(sol[2:4]) &&
		binary.LittleEndian.Uint16(sol[4:6]) <= binary.LittleEndian.Uint16(sol[6:8]) &&
		binary.LittleEndian.Uint16(sol[8:10]) <= binary.LittleEndian.Uint16(sol[10:12]) &&
		binary.LittleEndian.Uint16(sol[12:14]) <= binary.LittleEndian.Uint16(sol[14:16])
}

func equixVerifyInternal(ctx *HashXContext, idx [EquiXNumIdx]uint16) EquiXResult {
	pair0 := ctx.ExecU64(uint64(idx[0])) + ctx.ExecU64(uint64(idx[1]))
	if pair0&equixStage1Mask != 0 {
		return EquiXErrPartialSum
	}
	pair1 := ctx.ExecU64(uint64(idx[2])) + ctx.ExecU64(uint64(idx[3]))
	if pair1&equixStage1Mask != 0 {
		return EquiXErrPartialSum
	}
	pair4 := pair0 + pair1
	if pair4&equixStage2Mask != 0 {
		return EquiXErrPartialSum
	}
	pair2 := ctx.ExecU64(uint64(idx[4])) + ctx.ExecU64(uint64(idx[5]))
	if pair2&equixStage1Mask != 0 {
		return EquiXErrPartialSum
	}
	pair3 := ctx.ExecU64(uint64(idx[6])) + ctx.ExecU64(uint64(idx[7]))
	if pair3&equixStage1Mask != 0 {
		return EquiXErrPartialSum
	}
	pair5 := pair2 + pair3
	if pair5&equixStage2Mask != 0 {
		return EquiXErrPartialSum
	}
	pair6 := pair4 + pair5
	if pair6&equixFullMask != 0 {
		return EquiXErrFinalSum
	}
	return EquiXOK
}

// -----------------------------------------------------------------------------
// Pure-Go HashX v1.0.0 Counter-Mode Program Generator & Interpreter (0-FPU, 0-alloc)
// -----------------------------------------------------------------------------

const (
	hashxProgramMaxSize     = 512
	hashxTargetCycle        = 192
	hashxRequirementSize    = 512
	hashxRequirementMuls    = 192
	hashxRequirementLatency = 195
	hashxRegNeedsDisplace   = 5
	hashxPortMapSize        = hashxTargetCycle + 4
	hashxNumPorts           = 3
	hashxMaxRetries         = 1
	hashxLog2BranchProb     = 4
	hashxBranchMask         = 0x80000000
)

type hashxOpcode int8

const (
	instrNone   hashxOpcode = -1
	instrUMulhR hashxOpcode = 0
	instrSMulhR hashxOpcode = 1
	instrMulR   hashxOpcode = 2
	instrSubR   hashxOpcode = 3
	instrXorR   hashxOpcode = 4
	instrAddRS  hashxOpcode = 5
	instrRorC   hashxOpcode = 6
	instrAddC   hashxOpcode = 7
	instrXorC   hashxOpcode = 8
	instrTarget hashxOpcode = 9
	instrBranch hashxOpcode = 10
)

type hashxPort uint8

const (
	portNone hashxPort = 0
	portP0   hashxPort = 1
	portP1   hashxPort = 2
	portP5   hashxPort = 4
	portP01  hashxPort = portP0 | portP1
	portP05  hashxPort = portP0 | portP5
	portP015 hashxPort = portP0 | portP1 | portP5
)

type hashxInstr struct {
	opcode hashxOpcode
	src    int8
	dst    int8
	imm32  uint32
	opPar  uint32
}

type siphashState struct {
	v0, v1, v2, v3 uint64
}

type siphashRNG struct {
	keys            siphashState
	counter         uint64
	buffer8         uint64
	buffer32        uint64
	count8, count32 uint8
}

func (g *siphashRNG) init(state siphashState) {
	g.keys = state
	g.counter = 0
	g.buffer8 = 0
	g.buffer32 = 0
	g.count8 = 0
	g.count32 = 0
}

func (g *siphashRNG) nextU8() uint8 {
	if g.count8 == 0 {
		g.buffer8 = siphash13Ctr(g.counter, g.keys)
		g.counter++
		g.count8 = 8
	}
	g.count8--
	return uint8(g.buffer8 >> (g.count8 * 8))
}

func (g *siphashRNG) nextU32() uint32 {
	if g.count32 == 0 {
		g.buffer32 = siphash13Ctr(g.counter, g.keys)
		g.counter++
		g.count32 = 2
	}
	g.count32--
	return uint32(g.buffer32 >> (g.count32 * 32))
}

func sipRound(v0, v1, v2, v3 uint64) (uint64, uint64, uint64, uint64) {
	v0 += v1
	v2 += v3
	v1 = bits.RotateLeft64(v1, 13)
	v3 = bits.RotateLeft64(v3, 16)
	v1 ^= v0
	v3 ^= v2
	v0 = bits.RotateLeft64(v0, 32)
	v2 += v1
	v0 += v3
	v1 = bits.RotateLeft64(v1, 17)
	v3 = bits.RotateLeft64(v3, 21)
	v1 ^= v2
	v3 ^= v0
	v2 = bits.RotateLeft64(v2, 32)
	return v0, v1, v2, v3
}

func siphash13Ctr(input uint64, keys siphashState) uint64 {
	v0, v1, v2, v3 := keys.v0, keys.v1, keys.v2, keys.v3
	v3 ^= input
	v0, v1, v2, v3 = sipRound(v0, v1, v2, v3)
	v0 ^= input
	v2 ^= 0xff
	v0, v1, v2, v3 = sipRound(v0, v1, v2, v3)
	v0, v1, v2, v3 = sipRound(v0, v1, v2, v3)
	v0, v1, v2, v3 = sipRound(v0, v1, v2, v3)
	return (v0 ^ v1) ^ (v2 ^ v3)
}

func siphash24CtrState512(keys siphashState, input uint64) [8]uint64 {
	v0, v1, v2, v3 := keys.v0, keys.v1, keys.v2, keys.v3
	v1 ^= 0xee
	v3 ^= input
	v0, v1, v2, v3 = sipRound(v0, v1, v2, v3)
	v0, v1, v2, v3 = sipRound(v0, v1, v2, v3)
	v0 ^= input
	v2 ^= 0xee
	v0, v1, v2, v3 = sipRound(v0, v1, v2, v3)
	v0, v1, v2, v3 = sipRound(v0, v1, v2, v3)
	v0, v1, v2, v3 = sipRound(v0, v1, v2, v3)
	v0, v1, v2, v3 = sipRound(v0, v1, v2, v3)

	var out [8]uint64
	out[0], out[1], out[2], out[3] = v0, v1, v2, v3

	v1 ^= 0xdd
	v0, v1, v2, v3 = sipRound(v0, v1, v2, v3)
	v0, v1, v2, v3 = sipRound(v0, v1, v2, v3)
	v0, v1, v2, v3 = sipRound(v0, v1, v2, v3)
	v0, v1, v2, v3 = sipRound(v0, v1, v2, v3)
	out[4], out[5], out[6], out[7] = v0, v1, v2, v3
	return out
}

type instrTemplate struct {
	opcode        hashxOpcode
	latency       int
	uop1          hashxPort
	uop2          hashxPort
	immediateMask uint32
	group         hashxOpcode
	immCanBe0     bool
	distinctDst   bool
	opParSrc      bool
	hasSrc        bool
	hasDst        bool
}

var (
	tplUMulhR = instrTemplate{opcode: instrUMulhR, latency: 4, uop1: portP1, uop2: portP5, group: instrUMulhR, hasSrc: true, hasDst: true}
	tplSMulhR = instrTemplate{opcode: instrSMulhR, latency: 4, uop1: portP1, uop2: portP5, group: instrSMulhR, hasSrc: true, hasDst: true}
	tplMulR   = instrTemplate{opcode: instrMulR, latency: 3, uop1: portP1, uop2: portNone, group: instrMulR, distinctDst: true, opParSrc: true, hasSrc: true, hasDst: true}
	tplSubR   = instrTemplate{opcode: instrSubR, latency: 1, uop1: portP015, uop2: portNone, group: instrAddRS, distinctDst: true, opParSrc: true, hasSrc: true, hasDst: true}
	tplXorR   = instrTemplate{opcode: instrXorR, latency: 1, uop1: portP015, uop2: portNone, group: instrXorR, distinctDst: true, opParSrc: true, hasSrc: true, hasDst: true}
	tplAddRS  = instrTemplate{opcode: instrAddRS, latency: 1, uop1: portP01, uop2: portNone, immediateMask: 3, group: instrAddRS, immCanBe0: true, distinctDst: true, opParSrc: true, hasSrc: true, hasDst: true}
	tplRorC   = instrTemplate{opcode: instrRorC, latency: 1, uop1: portP05, uop2: portNone, immediateMask: 63, group: instrRorC, distinctDst: true, hasDst: true}
	tplAddC   = instrTemplate{opcode: instrAddC, latency: 1, uop1: portP015, uop2: portNone, immediateMask: ^uint32(0), group: instrAddC, distinctDst: true, hasDst: true}
	tplXorC   = instrTemplate{opcode: instrXorC, latency: 1, uop1: portP015, uop2: portNone, immediateMask: ^uint32(0), group: instrXorC, distinctDst: true, hasDst: true}
	tplTarget = instrTemplate{opcode: instrTarget, latency: 1, uop1: portP015, uop2: portP015, group: instrTarget, distinctDst: true}
	tplBranch = instrTemplate{opcode: instrBranch, latency: 1, uop1: portP015, uop2: portP015, immediateMask: hashxBranchMask, group: instrBranch, distinctDst: true}

	instrLookup   = [8]*instrTemplate{&tplRorC, &tplXorC, &tplAddC, &tplAddC, &tplSubR, &tplXorR, &tplXorC, &tplAddRS}
	wideMulLookup = [2]*instrTemplate{&tplSMulhR, &tplUMulhR}
	mulLookup     = [1]*instrTemplate{&tplMulR}
	targetLookup  = [1]*instrTemplate{&tplTarget}
	branchLookup  = [1]*instrTemplate{&tplBranch}
)

type programItem struct {
	templates  []*instrTemplate
	mask0      uint8
	mask1      uint8
	duplicates bool
}

var (
	itemMul     = programItem{templates: mulLookup[:], mask0: 0, mask1: 0, duplicates: true}
	itemTarget  = programItem{templates: targetLookup[:], mask0: 0, mask1: 0, duplicates: true}
	itemBranch  = programItem{templates: branchLookup[:], mask0: 0, mask1: 0, duplicates: true}
	itemWideMul = programItem{templates: wideMulLookup[:], mask0: 1, mask1: 1, duplicates: true}
	itemAny     = programItem{templates: instrLookup[:], mask0: 7, mask1: 3, duplicates: false}

	programLayout = [36]*programItem{
		&itemMul, &itemTarget, &itemAny,
		&itemMul, &itemAny, &itemAny,
		&itemMul, &itemAny, &itemAny,
		&itemMul, &itemAny, &itemAny,
		&itemWideMul, &itemAny, &itemAny,
		&itemMul, &itemAny, &itemAny,
		&itemMul, &itemBranch, &itemAny,
		&itemMul, &itemAny, &itemAny,
		&itemWideMul, &itemAny, &itemAny,
		&itemMul, &itemAny, &itemAny,
		&itemMul, &itemAny, &itemAny,
		&itemMul, &itemAny, &itemAny,
	}
)

type registerInfo struct {
	latency   int
	lastOp    hashxOpcode
	lastOpPar uint32
}

type generatorCtx struct {
	cycle     int
	subCycle  int
	mulCount  int
	chainMul  bool
	latency   int
	gen       siphashRNG
	registers [8]registerInfo
	ports     [hashxPortMapSize][hashxNumPorts]hashxPort
}

// HashXContext holds a compiled/interpreted value-type HashX v1.0.0 counter-mode
// program and finalization SipHash keys (stack-allocatable, 0 heap allocations).
type HashXContext struct {
	code     [hashxProgramMaxSize]hashxInstr
	codeSize int
	keys     siphashState
	ready    bool
}

// Make initializes c from seed using Blake2b-512("HashX v1") and generates the
// 512-instruction HashX program, returning false if seed fails uniform complexity
// constraints (matching tevador/hashx hashx_make).
func (c *HashXContext) Make(seed []byte) bool {
	if c == nil {
		return false
	}
	c.ready = false
	keyBytes := crypto.Blake2b512WithSalt(hashxDefaultSalt, seed)
	key0 := siphashState{
		v0: binary.LittleEndian.Uint64(keyBytes[0:8]),
		v1: binary.LittleEndian.Uint64(keyBytes[8:16]),
		v2: binary.LittleEndian.Uint64(keyBytes[16:24]),
		v3: binary.LittleEndian.Uint64(keyBytes[24:32]),
	}
	key1 := siphashState{
		v0: binary.LittleEndian.Uint64(keyBytes[32:40]),
		v1: binary.LittleEndian.Uint64(keyBytes[40:48]),
		v2: binary.LittleEndian.Uint64(keyBytes[48:56]),
		v3: binary.LittleEndian.Uint64(keyBytes[56:64]),
	}
	if !c.generateProgram(key0) {
		return false
	}
	c.keys = key1
	c.ready = true
	return true
}

func selectTemplate(ctx *generatorCtx, lastInstr hashxOpcode, attempt int) *instrTemplate {
	item := programLayout[ctx.subCycle%36]
	for {
		idx := uint8(0)
		if item.mask0 != 0 {
			m := item.mask0
			if attempt > 0 {
				m = item.mask1
			}
			idx = ctx.gen.nextU8() & m
		}
		tpl := item.templates[idx]
		if item.duplicates || tpl.group != lastInstr {
			return tpl
		}
	}
}

func branchMask(gen *siphashRNG) uint32 {
	var mask uint32
	popcnt := 0
	for popcnt < hashxLog2BranchProb {
		bit := gen.nextU8() & 31
		bitmask := uint32(1) << bit
		if mask&bitmask == 0 {
			mask |= bitmask
			popcnt++
		}
	}
	return mask
}

func instrFromTemplate(tpl *instrTemplate, gen *siphashRNG, instr *hashxInstr) {
	instr.opcode = tpl.opcode
	instr.imm32 = 0
	if tpl.immediateMask != 0 {
		if tpl.immediateMask == hashxBranchMask {
			instr.imm32 = branchMask(gen)
		} else {
			for {
				instr.imm32 = gen.nextU32() & tpl.immediateMask
				if instr.imm32 != 0 || tpl.immCanBe0 {
					break
				}
			}
		}
	}
	if !tpl.opParSrc {
		if tpl.distinctDst {
			instr.opPar = ^uint32(0)
		} else {
			instr.opPar = gen.nextU32()
		}
	}
	if !tpl.hasSrc {
		instr.src = -1
	}
	if !tpl.hasDst {
		instr.dst = -1
	}
}

func selectRegister(avail *[8]int8, count int, gen *siphashRNG) (int8, bool) {
	if count == 0 {
		return -1, false
	}
	if count == 1 {
		return avail[0], true
	}
	idx := gen.nextU32() % uint32(count)
	return avail[idx], true
}

func selectSource(tpl *instrTemplate, instr *hashxInstr, ctx *generatorCtx, cycle int) bool {
	var avail [8]int8
	count := 0
	for i := int8(0); i < 8; i++ {
		if ctx.registers[i].latency <= cycle {
			avail[count] = i
			count++
		}
	}
	if count == 2 && instr.opcode == instrAddRS {
		if avail[0] == hashxRegNeedsDisplace || avail[1] == hashxRegNeedsDisplace {
			instr.src = hashxRegNeedsDisplace
			instr.opPar = uint32(hashxRegNeedsDisplace)
			return true
		}
	}
	reg, ok := selectRegister(&avail, count, &ctx.gen)
	if !ok {
		return false
	}
	instr.src = reg
	if tpl.opParSrc {
		instr.opPar = uint32(reg)
	}
	return true
}

func selectDestination(tpl *instrTemplate, instr *hashxInstr, ctx *generatorCtx, cycle int) bool {
	var avail [8]int8
	count := 0
	for i := int8(0); i < 8; i++ {
		ok := ctx.registers[i].latency <= cycle
		if tpl.distinctDst && i == instr.src {
			ok = false
		}
		if !ctx.chainMul && tpl.group == instrMulR && ctx.registers[i].lastOp == instrMulR {
			ok = false
		}
		if ctx.registers[i].lastOp == tpl.group && ctx.registers[i].lastOpPar == instr.opPar {
			ok = false
		}
		if instr.opcode == instrAddRS && i == hashxRegNeedsDisplace {
			ok = false
		}
		if ok {
			avail[count] = i
			count++
		}
	}
	reg, ok := selectRegister(&avail, count, &ctx.gen)
	if !ok {
		return false
	}
	instr.dst = reg
	return true
}

func scheduleUop(uop hashxPort, ctx *generatorCtx, cycle int, commit bool) int {
	for ; cycle < hashxPortMapSize; cycle++ {
		if (uop&portP5) != 0 && ctx.ports[cycle][2] == 0 {
			if commit {
				ctx.ports[cycle][2] = uop
			}
			return cycle
		}
		if (uop&portP0) != 0 && ctx.ports[cycle][0] == 0 {
			if commit {
				ctx.ports[cycle][0] = uop
			}
			return cycle
		}
		if (uop&portP1) != 0 && ctx.ports[cycle][1] == 0 {
			if commit {
				ctx.ports[cycle][1] = uop
			}
			return cycle
		}
	}
	return -1
}

func scheduleInstr(tpl *instrTemplate, ctx *generatorCtx, commit bool) int {
	if tpl.uop2 == portNone {
		return scheduleUop(tpl.uop1, ctx, ctx.cycle, commit)
	}
	for cycle := ctx.cycle; cycle < hashxPortMapSize; cycle++ {
		c1 := scheduleUop(tpl.uop1, ctx, cycle, false)
		c2 := scheduleUop(tpl.uop2, ctx, cycle, false)
		if c1 >= 0 && c1 == c2 {
			if commit {
				scheduleUop(tpl.uop1, ctx, cycle, true)
				scheduleUop(tpl.uop2, ctx, cycle, true)
			}
			return c1
		}
	}
	return -1
}

func (c *HashXContext) generateProgram(key siphashState) bool {
	var ctx generatorCtx
	ctx.gen.init(key)
	for i := 0; i < 8; i++ {
		ctx.registers[i].lastOp = instrNone
		ctx.registers[i].latency = 0
		ctx.registers[i].lastOpPar = ^uint32(0)
	}
	c.codeSize = 0

	attempt := 0
	lastInstr := instrNone

	for c.codeSize < hashxProgramMaxSize {
		instr := &c.code[c.codeSize]
		tpl := selectTemplate(&ctx, lastInstr, attempt)
		lastInstr = tpl.group

		instrFromTemplate(tpl, &ctx.gen, instr)

		scheduleCycle := scheduleInstr(tpl, &ctx, false)
		if scheduleCycle < 0 {
			break
		}

		ctx.chainMul = attempt > 0

		if tpl.hasSrc {
			if !selectSource(tpl, instr, &ctx, scheduleCycle) {
				if attempt < hashxMaxRetries {
					attempt++
					continue
				}
				ctx.subCycle += 3
				ctx.cycle = ctx.subCycle / 3
				attempt = 0
				continue
			}
		}

		if tpl.hasDst {
			if !selectDestination(tpl, instr, &ctx, scheduleCycle) {
				if attempt < hashxMaxRetries {
					attempt++
					continue
				}
				ctx.subCycle += 3
				ctx.cycle = ctx.subCycle / 3
				attempt = 0
				continue
			}
		}
		attempt = 0

		scheduleCycle = scheduleInstr(tpl, &ctx, true)
		if scheduleCycle < 0 || scheduleCycle >= hashxTargetCycle {
			break
		}

		if tpl.hasDst {
			ri := &ctx.registers[instr.dst]
			retireCycle := scheduleCycle + tpl.latency
			ri.latency = retireCycle
			ri.lastOp = tpl.group
			ri.lastOpPar = instr.opPar
			if retireCycle > ctx.latency {
				ctx.latency = retireCycle
			}
		}

		c.codeSize++
		if instr.opcode <= instrMulR {
			ctx.mulCount++
		}
		ctx.subCycle++
		if tpl.uop2 != portNone {
			ctx.subCycle++
		}
		ctx.cycle = ctx.subCycle / 3
	}

	return c.codeSize == hashxRequirementSize &&
		ctx.mulCount == hashxRequirementMuls &&
		ctx.latency == hashxRequirementLatency-1
}

func smulh64(a, b int64) uint64 {
	hi, _ := bits.Mul64(uint64(a), uint64(b))
	if a < 0 {
		hi -= uint64(b)
	}
	if b < 0 {
		hi -= uint64(a)
	}
	return hi
}

func (c *HashXContext) executeRegisters(input uint64) [8]uint64 {
	r := siphash24CtrState512(c.keys, input)

	target := 0
	branchEnable := true
	var result uint32
	code := c.code[:c.codeSize]

	for i := 0; i < len(code); i++ {
		instr := code[i]
		dst := uint(instr.dst) & 7
		src := uint(instr.src) & 7
		switch instr.opcode {
		case instrUMulhR:
			hi, _ := bits.Mul64(r[dst], r[src])
			r[dst] = hi
			result = uint32(hi)
		case instrSMulhR:
			hi := smulh64(int64(r[dst]), int64(r[src]))
			r[dst] = hi
			result = uint32(hi)
		case instrMulR:
			r[dst] *= r[src]
		case instrSubR:
			r[dst] -= r[src]
		case instrXorR:
			r[dst] ^= r[src]
		case instrAddRS:
			r[dst] += r[src] << (instr.imm32 & 3)
		case instrRorC:
			r[dst] = bits.RotateLeft64(r[dst], -int(instr.imm32))
		case instrAddC:
			r[dst] += uint64(int64(int32(instr.imm32)))
		case instrXorC:
			r[dst] ^= uint64(int64(int32(instr.imm32)))
		case instrTarget:
			target = i
		case instrBranch:
			if branchEnable && (result&instr.imm32) == 0 {
				i = target
				branchEnable = false
			}
		}
	}

	r[0] += c.keys.v0
	r[1] += c.keys.v1
	r[6] += c.keys.v2
	r[7] += c.keys.v3

	r[0], r[1], r[2], r[3] = sipRound(r[0], r[1], r[2], r[3])
	r[4], r[5], r[6], r[7] = sipRound(r[4], r[5], r[6], r[7])
	return r
}

// Exec32 executes the 32-byte counter-mode HashX function on input (0 allocs).
func (c *HashXContext) Exec32(input uint64) [32]byte {
	var out [32]byte
	if c == nil || !c.ready {
		return out
	}
	r := c.executeRegisters(input)
	binary.LittleEndian.PutUint64(out[0:8], r[0]^r[4])
	binary.LittleEndian.PutUint64(out[8:16], r[1]^r[5])
	binary.LittleEndian.PutUint64(out[16:24], r[2]^r[6])
	binary.LittleEndian.PutUint64(out[24:32], r[3]^r[7])
	return out
}

// ExecU64 executes the 8-byte Equi-X counter-mode HashX function on input,
// returning load64(output[0:8]) = r[0] ^ r[4] directly in a register (0 allocs).
func (c *HashXContext) ExecU64(input uint64) uint64 {
	if c == nil || !c.ready {
		return 0
	}
	r := c.executeRegisters(input)
	return r[0] ^ r[4]
}

// -----------------------------------------------------------------------------
// Pure-Go Equi-X 4-Stage Wagner Tree Solver & Miner (matches tevador/equix 1:1)
// -----------------------------------------------------------------------------

// EquiXSolverHeap holds the reusable bucket tables for EquiXSolve (~2.2 MiB in Go
// without unsafe unions; allocate once via NewEquiXSolverHeap and reuse across nonces
// for zero per-attempt allocations).
type EquiXSolverHeap struct {
	stage1Counts  [equixNumCoarseBuckets]uint16
	stage1Indices [equixNumCoarseBuckets][equixCoarseBucketItems]uint16
	stage1Data    [equixNumCoarseBuckets][equixCoarseBucketItems]uint64

	stage2Counts  [equixNumCoarseBuckets]uint16
	stage2Indices [equixNumCoarseBuckets][equixCoarseBucketItems]uint32
	stage2Data    [equixNumCoarseBuckets][equixCoarseBucketItems]uint64

	stage3Counts  [equixNumCoarseBuckets]uint16
	stage3Indices [equixNumCoarseBuckets][equixCoarseBucketItems]uint32
	stage3Data    [equixNumCoarseBuckets][equixCoarseBucketItems]uint32

	scratchCounts  [equixNumFineBuckets]uint8
	scratchBuckets [equixNumFineBuckets][equixFineBucketItems]uint16
}

// NewEquiXSolverHeap allocates a reusable Equi-X solver scratchpad.
func NewEquiXSolverHeap() *EquiXSolverHeap {
	return &EquiXSolverHeap{}
}

func makeEquiXItem(bucket, left, right uint32) uint32 {
	return (left << 17) | (right << 8) | bucket
}

func itemBucket(item uint32) uint32   { return item & (equixNumCoarseBuckets - 1) }
func itemLeftIdx(item uint32) uint32  { return item >> 17 }
func itemRightIdx(item uint32) uint32 { return (item >> 8) & 511 }
func invertCoarse(idx uint32) uint32  { return (-idx) & (equixNumCoarseBuckets - 1) }
func invertScratch(idx uint32) uint32 { return (-idx) & (equixNumFineBuckets - 1) }

func buildSolutionStage1(heap *EquiXSolverHeap, root uint32) (uint16, uint16) {
	bucket := itemBucket(root)
	bucketInv := invertCoarse(bucket)
	left := heap.stage1Indices[bucket][itemLeftIdx(root)]
	right := heap.stage1Indices[bucketInv][itemRightIdx(root)]
	if !treeCmp1(left, right) {
		left, right = right, left
	}
	return left, right
}

func buildSolutionStage2(heap *EquiXSolverHeap, root uint32) (uint16, uint16, uint16, uint16) {
	bucket := itemBucket(root)
	bucketInv := invertCoarse(bucket)
	l0, l1 := buildSolutionStage1(heap, heap.stage2Indices[bucket][itemLeftIdx(root)])
	r0, r1 := buildSolutionStage1(heap, heap.stage2Indices[bucketInv][itemRightIdx(root)])
	if !treeCmp2(l0, l1, r0, r1) {
		l0, l1, r0, r1 = r0, r1, l0, l1
	}
	return l0, l1, r0, r1
}

func buildSolution(heap *EquiXSolverHeap, left, right uint32) [EquiXSolutionSize]byte {
	var idx [EquiXNumIdx]uint16
	idx[0], idx[1], idx[2], idx[3] = buildSolutionStage2(heap, left)
	idx[4], idx[5], idx[6], idx[7] = buildSolutionStage2(heap, right)
	if !treeCmp4(&idx) {
		idx[0], idx[4] = idx[4], idx[0]
		idx[1], idx[5] = idx[5], idx[1]
		idx[2], idx[6] = idx[6], idx[2]
		idx[3], idx[7] = idx[7], idx[3]
	}
	return encodeEquiXIndices(idx)
}

// EquiXSolve finds up to EquiXMaxSols (8) canonical 16-byte Equi-X solutions for
// challenge, matching upstream tevador/equix equix_solve bit-for-bit.
// If heap is nil, a fresh EquiXSolverHeap is allocated automatically.
func EquiXSolve(challenge []byte, heap *EquiXSolverHeap) [][EquiXSolutionSize]byte {
	var ctx HashXContext
	if !ctx.Make(challenge) {
		return nil
	}
	if heap == nil {
		heap = NewEquiXSolverHeap()
	}

	// Stage 0: evaluate HashX across [0, 65536) and bucket by low 8 bits.
	clear(heap.stage1Counts[:])
	for i := uint32(0); i < equixIndexSpace; i++ {
		val := ctx.ExecU64(uint64(i))
		bIdx := val & (equixNumCoarseBuckets - 1)
		pos := heap.stage1Counts[bIdx]
		if pos >= equixCoarseBucketItems {
			continue
		}
		heap.stage1Counts[bIdx] = pos + 1
		heap.stage1Indices[bIdx][pos] = uint16(i)
		heap.stage1Data[bIdx][pos] = val >> 8 // 52 remaining of 60 bits
	}

	// Stage 1: match complementary 15-bit pairs (8 coarse + 7 fine bits).
	clear(heap.stage2Counts[:])
	const buckEnd = equixNumCoarseBuckets/2 + 1
	for bIdx := uint32(0); bIdx < buckEnd; bIdx++ {
		cplBucket := invertCoarse(bIdx)
		var carry uint64
		if bIdx != 0 {
			carry = 1
		}
		clear(heap.scratchCounts[:])
		cplSize := uint32(heap.stage1Counts[cplBucket])

		makePairs1 := func(itemIdx uint32) {
			val := heap.stage1Data[bIdx][itemIdx] + carry
			fineBuck := uint32(val) & (equixNumFineBuckets - 1)
			fineCpl := invertScratch(fineBuck)
			fineCplSize := uint32(heap.scratchCounts[fineCpl])
			for fIdx := uint32(0); fIdx < fineCplSize; fIdx++ {
				cplIdx := uint32(heap.scratchBuckets[fineCpl][fIdx])
				sum := (val + heap.stage1Data[cplBucket][cplIdx]) >> 7 // 45 bits
				s2Buck := uint32(sum) & (equixNumCoarseBuckets - 1)
				s2Pos := heap.stage2Counts[s2Buck]
				if s2Pos >= equixCoarseBucketItems {
					continue
				}
				heap.stage2Counts[s2Buck] = s2Pos + 1
				heap.stage2Indices[s2Buck][s2Pos] = makeEquiXItem(bIdx, itemIdx, cplIdx)
				heap.stage2Data[s2Buck][s2Pos] = sum >> 8 // 37 bits
			}
		}

		for itemIdx := uint32(0); itemIdx < cplSize; itemIdx++ {
			val := heap.stage1Data[cplBucket][itemIdx]
			fineBuck := uint32(val) & (equixNumFineBuckets - 1)
			finePos := heap.scratchCounts[fineBuck]
			if finePos >= equixFineBucketItems {
				continue
			}
			heap.scratchCounts[fineBuck] = finePos + 1
			heap.scratchBuckets[fineBuck][finePos] = uint16(itemIdx)
			if cplBucket == bIdx {
				makePairs1(itemIdx)
			}
		}
		if cplBucket != bIdx {
			bSize := uint32(heap.stage1Counts[bIdx])
			for itemIdx := uint32(0); itemIdx < bSize; itemIdx++ {
				makePairs1(itemIdx)
			}
		}
	}

	// Stage 2: match complementary 30-bit 4-tuples.
	clear(heap.stage3Counts[:])
	for bIdx := uint32(0); bIdx < buckEnd; bIdx++ {
		cplBucket := invertCoarse(bIdx)
		var carry uint64
		if bIdx != 0 {
			carry = 1
		}
		clear(heap.scratchCounts[:])
		cplSize := uint32(heap.stage2Counts[cplBucket])

		makePairs2 := func(itemIdx uint32) {
			val := heap.stage2Data[bIdx][itemIdx] + carry
			fineBuck := uint32(val) & (equixNumFineBuckets - 1)
			fineCpl := invertScratch(fineBuck)
			fineCplSize := uint32(heap.scratchCounts[fineCpl])
			for fIdx := uint32(0); fIdx < fineCplSize; fIdx++ {
				cplIdx := uint32(heap.scratchBuckets[fineCpl][fIdx])
				sum := (val + heap.stage2Data[cplBucket][cplIdx]) >> 7 // 30 bits
				s3Buck := uint32(sum) & (equixNumCoarseBuckets - 1)
				s3Pos := heap.stage3Counts[s3Buck]
				if s3Pos >= equixCoarseBucketItems {
					continue
				}
				heap.stage3Counts[s3Buck] = s3Pos + 1
				heap.stage3Indices[s3Buck][s3Pos] = makeEquiXItem(bIdx, itemIdx, cplIdx)
				heap.stage3Data[s3Buck][s3Pos] = uint32(sum >> 8) // 22 bits
			}
		}

		for itemIdx := uint32(0); itemIdx < cplSize; itemIdx++ {
			val := heap.stage2Data[cplBucket][itemIdx]
			fineBuck := uint32(val) & (equixNumFineBuckets - 1)
			finePos := heap.scratchCounts[fineBuck]
			if finePos >= equixFineBucketItems {
				continue
			}
			heap.scratchCounts[fineBuck] = finePos + 1
			heap.scratchBuckets[fineBuck][finePos] = uint16(itemIdx)
			if cplBucket == bIdx {
				makePairs2(itemIdx)
			}
		}
		if cplBucket != bIdx {
			bSize := uint32(heap.stage2Counts[bIdx])
			for itemIdx := uint32(0); itemIdx < bSize; itemIdx++ {
				makePairs2(itemIdx)
			}
		}
	}

	// Stage 3: match final 60-bit 8-tuples (8 coarse + 7 fine + 15 upper zero bits).
	var out [EquiXMaxSols][EquiXSolutionSize]byte
	solsFound := 0
	for bIdx := uint32(0); bIdx < buckEnd; bIdx++ {
		cplBucket := invertCoarse(bIdx)
		var carry uint32
		if bIdx != 0 {
			carry = 1
		}
		clear(heap.scratchCounts[:])
		cplSize := uint32(heap.stage3Counts[cplBucket])

		makePairs3 := func(itemIdx uint32) bool {
			val := heap.stage3Data[bIdx][itemIdx] + carry
			fineBuck := val & (equixNumFineBuckets - 1)
			fineCpl := invertScratch(fineBuck)
			fineCplSize := uint32(heap.scratchCounts[fineCpl])
			for fIdx := uint32(0); fIdx < fineCplSize; fIdx++ {
				cplIdx := uint32(heap.scratchBuckets[fineCpl][fIdx])
				sum := (val + heap.stage3Data[cplBucket][cplIdx]) >> 7 // 15 bits
				if uint64(sum)&equixStage1Mask == 0 {
					left := heap.stage3Indices[bIdx][itemIdx]
					right := heap.stage3Indices[cplBucket][cplIdx]
					out[solsFound] = buildSolution(heap, left, right)
					solsFound++
					if solsFound >= EquiXMaxSols {
						return true
					}
				}
			}
			return false
		}

		for itemIdx := uint32(0); itemIdx < cplSize; itemIdx++ {
			val := heap.stage3Data[cplBucket][itemIdx]
			fineBuck := val & (equixNumFineBuckets - 1)
			finePos := heap.scratchCounts[fineBuck]
			if finePos >= equixFineBucketItems {
				continue
			}
			heap.scratchCounts[fineBuck] = finePos + 1
			heap.scratchBuckets[fineBuck][finePos] = uint16(itemIdx)
			if cplBucket == bIdx {
				if makePairs3(itemIdx) {
					return out[:solsFound]
				}
			}
		}
		if cplBucket != bIdx {
			bSize := uint32(heap.stage3Counts[bIdx])
			for itemIdx := uint32(0); itemIdx < bSize; itemIdx++ {
				if makePairs3(itemIdx) {
					return out[:solsFound]
				}
			}
		}
	}
	if solsFound == 0 {
		return nil
	}
	return out[:solsFound]
}

// MineEquiXPoW searches sequentially over 8-byte EquiXSalt nonces for a canonical
// 16-byte Equi-X solution satisfying BOTH EquiXVerify(C, sol) == EquiXOK AND
// CheckEquiXEffort(C, sol, difficulty). Returns (zeroNonce, nil, nil) when difficulty == 0.
func MineEquiXPoW(
	ctx context.Context,
	chainID uint64,
	addr types.Address,
	prevHash types.Hash,
	difficulty uint64,
) (nom.Nonce, []byte, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return nom.Nonce{}, nil, err
	}
	if difficulty == 0 {
		return nom.Nonce{}, nil, nil
	}

	heap := NewEquiXSolverHeap()
	for ctr := uint64(0); ; ctr++ {
		if err := ctx.Err(); err != nil {
			return nom.Nonce{}, nil, err
		}
		var nonce nom.Nonce
		binary.LittleEndian.PutUint64(nonce.Data[:], ctr)
		challenge := DeriveEquiXChallenge(chainID, addr, prevHash, nonce)
		sols := EquiXSolve(challenge[:], heap)
		for _, sol := range sols {
			if CheckEquiXEffort(challenge, sol, difficulty) {
				out := make([]byte, EquiXSolutionSize)
				copy(out, sol[:])
				return nonce, out, nil
			}
		}
		if ctr == ^uint64(0) {
			return nom.Nonce{}, nil, ErrNonceExhausted
		}
	}
}
