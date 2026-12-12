package zkverify

import (
	"crypto/sha3"
	"encoding/binary"
	"errors"
	"math/bits"
)

const (
	// SHA3256RateBytes is the FIPS-202 byte rate (1088 bits = 136 bytes) of SHA3-256.
	SHA3256RateBytes = 136

	// MerkleDomainLeaf is the domain separation prefix byte (0x00) for Merkle leaf hashes.
	MerkleDomainLeaf byte = 0x00

	// MerkleDomainInternal is the domain separation prefix byte (0x01) for Merkle internal node hashes.
	MerkleDomainInternal byte = 0x01

	// sha3DomainPad is the FIPS-202 SHA-3 domain separation suffix/padding byte (0x06).
	sha3DomainPad byte = 0x06
)

var (
	ErrInvalidMerkleLeafCount = errors.New("zkverify: merkle leaf count must be a power of two >= 1")
	ErrInvalidMerkleQueries   = errors.New("zkverify: merkle query indices must be non-empty, sorted, unique, and in range")
)

var keccakRoundConstants = [24]uint64{
	0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
	0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
	0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
	0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
	0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
	0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
}

// ExactSHA3Permutations returns the exact number of Keccak-f[1600] permutations executed
// by a single FIPS-202 SHA3-256 call over inputLen bytes: int(inputLen/136) + 1.
func ExactSHA3Permutations(inputLen int) int {
	return (inputLen / SHA3256RateBytes) + 1
}

// sha3CounterSponge is a stack-allocated, 0-heap-alloc FIPS-202 SHA3-256 sponge that counts
// every Keccak-f[1600] permutation and aborts immediately if cumulative permutations exceed maxPerms.
type sha3CounterSponge struct {
	a         [25]uint64
	buf       [SHA3256RateBytes]byte
	pos       int
	permCount *int
	maxPerms  int
	exceeded  bool
}

func newSHA3CounterSponge(permCount *int, maxPerms int) sha3CounterSponge {
	return sha3CounterSponge{
		permCount: permCount,
		maxPerms:  maxPerms,
	}
}

func (s *sha3CounterSponge) reset() {
	s.a = [25]uint64{}
	s.pos = 0
}

func (s *sha3CounterSponge) writeByte(b byte) bool {
	if s.exceeded {
		return false
	}
	s.buf[s.pos] = b
	s.pos++
	if s.pos == SHA3256RateBytes {
		if !s.absorbBlock(s.buf[:]) {
			return false
		}
		s.pos = 0
	}
	return true
}

func (s *sha3CounterSponge) write(p []byte) bool {
	if s.exceeded {
		return false
	}
	if s.pos > 0 {
		n := copy(s.buf[s.pos:], p)
		s.pos += n
		p = p[n:]
		if s.pos == SHA3256RateBytes {
			if !s.absorbBlock(s.buf[:]) {
				return false
			}
			s.pos = 0
		}
	}
	for len(p) >= SHA3256RateBytes {
		if !s.absorbBlock(p[:SHA3256RateBytes]) {
			return false
		}
		p = p[SHA3256RateBytes:]
	}
	if len(p) > 0 {
		s.pos = copy(s.buf[:], p)
	}
	return true
}

func (s *sha3CounterSponge) writeString(p string) bool {
	if s.exceeded {
		return false
	}
	for i := 0; i < len(p); i++ {
		if !s.writeByte(p[i]) {
			return false
		}
	}
	return true
}

func (s *sha3CounterSponge) finalize() ([32]byte, bool) {
	var out [32]byte
	if s.exceeded {
		return out, false
	}
	clear(s.buf[s.pos:])
	s.buf[s.pos] ^= sha3DomainPad
	s.buf[SHA3256RateBytes-1] ^= 0x80
	if !s.absorbBlock(s.buf[:]) {
		return out, false
	}
	binary.LittleEndian.PutUint64(out[0:8], s.a[0])
	binary.LittleEndian.PutUint64(out[8:16], s.a[1])
	binary.LittleEndian.PutUint64(out[16:24], s.a[2])
	binary.LittleEndian.PutUint64(out[24:32], s.a[3])
	return out, true
}

func (s *sha3CounterSponge) absorbBlock(block []byte) bool {
	if s.permCount != nil {
		*s.permCount++
		if s.maxPerms > 0 && *s.permCount > s.maxPerms {
			s.exceeded = true
			return false
		}
	}
	_ = block[SHA3256RateBytes-1]
	s.a[0] ^= binary.LittleEndian.Uint64(block[0:8])
	s.a[1] ^= binary.LittleEndian.Uint64(block[8:16])
	s.a[2] ^= binary.LittleEndian.Uint64(block[16:24])
	s.a[3] ^= binary.LittleEndian.Uint64(block[24:32])
	s.a[4] ^= binary.LittleEndian.Uint64(block[32:40])
	s.a[5] ^= binary.LittleEndian.Uint64(block[40:48])
	s.a[6] ^= binary.LittleEndian.Uint64(block[48:56])
	s.a[7] ^= binary.LittleEndian.Uint64(block[56:64])
	s.a[8] ^= binary.LittleEndian.Uint64(block[64:72])
	s.a[9] ^= binary.LittleEndian.Uint64(block[72:80])
	s.a[10] ^= binary.LittleEndian.Uint64(block[80:88])
	s.a[11] ^= binary.LittleEndian.Uint64(block[88:96])
	s.a[12] ^= binary.LittleEndian.Uint64(block[96:104])
	s.a[13] ^= binary.LittleEndian.Uint64(block[104:112])
	s.a[14] ^= binary.LittleEndian.Uint64(block[112:120])
	s.a[15] ^= binary.LittleEndian.Uint64(block[120:128])
	s.a[16] ^= binary.LittleEndian.Uint64(block[128:136])
	keccakF1600Perm(&s.a)
	return true
}

// keccakF1600Perm executes the 24-round FIPS-202 Keccak-f[1600] permutation with 0 allocations.
func keccakF1600Perm(a *[25]uint64) {
	a00, a01, a02, a03, a04 := a[0], a[1], a[2], a[3], a[4]
	a05, a06, a07, a08, a09 := a[5], a[6], a[7], a[8], a[9]
	a10, a11, a12, a13, a14 := a[10], a[11], a[12], a[13], a[14]
	a15, a16, a17, a18, a19 := a[15], a[16], a[17], a[18], a[19]
	a20, a21, a22, a23, a24 := a[20], a[21], a[22], a[23], a[24]

	for ir := 0; ir < 24; ir += 2 {
		c0 := a00 ^ a05 ^ a10 ^ a15 ^ a20
		c1 := a01 ^ a06 ^ a11 ^ a16 ^ a21
		c2 := a02 ^ a07 ^ a12 ^ a17 ^ a22
		c3 := a03 ^ a08 ^ a13 ^ a18 ^ a23
		c4 := a04 ^ a09 ^ a14 ^ a19 ^ a24

		d := c4 ^ bits.RotateLeft64(c1, 1)
		a00 ^= d
		a05 ^= d
		a10 ^= d
		a15 ^= d
		a20 ^= d

		d = c0 ^ bits.RotateLeft64(c2, 1)
		a01 ^= d
		a06 ^= d
		a11 ^= d
		a16 ^= d
		a21 ^= d

		d = c1 ^ bits.RotateLeft64(c3, 1)
		a02 ^= d
		a07 ^= d
		a12 ^= d
		a17 ^= d
		a22 ^= d

		d = c2 ^ bits.RotateLeft64(c4, 1)
		a03 ^= d
		a08 ^= d
		a13 ^= d
		a18 ^= d
		a23 ^= d

		d = c3 ^ bits.RotateLeft64(c0, 1)
		a04 ^= d
		a09 ^= d
		a14 ^= d
		a19 ^= d
		a24 ^= d

		r0 := a00
		r1 := bits.RotateLeft64(a06, 44)
		r2 := bits.RotateLeft64(a12, 43)
		r3 := bits.RotateLeft64(a18, 21)
		r4 := bits.RotateLeft64(a24, 14)
		b00 := r0 ^ (r2 &^ r1) ^ keccakRoundConstants[ir]
		b01 := r1 ^ (r3 &^ r2)
		b02 := r2 ^ (r4 &^ r3)
		b03 := r3 ^ (r0 &^ r4)
		b04 := r4 ^ (r1 &^ r0)

		r0 = bits.RotateLeft64(a03, 28)
		r1 = bits.RotateLeft64(a09, 20)
		r2 = bits.RotateLeft64(a10, 3)
		r3 = bits.RotateLeft64(a16, 45)
		r4 = bits.RotateLeft64(a22, 61)
		b05 := r0 ^ (r2 &^ r1)
		b06 := r1 ^ (r3 &^ r2)
		b07 := r2 ^ (r4 &^ r3)
		b08 := r3 ^ (r0 &^ r4)
		b09 := r4 ^ (r1 &^ r0)

		r0 = bits.RotateLeft64(a01, 1)
		r1 = bits.RotateLeft64(a07, 6)
		r2 = bits.RotateLeft64(a13, 25)
		r3 = bits.RotateLeft64(a19, 8)
		r4 = bits.RotateLeft64(a20, 18)
		b10 := r0 ^ (r2 &^ r1)
		b11 := r1 ^ (r3 &^ r2)
		b12 := r2 ^ (r4 &^ r3)
		b13 := r3 ^ (r0 &^ r4)
		b14 := r4 ^ (r1 &^ r0)

		r0 = bits.RotateLeft64(a04, 27)
		r1 = bits.RotateLeft64(a05, 36)
		r2 = bits.RotateLeft64(a11, 10)
		r3 = bits.RotateLeft64(a17, 15)
		r4 = bits.RotateLeft64(a23, 56)
		b15 := r0 ^ (r2 &^ r1)
		b16 := r1 ^ (r3 &^ r2)
		b17 := r2 ^ (r4 &^ r3)
		b18 := r3 ^ (r0 &^ r4)
		b19 := r4 ^ (r1 &^ r0)

		r0 = bits.RotateLeft64(a02, 62)
		r1 = bits.RotateLeft64(a08, 55)
		r2 = bits.RotateLeft64(a14, 39)
		r3 = bits.RotateLeft64(a15, 41)
		r4 = bits.RotateLeft64(a21, 2)
		b20 := r0 ^ (r2 &^ r1)
		b21 := r1 ^ (r3 &^ r2)
		b22 := r2 ^ (r4 &^ r3)
		b23 := r3 ^ (r0 &^ r4)
		b24 := r4 ^ (r1 &^ r0)

		c0 = b00 ^ b05 ^ b10 ^ b15 ^ b20
		c1 = b01 ^ b06 ^ b11 ^ b16 ^ b21
		c2 = b02 ^ b07 ^ b12 ^ b17 ^ b22
		c3 = b03 ^ b08 ^ b13 ^ b18 ^ b23
		c4 = b04 ^ b09 ^ b14 ^ b19 ^ b24

		d = c4 ^ bits.RotateLeft64(c1, 1)
		b00 ^= d
		b05 ^= d
		b10 ^= d
		b15 ^= d
		b20 ^= d

		d = c0 ^ bits.RotateLeft64(c2, 1)
		b01 ^= d
		b06 ^= d
		b11 ^= d
		b16 ^= d
		b21 ^= d

		d = c1 ^ bits.RotateLeft64(c3, 1)
		b02 ^= d
		b07 ^= d
		b12 ^= d
		b17 ^= d
		b22 ^= d

		d = c2 ^ bits.RotateLeft64(c4, 1)
		b03 ^= d
		b08 ^= d
		b13 ^= d
		b18 ^= d
		b23 ^= d

		d = c3 ^ bits.RotateLeft64(c0, 1)
		b04 ^= d
		b09 ^= d
		b14 ^= d
		b19 ^= d
		b24 ^= d

		r0 = b00
		r1 = bits.RotateLeft64(b06, 44)
		r2 = bits.RotateLeft64(b12, 43)
		r3 = bits.RotateLeft64(b18, 21)
		r4 = bits.RotateLeft64(b24, 14)
		a00 = r0 ^ (r2 &^ r1) ^ keccakRoundConstants[ir+1]
		a01 = r1 ^ (r3 &^ r2)
		a02 = r2 ^ (r4 &^ r3)
		a03 = r3 ^ (r0 &^ r4)
		a04 = r4 ^ (r1 &^ r0)

		r0 = bits.RotateLeft64(b03, 28)
		r1 = bits.RotateLeft64(b09, 20)
		r2 = bits.RotateLeft64(b10, 3)
		r3 = bits.RotateLeft64(b16, 45)
		r4 = bits.RotateLeft64(b22, 61)
		a05 = r0 ^ (r2 &^ r1)
		a06 = r1 ^ (r3 &^ r2)
		a07 = r2 ^ (r4 &^ r3)
		a08 = r3 ^ (r0 &^ r4)
		a09 = r4 ^ (r1 &^ r0)

		r0 = bits.RotateLeft64(b01, 1)
		r1 = bits.RotateLeft64(b07, 6)
		r2 = bits.RotateLeft64(b13, 25)
		r3 = bits.RotateLeft64(b19, 8)
		r4 = bits.RotateLeft64(b20, 18)
		a10 = r0 ^ (r2 &^ r1)
		a11 = r1 ^ (r3 &^ r2)
		a12 = r2 ^ (r4 &^ r3)
		a13 = r3 ^ (r0 &^ r4)
		a14 = r4 ^ (r1 &^ r0)

		r0 = bits.RotateLeft64(b04, 27)
		r1 = bits.RotateLeft64(b05, 36)
		r2 = bits.RotateLeft64(b11, 10)
		r3 = bits.RotateLeft64(b17, 15)
		r4 = bits.RotateLeft64(b23, 56)
		a15 = r0 ^ (r2 &^ r1)
		a16 = r1 ^ (r3 &^ r2)
		a17 = r2 ^ (r4 &^ r3)
		a18 = r3 ^ (r0 &^ r4)
		a19 = r4 ^ (r1 &^ r0)

		r0 = bits.RotateLeft64(b02, 62)
		r1 = bits.RotateLeft64(b08, 55)
		r2 = bits.RotateLeft64(b14, 39)
		r3 = bits.RotateLeft64(b15, 41)
		r4 = bits.RotateLeft64(b21, 2)
		a20 = r0 ^ (r2 &^ r1)
		a21 = r1 ^ (r3 &^ r2)
		a22 = r2 ^ (r4 &^ r3)
		a23 = r3 ^ (r0 &^ r4)
		a24 = r4 ^ (r1 &^ r0)
	}

	a[0], a[1], a[2], a[3], a[4] = a00, a01, a02, a03, a04
	a[5], a[6], a[7], a[8], a[9] = a05, a06, a07, a08, a09
	a[10], a[11], a[12], a[13], a[14] = a10, a11, a12, a13, a14
	a[15], a[16], a[17], a[18], a[19] = a15, a16, a17, a18, a19
	a[20], a[21], a[22], a[23], a[24] = a20, a21, a22, a23, a24
}

// HashMerkleLeaf computes SHA3-256([0x00] || leafBytes) with 0 heap allocations,
// counting exact Keccak-f[1600] permutations and aborting immediately if *permCount > maxPerms.
func HashMerkleLeaf(leafBytes []byte, permCount *int, maxPerms int) ([32]byte, bool) {
	s := newSHA3CounterSponge(permCount, maxPerms)
	if !s.writeByte(MerkleDomainLeaf) {
		return [32]byte{}, false
	}
	if !s.write(leafBytes) {
		return [32]byte{}, false
	}
	return s.finalize()
}

// HashMerkleInternal computes SHA3-256([0x01] || left[32] || right[32]) with 0 heap allocations
// (inputLen = 65 < 136 => exact 1 Keccak-f[1600] permutation), aborting if *permCount > maxPerms.
func HashMerkleInternal(left, right [32]byte, permCount *int, maxPerms int) ([32]byte, bool) {
	s := newSHA3CounterSponge(permCount, maxPerms)
	s.buf[0] = MerkleDomainInternal
	copy(s.buf[1:33], left[:])
	copy(s.buf[33:65], right[:])
	s.pos = 65
	return s.finalize()
}

// hashMerkleLeafProver uses stdlib hardware-accelerated SHA3-256 on the prover side.
func hashMerkleLeafProver(leafBytes []byte) [32]byte {
	h := sha3.New256()
	_, _ = h.Write([]byte{MerkleDomainLeaf})
	_, _ = h.Write(leafBytes)
	var out [32]byte
	_ = h.Sum(out[:0])
	return out
}

// hashMerkleInternalProver computes SHA3-256([0x01] || left || right) on the prover side.
func hashMerkleInternalProver(left, right [32]byte) [32]byte {
	var buf [65]byte
	buf[0] = MerkleDomainInternal
	copy(buf[1:33], left[:])
	copy(buf[33:65], right[:])
	return sha3.Sum256(buf[:])
}

// ValidateSortedUniqueIndices verifies that numLeaves is a power of two >= 1,
// 1 <= len(indices) <= maxQueries, and indices are strictly ascending and < numLeaves.
func ValidateSortedUniqueIndices(numLeaves uint32, indices []uint32, maxQueries int) bool {
	if numLeaves == 0 || (numLeaves&(numLeaves-1)) != 0 {
		return false
	}
	k := len(indices)
	if k == 0 || (maxQueries > 0 && k > maxQueries) || uint32(k) > numLeaves {
		return false
	}
	for i := 0; i < k; i++ {
		if indices[i] >= numLeaves {
			return false
		}
		if i > 0 && indices[i] <= indices[i-1] {
			return false
		}
	}
	return true
}

// MerkleTree is a complete binary SHA3-256 Merkle tree over 2^h domain-separated leaves.
// Heap layout: nodes[1] is the root; nodes[numLeaves + i] is leaf i (0 <= i < numLeaves).
type MerkleTree struct {
	numLeaves uint32
	height    int
	nodes     [][32]byte
}

// BuildMerkleTreeFromHashes constructs a binary MerkleTree from pre-hashed 32-byte leaves.
func BuildMerkleTreeFromHashes(leafHashes [][32]byte) (*MerkleTree, error) {
	n := len(leafHashes)
	if n == 0 || (n&(n-1)) != 0 {
		return nil, ErrInvalidMerkleLeafCount
	}
	nodes := make([][32]byte, 2*n)
	copy(nodes[n:], leafHashes)
	for i := n - 1; i >= 1; i-- {
		nodes[i] = hashMerkleInternalProver(nodes[2*i], nodes[2*i+1])
	}
	return &MerkleTree{
		numLeaves: uint32(n),
		height:    bits.TrailingZeros32(uint32(n)),
		nodes:     nodes,
	}, nil
}

// BuildMerkleTree hashes each leaf with domain prefix 0x00 and builds the complete binary tree.
func BuildMerkleTree(leaves [][]byte) (*MerkleTree, error) {
	n := len(leaves)
	if n == 0 || (n&(n-1)) != 0 {
		return nil, ErrInvalidMerkleLeafCount
	}
	leafHashes := make([][32]byte, n)
	for i, lf := range leaves {
		leafHashes[i] = hashMerkleLeafProver(lf)
	}
	return BuildMerkleTreeFromHashes(leafHashes)
}

// Root returns the 32-byte Merkle root commitment.
func (t *MerkleTree) Root() [32]byte {
	return t.nodes[1]
}

// NumLeaves returns the number of leaves in the tree.
func (t *MerkleTree) NumLeaves() uint32 {
	return t.numLeaves
}

// ProveMulti generates a canonical deduplicated sorted-index Merkle multiproof for indices.
// Returns an error if indices are empty, out of range, unsorted, or contain duplicates.
func (t *MerkleTree) ProveMulti(indices []uint32) ([]byte, error) {
	if !ValidateSortedUniqueIndices(t.numLeaves, indices, 0) {
		return nil, ErrInvalidMerkleQueries
	}
	pos := make([]uint32, len(indices))
	copy(pos, indices)

	// Pre-bound sibling capacity: at most len(indices) * height * 32 bytes.
	out := make([]byte, 0, len(indices)*t.height*32)
	m := len(pos)
	levelOffset := t.numLeaves
	for lvl := t.height; lvl >= 1; lvl-- {
		write := 0
		read := 0
		for read < m {
			idx := pos[read]
			if (idx & 1) == 0 {
				if read+1 < m && pos[read+1] == idx+1 {
					read += 2
				} else {
					sib := t.nodes[levelOffset+idx+1]
					out = append(out, sib[:]...)
					read++
				}
			} else {
				sib := t.nodes[levelOffset+idx-1]
				out = append(out, sib[:]...)
				read++
			}
			pos[write] = idx >> 1
			write++
		}
		m = write
		levelOffset >>= 1
	}
	return out, nil
}

// VerifyMerkleMultiProofStream verifies a canonical deduplicated Merkle multiproof reading
// strictly required sibling hashes from proof[0:], using caller-supplied arena scratch slices
// (len(scratchPos) >= len(indices) and len(scratchHashes) >= len(indices)) for 0 heap allocations.
//
// It enforces:
//   - numLeaves is a power of two >= 1
//   - 1 <= len(indices) <= MaxTotalMerkleQueries
//   - indices are strictly ascending (no duplicates, no unsorted order) and < numLeaves
//   - cumulative Keccak-f[1600] permutations in *permCount never exceed maxPerms
//
// Returns (bytesConsumed, true) iff the reconstructed root matches expectedRoot.
func VerifyMerkleMultiProofStream(
	expectedRoot [32]byte,
	numLeaves uint32,
	indices []uint32,
	leafHashes [][32]byte,
	proof []byte,
	scratchPos []uint32,
	scratchHashes [][32]byte,
	permCount *int,
	maxPerms int,
) (int, bool) {
	k := len(indices)
	if k != len(leafHashes) || len(scratchPos) < k || len(scratchHashes) < k {
		return 0, false
	}
	if !ValidateSortedUniqueIndices(numLeaves, indices, MaxTotalMerkleQueries) {
		return 0, false
	}

	copy(scratchPos[:k], indices)
	copy(scratchHashes[:k], leafHashes)

	height := bits.TrailingZeros32(numLeaves)
	offset := 0
	m := k

	for lvl := height; lvl >= 1; lvl-- {
		write := 0
		read := 0
		for read < m {
			idx := scratchPos[read]
			var leftHash, rightHash [32]byte
			if (idx & 1) == 0 {
				leftHash = scratchHashes[read]
				if read+1 < m && scratchPos[read+1] == idx+1 {
					rightHash = scratchHashes[read+1]
					read += 2
				} else {
					if offset+32 > len(proof) {
						return 0, false
					}
					copy(rightHash[:], proof[offset:offset+32])
					offset += 32
					read++
				}
			} else {
				if offset+32 > len(proof) {
					return 0, false
				}
				copy(leftHash[:], proof[offset:offset+32])
				offset += 32
				rightHash = scratchHashes[read]
				read++
			}
			parentHash, ok := HashMerkleInternal(leftHash, rightHash, permCount, maxPerms)
			if !ok {
				return 0, false
			}
			scratchPos[write] = idx >> 1
			scratchHashes[write] = parentHash
			write++
		}
		m = write
	}

	if m != 1 || scratchPos[0] != 0 || scratchHashes[0] != expectedRoot {
		return 0, false
	}
	return offset, true
}

// VerifyMerkleMultiProof verifies a standalone deduplicated Merkle multiproof and additionally
// rejects any unused trailing sibling bytes (requiring bytesConsumed == len(proof)).
func VerifyMerkleMultiProof(
	expectedRoot [32]byte,
	numLeaves uint32,
	indices []uint32,
	leafHashes [][32]byte,
	proof []byte,
	scratchPos []uint32,
	scratchHashes [][32]byte,
	permCount *int,
	maxPerms int,
) bool {
	consumed, ok := VerifyMerkleMultiProofStream(
		expectedRoot,
		numLeaves,
		indices,
		leafHashes,
		proof,
		scratchPos,
		scratchHashes,
		permCount,
		maxPerms,
	)
	return ok && consumed == len(proof)
}
