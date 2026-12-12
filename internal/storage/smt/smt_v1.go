package smt

import (
	"bytes"
	"crypto/sha3"
	"encoding/binary"
	"errors"
	"fmt"
	"math/bits"
	"runtime"
	"slices"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// Domain-separated smt-v1 constants (ZNN-SPEC-PHASE1-v4 / ZNN-IMP-PQ-V1 §4.2.3, R4-07).
const (
	// TreeDepth is the fixed binary bit-depth of smt-v1 (SHA3-256 leaf paths).
	TreeDepth = 256

	// BitmapBytes is the byte length of the 256-bit non-empty sibling bitmap in SMTProof.
	BitmapBytes = TreeDepth / 8 // 32

	// MaxSMTProofBytes is the hard worst-case canonical wire size of an SMTProof
	// (32B bitmap + 256 * 32B siblings = 8,224 B; random keys average ~1.0–1.2 KiB).
	MaxSMTProofBytes = BitmapBytes + TreeDepth*types.HashSize

	// DomainLeaf is the RFC-6962 1-byte domain prefix for smt-v1 leaf hashes.
	DomainLeaf byte = 0x00

	// DomainInternal is the RFC-6962 1-byte domain prefix for smt-v1 internal node hashes.
	DomainInternal byte = 0x01

	// PrefixSMT is the physical top-level Pebble namespace byte for smt-v1 records
	// ([0x10] || nodeHash[32], strictly disjoint from VersionedStore 0x55/0x66/0x6d/0x77
	// and [0x11] witness sidecars).
	PrefixSMT byte = 0x10

	// DefaultNodeCacheBytes is the default sharded in-memory decoded-node cache budget (64 MiB).
	DefaultNodeCacheBytes int64 = 64 << 20

	// DefaultInitBatchMaxBytes caps individual Pebble KVBatch payloads during multi-million-key
	// initial Spork #9 builds (64 MiB << Pebble's 4 GiB hard batch limit; H-2).
	DefaultInitBatchMaxBytes int = 64 << 20

	nodeMetaHeaderLen       = 16   // be_u64(lastTouchedHeight) || be_u64(lastRetiredHeight)
	nodeRecordBranch   byte = 0x01 // [16B hdr] || [0x01] || leftHash[32] || rightHash[32] (81B)
	nodeRecordShortcut byte = 0x02 // [16B hdr] || [0x02] || be_u16(depth) || path[32] || value (>=51B)

	nodeCacheShards    = 64
	minNodeShardBytes  = 4096
	parallelDepthBits  = 6 // 64 independent top-level buckets when len(ops) >= parallelOpsMin
	parallelBuckets    = 1 << parallelDepthBits
	parallelOpsMin     = 512
	nodeKeyLen         = 1 + types.HashSize // 33B: [0x10] || nodeHash[32]
	metaFixedKeyLen    = 6                  // 6B:  [0x10, 0x00, 0x00, 0x00, 0x00, tag]
	metaIndexedKeyLen  = 6 + 8              // 14B: [0x10, 0x00, 0x00, 0x00, 0x00, tag] || be_u64(height)
	latestMetaValueLen = 8 + types.HashSize // 40B: be_u64(height) || rootHash[32]

	metaTagLatest  byte = 'l'
	metaTagBase    byte = 'b'
	metaTagHeight  byte = 'h'
	metaTagJournal byte = 'j'
)

// Physical metadata keys under [0x10, 0x00, 0x00, 0x00, 0x00, ...].
// Using a 5-byte zero-guarded prefix gives strictly distinct key lengths (6B and 14B
// vs 33B node keys) AND narrows metadata iterator scans to 2^-32 of the hash space.
var (
	metaScanLower  = []byte{PrefixSMT, 0x00, 0x00, 0x00, 0x00, 0x00}
	metaScanUpper  = []byte{PrefixSMT, 0x00, 0x00, 0x00, 0x01}
	metaLatestKey  = []byte{PrefixSMT, 0x00, 0x00, 0x00, 0x00, metaTagLatest}
	metaBaseKey    = []byte{PrefixSMT, 0x00, 0x00, 0x00, 0x00, metaTagBase}
	smtNamespaceLo = []byte{PrefixSMT}
	smtNamespaceHi = []byte{PrefixSMT + 1}
)

// EmptyHash is the canonical all-zero 32-byte hash representing an empty subtree
// at every depth 0..256 in smt-v1.
var EmptyHash = types.ZeroHash

// Sentinel errors for smt-v1 operations and proof verification.
var (
	ErrNilEngine            = errors.New("smt: nil KVEngine")
	ErrNilReader            = errors.New("smt: nil KVReader")
	ErrNilStagedPatch       = errors.New("smt: nil staged patch")
	ErrTreeClosed           = errors.New("smt: tree closed")
	ErrTreeUninitialized    = errors.New("smt: tree not initialized")
	ErrExcludedSMTKey       = errors.New("smt: key excluded from smt-v1 live mutable commitment domain")
	ErrStaleBaseRoot        = errors.New("smt: staged patch base root does not match current tree root")
	ErrInvalidCommitHeight  = errors.New("smt: commit height must exceed 1 and advance by exactly +1")
	ErrBelowBaseHeight      = errors.New("smt: target height is below pruned base height")
	ErrSMTRootNotFound      = errors.New("smt: state root not found")
	ErrCorruptSMTNode       = errors.New("smt: corrupt persisted node record")
	ErrCorruptSMTMetadata   = errors.New("smt: corrupt persisted metadata record")
	ErrInvalidSMTProofBytes = errors.New("smt: invalid compact proof byte length")
	ErrNonCanonicalSMTProof = errors.New("smt: non-canonical compact proof (zero sibling or count mismatch)")
)

// IsSMTV1CommittedKey reports whether logicalKey belongs to the consensus state
// committed inside Momentum v3's smt-v1 StateRoot (D-1, F-09, Ch.13 §4.2.3, R2-01):
//   - Excludes empty keys and top-level MomentumStore index/blob keys [0x00, 0x01, 0x02].
//   - Excludes per-account write-once historical block index/blob keys
//     [0x03] || addr[20] || [0x01] || ... and [0x03] || addr[20] || [0x02] || ...
//     (every account's full block history is already chained via [0x03]||addr||[0x00]).
//   - Commits all verifier-read and mutable consensus state: AccountStore
//     ([0x00, 0x03..0x0a], including [0x06] double-receive markers), all [0x04]
//     AccountMailbox entries, [0x05] block confirmation heights, [0x08] ZNN weights,
//     and [0x09] account headers, with zero coupling to cache-residency heuristics.
func IsSMTV1CommittedKey(logicalKey []byte) bool {
	if len(logicalKey) == 0 || logicalKey[0] <= 0x02 {
		return false
	}
	if logicalKey[0] == 0x03 && len(logicalKey) >= 1+types.AddressSize+1 {
		sub := logicalKey[1+types.AddressSize]
		if sub == 0x01 || sub == 0x02 {
			return false
		}
	}
	return true
}

// LeafPath computes the 256-bit MSB-first tree path SHA3-256(logicalKey) with 0 heap allocations.
func LeafPath(logicalKey []byte) types.Hash {
	return types.Hash(sha3.Sum256(logicalKey))
}

// PathBit returns bit depth (0..255, MSB-first: depth 0 is bit 7 of path[0],
// depth 255 is bit 0 of path[31]) of path.
func PathBit(path types.Hash, depth int) uint8 {
	return (path[depth>>3] >> uint(7-(depth&7))) & 1
}

// LeafHash computes the domain-separated smt-v1 leaf hash:
//
//	SHA3-256([0x00] || path[32] || value)
//
// preventing 32-byte leaf values from colliding with 64-byte internal nodes (R4-07).
// Even a live 0-byte value produces a non-zero LeafHash distinct from EmptyHash.
// Stack-fast (0 heap allocations) for values <= 223 bytes.
func LeafHash(path types.Hash, value []byte) types.Hash {
	if len(value) <= 256-(1+types.HashSize) {
		var buf [256]byte
		buf[0] = DomainLeaf
		copy(buf[1:1+types.HashSize], path[:])
		copy(buf[1+types.HashSize:], value)
		return types.Hash(sha3.Sum256(buf[:1+types.HashSize+len(value)]))
	}
	h := sha3.New256()
	_, _ = h.Write([]byte{DomainLeaf})
	_, _ = h.Write(path[:])
	_, _ = h.Write(value)
	var out types.Hash
	h.Sum(out[:0])
	return out
}

// InternalHash computes the domain-separated smt-v1 internal branch hash:
//   - EmptyHash ([32]byte{0}) when left == EmptyHash && right == EmptyHash
//   - SHA3-256([0x01] || left[32] || right[32]) otherwise.
//
// Uses stdlib crypto/sha3.Sum256 over a stack [65]byte buffer (0 heap allocations
// and native hardware FEAT_SHA3 acceleration).
func InternalHash(left, right types.Hash) types.Hash {
	if left == EmptyHash && right == EmptyHash {
		return EmptyHash
	}
	var buf [1 + 2*types.HashSize]byte
	buf[0] = DomainInternal
	copy(buf[1:1+types.HashSize], left[:])
	copy(buf[1+types.HashSize:], right[:])
	return types.Hash(sha3.Sum256(buf[:]))
}

// chainToDepth folds a single non-empty leaf hash upward with EmptyHash siblings
// from level 256 up to targetDepth (0 <= targetDepth <= 256).
func chainToDepth(leafHash, path types.Hash, targetDepth int) types.Hash {
	cur := leafHash
	for d := TreeDepth - 1; d >= targetDepth; d-- {
		if PathBit(path, d) == 0 {
			cur = InternalHash(cur, EmptyHash)
		} else {
			cur = InternalHash(EmptyHash, cur)
		}
	}
	return cur
}

func firstDivergenceDepth(a, b types.Hash, startDepth int) int {
	for d := startDepth; d < TreeDepth; d++ {
		if PathBit(a, d) != PathBit(b, d) {
			return d
		}
	}
	return TreeDepth
}

// matchesPrefixBits reports whether a and b share identical MSB-first bits [0, bitCount).
func matchesPrefixBits(a, b types.Hash, bitCount int) bool {
	if bitCount <= 0 {
		return true
	}
	if bitCount >= TreeDepth {
		return a == b
	}
	fullBytes := bitCount >> 3
	if !bytes.Equal(a[:fullBytes], b[:fullBytes]) {
		return false
	}
	remBits := bitCount & 7
	if remBits == 0 {
		return true
	}
	mask := byte(0xff << uint(8-remBits))
	return (a[fullBytes] & mask) == (b[fullBytes] & mask)
}

func bitmapBit(bm [BitmapBytes]byte, depth int) bool {
	return ((bm[depth>>3] >> uint(7-(depth&7))) & 1) != 0
}

func setBitmapBit(bm *[BitmapBytes]byte, depth int) {
	bm[depth>>3] |= byte(1 << uint(7-(depth&7)))
}

func bitmapPopCount(bm [BitmapBytes]byte) int {
	n := 0
	for i := 0; i < BitmapBytes; i += 8 {
		n += bits.OnesCount64(binary.BigEndian.Uint64(bm[i : i+8]))
	}
	return n
}

// SMTProof is a compact domain-separated smt-v1 inclusion or non-inclusion proof
// (~1.0–1.2 KiB typical for random keys at 100k–1M leaves; 8,224 B worst-case cap).
//
// Bitmap bit d (MSB-first, d in 0..255) is 1 iff the sibling subtree at depth d
// along LeafPath(key) is non-empty, and Siblings lists those exact k = popcount(Bitmap)
// non-empty 32-byte sibling hashes in strictly ascending depth order d = 0..255.
type SMTProof struct {
	Bitmap   [BitmapBytes]byte
	Siblings []types.Hash
}

// Validate enforces canonical proof structure: len(Siblings) == popcount(Bitmap)
// and every sibling in Siblings is strictly non-zero (eliminating EmptyHash
// proof malleability).
func (p SMTProof) Validate() error {
	want := bitmapPopCount(p.Bitmap)
	if len(p.Siblings) != want {
		return ErrNonCanonicalSMTProof
	}
	for i := range p.Siblings {
		if p.Siblings[i] == EmptyHash {
			return ErrNonCanonicalSMTProof
		}
	}
	return nil
}

// EncodeSMTProof serializes p into canonical compact wire format:
//
//	[32B nonEmptyBitmap] || [k * 32B nonEmptySiblings]
func EncodeSMTProof(p SMTProof) ([]byte, error) {
	if err := p.Validate(); err != nil {
		return nil, err
	}
	out := make([]byte, BitmapBytes+len(p.Siblings)*types.HashSize)
	copy(out[:BitmapBytes], p.Bitmap[:])
	off := BitmapBytes
	for i := range p.Siblings {
		copy(out[off:off+types.HashSize], p.Siblings[i][:])
		off += types.HashSize
	}
	return out, nil
}

// DecodeSMTProof parses and strictly validates a compact SMTProof wire slice,
// rejecting truncated/trailing bytes and any all-zero sibling hash fail-closed.
func DecodeSMTProof(raw []byte) (SMTProof, error) {
	if len(raw) < BitmapBytes || len(raw) > MaxSMTProofBytes || (len(raw)-BitmapBytes)%types.HashSize != 0 {
		return SMTProof{}, ErrInvalidSMTProofBytes
	}
	var bm [BitmapBytes]byte
	copy(bm[:], raw[:BitmapBytes])
	k := bitmapPopCount(bm)
	if len(raw) != BitmapBytes+k*types.HashSize {
		return SMTProof{}, ErrInvalidSMTProofBytes
	}
	var sibs []types.Hash
	if k > 0 {
		sibs = make([]types.Hash, k)
		off := BitmapBytes
		for i := 0; i < k; i++ {
			copy(sibs[i][:], raw[off:off+types.HashSize])
			if sibs[i] == EmptyHash {
				return SMTProof{}, ErrNonCanonicalSMTProof
			}
			off += types.HashSize
		}
	}
	return SMTProof{
		Bitmap:   bm,
		Siblings: sibs,
	}, nil
}

func computeRootFromProof(path, leafSlotHash types.Hash, proof SMTProof) (types.Hash, error) {
	if err := proof.Validate(); err != nil {
		return EmptyHash, err
	}
	cur := leafSlotHash
	sibIdx := len(proof.Siblings) - 1
	for d := TreeDepth - 1; d >= 0; d-- {
		var sib types.Hash
		if bitmapBit(proof.Bitmap, d) {
			sib = proof.Siblings[sibIdx]
			sibIdx--
		}
		if PathBit(path, d) == 0 {
			cur = InternalHash(cur, sib)
		} else {
			cur = InternalHash(sib, cur)
		}
	}
	return cur, nil
}

// VerifySMTInclusion verifies that committed logicalKey maps to value under root in smt-v1
// (0 heap allocations for values <= 223 bytes). Rejects keys outside IsSMTV1CommittedKey (M-2).
func VerifySMTInclusion(root types.Hash, logicalKey, value []byte, proof SMTProof) bool {
	if root == EmptyHash || !IsSMTV1CommittedKey(logicalKey) {
		return false
	}
	path := LeafPath(logicalKey)
	got, err := computeRootFromProof(path, LeafHash(path, value), proof)
	return err == nil && got == root
}

// VerifySMTNonInclusion verifies that committed logicalKey is absent under root in smt-v1
// (0 heap allocations). Rejects keys outside IsSMTV1CommittedKey so an excluded write-once
// block/momentum key can never be falsely "proven absent" (M-2).
func VerifySMTNonInclusion(root types.Hash, logicalKey []byte, proof SMTProof) bool {
	if !IsSMTV1CommittedKey(logicalKey) {
		return false
	}
	path := LeafPath(logicalKey)
	got, err := computeRootFromProof(path, EmptyHash, proof)
	return err == nil && got == root
}

// VerifySMTInclusionBytes decodes rawProof and verifies inclusion of (logicalKey, value) under root.
func VerifySMTInclusionBytes(root types.Hash, logicalKey, value, rawProof []byte) bool {
	if !IsSMTV1CommittedKey(logicalKey) {
		return false
	}
	proof, err := DecodeSMTProof(rawProof)
	if err != nil {
		return false
	}
	return VerifySMTInclusion(root, logicalKey, value, proof)
}

// VerifySMTNonInclusionBytes decodes rawProof and verifies non-inclusion of logicalKey under root.
func VerifySMTNonInclusionBytes(root types.Hash, logicalKey, rawProof []byte) bool {
	if !IsSMTV1CommittedKey(logicalKey) {
		return false
	}
	proof, err := DecodeSMTProof(rawProof)
	if err != nil {
		return false
	}
	return VerifySMTNonInclusion(root, logicalKey, proof)
}

// Mutation represents a logical key Put or Delete input to StageMutations.
type Mutation struct {
	Key     []byte
	Value   []byte
	Deleted bool
}

// decodedNode is an immutable in-memory representation of a persisted [0x10] || nodeHash[32] payload.
type decodedNode struct {
	hash     types.Hash
	isBranch bool
	// Branch fields (isBranch == true):
	left  types.Hash
	right types.Hash
	// Single-leaf shortcut fields (isBranch == false):
	depth uint16 // 0..256 inclusive
	path  types.Hash
	value []byte
}

func (n *decodedNode) approxBytes() int64 {
	// Accounts for decodedNode struct (128B), nodeCacheEntry wrapper (64B), and Go map bucket slot (~64B).
	return int64(256 + len(n.value))
}

func encodeBranchPayload(left, right types.Hash) []byte {
	out := make([]byte, 1+2*types.HashSize)
	out[0] = nodeRecordBranch
	copy(out[1:1+types.HashSize], left[:])
	copy(out[1+types.HashSize:], right[:])
	return out
}

func encodeShortcutPayload(depth uint16, path types.Hash, value []byte) []byte {
	out := make([]byte, 1+2+types.HashSize+len(value))
	out[0] = nodeRecordShortcut
	binary.BigEndian.PutUint16(out[1:3], depth)
	copy(out[3:3+types.HashSize], path[:])
	copy(out[3+types.HashSize:], value)
	return out
}

func wrapDiskNodeValue(lastTouched, lastRetired uint64, payload []byte) []byte {
	out := make([]byte, nodeMetaHeaderLen+len(payload))
	binary.BigEndian.PutUint64(out[0:8], lastTouched)
	binary.BigEndian.PutUint64(out[8:16], lastRetired)
	copy(out[nodeMetaHeaderLen:], payload)
	return out
}

func splitDiskNodeValue(raw []byte) (lastTouched, lastRetired uint64, payload []byte, err error) {
	if len(raw) < nodeMetaHeaderLen+1 {
		return 0, 0, nil, ErrCorruptSMTNode
	}
	return binary.BigEndian.Uint64(raw[0:8]),
		binary.BigEndian.Uint64(raw[8:16]),
		raw[nodeMetaHeaderLen:],
		nil
}

func decodeAndVerifyNodeRecord(expectedHash types.Hash, rawDisk []byte) (*decodedNode, error) {
	_, _, raw, err := splitDiskNodeValue(rawDisk)
	if err != nil {
		return nil, err
	}
	switch raw[0] {
	case nodeRecordBranch:
		if len(raw) != 1+2*types.HashSize {
			return nil, ErrCorruptSMTNode
		}
		var left, right types.Hash
		copy(left[:], raw[1:1+types.HashSize])
		copy(right[:], raw[1+types.HashSize:])
		if left == EmptyHash && right == EmptyHash {
			return nil, ErrCorruptSMTNode
		}
		if InternalHash(left, right) != expectedHash {
			return nil, ErrCorruptSMTNode
		}
		return &decodedNode{
			hash:     expectedHash,
			isBranch: true,
			left:     left,
			right:    right,
		}, nil

	case nodeRecordShortcut:
		if len(raw) < 1+2+types.HashSize {
			return nil, ErrCorruptSMTNode
		}
		depth := binary.BigEndian.Uint16(raw[1:3])
		if depth > TreeDepth {
			return nil, ErrCorruptSMTNode
		}
		var path types.Hash
		copy(path[:], raw[3:3+types.HashSize])
		val := make([]byte, len(raw)-(1+2+types.HashSize))
		copy(val, raw[3+types.HashSize:])
		if chainToDepth(LeafHash(path, val), path, int(depth)) != expectedHash {
			return nil, ErrCorruptSMTNode
		}
		return &decodedNode{
			hash:     expectedHash,
			isBranch: false,
			depth:    depth,
			path:     path,
			value:    val,
		}, nil

	default:
		return nil, ErrCorruptSMTNode
	}
}

func makePhysicalNodeKey(nodeHash types.Hash) [nodeKeyLen]byte {
	var k [nodeKeyLen]byte
	k[0] = PrefixSMT
	copy(k[1:], nodeHash[:])
	return k
}

func makeIndexedMetaKey(tag byte, height uint64) [metaIndexedKeyLen]byte {
	var k [metaIndexedKeyLen]byte
	k[0] = PrefixSMT
	k[5] = tag
	binary.BigEndian.PutUint64(k[6:], height)
	return k
}

func makeHeightMetaKey(height uint64) [metaIndexedKeyLen]byte {
	return makeIndexedMetaKey(metaTagHeight, height)
}

func makeJournalMetaKey(height uint64) [metaIndexedKeyLen]byte {
	return makeIndexedMetaKey(metaTagJournal, height)
}

type journalCreatedEntry struct {
	hash        types.Hash
	existed     bool
	prevTouched uint64
	prevRetired uint64
}

type journalRetiredEntry struct {
	hash        types.Hash
	prevTouched uint64
	prevRetired uint64
}

type heightJournal struct {
	created []journalCreatedEntry
	retired []journalRetiredEntry
}

func encodeHeightJournal(j heightJournal) []byte {
	sz := 10 + len(j.created)*(types.HashSize+1+16) + 10 + len(j.retired)*(types.HashSize+16)
	buf := make([]byte, 0, sz)
	buf = binary.AppendUvarint(buf, uint64(len(j.created)))
	for _, c := range j.created {
		buf = append(buf, c.hash[:]...)
		if c.existed {
			buf = append(buf, 1)
			buf = binary.BigEndian.AppendUint64(buf, c.prevTouched)
			buf = binary.BigEndian.AppendUint64(buf, c.prevRetired)
		} else {
			buf = append(buf, 0)
		}
	}
	buf = binary.AppendUvarint(buf, uint64(len(j.retired)))
	for _, r := range j.retired {
		buf = append(buf, r.hash[:]...)
		buf = binary.BigEndian.AppendUint64(buf, r.prevTouched)
		buf = binary.BigEndian.AppendUint64(buf, r.prevRetired)
	}
	return buf
}

func decodeHeightJournal(raw []byte) (heightJournal, error) {
	off := 0
	nCreated, n := binary.Uvarint(raw[off:])
	if n <= 0 {
		return heightJournal{}, ErrCorruptSMTMetadata
	}
	off += n
	if nCreated > uint64(len(raw)-off)/33 {
		return heightJournal{}, ErrCorruptSMTMetadata
	}
	created := make([]journalCreatedEntry, int(nCreated))
	for i := range created {
		if len(raw)-off < types.HashSize+1 {
			return heightJournal{}, ErrCorruptSMTMetadata
		}
		copy(created[i].hash[:], raw[off:off+types.HashSize])
		off += types.HashSize
		flag := raw[off]
		off++
		switch flag {
		case 0:
		case 1:
			if len(raw)-off < 16 {
				return heightJournal{}, ErrCorruptSMTMetadata
			}
			created[i].existed = true
			created[i].prevTouched = binary.BigEndian.Uint64(raw[off : off+8])
			created[i].prevRetired = binary.BigEndian.Uint64(raw[off+8 : off+16])
			off += 16
		default:
			return heightJournal{}, ErrCorruptSMTMetadata
		}
	}

	nRetired, n := binary.Uvarint(raw[off:])
	if n <= 0 {
		return heightJournal{}, ErrCorruptSMTMetadata
	}
	off += n
	if nRetired > uint64(len(raw)-off)/48 {
		return heightJournal{}, ErrCorruptSMTMetadata
	}
	retired := make([]journalRetiredEntry, int(nRetired))
	for i := range retired {
		if len(raw)-off < types.HashSize+16 {
			return heightJournal{}, ErrCorruptSMTMetadata
		}
		copy(retired[i].hash[:], raw[off:off+types.HashSize])
		off += types.HashSize
		retired[i].prevTouched = binary.BigEndian.Uint64(raw[off : off+8])
		retired[i].prevRetired = binary.BigEndian.Uint64(raw[off+8 : off+16])
		off += 16
	}
	if off != len(raw) {
		return heightJournal{}, ErrCorruptSMTMetadata
	}
	return heightJournal{
		created: created,
		retired: retired,
	}, nil
}

// Sharded clock-sweep LRU cache for immutable decodedNode pointers (lock rank L6 leaf).
type nodeCacheEntry struct {
	key      types.Hash
	node     *decodedNode
	size     int64
	accessed bool
	prev     *nodeCacheEntry
	next     *nodeCacheEntry
}

type nodeCacheShard struct {
	mu       sync.Mutex
	maxBytes int64
	used     int64
	entries  map[types.Hash]*nodeCacheEntry
	head     *nodeCacheEntry
	tail     *nodeCacheEntry
}

type shardedNodeCache struct {
	shards [nodeCacheShards]nodeCacheShard
}

func newShardedNodeCache(maxBytes int64) *shardedNodeCache {
	if maxBytes <= 0 {
		maxBytes = DefaultNodeCacheBytes
	}
	perShard := maxBytes / nodeCacheShards
	if perShard < minNodeShardBytes {
		perShard = minNodeShardBytes
	}
	c := &shardedNodeCache{}
	for i := range c.shards {
		c.shards[i].maxBytes = perShard
		c.shards[i].entries = make(map[types.Hash]*nodeCacheEntry)
	}
	return c
}

func (c *shardedNodeCache) shardFor(h types.Hash) *nodeCacheShard {
	return &c.shards[h[0]&(nodeCacheShards-1)]
}

func (c *shardedNodeCache) get(h types.Hash) (*decodedNode, bool) {
	if c == nil {
		return nil, false
	}
	s := c.shardFor(h)
	s.mu.Lock()
	e, ok := s.entries[h]
	if ok {
		e.accessed = true
	}
	s.mu.Unlock()
	if !ok {
		return nil, false
	}
	return e.node, true
}

func (c *shardedNodeCache) put(n *decodedNode) {
	if c == nil || n == nil || n.hash == EmptyHash {
		return
	}
	sz := n.approxBytes()
	s := c.shardFor(n.hash)
	s.mu.Lock()
	defer s.mu.Unlock()
	if _, exists := s.entries[n.hash]; exists {
		return
	}
	if sz > s.maxBytes {
		return
	}
	for s.used+sz > s.maxBytes && s.head != nil {
		victim := s.head
		if victim.accessed {
			victim.accessed = false
			if victim != s.tail {
				s.unlink(victim)
				s.appendTail(victim)
			}
			continue
		}
		s.unlink(victim)
		delete(s.entries, victim.key)
		s.used -= victim.size
	}
	entry := &nodeCacheEntry{
		key:  n.hash,
		node: n,
		size: sz,
	}
	s.appendTail(entry)
	s.entries[n.hash] = entry
	s.used += sz
}

func (c *shardedNodeCache) evict(h types.Hash) {
	if c == nil || h == EmptyHash {
		return
	}
	s := c.shardFor(h)
	s.mu.Lock()
	if e, ok := s.entries[h]; ok {
		s.unlink(e)
		delete(s.entries, h)
		s.used -= e.size
	}
	s.mu.Unlock()
}

func (c *shardedNodeCache) clear() {
	if c == nil {
		return
	}
	for i := range c.shards {
		s := &c.shards[i]
		s.mu.Lock()
		clear(s.entries)
		s.head = nil
		s.tail = nil
		s.used = 0
		s.mu.Unlock()
	}
}

func (s *nodeCacheShard) appendTail(e *nodeCacheEntry) {
	e.prev = s.tail
	e.next = nil
	if s.tail != nil {
		s.tail.next = e
	} else {
		s.head = e
	}
	s.tail = e
}

func (s *nodeCacheShard) unlink(e *nodeCacheEntry) {
	if e.prev != nil {
		e.prev.next = e.next
	} else {
		s.head = e.next
	}
	if e.next != nil {
		e.next.prev = e.prev
	} else {
		s.tail = e.prev
	}
	e.prev = nil
	e.next = nil
}

// TreeOptions configures a persistent smt-v1 Tree.
type TreeOptions struct {
	// NodeCacheBytes caps RAM used by the decoded-node LRU cache (default 64 MiB).
	NodeCacheBytes int64
	// SyncWrites requests fsync on standalone CommitStaged / RollbackTo / PruneBelow / Reset batches.
	SyncWrites bool
	// InitBatchMaxBytes caps per-batch payload bytes during BuildFromLogicalReader (default 64 MiB).
	InitBatchMaxBytes int
}

type stagedRecord struct {
	node    *decodedNode
	payload []byte
}

// StagedPatch holds the pure side-effect-free result of staging a Momentum state
// transition (or initial Spork #9 frontier build) against a specific baseRoot.
// Neither the KVEngine nor the in-memory Tree is mutated until CommitStaged or
// WriteStagedToBatch is invoked, allowing speculative MomentumVM verification
// and PillarWorker candidate construction without rollback side effects.
type StagedPatch struct {
	fromInit bool
	baseRoot types.Hash
	nextRoot types.Hash
	records  []stagedRecord
	retired  []types.Hash
}

// BaseRoot returns the pre-state root against which this StagedPatch was computed.
func (s *StagedPatch) BaseRoot() types.Hash {
	if s == nil {
		return EmptyHash
	}
	return s.baseRoot
}

// NextRoot returns the resulting post-state smt-v1 StateRoot.
func (s *StagedPatch) NextRoot() types.Hash {
	if s == nil {
		return EmptyHash
	}
	return s.nextRoot
}

// NodeCount returns the number of new content-addressed [0x10] node records staged.
func (s *StagedPatch) NodeCount() int {
	if s == nil {
		return 0
	}
	return len(s.records)
}

// RetiredCount returns the number of superseded [0x10] node hashes recorded for pruning.
func (s *StagedPatch) RetiredCount() int {
	if s == nil {
		return 0
	}
	return len(s.retired)
}

// Tree manages the persistent domain-separated depth-256 SHA3-256 Sparse Merkle Tree
// (smt-v1) stored under Pebble namespace [0x10] || nodeHash[32].
//
// Concurrency model (OWNERSHIP.tsv):
//   - CommitStaged, BuildFromLogicalReader, RollbackTo, PruneBelow, Reset, and Close
//     serialize all mutations on commitMu -> mu (lock rank L6 leaf).
//   - External atomic batch callers (WriteStagedToBatch / WriteRollbackToBatch /
//     WriteResetToBatch) serialize under chainInsertMu (L1) and re-validate frontier
//     invariants inside applyMem() under mu.Lock().
//   - Get, Prove, GetAtRoot, ProveAtRoot, Root, Height, and RootAtHeight are
//     concurrent-safe for RPC and verifier callers.
type Tree struct {
	engine storage.KVEngine
	opts   TreeOptions
	cache  *shardedNodeCache

	commitMu    sync.Mutex // serializes standalone commits, rollbacks, prunes, and resets (L-1)
	mu          sync.RWMutex
	closed      bool
	initialized bool
	baseHeight  uint64
	height      uint64
	root        types.Hash
}

// OpenTree opens or restores a persistent smt-v1 Tree over engine.
// Cross-validates metaLatestKey, metaBaseKey, height-index consistency, and root
// node integrity fail-closed on startup (L-2).
func OpenTree(engine storage.KVEngine, opts TreeOptions) (*Tree, error) {
	if engine == nil {
		return nil, ErrNilEngine
	}
	if opts.InitBatchMaxBytes <= 0 {
		opts.InitBatchMaxBytes = DefaultInitBatchMaxBytes
	}
	t := &Tree{
		engine: engine,
		opts:   opts,
		cache:  newShardedNodeCache(opts.NodeCacheBytes),
	}

	rawLatest, closer, err := engine.Get(metaLatestKey)
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		if errors.Is(err, storage.ErrNotFound) {
			// Ensure no partial/orphan metadata exists when metaLatestKey is missing (L-2).
			hasOrphanMeta, scanErr := t.hasAnyMetadataRecords()
			if scanErr != nil {
				return nil, scanErr
			}
			if hasOrphanMeta {
				return nil, ErrCorruptSMTMetadata
			}
			return t, nil
		}
		return nil, err
	}
	latestBuf := make([]byte, len(rawLatest))
	copy(latestBuf, rawLatest)
	if closeErr := closer.Close(); closeErr != nil {
		return nil, closeErr
	}
	if len(latestBuf) != latestMetaValueLen {
		return nil, ErrCorruptSMTMetadata
	}
	latestHeight := binary.BigEndian.Uint64(latestBuf[:8])
	var latestRoot types.Hash
	copy(latestRoot[:], latestBuf[8:])
	if latestHeight <= 1 {
		return nil, ErrCorruptSMTMetadata
	}

	rawBase, baseCloser, baseErr := engine.Get(metaBaseKey)
	if baseErr != nil {
		if baseCloser != nil {
			_ = baseCloser.Close()
		}
		if errors.Is(baseErr, storage.ErrNotFound) {
			return nil, ErrCorruptSMTMetadata
		}
		return nil, baseErr
	}
	baseBuf := make([]byte, len(rawBase))
	copy(baseBuf, rawBase)
	if closeErr := baseCloser.Close(); closeErr != nil {
		return nil, closeErr
	}
	if len(baseBuf) != 8 {
		return nil, ErrCorruptSMTMetadata
	}
	baseHeight := binary.BigEndian.Uint64(baseBuf)
	if baseHeight <= 1 || baseHeight > latestHeight {
		return nil, ErrCorruptSMTMetadata
	}

	// Cross-check height-index records at both latestHeight and baseHeight (L-2).
	idxLatestRoot, err := t.readHeightIndexRaw(latestHeight)
	if err != nil {
		if errors.Is(err, ErrSMTRootNotFound) {
			return nil, ErrCorruptSMTMetadata
		}
		return nil, err
	}
	if idxLatestRoot != latestRoot {
		return nil, ErrCorruptSMTMetadata
	}
	baseRoot, err := t.readHeightIndexRaw(baseHeight)
	if err != nil {
		if errors.Is(err, ErrSMTRootNotFound) {
			return nil, ErrCorruptSMTMetadata
		}
		return nil, err
	}

	// Verify both latestRoot and baseRoot nodes exist and pass content-addressed integrity checks.
	if latestRoot != EmptyHash {
		if _, err := t.loadNode(latestRoot, 0); err != nil {
			return nil, err
		}
	}
	if baseRoot != EmptyHash && baseRoot != latestRoot {
		if _, err := t.loadNode(baseRoot, 0); err != nil {
			return nil, err
		}
	}

	t.initialized = true
	t.baseHeight = baseHeight
	t.height = latestHeight
	t.root = latestRoot
	return t, nil
}

func (t *Tree) hasAnyMetadataRecords() (bool, error) {
	it, err := t.engine.NewIter(metaScanLower, metaScanUpper)
	if err != nil {
		return false, err
	}
	found := false
	for valid := it.First(); valid; valid = it.Next() {
		kLen := len(it.Key())
		if kLen == metaFixedKeyLen || kLen == metaIndexedKeyLen {
			found = true
			break
		}
	}
	iterErr := it.Error()
	closeErr := it.Close()
	if iterErr != nil {
		return false, iterErr
	}
	if closeErr != nil {
		return false, closeErr
	}
	return found, nil
}

func (t *Tree) readHeightIndexRaw(height uint64) (types.Hash, error) {
	hk := makeHeightMetaKey(height)
	raw, closer, err := t.engine.Get(hk[:])
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		if errors.Is(err, storage.ErrNotFound) {
			return EmptyHash, ErrSMTRootNotFound
		}
		return EmptyHash, err
	}
	if len(raw) != types.HashSize {
		_ = closer.Close()
		return EmptyHash, ErrCorruptSMTMetadata
	}
	var root types.Hash
	copy(root[:], raw)
	if closeErr := closer.Close(); closeErr != nil {
		return EmptyHash, closeErr
	}
	return root, nil
}

// Initialized reports whether smt-v1 has committed its initial Spork #9 frontier state.
func (t *Tree) Initialized() bool {
	t.mu.RLock()
	defer t.mu.RUnlock()
	return t.initialized
}

// BaseHeight returns the earliest retained rollback height of smt-v1 (0 if uninitialized).
func (t *Tree) BaseHeight() uint64 {
	t.mu.RLock()
	defer t.mu.RUnlock()
	return t.baseHeight
}

// Height returns the latest committed Momentum height (0 if uninitialized).
func (t *Tree) Height() uint64 {
	t.mu.RLock()
	defer t.mu.RUnlock()
	return t.height
}

// Root returns the latest committed 32-byte smt-v1 StateRoot (EmptyHash if uninitialized or empty).
func (t *Tree) Root() types.Hash {
	t.mu.RLock()
	defer t.mu.RUnlock()
	return t.root
}

// Frontier returns (initialized, height, root) atomically under RLock.
func (t *Tree) Frontier() (initialized bool, height uint64, root types.Hash) {
	t.mu.RLock()
	defer t.mu.RUnlock()
	return t.initialized, t.height, t.root
}

// Close marks the Tree closed (does not close the caller-owned KVEngine).
func (t *Tree) Close() error {
	t.commitMu.Lock()
	defer t.commitMu.Unlock()
	t.mu.Lock()
	t.closed = true
	t.mu.Unlock()
	return nil
}

// RootAtHeight reads the persisted StateRoot committed at height.
func (t *Tree) RootAtHeight(height uint64) (types.Hash, error) {
	t.mu.RLock()
	if t.closed {
		t.mu.RUnlock()
		return EmptyHash, ErrTreeClosed
	}
	t.mu.RUnlock()
	return t.readHeightIndexRaw(height)
}

func (t *Tree) loadNode(nodeHash types.Hash, expectedDepth int) (*decodedNode, error) {
	if nodeHash == EmptyHash {
		return nil, nil
	}
	if cached, ok := t.cache.get(nodeHash); ok {
		if !cached.isBranch && int(cached.depth) != expectedDepth {
			return nil, ErrCorruptSMTNode
		}
		return cached, nil
	}
	physKey := makePhysicalNodeKey(nodeHash)
	raw, closer, err := t.engine.Get(physKey[:])
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		if errors.Is(err, storage.ErrNotFound) {
			if expectedDepth == 0 {
				return nil, ErrSMTRootNotFound
			}
			return nil, fmt.Errorf("%w: missing child node %s", ErrCorruptSMTNode, nodeHash)
		}
		return nil, err
	}
	node, decErr := decodeAndVerifyNodeRecord(nodeHash, raw)
	closeErr := closer.Close()
	if decErr != nil {
		return nil, decErr
	}
	if closeErr != nil {
		return nil, closeErr
	}
	if !node.isBranch && int(node.depth) != expectedDepth {
		return nil, ErrCorruptSMTNode
	}
	t.cache.put(node)
	return node, nil
}

// Get retrieves the committed value for logicalKey at the current Tree root.
// Rejects keys excluded by IsSMTV1CommittedKey with ErrExcludedSMTKey (M-2).
func (t *Tree) Get(logicalKey []byte) ([]byte, bool, error) {
	t.mu.RLock()
	defer t.mu.RUnlock()
	if t.closed {
		return nil, false, ErrTreeClosed
	}
	if !t.initialized {
		return nil, false, ErrTreeUninitialized
	}
	return t.getAtRootRLocked(t.root, logicalKey)
}

// GetAtRoot retrieves the committed value for logicalKey at any retained historical root.
// Returns ErrExcludedSMTKey if logicalKey is outside IsSMTV1CommittedKey, and
// ErrSMTRootNotFound if root is unknown (M-2, L-6).
func (t *Tree) GetAtRoot(root types.Hash, logicalKey []byte) ([]byte, bool, error) {
	t.mu.RLock()
	defer t.mu.RUnlock()
	if t.closed {
		return nil, false, ErrTreeClosed
	}
	return t.getAtRootRLocked(root, logicalKey)
}

func (t *Tree) getAtRootRLocked(root types.Hash, logicalKey []byte) ([]byte, bool, error) {
	if !IsSMTV1CommittedKey(logicalKey) {
		return nil, false, ErrExcludedSMTKey
	}
	if root == EmptyHash {
		return nil, false, nil
	}
	targetPath := LeafPath(logicalKey)
	cur := root
	for d := 0; d <= TreeDepth; d++ {
		if cur == EmptyHash {
			return nil, false, nil
		}
		node, err := t.loadNode(cur, d)
		if err != nil {
			return nil, false, err
		}
		if !node.isBranch {
			if !matchesPrefixBits(node.path, targetPath, d) {
				return nil, false, ErrCorruptSMTNode
			}
			if node.path != targetPath {
				return nil, false, nil
			}
			out := make([]byte, len(node.value))
			copy(out, node.value)
			return out, true, nil
		}
		if d == TreeDepth {
			return nil, false, ErrCorruptSMTNode
		}
		if PathBit(targetPath, d) == 0 {
			cur = node.left
		} else {
			cur = node.right
		}
	}
	return nil, false, nil
}

// Prove generates a compact smt-v1 inclusion or non-inclusion proof for committed
// logicalKey against the current Tree root, returning (proof, value, included, root, err).
// Returns ErrExcludedSMTKey if logicalKey is outside IsSMTV1CommittedKey (M-2).
func (t *Tree) Prove(logicalKey []byte) (proof SMTProof, value []byte, included bool, root types.Hash, err error) {
	t.mu.RLock()
	defer t.mu.RUnlock()
	if t.closed {
		return SMTProof{}, nil, false, EmptyHash, ErrTreeClosed
	}
	if !t.initialized {
		return SMTProof{}, nil, false, EmptyHash, ErrTreeUninitialized
	}
	root = t.root
	proof, value, included, err = t.proveAtRootRLocked(root, logicalKey)
	return proof, value, included, root, err
}

// ProveAtRoot generates a compact smt-v1 inclusion or non-inclusion proof for
// committed logicalKey against any retained historical StateRoot.
// Returns ErrExcludedSMTKey if logicalKey is outside IsSMTV1CommittedKey, and
// ErrSMTRootNotFound if root is unknown (M-2, L-6).
func (t *Tree) ProveAtRoot(root types.Hash, logicalKey []byte) (SMTProof, []byte, bool, error) {
	t.mu.RLock()
	defer t.mu.RUnlock()
	if t.closed {
		return SMTProof{}, nil, false, ErrTreeClosed
	}
	return t.proveAtRootRLocked(root, logicalKey)
}

func (t *Tree) proveAtRootRLocked(root types.Hash, logicalKey []byte) (SMTProof, []byte, bool, error) {
	if !IsSMTV1CommittedKey(logicalKey) {
		return SMTProof{}, nil, false, ErrExcludedSMTKey
	}
	if root == EmptyHash {
		return SMTProof{}, nil, false, nil
	}

	targetPath := LeafPath(logicalKey)
	var bm [BitmapBytes]byte
	var sibs []types.Hash

	cur := root
	for d := 0; d <= TreeDepth; d++ {
		if cur == EmptyHash {
			return SMTProof{Bitmap: bm, Siblings: sibs}, nil, false, nil
		}
		node, err := t.loadNode(cur, d)
		if err != nil {
			return SMTProof{}, nil, false, err
		}
		if !node.isBranch {
			if !matchesPrefixBits(node.path, targetPath, d) {
				return SMTProof{}, nil, false, ErrCorruptSMTNode
			}
			if node.path == targetPath {
				val := make([]byte, len(node.value))
				copy(val, node.value)
				return SMTProof{Bitmap: bm, Siblings: sibs}, val, true, nil
			}
			divDepth := firstDivergenceDepth(targetPath, node.path, d)
			if divDepth >= TreeDepth {
				return SMTProof{}, nil, false, ErrCorruptSMTNode
			}
			sibHash := chainToDepth(LeafHash(node.path, node.value), node.path, divDepth+1)
			setBitmapBit(&bm, divDepth)
			sibs = append(sibs, sibHash)
			return SMTProof{Bitmap: bm, Siblings: sibs}, nil, false, nil
		}
		if d == TreeDepth {
			return SMTProof{}, nil, false, ErrCorruptSMTNode
		}
		var sib types.Hash
		if PathBit(targetPath, d) == 0 {
			sib = node.right
			cur = node.left
		} else {
			sib = node.left
			cur = node.right
		}
		if sib != EmptyHash {
			setBitmapBit(&bm, d)
			sibs = append(sibs, sib)
		}
	}
	return SMTProof{Bitmap: bm, Siblings: sibs}, nil, false, nil
}

type pathOp struct {
	path    types.Hash
	value   []byte
	deleted bool
	seq     int
}

type nodeRef struct {
	hash     types.Hash
	loaded   bool
	isBranch bool
	path     types.Hash
	value    []byte
}

type recordCollector struct {
	records     []stagedRecord
	seen        map[types.Hash]struct{}
	retired     []types.Hash
	retiredSeen map[types.Hash]struct{}
	noDedup     bool
}

func (c *recordCollector) retire(h types.Hash) {
	if h == EmptyHash {
		return
	}
	if _, dup := c.retiredSeen[h]; dup {
		return
	}
	if c.retiredSeen == nil {
		c.retiredSeen = make(map[types.Hash]struct{}, 32)
	}
	c.retiredSeen[h] = struct{}{}
	c.retired = append(c.retired, h)
}

func (c *recordCollector) addShortcut(depth int, hash, path types.Hash, val []byte) nodeRef {
	valCopy := val
	if !c.noDedup {
		valCopy = make([]byte, len(val))
		copy(valCopy, val)
	}
	if c.noDedup {
		dn := &decodedNode{
			hash:     hash,
			isBranch: false,
			depth:    uint16(depth),
			path:     path,
			value:    valCopy,
		}
		c.records = append(c.records, stagedRecord{
			node:    dn,
			payload: encodeShortcutPayload(uint16(depth), path, valCopy),
		})
	} else if _, dup := c.seen[hash]; !dup {
		if c.seen == nil {
			c.seen = make(map[types.Hash]struct{}, 64)
		}
		c.seen[hash] = struct{}{}
		dn := &decodedNode{
			hash:     hash,
			isBranch: false,
			depth:    uint16(depth),
			path:     path,
			value:    valCopy,
		}
		c.records = append(c.records, stagedRecord{
			node:    dn,
			payload: encodeShortcutPayload(uint16(depth), path, valCopy),
		})
	}
	return nodeRef{
		hash:     hash,
		loaded:   true,
		isBranch: false,
		path:     path,
		value:    valCopy,
	}
}

func (c *recordCollector) addBranch(hash, left, right types.Hash) nodeRef {
	if c.noDedup {
		dn := &decodedNode{
			hash:     hash,
			isBranch: true,
			left:     left,
			right:    right,
		}
		c.records = append(c.records, stagedRecord{
			node:    dn,
			payload: encodeBranchPayload(left, right),
		})
	} else if _, dup := c.seen[hash]; !dup {
		if c.seen == nil {
			c.seen = make(map[types.Hash]struct{}, 64)
		}
		c.seen[hash] = struct{}{}
		dn := &decodedNode{
			hash:     hash,
			isBranch: true,
			left:     left,
			right:    right,
		}
		c.records = append(c.records, stagedRecord{
			node:    dn,
			payload: encodeBranchPayload(left, right),
		})
	}
	return nodeRef{
		hash:     hash,
		loaded:   true,
		isBranch: true,
	}
}

func splitOpsAtDepth(ops []pathOp, depth int) int {
	lo, hi := 0, len(ops)
	for lo < hi {
		mid := int(uint(lo+hi) >> 1)
		if PathBit(ops[mid].path, depth) == 0 {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo
}

func buildFromSortedLiveOps(col *recordCollector, depth int, liveOps []pathOp) nodeRef {
	if len(liveOps) == 0 {
		return nodeRef{}
	}
	if len(liveOps) == 1 {
		op := liveOps[0]
		h := chainToDepth(LeafHash(op.path, op.value), op.path, depth)
		return col.addShortcut(depth, h, op.path, op.value)
	}
	mid := splitOpsAtDepth(liveOps, depth)
	leftRef := buildFromSortedLiveOps(col, depth+1, liveOps[:mid])
	rightRef := buildFromSortedLiveOps(col, depth+1, liveOps[mid:])
	if leftRef.hash == EmptyHash && rightRef.hash == EmptyHash {
		return nodeRef{}
	}
	h := InternalHash(leftRef.hash, rightRef.hash)
	return col.addBranch(h, leftRef.hash, rightRef.hash)
}

type nodeLoaderFn func(nodeHash types.Hash, expectedDepth int) (*decodedNode, error)

func (t *Tree) resolveChildInfo(ref nodeRef, depth int) (nodeRef, error) {
	return resolveChildInfoWithLoader(t.loadNode, ref, depth)
}

func resolveChildInfoWithLoader(load nodeLoaderFn, ref nodeRef, depth int) (nodeRef, error) {
	if ref.hash == EmptyHash || ref.loaded {
		return ref, nil
	}
	n, err := load(ref.hash, depth)
	if err != nil {
		return nodeRef{}, err
	}
	out := nodeRef{
		hash:     ref.hash,
		loaded:   true,
		isBranch: n.isBranch,
	}
	if !n.isBranch {
		out.path = n.path
		out.value = n.value
	}
	return out, nil
}

func (t *Tree) updateSubtree(col *recordCollector, curHash types.Hash, depth int, ops []pathOp) (nodeRef, error) {
	return updateSubtreeWithLoader(t.loadNode, col, curHash, depth, ops)
}

func updateSubtreeWithLoader(load nodeLoaderFn, col *recordCollector, curHash types.Hash, depth int, ops []pathOp) (nodeRef, error) {
	if len(ops) == 0 {
		return nodeRef{hash: curHash}, nil
	}
	if curHash == EmptyHash {
		live := make([]pathOp, 0, len(ops))
		for i := range ops {
			if !ops[i].deleted {
				live = append(live, ops[i])
			}
		}
		return buildFromSortedLiveOps(col, depth, live), nil
	}

	node, err := load(curHash, depth)
	if err != nil {
		return nodeRef{}, err
	}

	if !node.isBranch {
		if !matchesPrefixBits(node.path, ops[0].path, depth) {
			return nodeRef{}, ErrCorruptSMTNode
		}
		idx, overwritten := slices.BinarySearchFunc(ops, node.path, func(op pathOp, target types.Hash) int {
			return bytes.Compare(op.path[:], target[:])
		})
		if !overwritten {
			hasLiveInsert := false
			for i := range ops {
				if !ops[i].deleted {
					hasLiveInsert = true
					break
				}
			}
			if !hasLiveInsert {
				return nodeRef{
					hash:     curHash,
					loaded:   true,
					isBranch: false,
					path:     node.path,
					value:    node.value,
				}, nil
			}
		}

		merged := make([]pathOp, 0, len(ops)+1)
		for i := 0; i < idx; i++ {
			if !ops[i].deleted {
				merged = append(merged, ops[i])
			}
		}
		if !overwritten {
			merged = append(merged, pathOp{
				path:  node.path,
				value: node.value,
			})
		}
		for i := idx; i < len(ops); i++ {
			if !ops[i].deleted {
				merged = append(merged, ops[i])
			}
		}
		// R2-02: if the net surviving leaf is identical to the existing shortcut,
		// return curHash untouched without re-emitting it into col.records so a
		// simultaneous sibling deletion + collapse at depth-1 never cancels its retirement!
		if len(merged) == 1 && merged[0].path == node.path && bytes.Equal(merged[0].value, node.value) {
			return nodeRef{
				hash:     curHash,
				loaded:   true,
				isBranch: false,
				path:     node.path,
				value:    node.value,
			}, nil
		}
		newRef := buildFromSortedLiveOps(col, depth, merged)
		if newRef.hash != curHash {
			col.retire(curHash)
		}
		return newRef, nil
	}

	if depth >= TreeDepth {
		return nodeRef{}, ErrCorruptSMTNode
	}

	mid := splitOpsAtDepth(ops, depth)
	leftOps := ops[:mid]
	rightOps := ops[mid:]

	var leftRef, rightRef nodeRef
	if len(leftOps) > 0 {
		leftRef, err = updateSubtreeWithLoader(load, col, node.left, depth+1, leftOps)
		if err != nil {
			return nodeRef{}, err
		}
	} else {
		leftRef = nodeRef{hash: node.left}
	}

	if len(rightOps) > 0 {
		rightRef, err = updateSubtreeWithLoader(load, col, node.right, depth+1, rightOps)
		if err != nil {
			return nodeRef{}, err
		}
	} else {
		rightRef = nodeRef{hash: node.right}
	}

	if leftRef.hash == node.left && rightRef.hash == node.right {
		return nodeRef{
			hash:     curHash,
			loaded:   true,
			isBranch: true,
		}, nil
	}
	col.retire(curHash)
	return combineChildrenWithLoader(load, col, depth, leftRef, rightRef)
}

func (t *Tree) combineChildren(col *recordCollector, depth int, leftRef, rightRef nodeRef) (nodeRef, error) {
	return combineChildrenWithLoader(t.loadNode, col, depth, leftRef, rightRef)
}

func combineChildrenWithLoader(load nodeLoaderFn, col *recordCollector, depth int, leftRef, rightRef nodeRef) (nodeRef, error) {
	if leftRef.hash == EmptyHash && rightRef.hash == EmptyHash {
		return nodeRef{}, nil
	}
	if rightRef.hash == EmptyHash {
		resolved, err := resolveChildInfoWithLoader(load, leftRef, depth+1)
		if err != nil {
			return nodeRef{}, err
		}
		if !resolved.isBranch && PathBit(resolved.path, depth) != 0 {
			return nodeRef{}, ErrCorruptSMTNode
		}
		h := InternalHash(resolved.hash, EmptyHash)
		if !resolved.isBranch {
			// Single-leaf shortcut at depth+1 collapsed into depth; retire depth+1 record.
			col.retire(resolved.hash)
			return col.addShortcut(depth, h, resolved.path, resolved.value), nil
		}
		return col.addBranch(h, resolved.hash, EmptyHash), nil
	}
	if leftRef.hash == EmptyHash {
		resolved, err := resolveChildInfoWithLoader(load, rightRef, depth+1)
		if err != nil {
			return nodeRef{}, err
		}
		if !resolved.isBranch && PathBit(resolved.path, depth) != 1 {
			return nodeRef{}, ErrCorruptSMTNode
		}
		h := InternalHash(EmptyHash, resolved.hash)
		if !resolved.isBranch {
			// Single-leaf shortcut at depth+1 collapsed into depth; retire depth+1 record.
			col.retire(resolved.hash)
			return col.addShortcut(depth, h, resolved.path, resolved.value), nil
		}
		return col.addBranch(h, EmptyHash, resolved.hash), nil
	}

	h := InternalHash(leftRef.hash, rightRef.hash)
	return col.addBranch(h, leftRef.hash, rightRef.hash), nil
}

func sortAndDedupPathOps(ops []pathOp) []pathOp {
	if len(ops) == 0 {
		return nil
	}
	slices.SortFunc(ops, func(a, b pathOp) int {
		if cmp := bytes.Compare(a.path[:], b.path[:]); cmp != 0 {
			return cmp
		}
		return a.seq - b.seq
	})
	out := ops[:0]
	for i := range ops {
		if len(out) > 0 && out[len(out)-1].path == ops[i].path {
			out[len(out)-1] = ops[i]
		} else {
			out = append(out, ops[i])
		}
	}
	return out
}

func prepareSortedOps(muts []Mutation) []pathOp {
	filtered := make([]Mutation, 0, len(muts))
	for i := range muts {
		if IsSMTV1CommittedKey(muts[i].Key) {
			filtered = append(filtered, muts[i])
		}
	}
	if len(filtered) == 0 {
		return nil
	}

	ops := make([]pathOp, len(filtered))
	workers := runtime.GOMAXPROCS(0)
	if len(filtered) >= parallelOpsMin && workers > 1 {
		if workers > 32 {
			workers = 32
		}
		var wg sync.WaitGroup
		chunk := (len(filtered) + workers - 1) / workers
		for w := 0; w < workers; w++ {
			start := w * chunk
			if start >= len(filtered) {
				break
			}
			end := min(start+chunk, len(filtered))
			wg.Add(1)
			go func(lo, hi int) {
				defer wg.Done()
				for i := lo; i < hi; i++ {
					m := filtered[i]
					var valCopy []byte
					if !m.Deleted {
						valCopy = make([]byte, len(m.Value))
						copy(valCopy, m.Value)
					}
					ops[i] = pathOp{
						path:    LeafPath(m.Key),
						value:   valCopy,
						deleted: m.Deleted,
						seq:     i,
					}
				}
			}(start, end)
		}
		wg.Wait()
	} else {
		for i, m := range filtered {
			var valCopy []byte
			if !m.Deleted {
				valCopy = make([]byte, len(m.Value))
				copy(valCopy, m.Value)
			}
			ops[i] = pathOp{
				path:    LeafPath(m.Key),
				value:   valCopy,
				deleted: m.Deleted,
				seq:     i,
			}
		}
	}
	return sortAndDedupPathOps(ops)
}

// canonicalizeStagedRecords cancels any node hash that appears in both records and
// retired (e.g. an idempotent same-value Put overwrite or top-level collapse of a
// fresh bucket root), guaranteeing disjoint created vs retired sets per height.
func canonicalizeStagedRecords(records []stagedRecord, retired []types.Hash) ([]stagedRecord, []types.Hash) {
	if len(retired) == 0 || len(records) == 0 {
		return records, retired
	}
	retSet := make(map[types.Hash]struct{}, len(retired))
	for _, h := range retired {
		retSet[h] = struct{}{}
	}
	recSet := make(map[types.Hash]struct{}, len(records))
	cleanRecs := make([]stagedRecord, 0, len(records))
	for _, r := range records {
		recSet[r.node.hash] = struct{}{}
		if _, wasAlreadyLive := retSet[r.node.hash]; !wasAlreadyLive {
			cleanRecs = append(cleanRecs, r)
		}
	}
	cleanRet := make([]types.Hash, 0, len(retired))
	for _, h := range retired {
		if _, stillLive := recSet[h]; !stillLive {
			cleanRet = append(cleanRet, h)
		}
	}
	return cleanRecs, cleanRet
}

func (t *Tree) stageSortedOpsFromRoot(baseRoot types.Hash, fromInit bool, ops []pathOp) (*StagedPatch, types.Hash, error) {
	if len(ops) == 0 {
		return &StagedPatch{
			fromInit: fromInit,
			baseRoot: baseRoot,
			nextRoot: baseRoot,
		}, baseRoot, nil
	}

	// Multi-core fan-out across 64 depth-6 subtrees when building from EmptyHash
	// with >= 512 live keys. Notice: if a sparse bucket has 1 leaf and its sibling
	// buckets are empty, combineChildren collapses that depth-6 shortcut upward and
	// marks the temporary depth-6 hash in topCol.retired; filtering temporary
	// collapsed hashes out before returning keeps only true live nodes in records!
	if baseRoot == EmptyHash && len(ops) >= parallelOpsMin && runtime.GOMAXPROCS(0) > 1 {
		live := make([]pathOp, 0, len(ops))
		for i := range ops {
			if !ops[i].deleted {
				live = append(live, ops[i])
			}
		}
		if len(live) >= parallelOpsMin {
			var bucketSlices [parallelBuckets][]pathOp
			start := 0
			const shift = 8 - parallelDepthBits
			for b := 0; b < parallelBuckets; b++ {
				end := start
				for end < len(live) && int(live[end].path[0]>>shift) == b {
					end++
				}
				bucketSlices[b] = live[start:end]
				start = end
			}

			var cols [parallelBuckets]recordCollector
			var refs [parallelBuckets]nodeRef
			var wg sync.WaitGroup
			for b := 0; b < parallelBuckets; b++ {
				nBucket := len(bucketSlices[b])
				if nBucket == 0 {
					continue
				}
				cols[b] = recordCollector{
					records: make([]stagedRecord, 0, 2*nBucket),
					noDedup: true,
				}
				wg.Add(1)
				go func(bucket int) {
					defer wg.Done()
					refs[bucket] = buildFromSortedLiveOps(&cols[bucket], parallelDepthBits, bucketSlices[bucket])
				}(b)
			}
			wg.Wait()

			topCol := recordCollector{
				records: make([]stagedRecord, 0, parallelBuckets),
				noDedup: true,
			}
			totalRecs := 0
			for b := 0; b < parallelBuckets; b++ {
				totalRecs += len(cols[b].records)
			}
			curLevel := refs[:]
			for d := parallelDepthBits - 1; d >= 0; d-- {
				nextLevel := make([]nodeRef, len(curLevel)/2)
				for i := 0; i < len(nextLevel); i++ {
					combined, err := t.combineChildren(&topCol, d, curLevel[2*i], curLevel[2*i+1])
					if err != nil {
						return nil, EmptyHash, err
					}
					nextLevel[i] = combined
				}
				curLevel = nextLevel
			}

			mergedRecs := make([]stagedRecord, 0, totalRecs+len(topCol.records))
			for b := 0; b < parallelBuckets; b++ {
				for _, r := range cols[b].records {
					if _, collapsedAway := topCol.retiredSeen[r.node.hash]; !collapsedAway {
						mergedRecs = append(mergedRecs, r)
					}
				}
			}
			for _, r := range topCol.records {
				if _, collapsedAway := topCol.retiredSeen[r.node.hash]; !collapsedAway {
					mergedRecs = append(mergedRecs, r)
				}
			}

			rootHash := curLevel[0].hash
			return &StagedPatch{
				fromInit: fromInit,
				baseRoot: EmptyHash,
				nextRoot: rootHash,
				records:  mergedRecs,
			}, rootHash, nil
		}
	}

	var col recordCollector
	rootRef, err := t.updateSubtree(&col, baseRoot, 0, ops)
	if err != nil {
		return nil, EmptyHash, err
	}
	cleanRecs, cleanRet := canonicalizeStagedRecords(col.records, col.retired)
	return &StagedPatch{
		fromInit: fromInit,
		baseRoot: baseRoot,
		nextRoot: rootRef.hash,
		records:  cleanRecs,
		retired:  cleanRet,
	}, rootRef.hash, nil
}

// StageMutations computes the next smt-v1 StateRoot and staged [0x10] node records
// from an arbitrary slice of logical mutations against the current initialized Tree
// without mutating disk or in-memory state.
func (t *Tree) StageMutations(muts []Mutation) (*StagedPatch, types.Hash, error) {
	ops := prepareSortedOps(muts)

	t.mu.RLock()
	defer t.mu.RUnlock()
	if t.closed {
		return nil, EmptyHash, ErrTreeClosed
	}
	if !t.initialized {
		return nil, EmptyHash, ErrTreeUninitialized
	}
	return t.stageSortedOpsFromRoot(t.root, false, ops)
}

// StageNomPatch computes the next smt-v1 StateRoot and staged [0x10] node records
// from a MomentumChanges() Patch (filtering via IsSMTV1CommittedKey) without
// mutating disk or in-memory state.
func (t *Tree) StageNomPatch(patch *storage.Patch) (*StagedPatch, types.Hash, error) {
	var ops []pathOp
	if patch != nil && patch.Len() > 0 {
		ops = make([]pathOp, 0, patch.Len())
		seq := 0
		_ = patch.ForEach(func(key, value []byte, deleted bool) error {
			if IsSMTV1CommittedKey(key) {
				var valCopy []byte
				if !deleted {
					valCopy = make([]byte, len(value))
					copy(valCopy, value)
				}
				ops = append(ops, pathOp{
					path:    LeafPath(key),
					value:   valCopy,
					deleted: deleted,
					seq:     seq,
				})
				seq++
			}
			return nil
		})
		ops = sortAndDedupPathOps(ops)
	}

	t.mu.RLock()
	defer t.mu.RUnlock()
	if t.closed {
		return nil, EmptyHash, ErrTreeClosed
	}
	if !t.initialized {
		return nil, EmptyHash, ErrTreeUninitialized
	}
	return t.stageSortedOpsFromRoot(t.root, false, ops)
}

// StageFromLogicalReaderAndPatch builds the initial Spork #9 smt-v1 tree from a
// logical nom KVReader (e.g. *storage.FrontierView) plus an optional
// MomentumChanges() overlay patch without mutating disk or in-memory state.
//
// Starts at 0x03 (skipping all [0x00..0x02] Momentum blobs), jumps over per-account
// write-once [0x03]||addr||{0x01,0x02} AccountBlock blobs via O(log N) SeekGE, and
// hashes LeafPath(k) inline with a single value copy.
func (t *Tree) StageFromLogicalReaderAndPatch(logicalReader storage.KVReader, overlayPatch *storage.Patch) (*StagedPatch, types.Hash, error) {
	if logicalReader == nil {
		return nil, EmptyHash, ErrNilReader
	}
	t.mu.RLock()
	closed := t.closed
	t.mu.RUnlock()
	if closed {
		return nil, EmptyHash, ErrTreeClosed
	}

	it, err := logicalReader.NewIter([]byte{0x03}, nil)
	if err != nil {
		return nil, EmptyHash, err
	}

	var ops []pathOp
	var seekAcct [1 + types.AddressSize + 1]byte
	seq := 0
	valid := it.First()
	for valid {
		k := it.Key()
		if len(k) >= 1+types.AddressSize+1 && k[0] == 0x03 && (k[1+types.AddressSize] == 0x01 || k[1+types.AddressSize] == 0x02) {
			copy(seekAcct[:1+types.AddressSize], k[:1+types.AddressSize])
			seekAcct[1+types.AddressSize] = 0x03
			valid = it.SeekGE(seekAcct[:])
			continue
		}
		if IsSMTV1CommittedKey(k) {
			if overlayPatch == nil || !overlayPatch.Has(k) {
				v := it.Value()
				vCopy := make([]byte, len(v))
				copy(vCopy, v)
				ops = append(ops, pathOp{
					path:  LeafPath(k),
					value: vCopy,
					seq:   seq,
				})
				seq++
			}
		}
		valid = it.Next()
	}
	iterErr := it.Error()
	closeErr := it.Close()
	if iterErr != nil {
		return nil, EmptyHash, iterErr
	}
	if closeErr != nil {
		return nil, EmptyHash, closeErr
	}

	if overlayPatch != nil && overlayPatch.Len() > 0 {
		_ = overlayPatch.ForEach(func(key, value []byte, deleted bool) error {
			if !deleted && IsSMTV1CommittedKey(key) {
				vCopy := make([]byte, len(value))
				copy(vCopy, value)
				ops = append(ops, pathOp{
					path:  LeafPath(key),
					value: vCopy,
					seq:   seq,
				})
				seq++
			}
			return nil
		})
	}

	ops = sortAndDedupPathOps(ops)
	return t.stageSortedOpsFromRoot(EmptyHash, true, ops)
}

func (t *Tree) readDiskNodeHeader(nodeHash types.Hash) (existed bool, lastTouched, lastRetired uint64, payload []byte, err error) {
	nk := makePhysicalNodeKey(nodeHash)
	raw, closer, err := t.engine.Get(nk[:])
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		if errors.Is(err, storage.ErrNotFound) {
			return false, 0, 0, nil, nil
		}
		return false, 0, 0, nil, err
	}
	lt, lr, pl, splitErr := splitDiskNodeValue(raw)
	if splitErr != nil {
		_ = closer.Close()
		return false, 0, 0, nil, splitErr
	}
	plCopy := make([]byte, len(pl))
	copy(plCopy, pl)
	if closeErr := closer.Close(); closeErr != nil {
		return false, 0, 0, nil, closeErr
	}
	return true, lt, lr, plCopy, nil
}

// WriteStagedToBatch writes all [0x10] node records, retired-node headers, per-height
// delta journal, and height/root metadata for staged at height onto an external KVBatch,
// returning a commitFn closure that the caller MUST invoke immediately after dst.Commit
// succeeds to advance Tree's in-memory frontier and warm the decoded-node cache.
func (t *Tree) WriteStagedToBatch(dst storage.KVBatch, height uint64, staged *StagedPatch) (commitFn func() error, err error) {
	return t.writeStagedToBatchInternal(dst, height, staged, false)
}

func (t *Tree) writeStagedToBatchInternal(dst storage.KVBatch, height uint64, staged *StagedPatch, nodesPrewritten bool) (func() error, error) {
	if dst == nil {
		return nil, errors.New("smt: nil KVBatch")
	}
	if staged == nil {
		return nil, ErrNilStagedPatch
	}
	if height <= 1 {
		return nil, ErrInvalidCommitHeight
	}

	t.mu.RLock()
	if t.closed {
		t.mu.RUnlock()
		return nil, ErrTreeClosed
	}
	expectedPrevH := t.height
	if staged.fromInit {
		if t.initialized {
			t.mu.RUnlock()
			return nil, ErrStaleBaseRoot
		}
	} else {
		if !t.initialized || t.root != staged.baseRoot {
			t.mu.RUnlock()
			return nil, ErrStaleBaseRoot
		}
		// R2-03: enforce strictly contiguous Momentum heights (matching VersionedStore.Add)
		// so height-index and delta-journal ranges never contain gaps.
		if height != t.height+1 {
			t.mu.RUnlock()
			return nil, ErrInvalidCommitHeight
		}
	}
	t.mu.RUnlock()

	if staged.fromInit && !nodesPrewritten {
		// R2-04: wipe any stray [0x10] records left behind by an earlier interrupted chunked init.
		if err := dst.DeleteRange(smtNamespaceLo, smtNamespaceHi); err != nil {
			return nil, err
		}
	}

	var j heightJournal
	if staged.fromInit {
		// R2-05: omit redundant 81 B/key created list on fromInit (RollbackTo(< baseH) wipes [0x10]
		// via DeleteRange, so only the 2-byte unpruned-init journal marker is needed, keeping the
		// final metadata batch at a constant 122 B payload regardless of key count!).
		if !nodesPrewritten {
			for i := range staged.records {
				nk := makePhysicalNodeKey(staged.records[i].node.hash)
				if err := dst.Set(nk[:], wrapDiskNodeValue(height, 0, staged.records[i].payload)); err != nil {
					return nil, err
				}
			}
		}
	} else {
		j = heightJournal{
			created: make([]journalCreatedEntry, len(staged.records)),
			retired: make([]journalRetiredEntry, len(staged.retired)),
		}
		for i := range staged.records {
			h := staged.records[i].node.hash
			existed, prevTouched, prevRetired, _, rdErr := t.readDiskNodeHeader(h)
			if rdErr != nil {
				return nil, rdErr
			}
			j.created[i] = journalCreatedEntry{
				hash:        h,
				existed:     existed,
				prevTouched: prevTouched,
				prevRetired: prevRetired,
			}
			nk := makePhysicalNodeKey(h)
			if err := dst.Set(nk[:], wrapDiskNodeValue(height, 0, staged.records[i].payload)); err != nil {
				return nil, err
			}
		}
	}

	for i, retHash := range staged.retired {
		existed, prevTouched, prevRetired, payload, rdErr := t.readDiskNodeHeader(retHash)
		if rdErr != nil {
			return nil, rdErr
		}
		if !existed {
			return nil, fmt.Errorf("%w: retiring missing node %s", ErrCorruptSMTNode, retHash)
		}
		j.retired[i] = journalRetiredEntry{
			hash:        retHash,
			prevTouched: prevTouched,
			prevRetired: prevRetired,
		}
		nk := makePhysicalNodeKey(retHash)
		if err := dst.Set(nk[:], wrapDiskNodeValue(prevTouched, height, payload)); err != nil {
			return nil, err
		}
	}

	jk := makeJournalMetaKey(height)
	if err := dst.Set(jk[:], encodeHeightJournal(j)); err != nil {
		return nil, err
	}

	if staged.fromInit {
		var baseVal [8]byte
		binary.BigEndian.PutUint64(baseVal[:], height)
		if err := dst.Set(metaBaseKey, baseVal[:]); err != nil {
			return nil, err
		}
	}

	hk := makeHeightMetaKey(height)
	if err := dst.Set(hk[:], staged.nextRoot[:]); err != nil {
		return nil, err
	}

	var latestVal [latestMetaValueLen]byte
	binary.BigEndian.PutUint64(latestVal[:8], height)
	copy(latestVal[8:], staged.nextRoot[:])
	if err := dst.Set(metaLatestKey, latestVal[:]); err != nil {
		return nil, err
	}

	return func() error {
		t.mu.Lock()
		defer t.mu.Unlock()
		if t.closed {
			return ErrTreeClosed
		}
		if staged.fromInit {
			if t.initialized {
				return ErrStaleBaseRoot
			}
			t.initialized = true
			t.baseHeight = height
		} else {
			if !t.initialized || t.root != staged.baseRoot || t.height != expectedPrevH {
				return ErrStaleBaseRoot
			}
			if height != t.height+1 {
				return ErrInvalidCommitHeight
			}
		}
		t.height = height
		t.root = staged.nextRoot
		for i := range staged.records {
			t.cache.put(staged.records[i].node)
		}
		return nil
	}, nil
}

// CommitStaged persists staged at height under commitMu serialization (L-1),
// chunking large fromInit batches across InitBatchMaxBytes so multi-million-key
// initial builds never approach Pebble's 4 GiB batch limit (H-2).
func (t *Tree) CommitStaged(height uint64, staged *StagedPatch) error {
	if staged == nil {
		return ErrNilStagedPatch
	}
	t.commitMu.Lock()
	defer t.commitMu.Unlock()

	maxChunk := t.opts.InitBatchMaxBytes
	if maxChunk <= 0 {
		maxChunk = DefaultInitBatchMaxBytes
	}

	nodesPrewritten := false
	if staged.fromInit && len(staged.records) > 0 {
		// Pre-validate state under RLock before writing any node chunks.
		t.mu.RLock()
		closed := t.closed
		initDone := t.initialized
		t.mu.RUnlock()
		if closed {
			return ErrTreeClosed
		}
		if initDone {
			return ErrStaleBaseRoot
		}
		if height <= 1 {
			return ErrInvalidCommitHeight
		}

		// Estimate total payload size; chunk node writes if > maxChunk.
		totalBytes := 0
		for i := range staged.records {
			totalBytes += nodeKeyLen + nodeMetaHeaderLen + len(staged.records[i].payload)
		}
		if totalBytes > maxChunk {
			// R2-04: wipe any stray [0x10] records left by an earlier interrupted chunked init
			// before writing the first node chunk.
			wipeBatch := t.engine.NewBatch()
			if err := wipeBatch.DeleteRange(smtNamespaceLo, smtNamespaceHi); err != nil {
				_ = wipeBatch.Close()
				return err
			}
			if err := wipeBatch.Commit(false); err != nil {
				_ = wipeBatch.Close()
				return err
			}
			_ = wipeBatch.Close()

			chunkBatch := t.engine.NewBatch()
			chunkBytes := 0
			for i := range staged.records {
				nk := makePhysicalNodeKey(staged.records[i].node.hash)
				val := wrapDiskNodeValue(height, 0, staged.records[i].payload)
				entryBytes := nodeKeyLen + len(val)
				if chunkBytes > 0 && chunkBytes+entryBytes > maxChunk {
					if err := chunkBatch.Commit(false); err != nil {
						_ = chunkBatch.Close()
						return err
					}
					chunkBatch.Reset()
					chunkBytes = 0
				}
				if err := chunkBatch.Set(nk[:], val); err != nil {
					_ = chunkBatch.Close()
					return err
				}
				chunkBytes += entryBytes
			}
			if chunkBytes > 0 {
				if err := chunkBatch.Commit(false); err != nil {
					_ = chunkBatch.Close()
					return err
				}
			}
			_ = chunkBatch.Close()
			nodesPrewritten = true
		}
	}

	batch := t.engine.NewBatch()
	defer func() { _ = batch.Close() }()

	applyMem, err := t.writeStagedToBatchInternal(batch, height, staged, nodesPrewritten)
	if err != nil {
		return err
	}
	if err := batch.Commit(t.opts.SyncWrites); err != nil {
		return err
	}
	return applyMem()
}

// BuildFromLogicalReader initializes and commits smt-v1 at height from a logical
// nom KVReader (chunking node writes automatically when exceeding InitBatchMaxBytes).
func (t *Tree) BuildFromLogicalReader(logicalReader storage.KVReader, height uint64) (types.Hash, error) {
	staged, root, err := t.StageFromLogicalReaderAndPatch(logicalReader, nil)
	if err != nil {
		return EmptyHash, err
	}
	if err := t.CommitStaged(height, staged); err != nil {
		return EmptyHash, err
	}
	return root, nil
}

// ApplyNomPatch stages and commits a MomentumChanges() Patch at height.
func (t *Tree) ApplyNomPatch(height uint64, patch *storage.Patch) (types.Hash, error) {
	staged, root, err := t.StageNomPatch(patch)
	if err != nil {
		return EmptyHash, err
	}
	if err := t.CommitStaged(height, staged); err != nil {
		return EmptyHash, err
	}
	return root, nil
}

// ApplyMutations stages and commits a slice of logical Mutations at height.
func (t *Tree) ApplyMutations(height uint64, muts []Mutation) (types.Hash, error) {
	staged, root, err := t.StageMutations(muts)
	if err != nil {
		return EmptyHash, err
	}
	if err := t.CommitStaged(height, staged); err != nil {
		return EmptyHash, err
	}
	return root, nil
}

func (t *Tree) readHeightJournal(height uint64) (heightJournal, error) {
	jk := makeJournalMetaKey(height)
	raw, closer, err := t.engine.Get(jk[:])
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		if errors.Is(err, storage.ErrNotFound) {
			return heightJournal{}, storage.ErrNotFound
		}
		return heightJournal{}, err
	}
	j, decErr := decodeHeightJournal(raw)
	closeErr := closer.Close()
	if decErr != nil {
		return heightJournal{}, decErr
	}
	if closeErr != nil {
		return heightJournal{}, closeErr
	}
	return j, nil
}

// CommitRollbackWithBatch stages an smt-v1 rollback to targetHeight onto dst and
// invokes commitBatch(dst) while holding commitMu and mu.Lock(), guaranteeing
// concurrent RLock Get/Prove/Stage readers never observe mid-walk deletions
// between dst.Commit and Tree's in-memory root update (R2-07).
func (t *Tree) CommitRollbackWithBatch(dst storage.KVBatch, targetHeight uint64, commitBatch func(storage.KVBatch) error) (types.Hash, error) {
	if dst == nil {
		return EmptyHash, errors.New("smt: nil KVBatch")
	}
	if commitBatch == nil {
		return EmptyHash, errors.New("smt: nil commitBatch callback")
	}
	t.commitMu.Lock()
	defer t.commitMu.Unlock()
	t.mu.Lock()
	defer t.mu.Unlock()

	targetRoot, applyLocked, err := t.writeRollbackToBatchLocked(dst, targetHeight)
	if err != nil {
		return EmptyHash, err
	}
	if err := commitBatch(dst); err != nil {
		return EmptyHash, err
	}
	if err := applyLocked(); err != nil {
		return EmptyHash, err
	}
	return targetRoot, nil
}

// CommitResetWithBatch stages a wipe of [0x10] onto dst and invokes commitBatch(dst)
// while holding commitMu and mu.Lock(), eliminating any mid-walk deletion window
// on external atomic ResetAll batches (R2-07).
func (t *Tree) CommitResetWithBatch(dst storage.KVBatch, commitBatch func(storage.KVBatch) error) error {
	if dst == nil {
		return errors.New("smt: nil KVBatch")
	}
	if commitBatch == nil {
		return errors.New("smt: nil commitBatch callback")
	}
	t.commitMu.Lock()
	defer t.commitMu.Unlock()
	t.mu.Lock()
	defer t.mu.Unlock()

	if t.closed {
		return ErrTreeClosed
	}
	if err := dst.DeleteRange(smtNamespaceLo, smtNamespaceHi); err != nil {
		return err
	}
	if err := commitBatch(dst); err != nil {
		return err
	}
	t.initialized = false
	t.baseHeight = 0
	t.height = 0
	t.root = EmptyHash
	t.cache.clear()
	return nil
}

// WriteRollbackToBatch stages an smt-v1 rewind to targetHeight onto an external
// KVBatch (prefer CommitRollbackWithBatch when concurrent readers are active so
// mu.Lock() spans dst.Commit + applyMem; L-3, R2-07):
//   - If targetHeight >= BaseHeight(): undoes per-height delta journals in reverse
//     height order (t.height .. targetHeight+1), deleting orphan fork-created nodes
//     and restoring retired-node headers, then restores RootAtHeight(targetHeight).
//   - If targetHeight < BaseHeight() AND BaseHeight() has NEVER been pruned below
//     the initial Spork #9 activation height (or caller is rewinding across Spork #9
//     activation before finality): wipes the [0x10] namespace back to Initialized() == false!
func (t *Tree) WriteRollbackToBatch(dst storage.KVBatch, targetHeight uint64) (targetRoot types.Hash, applyMem func() error, err error) {
	if dst == nil {
		return EmptyHash, nil, errors.New("smt: nil KVBatch")
	}
	t.mu.RLock()
	targetRoot, applyLocked, err := t.writeRollbackToBatchLocked(dst, targetHeight)
	t.mu.RUnlock()
	if err != nil {
		return EmptyHash, nil, err
	}
	return targetRoot, func() error {
		t.mu.Lock()
		defer t.mu.Unlock()
		return applyLocked()
	}, nil
}

// writeRollbackToBatchLocked requires caller to hold at least t.mu.RLock(); the returned
// applyLocked closure requires caller to hold exclusive t.mu.Lock().
func (t *Tree) writeRollbackToBatchLocked(dst storage.KVBatch, targetHeight uint64) (targetRoot types.Hash, applyLocked func() error, err error) {
	if dst == nil {
		return EmptyHash, nil, errors.New("smt: nil KVBatch")
	}
	closed := t.closed
	initDone := t.initialized
	baseH := t.baseHeight
	curH := t.height
	curR := t.root

	if closed {
		return EmptyHash, nil, ErrTreeClosed
	}
	if !initDone {
		return EmptyHash, func() error {
			if t.closed {
				return ErrTreeClosed
			}
			if t.initialized {
				return ErrStaleBaseRoot
			}
			return nil
		}, nil
	}
	if targetHeight > curH {
		return EmptyHash, nil, fmt.Errorf("%w: target %d exceeds current height %d", storage.ErrHeightMismatch, targetHeight, curH)
	}
	if targetHeight == curH {
		return curR, func() error {
			if t.closed {
				return ErrTreeClosed
			}
			if !t.initialized || t.height != curH || t.root != curR {
				return ErrStaleBaseRoot
			}
			return nil
		}, nil
	}

	if targetHeight < baseH {
		// Check whether baseH still has its fromInit journal (unpruned Spork #9 activation)
		// vs an already-pruned finality watermark (cannot roll back below pruned baseH).
		_, jErr := t.readHeightJournal(baseH)
		if jErr != nil {
			if errors.Is(jErr, storage.ErrNotFound) {
				return EmptyHash, nil, ErrBelowBaseHeight
			}
			return EmptyHash, nil, jErr
		}
		if err := dst.DeleteRange(smtNamespaceLo, smtNamespaceHi); err != nil {
			return EmptyHash, nil, err
		}
		return EmptyHash, func() error {
			return t.applyRollbackPreSporkLocked(baseH, curH, curR)
		}, nil
	}

	targetRoot, err = t.readHeightIndexRaw(targetHeight)
	if err != nil {
		return EmptyHash, nil, err
	}

	// Track live in-memory header state across multi-block backward journal application
	// so rolling back h = curH, curH-1, ..., targetHeight+1 within a single KVBatch
	// composes cleanly even when the same node was touched at multiple heights in (targetHeight, curH].
	type nodeOverlay struct {
		deleted     bool
		lastTouched uint64
		lastRetired uint64
		payload     []byte
	}
	overlay := make(map[types.Hash]nodeOverlay)
	getNodeState := func(h types.Hash) (bool, uint64, uint64, []byte, error) {
		if ov, ok := overlay[h]; ok {
			if ov.deleted {
				return false, 0, 0, nil, nil
			}
			return true, ov.lastTouched, ov.lastRetired, ov.payload, nil
		}
		return t.readDiskNodeHeader(h)
	}

	var evicted []types.Hash
	for h := curH; h > targetHeight; h-- {
		j, jErr := t.readHeightJournal(h)
		if jErr != nil {
			if errors.Is(jErr, storage.ErrNotFound) {
				return EmptyHash, nil, ErrCorruptSMTMetadata
			}
			return EmptyHash, nil, jErr
		}
		// 1. Undo retirements at height h.
		for _, r := range j.retired {
			existed, _, _, pl, rdErr := getNodeState(r.hash)
			if rdErr != nil {
				return EmptyHash, nil, rdErr
			}
			if !existed {
				return EmptyHash, nil, ErrCorruptSMTNode
			}
			overlay[r.hash] = nodeOverlay{
				lastTouched: r.prevTouched,
				lastRetired: r.prevRetired,
				payload:     pl,
			}
		}
		// 2. Undo creations at height h.
		for _, c := range j.created {
			if !c.existed || (c.prevRetired > 0 && c.prevRetired <= baseH) {
				overlay[c.hash] = nodeOverlay{deleted: true}
				evicted = append(evicted, c.hash)
			} else {
				existed, _, _, pl, rdErr := getNodeState(c.hash)
				if rdErr != nil {
					return EmptyHash, nil, rdErr
				}
				if !existed {
					return EmptyHash, nil, ErrCorruptSMTNode
				}
				overlay[c.hash] = nodeOverlay{
					lastTouched: c.prevTouched,
					lastRetired: c.prevRetired,
					payload:     pl,
				}
			}
		}

		hk := makeHeightMetaKey(h)
		if err := dst.Delete(hk[:]); err != nil {
			return EmptyHash, nil, err
		}
		jk := makeJournalMetaKey(h)
		if err := dst.Delete(jk[:]); err != nil {
			return EmptyHash, nil, err
		}
	}

	for h, ov := range overlay {
		nk := makePhysicalNodeKey(h)
		if ov.deleted {
			if err := dst.Delete(nk[:]); err != nil {
				return EmptyHash, nil, err
			}
		} else {
			if err := dst.Set(nk[:], wrapDiskNodeValue(ov.lastTouched, ov.lastRetired, ov.payload)); err != nil {
				return EmptyHash, nil, err
			}
		}
	}

	var latestVal [latestMetaValueLen]byte
	binary.BigEndian.PutUint64(latestVal[:8], targetHeight)
	copy(latestVal[8:], targetRoot[:])
	if err := dst.Set(metaLatestKey, latestVal[:]); err != nil {
		return EmptyHash, nil, err
	}

	return targetRoot, func() error {
		return t.applyRollbackTargetLocked(baseH, curH, curR, targetHeight, targetRoot, evicted)
	}, nil
}

func (t *Tree) applyRollbackPreSporkLocked(expectedBaseH, expectedCurH uint64, expectedCurR types.Hash) error {
	if t.closed {
		return ErrTreeClosed
	}
	if !t.initialized || t.baseHeight != expectedBaseH || t.height != expectedCurH || t.root != expectedCurR {
		return ErrStaleBaseRoot
	}
	t.initialized = false
	t.baseHeight = 0
	t.height = 0
	t.root = EmptyHash
	t.cache.clear()
	return nil
}

func (t *Tree) applyRollbackTargetLocked(expectedBaseH, expectedCurH uint64, expectedCurR types.Hash, targetHeight uint64, targetRoot types.Hash, evicted []types.Hash) error {
	if t.closed {
		return ErrTreeClosed
	}
	if !t.initialized || t.baseHeight != expectedBaseH || t.height != expectedCurH || t.root != expectedCurR {
		return ErrStaleBaseRoot
	}
	for _, h := range evicted {
		t.cache.evict(h)
	}
	t.height = targetHeight
	t.root = targetRoot
	return nil
}

// RollbackTo rewinds smt-v1 to targetHeight atomically under commitMu, holding
// mu.Lock() across the destructive batch commit so concurrent RLock readers
// never observe mid-walk node deletions (R2-07).
func (t *Tree) RollbackTo(targetHeight uint64) (types.Hash, error) {
	t.commitMu.Lock()
	defer t.commitMu.Unlock()

	batch := t.engine.NewBatch()
	defer func() { _ = batch.Close() }()

	t.mu.Lock()
	defer t.mu.Unlock()

	targetRoot, applyLocked, err := t.writeRollbackToBatchLocked(batch, targetHeight)
	if err != nil {
		return EmptyHash, err
	}
	if batch.Count() > 0 {
		if err := batch.Commit(t.opts.SyncWrites); err != nil {
			return EmptyHash, err
		}
	}
	if err := applyLocked(); err != nil {
		return EmptyHash, err
	}
	return targetRoot, nil
}

// PruneBelow reclaims all superseded content-addressed [0x10] node records,
// height-root index entries, and delta journals strictly below finalizedHeight,
// advancing BaseHeight() to finalizedHeight so steady-state smt-v1 disk usage stays
// strictly O(live_keys) with zero mark-and-sweep GC and full A-B-A safety (M-1).
func (t *Tree) PruneBelow(finalizedHeight uint64) (prunedNodes int, err error) {
	t.commitMu.Lock()
	defer t.commitMu.Unlock()

	t.mu.RLock()
	closed := t.closed
	initDone := t.initialized
	baseH := t.baseHeight
	curH := t.height
	t.mu.RUnlock()

	if closed {
		return 0, ErrTreeClosed
	}
	if !initDone || finalizedHeight <= baseH {
		return 0, nil
	}
	if finalizedHeight > curH {
		return 0, fmt.Errorf("%w: prune height %d exceeds current height %d", storage.ErrHeightMismatch, finalizedHeight, curH)
	}

	batch := t.engine.NewBatch()
	defer func() { _ = batch.Close() }()

	// Delete the initial baseH journal once baseH advances so RollbackTo(< finalizedHeight)
	// refuses to rewind below the finalized watermark with ErrBelowBaseHeight.
	baseJK := makeJournalMetaKey(baseH)
	if err := batch.Delete(baseJK[:]); err != nil {
		return 0, err
	}

	var evicted []types.Hash
	for h := baseH + 1; h <= finalizedHeight; h++ {
		j, jErr := t.readHeightJournal(h)
		if jErr != nil {
			if errors.Is(jErr, storage.ErrNotFound) {
				return 0, ErrCorruptSMTMetadata
			}
			return 0, jErr
		}
		for _, r := range j.retired {
			existed, _, lastRetired, _, rdErr := t.readDiskNodeHeader(r.hash)
			if rdErr != nil {
				return 0, rdErr
			}
			// Only delete if r.hash's latest retirement is still h (i.e. NOT re-created
			// and currently live with lastRetired == 0, and NOT re-created & retired at a later height > h).
			if existed && lastRetired == h {
				nk := makePhysicalNodeKey(r.hash)
				if err := batch.Delete(nk[:]); err != nil {
					return 0, err
				}
				evicted = append(evicted, r.hash)
				prunedNodes++
			}
		}

		prevHK := makeHeightMetaKey(h - 1)
		if err := batch.Delete(prevHK[:]); err != nil {
			return 0, err
		}
		jk := makeJournalMetaKey(h)
		if err := batch.Delete(jk[:]); err != nil {
			return 0, err
		}
	}

	var baseVal [8]byte
	binary.BigEndian.PutUint64(baseVal[:], finalizedHeight)
	if err := batch.Set(metaBaseKey, baseVal[:]); err != nil {
		return 0, err
	}

	// R2-07: hold mu.Lock() across the destructive batch commit + cache eviction so
	// concurrent RLock Get/Prove/Stage walks finish before pruned nodes disappear from disk.
	t.mu.Lock()
	defer t.mu.Unlock()
	if t.closed {
		return 0, ErrTreeClosed
	}
	if err := batch.Commit(t.opts.SyncWrites); err != nil {
		return 0, err
	}
	for _, h := range evicted {
		t.cache.evict(h)
	}
	t.baseHeight = finalizedHeight
	return prunedNodes, nil
}

// WriteResetToBatch stages a complete wipe of the [0x10] smt-v1 namespace onto an
// external KVBatch (for atomic shared-Pebble ResetAll alongside VersionedStore; L-3).
func (t *Tree) WriteResetToBatch(dst storage.KVBatch) (applyMem func() error, err error) {
	if dst == nil {
		return nil, errors.New("smt: nil KVBatch")
	}
	t.mu.RLock()
	closed := t.closed
	initDone := t.initialized
	baseH := t.baseHeight
	curH := t.height
	curR := t.root
	t.mu.RUnlock()
	if closed {
		return nil, ErrTreeClosed
	}
	if err := dst.DeleteRange(smtNamespaceLo, smtNamespaceHi); err != nil {
		return nil, err
	}
	return func() error {
		t.mu.Lock()
		defer t.mu.Unlock()
		if t.closed {
			return ErrTreeClosed
		}
		if t.initialized != initDone || t.baseHeight != baseH || t.height != curH || t.root != curR {
			return ErrStaleBaseRoot
		}
		t.initialized = false
		t.baseHeight = 0
		t.height = 0
		t.root = EmptyHash
		t.cache.clear()
		return nil
	}, nil
}

// Reset wipes all persisted [0x10] smt-v1 records and resets the in-memory Tree
// to Initialized() == false (L-3, R2-07).
func (t *Tree) Reset() error {
	t.commitMu.Lock()
	defer t.commitMu.Unlock()

	batch := t.engine.NewBatch()
	defer func() { _ = batch.Close() }()

	t.mu.Lock()
	defer t.mu.Unlock()
	if t.closed {
		return ErrTreeClosed
	}
	if err := batch.DeleteRange(smtNamespaceLo, smtNamespaceHi); err != nil {
		return err
	}
	if err := batch.Commit(t.opts.SyncWrites); err != nil {
		return err
	}
	t.initialized = false
	t.baseHeight = 0
	t.height = 0
	t.root = EmptyHash
	t.cache.clear()
	return nil
}

// HasRoot reports whether root is EmptyHash or resolves to a valid depth-0 node in t.
func (t *Tree) HasRoot(root types.Hash) (bool, error) {
	if t == nil {
		return false, nil
	}
	t.mu.RLock()
	defer t.mu.RUnlock()
	if t.closed {
		return false, ErrTreeClosed
	}
	if !t.initialized {
		return false, nil
	}
	if root == EmptyHash {
		return true, nil
	}
	_, err := t.loadNode(root, 0)
	if err != nil {
		if errors.Is(err, ErrSMTRootNotFound) {
			return false, nil
		}
		return false, err
	}
	return true, nil
}

func extractSortedOpsFromPatch(patch *storage.Patch) []pathOp {
	if patch == nil || patch.Len() == 0 {
		return nil
	}
	ops := make([]pathOp, 0, patch.Len())
	seq := 0
	_ = patch.ForEach(func(key, value []byte, deleted bool) error {
		if IsSMTV1CommittedKey(key) {
			var valCopy []byte
			if !deleted {
				valCopy = make([]byte, len(value))
				copy(valCopy, value)
			}
			ops = append(ops, pathOp{
				path:    LeafPath(key),
				value:   valCopy,
				deleted: deleted,
				seq:     seq,
			})
			seq++
		}
		return nil
	})
	return sortAndDedupPathOps(ops)
}

// StageNomPatchAtRoot computes the next smt-v1 StateRoot and staged [0x10] node
// records from patch against any retained baseRoot (including side-chain ancestor
// roots during speculative reorg verification) without mutating disk or in-memory state.
func (t *Tree) StageNomPatchAtRoot(baseRoot types.Hash, patch *storage.Patch) (*StagedPatch, types.Hash, error) {
	ops := extractSortedOpsFromPatch(patch)

	t.mu.RLock()
	defer t.mu.RUnlock()
	if t.closed {
		return nil, EmptyHash, ErrTreeClosed
	}
	if !t.initialized {
		return nil, EmptyHash, ErrTreeUninitialized
	}
	if baseRoot != EmptyHash {
		if _, err := t.loadNode(baseRoot, 0); err != nil {
			return nil, EmptyHash, err
		}
	}
	return t.stageSortedOpsFromRoot(baseRoot, false, ops)
}

// StagingSession overlays uncommitted content-addressed smt-v1 nodes in RAM over
// a persistent *Tree so multi-momentum coalesced chunks (up to 256 momentums in
// Pipeline Stage 4) can compute and verify consecutive StateRoots purely in RAM
// before committing to Pebble. Single-goroutine owned during Stage-4 execution.
type StagingSession struct {
	base        *Tree
	initialized bool
	curRoot     types.Hash
	nodes       map[types.Hash]*decodedNode
}

// NewStagingSession constructs an in-memory multi-step StagingSession anchored on t.
func (t *Tree) NewStagingSession() *StagingSession {
	if t == nil {
		return nil
	}
	initDone, _, root := t.Frontier()
	return &StagingSession{
		base:        t,
		initialized: initDone,
		curRoot:     root,
	}
}

func (s *StagingSession) loadNode(nodeHash types.Hash, expectedDepth int) (*decodedNode, error) {
	if nodeHash == EmptyHash {
		return nil, nil
	}
	if s.nodes != nil {
		if n, ok := s.nodes[nodeHash]; ok {
			if !n.isBranch && int(n.depth) != expectedDepth {
				return nil, ErrCorruptSMTNode
			}
			return n, nil
		}
	}
	return s.base.loadNode(nodeHash, expectedDepth)
}

// HasRoot reports whether root is available in either the uncommitted session
// overlay or the underlying persistent Tree.
func (s *StagingSession) HasRoot(root types.Hash) (bool, error) {
	if s == nil || s.base == nil {
		return false, nil
	}
	if !s.initialized {
		return false, nil
	}
	if root == EmptyHash {
		return true, nil
	}
	if s.nodes != nil {
		if n, ok := s.nodes[root]; ok {
			if !n.isBranch && n.depth != 0 {
				return false, ErrCorruptSMTNode
			}
			return true, nil
		}
	}
	return s.base.HasRoot(root)
}

// StageTransition stages either the initial Spork #9 build (when !s.initialized or
// parentHasStateRoot is false) or an incremental delta against baseRoot without
// mutating s until RecordStaged is called after Momentum verification succeeds.
func (s *StagingSession) StageTransition(
	parentHasStateRoot bool,
	baseRoot types.Hash,
	parentReader storage.KVReader,
	momChanges *storage.Patch,
) (*StagedPatch, types.Hash, error) {
	if s == nil || s.base == nil {
		root, err := ComputeEphemeralStateRoot(parentReader, momChanges)
		return nil, root, err
	}
	if !parentHasStateRoot || !s.initialized {
		return s.base.StageFromLogicalReaderAndPatch(parentReader, momChanges)
	}
	has, err := s.HasRoot(baseRoot)
	if err != nil {
		return nil, EmptyHash, err
	}
	if !has {
		return s.base.StageFromLogicalReaderAndPatch(parentReader, momChanges)
	}

	ops := extractSortedOpsFromPatch(momChanges)
	if len(ops) == 0 {
		return &StagedPatch{
			fromInit: false,
			baseRoot: baseRoot,
			nextRoot: baseRoot,
		}, baseRoot, nil
	}

	s.base.mu.RLock()
	defer s.base.mu.RUnlock()
	if s.base.closed {
		return nil, EmptyHash, ErrTreeClosed
	}

	var col recordCollector
	rootRef, err := updateSubtreeWithLoader(s.loadNode, &col, baseRoot, 0, ops)
	if err != nil {
		return nil, EmptyHash, err
	}
	cleanRecs, cleanRet := canonicalizeStagedRecords(col.records, col.retired)
	return &StagedPatch{
		fromInit: false,
		baseRoot: baseRoot,
		nextRoot: rootRef.hash,
		records:  cleanRecs,
		retired:  cleanRet,
	}, rootRef.hash, nil
}

// RecordStaged publishes staged's newly created nodes into s's in-memory overlay
// so subsequent momentums in the same coalesced chunk resolve them in O(1).
func (s *StagingSession) RecordStaged(staged *StagedPatch) {
	if s == nil || staged == nil {
		return
	}
	if s.nodes == nil && len(staged.records) > 0 {
		s.nodes = make(map[types.Hash]*decodedNode, len(staged.records)*2)
	}
	for i := range staged.records {
		r := staged.records[i]
		if r.node != nil {
			s.nodes[r.node.hash] = r.node
		}
	}
	s.initialized = true
	s.curRoot = staged.nextRoot
}

// ComputeEphemeralStateRoot computes the canonical smt-v1 StateRoot from a logical
// KVReader plus an optional MomentumChanges() overlay patch purely in memory
// (used when MomentumVM executes without an attached persistent *Tree).
func ComputeEphemeralStateRoot(logicalReader storage.KVReader, overlayPatch *storage.Patch) (types.Hash, error) {
	mem := storage.NewMemEngine()
	defer func() { _ = mem.Close() }()
	ephem, err := OpenTree(mem, TreeOptions{NodeCacheBytes: 4 << 20})
	if err != nil {
		return EmptyHash, err
	}
	_, root, err := ephem.StageFromLogicalReaderAndPatch(logicalReader, overlayPatch)
	return root, err
}
