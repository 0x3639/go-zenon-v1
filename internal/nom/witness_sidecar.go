package nom

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
	"math"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

const (
	// WitnessSidecarFormatV1 tags canonical [0x11] witness sidecar records:
	//   [0x01] || be_u32(|pk|) || pk || be_u32(|sig|) || sig || be_u32(|proof|) || proof || be_u32(|equix|) || equix
	// Note that record[1:] is the exact length-framed preimage of AccountBlock.WitnessCommitment().
	WitnessSidecarFormatV1 byte = 0x01

	witnessSidecarHeaderBytes = 1 + 4*4 // version(1) + 4 x be_u32 length frames

	// Logical MomentumStore / AccountStore key bytes for extracting tag-26
	// commitments from a committed [0x03]||addr[20]||[0x02]||be_u64(height) patch.
	nomPrefixMomentumAccountStore byte = 0x03
	nomPrefixEntryByHeight        byte = 0x02
	nomAccountEntryKeyLen              = 1 + types.AddressSize + 1 + 8 // 30 bytes
)

// EmptyWitnessCommitment is the canonical SHA3-256 WitnessCommitment of 4
// zero-length witness slices (SHA3-256(16 zero bytes)), shared by all unsigned
// embedded ContractReceive / ContractSend / GenesisReceive v2 blocks.
// Rehydrating EmptyWitnessCommitment requires zero [0x11] DB writes or reads.
var EmptyWitnessCommitment = (&AccountBlock{Version: 2}).WitnessCommitment()

// DecodedWitnessSidecar holds the 4 uncommitted witness slices stored in [0x11].
type DecodedWitnessSidecar struct {
	PublicKey     []byte
	Signature     []byte
	ProofWitness  []byte
	EquiXSolution []byte
	Commitment    types.Hash
}

func hasNonEmptyWitnessBytes(ab *AccountBlock) bool {
	return ab != nil && (len(ab.PublicKey) > 0 ||
		len(ab.Signature) > 0 ||
		len(ab.ProofWitness) > 0 ||
		len(ab.EquiXSolution) > 0)
}

// EncodeWitnessSidecar encodes ab's 4 witness slices into a canonical [0x11]
// sidecar record ([0x01] || LP(PublicKey) || LP(Signature) || LP(ProofWitness) || LP(EquiXSolution)).
func EncodeWitnessSidecar(ab *AccountBlock) ([]byte, error) {
	if ab == nil {
		return nil, ErrNilAccountBlock
	}
	nPK := uint64(len(ab.PublicKey))
	nSig := uint64(len(ab.Signature))
	nProof := uint64(len(ab.ProofWitness))
	nEquiX := uint64(len(ab.EquiXSolution))
	if nPK > math.MaxUint32 || nSig > math.MaxUint32 || nProof > math.MaxUint32 || nEquiX > math.MaxUint32 {
		return nil, ErrInvalidAccountBlockWitnessCaps
	}
	total := uint64(witnessSidecarHeaderBytes) + nPK + nSig + nProof + nEquiX
	if total > uint64(math.MaxInt) {
		return nil, ErrInvalidAccountBlockWitnessCaps
	}
	out := make([]byte, int(total))
	out[0] = WitnessSidecarFormatV1
	pos := 1
	appendLP := func(b []byte) {
		binary.BigEndian.PutUint32(out[pos:pos+4], uint32(len(b)))
		pos += 4
		copy(out[pos:], b)
		pos += len(b)
	}
	appendLP(ab.PublicKey)
	appendLP(ab.Signature)
	appendLP(ab.ProofWitness)
	appendLP(ab.EquiXSolution)
	return out, nil
}

// DecodeWitnessSidecar decodes and validates a [0x11] witness sidecar record
// and computes its canonical SHA3-256 WitnessCommitment.
func DecodeWitnessSidecar(raw []byte) (DecodedWitnessSidecar, error) {
	var dec DecodedWitnessSidecar
	if len(raw) < witnessSidecarHeaderBytes || raw[0] != WitnessSidecarFormatV1 {
		return dec, ErrCorruptWitnessSidecar
	}
	pos := 1
	readLP := func() ([]byte, bool) {
		if len(raw)-pos < 4 {
			return nil, false
		}
		n := uint64(binary.BigEndian.Uint32(raw[pos : pos+4]))
		pos += 4
		if uint64(len(raw)-pos) < n {
			return nil, false
		}
		if n == 0 {
			return nil, true
		}
		buf := make([]byte, int(n))
		copy(buf, raw[pos:pos+int(n)])
		pos += int(n)
		return buf, true
	}
	var ok bool
	if dec.PublicKey, ok = readLP(); !ok {
		return DecodedWitnessSidecar{}, ErrCorruptWitnessSidecar
	}
	if dec.Signature, ok = readLP(); !ok {
		return DecodedWitnessSidecar{}, ErrCorruptWitnessSidecar
	}
	if dec.ProofWitness, ok = readLP(); !ok {
		return DecodedWitnessSidecar{}, ErrCorruptWitnessSidecar
	}
	if dec.EquiXSolution, ok = readLP(); !ok {
		return DecodedWitnessSidecar{}, ErrCorruptWitnessSidecar
	}
	if pos != len(raw) {
		return DecodedWitnessSidecar{}, ErrCorruptWitnessSidecar
	}
	var s crypto.KeccakSponge
	_, _ = s.Write(raw[1:])
	dec.Commitment = types.Hash(s.CloneSum())
	return dec, nil
}

// WitnessSidecarCommitment validates raw's framing without copying slices and
// returns its canonical SHA3-256 WitnessCommitment.
func WitnessSidecarCommitment(raw []byte) (types.Hash, error) {
	if len(raw) < witnessSidecarHeaderBytes || raw[0] != WitnessSidecarFormatV1 {
		return types.ZeroHash, ErrCorruptWitnessSidecar
	}
	pos := 1
	for field := 0; field < 4; field++ {
		if len(raw)-pos < 4 {
			return types.ZeroHash, ErrCorruptWitnessSidecar
		}
		n := uint64(binary.BigEndian.Uint32(raw[pos : pos+4]))
		pos += 4
		if uint64(len(raw)-pos) < n {
			return types.ZeroHash, ErrCorruptWitnessSidecar
		}
		pos += int(n)
	}
	if pos != len(raw) {
		return types.ZeroHash, ErrCorruptWitnessSidecar
	}
	var s crypto.KeccakSponge
	_, _ = s.Write(raw[1:])
	return types.Hash(s.CloneSum()), nil
}

// MakeWitnessSidecarRelKey returns the canonical 32-byte relative sidecar key
// (physical [0x11] || blockHash[32], 33 bytes).
func MakeWitnessSidecarRelKey(blockHash types.Hash) [types.HashSize]byte {
	return blockHash
}

// MakeCommittedWitnessSidecarRelKey returns the 64-byte fork-disambiguated
// relative sidecar key (physical [0x11] || blockHash[32] || commitment[32], 65 bytes),
// populated automatically whenever two competing hedged-signature witnesses for
// the same v2 blockHash ever touch storage across a fork/reorg.
func MakeCommittedWitnessSidecarRelKey(blockHash, commitment types.Hash) [2 * types.HashSize]byte {
	var out [2 * types.HashSize]byte
	copy(out[0:types.HashSize], blockHash[:])
	copy(out[types.HashSize:2*types.HashSize], commitment[:])
	return out
}

// SidecarGetter matches *storage.FrontierView (and any snapshot/engine adapter)
// capable of point-reading [0x11] || relKey records.
type SidecarGetter interface {
	GetSidecar(relKey []byte) ([]byte, io.Closer, error)
}

// WitnessReader resolves and verifies [0x11] witness sidecars by
// (blockHash, expectedCommitment).
type WitnessReader interface {
	GetWitnessSidecar(blockHash, expectedCommitment types.Hash) (DecodedWitnessSidecar, bool, error)
}

type sidecarGetterWitnessReader struct {
	getter SidecarGetter
}

// NewSidecarGetterWitnessReader wraps a SidecarGetter (such as *storage.FrontierView)
// as a reorg-safe WitnessReader:
//  1. Probes the primary 33-byte [0x11] || blockHash[32] record first (1 lookup, 0 overhead in normal operation).
//  2. If a hedged-signature fork overwrote [0x11] || blockHash[32] and later popped,
//     falls back seamlessly to [0x11] || blockHash[32] || expectedCommitment[32].
func NewSidecarGetterWitnessReader(g SidecarGetter) WitnessReader {
	if g == nil {
		return nil
	}
	return &sidecarGetterWitnessReader{getter: g}
}

func (r *sidecarGetterWitnessReader) GetWitnessSidecar(blockHash, expectedCommitment types.Hash) (DecodedWitnessSidecar, bool, error) {
	if r == nil || r.getter == nil {
		return DecodedWitnessSidecar{}, false, nil
	}
	if expectedCommitment == EmptyWitnessCommitment {
		return DecodedWitnessSidecar{Commitment: EmptyWitnessCommitment}, true, nil
	}

	k32 := MakeWitnessSidecarRelKey(blockHash)
	raw, closer, err := r.getter.GetSidecar(k32[:])
	if err == nil {
		dec, decErr := DecodeWitnessSidecar(raw)
		closeErr := closeIfNonNil(closer)
		if decErr != nil {
			return DecodedWitnessSidecar{}, false, decErr
		}
		if closeErr != nil {
			return DecodedWitnessSidecar{}, false, closeErr
		}
		if dec.Commitment == expectedCommitment {
			return dec, true, nil
		}
		// Primary slot holds a different witness variant from a hedged-signature
		// fork; probe the exact 64-byte fork-disambiguated slot below.
	} else {
		_ = closeIfNonNil(closer)
		if !errors.Is(err, storage.ErrNotFound) {
			return DecodedWitnessSidecar{}, false, err
		}
	}

	k64 := MakeCommittedWitnessSidecarRelKey(blockHash, expectedCommitment)
	raw64, closer64, err64 := r.getter.GetSidecar(k64[:])
	if err64 != nil {
		_ = closeIfNonNil(closer64)
		if errors.Is(err64, storage.ErrNotFound) {
			return DecodedWitnessSidecar{}, false, nil
		}
		return DecodedWitnessSidecar{}, false, err64
	}
	dec64, decErr64 := DecodeWitnessSidecar(raw64)
	closeErr64 := closeIfNonNil(closer64)
	if decErr64 != nil {
		return DecodedWitnessSidecar{}, false, decErr64
	}
	if closeErr64 != nil {
		return DecodedWitnessSidecar{}, false, closeErr64
	}
	if dec64.Commitment != expectedCommitment {
		return DecodedWitnessSidecar{}, false, ErrCorruptWitnessSidecar
	}
	return dec64, true, nil
}

func closeIfNonNil(c io.Closer) error {
	if c == nil {
		return nil
	}
	return c.Close()
}

// blockPointerWitnessReader lazily resolves witnesses from an immutable slice
// of live *AccountBlock pointers (e.g. uncommitted AccountPool entries or
// intra-slot ContentSelector overlays) with ZERO upfront byte copying or SHA3
// hashing when constructing the view (M-1).
type blockPointerWitnessReader struct {
	blocks []*AccountBlock
	base   WitnessReader
}

// NewBlockPointerWitnessReader wraps live in-memory AccountBlocks over base
// without copying or hashing any witness bytes until GetWitnessSidecar is called.
func NewBlockPointerWitnessReader(blocks []*AccountBlock, base WitnessReader) WitnessReader {
	if len(blocks) == 0 {
		return base
	}
	cp := make([]*AccountBlock, len(blocks))
	copy(cp, blocks)
	return &blockPointerWitnessReader{
		blocks: cp,
		base:   base,
	}
}

func (r *blockPointerWitnessReader) GetWitnessSidecar(blockHash, expectedCommitment types.Hash) (DecodedWitnessSidecar, bool, error) {
	if r == nil {
		return DecodedWitnessSidecar{}, false, nil
	}
	if expectedCommitment == EmptyWitnessCommitment {
		return DecodedWitnessSidecar{Commitment: EmptyWitnessCommitment}, true, nil
	}
	for i := len(r.blocks) - 1; i >= 0; i-- {
		root := r.blocks[i]
		if root == nil {
			continue
		}
		if root.Hash == blockHash && root.Version >= 2 && !root.HasStoredWitnessCommitment {
			if root.WitnessCommitment() == expectedCommitment {
				return DecodedWitnessSidecar{
					PublicKey:     cloneBytesPreserveNil(root.PublicKey),
					Signature:     cloneBytesPreserveNil(root.Signature),
					ProofWitness:  cloneBytesPreserveNil(root.ProofWitness),
					EquiXSolution: cloneBytesPreserveNil(root.EquiXSolution),
					Commitment:    expectedCommitment,
				}, true, nil
			}
		}
		if len(root.DescendantBlocks) > 0 {
			stack := make([]*AccountBlock, 0, len(root.DescendantBlocks))
			stack = append(stack, root.DescendantBlocks...)
			for len(stack) > 0 {
				cur := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				if cur == nil {
					continue
				}
				if cur.Hash == blockHash && cur.Version >= 2 && !cur.HasStoredWitnessCommitment {
					if cur.WitnessCommitment() == expectedCommitment {
						return DecodedWitnessSidecar{
							PublicKey:     cloneBytesPreserveNil(cur.PublicKey),
							Signature:     cloneBytesPreserveNil(cur.Signature),
							ProofWitness:  cloneBytesPreserveNil(cur.ProofWitness),
							EquiXSolution: cloneBytesPreserveNil(cur.EquiXSolution),
							Commitment:    expectedCommitment,
						}, true, nil
					}
				}
				stack = append(stack, cur.DescendantBlocks...)
			}
		}
	}
	if r.base != nil {
		return r.base.GetWitnessSidecar(blockHash, expectedCommitment)
	}
	return DecodedWitnessSidecar{}, false, nil
}

// WitnessMemStore is a thread-safe in-memory witness overlay layered over an
// optional fallback WitnessReader (used for writable AccountStore/MomentumStore
// overlays, MomentumVM intra-momentum execution, and Stage-4 coalesced chunks
// prior to BatchCommitter.Commit).
type WitnessMemStore struct {
	mu       sync.RWMutex
	base     WitnessReader
	byCommit map[[2 * types.HashSize]byte][]byte
}

// NewWitnessMemStore constructs an in-memory WitnessReader backed by base.
func NewWitnessMemStore(base WitnessReader) *WitnessMemStore {
	return &WitnessMemStore{
		base: base,
	}
}

// SetBase updates m's fallback WitnessReader without discarding already-staged
// in-memory witness records (L-9).
func (m *WitnessMemStore) SetBase(base WitnessReader) {
	if m == nil || base == m {
		return
	}
	m.mu.Lock()
	m.base = base
	m.mu.Unlock()
}

// HasAnyV2Witnesses reports whether blocks (or any nested DescendantBlocks)
// contain at least one Version >= 2 block with non-empty witness bytes.
// Iterative up to MaxDescendantDepth.
func HasAnyV2Witnesses(blocks []*AccountBlock) bool {
	if len(blocks) == 0 {
		return false
	}
	stack := make([]*AccountBlock, 0, len(blocks))
	for _, b := range blocks {
		if b != nil {
			stack = append(stack, b)
		}
	}
	for len(stack) > 0 {
		cur := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if cur.Version >= 2 && hasNonEmptyWitnessBytes(cur) {
			return true
		}
		for _, d := range cur.DescendantBlocks {
			if d != nil {
				stack = append(stack, d)
			}
		}
	}
	return false
}

// StageBlock records ab and all non-empty Version >= 2 DescendantBlocks into m.
func (m *WitnessMemStore) StageBlock(ab *AccountBlock) error {
	if m == nil || ab == nil {
		return nil
	}
	return m.StageBlocks([]*AccountBlock{ab})
}

// StageBlocks records every non-empty Version >= 2 block (and descendant) in blocks into m.
func (m *WitnessMemStore) StageBlocks(blocks []*AccountBlock) error {
	if m == nil || !HasAnyV2Witnesses(blocks) {
		return nil
	}
	nodes := make([]*AccountBlock, 0, len(blocks))
	for _, blk := range blocks {
		if blk != nil {
			nodes = append(nodes, blk)
		}
	}

	type pendingItem struct {
		key [2 * types.HashSize]byte
		raw []byte
	}
	var staged []pendingItem
	for len(nodes) > 0 {
		cur := nodes[len(nodes)-1]
		nodes = nodes[:len(nodes)-1]
		for _, d := range cur.DescendantBlocks {
			if d != nil {
				nodes = append(nodes, d)
			}
		}
		if cur.Version < 2 || !hasNonEmptyWitnessBytes(cur) {
			continue
		}
		raw, err := EncodeWitnessSidecar(cur)
		if err != nil {
			return err
		}
		wc := cur.WitnessCommitment()
		staged = append(staged, pendingItem{
			key: MakeCommittedWitnessSidecarRelKey(cur.Hash, wc),
			raw: raw,
		})
	}
	if len(staged) == 0 {
		return nil
	}

	m.mu.Lock()
	if m.byCommit == nil {
		m.byCommit = make(map[[2 * types.HashSize]byte][]byte, len(staged))
	}
	for _, it := range staged {
		m.byCommit[it.key] = it.raw
	}
	m.mu.Unlock()
	return nil
}

// GetWitnessSidecar implements WitnessReader.
func (m *WitnessMemStore) GetWitnessSidecar(blockHash, expectedCommitment types.Hash) (DecodedWitnessSidecar, bool, error) {
	if m == nil {
		return DecodedWitnessSidecar{}, false, nil
	}
	if expectedCommitment == EmptyWitnessCommitment {
		return DecodedWitnessSidecar{Commitment: EmptyWitnessCommitment}, true, nil
	}
	key := MakeCommittedWitnessSidecarRelKey(blockHash, expectedCommitment)
	m.mu.RLock()
	raw, ok := m.byCommit[key]
	base := m.base
	m.mu.RUnlock()
	if ok {
		dec, err := DecodeWitnessSidecar(raw)
		if err != nil {
			return DecodedWitnessSidecar{}, false, err
		}
		if dec.Commitment != expectedCommitment {
			return DecodedWitnessSidecar{}, false, ErrCorruptWitnessSidecar
		}
		return dec, true, nil
	}
	if base != nil {
		return base.GetWitnessSidecar(blockHash, expectedCommitment)
	}
	return DecodedWitnessSidecar{}, false, nil
}

// extractPatchV2Commitments scans patches for committed [0x03]||addr[20]||[0x02]||be_u64(height)
// stripped account-block records and returns the exact allowlist of non-empty
// (blockHash, tag26WitnessCommitment) pairs actually committed to state (H-1).
func extractPatchV2Commitments(patches []*storage.Patch) (map[[2 * types.HashSize]byte]struct{}, error) {
	var allowed map[[2 * types.HashSize]byte]struct{}
	for _, p := range patches {
		if p == nil || p.Len() == 0 {
			continue
		}
		for _, e := range p.Entries() {
			if e.Deleted || len(e.Key) != nomAccountEntryKeyLen ||
				e.Key[0] != nomPrefixMomentumAccountStore ||
				e.Key[1+types.AddressSize] != nomPrefixEntryByHeight {
				continue
			}
			blk, err := DeserializeAccountBlockProto(e.Value)
			if err != nil {
				return nil, err
			}
			stack := []*AccountBlock{blk}
			for len(stack) > 0 {
				cur := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				for _, d := range cur.DescendantBlocks {
					if d != nil {
						stack = append(stack, d)
					}
				}
				if cur.Version < 2 || !cur.HasStoredWitnessCommitment || cur.StoredWitnessCommitment == EmptyWitnessCommitment {
					continue
				}
				if allowed == nil {
					allowed = make(map[[2 * types.HashSize]byte]struct{}, 8)
				}
				allowed[MakeCommittedWitnessSidecarRelKey(cur.Hash, cur.StoredWitnessCommitment)] = struct{}{}
			}
		}
	}
	return allowed, nil
}

// CollectPatchVerifiedWitnessSidecarWrites collects [0x11] storage.SidecarEntry
// records for blocks strictly filtered against the tag-26 WitnessCommitments
// actually written into patches' [0x03]||addr||[0x02]||height entries (H-1):
//   - Top-level standalone BlockTypeContractSend copies, Version < 2 blocks,
//     empty-witness blocks (EmptyWitnessCommitment), and any block whose
//     (Hash, WitnessCommitment) is not committed in patches emit ZERO writes.
//   - Every emitted block must also satisfy ValidateAccountBlockWitnessCaps.
func CollectPatchVerifiedWitnessSidecarWrites(blocks []*AccountBlock, patches []*storage.Patch, base SidecarGetter) ([]storage.SidecarEntry, error) {
	if !HasAnyV2Witnesses(blocks) {
		return nil, nil
	}
	allowed, err := extractPatchV2Commitments(patches)
	if err != nil {
		return nil, err
	}
	if len(allowed) == 0 {
		return nil, nil
	}
	return collectWitnessSidecarWritesFiltered(blocks, allowed, base)
}

// CollectBlocksWitnessSidecarWrites builds the deterministic list of [0x11]
// storage.SidecarEntry records for blocks (and nested DescendantBlocks) against base.
func CollectBlocksWitnessSidecarWrites(blocks []*AccountBlock, base SidecarGetter) ([]storage.SidecarEntry, error) {
	if !HasAnyV2Witnesses(blocks) {
		return nil, nil
	}
	return collectWitnessSidecarWritesFiltered(blocks, nil, base)
}

func collectWitnessSidecarWritesFiltered(
	blocks []*AccountBlock,
	allowed map[[2 * types.HashSize]byte]struct{},
	base SidecarGetter,
) ([]storage.SidecarEntry, error) {
	nodes := make([]*AccountBlock, 0, len(blocks))
	for i := len(blocks) - 1; i >= 0; i-- {
		blk := blocks[i]
		// Top-level standalone ContractSend entries in DetailedMomentum are wire
		// mirrors of their parent ContractReceive's DescendantBlocks and never
		// carry independent witness sidecars (H-1).
		if blk == nil || blk.BlockType == BlockTypeContractSend {
			continue
		}
		nodes = append(nodes, blk)
	}

	pending := make(map[string][]byte, len(nodes))
	lookupExisting32 := func(k32 []byte) ([]byte, bool, error) {
		if v, ok := pending[string(k32)]; ok {
			return v, true, nil
		}
		if base == nil {
			return nil, false, nil
		}
		raw, closer, err := base.GetSidecar(k32)
		if err != nil {
			_ = closeIfNonNil(closer)
			if errors.Is(err, storage.ErrNotFound) {
				return nil, false, nil
			}
			return nil, false, err
		}
		cp := append([]byte(nil), raw...)
		if closeErr := closeIfNonNil(closer); closeErr != nil {
			return nil, false, closeErr
		}
		return cp, true, nil
	}

	for len(nodes) > 0 {
		cur := nodes[len(nodes)-1]
		nodes = nodes[:len(nodes)-1]
		for i := len(cur.DescendantBlocks) - 1; i >= 0; i-- {
			if cur.DescendantBlocks[i] != nil {
				nodes = append(nodes, cur.DescendantBlocks[i])
			}
		}
		if cur.Version < 2 || !hasNonEmptyWitnessBytes(cur) {
			continue
		}
		if err := validateSingleBlockWitnessCaps(cur); err != nil {
			continue
		}
		newWC := cur.WitnessCommitment()
		if newWC == EmptyWitnessCommitment {
			continue
		}
		newK64 := MakeCommittedWitnessSidecarRelKey(cur.Hash, newWC)
		if allowed != nil {
			if _, ok := allowed[newK64]; !ok {
				continue
			}
		}
		raw, err := EncodeWitnessSidecar(cur)
		if err != nil {
			return nil, err
		}
		k32 := MakeWitnessSidecarRelKey(cur.Hash)
		existing, existed, err := lookupExisting32(k32[:])
		if err != nil {
			return nil, err
		}
		if existed && bytes.Equal(existing, raw) {
			continue
		}
		if existed {
			if oldWC, wcErr := WitnessSidecarCommitment(existing); wcErr == nil {
				oldK64 := MakeCommittedWitnessSidecarRelKey(cur.Hash, oldWC)
				pending[string(oldK64[:])] = existing
			}
			pending[string(newK64[:])] = raw
		}
		pending[string(k32[:])] = raw
	}

	if len(pending) == 0 {
		return nil, nil
	}
	out := make([]storage.SidecarEntry, 0, len(pending))
	for k, v := range pending {
		out = append(out, storage.SidecarEntry{
			RelKey: []byte(k),
			Value:  v,
		})
	}
	return out, nil
}

// RehydrateBlockWitnesses populates PublicKey, Signature, ProofWitness, and
// EquiXSolution from reader on ab and every stripped Version >= 2
// DescendantBlock, verifying each decoded witness against its tag-26
// StoredWitnessCommitment (F-01, ZNN-IMP-PQ-V1 §4.3.1):
//   - EmptyWitnessCommitment resolves in O(1) with zero DB reads or SHA3 passes (L-6).
//   - Non-empty witnesses verify dec.Commitment == StoredWitnessCommitment in a
//     single SHA3 pass inside reader.GetWitnessSidecar (L-6).
func RehydrateBlockWitnesses(ab *AccountBlock, reader WitnessReader) error {
	if ab == nil {
		return nil
	}
	stack := []*AccountBlock{ab}
	for len(stack) > 0 {
		cur := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, d := range cur.DescendantBlocks {
			if d != nil {
				stack = append(stack, d)
			}
		}
		if cur.Version < 2 || !cur.HasStoredWitnessCommitment {
			continue
		}
		if cur.StoredWitnessCommitment == EmptyWitnessCommitment {
			cur.PublicKey = nil
			cur.Signature = nil
			cur.ProofWitness = nil
			cur.EquiXSolution = nil
			cur.HasStoredWitnessCommitment = false
			cur.StoredWitnessCommitment = types.ZeroHash
			continue
		}
		if reader == nil {
			continue
		}
		dec, ok, err := reader.GetWitnessSidecar(cur.Hash, cur.StoredWitnessCommitment)
		if err != nil {
			return err
		}
		if !ok {
			continue
		}
		if dec.Commitment != cur.StoredWitnessCommitment {
			return ErrCorruptWitnessSidecar
		}
		cur.PublicKey = dec.PublicKey
		cur.Signature = dec.Signature
		cur.ProofWitness = dec.ProofWitness
		cur.EquiXSolution = dec.EquiXSolution
		cur.HasStoredWitnessCommitment = false
		cur.StoredWitnessCommitment = types.ZeroHash
	}
	return nil
}

// EnsureBlockWitnessRehydrated fails closed with ErrMissingWitnessSidecar if ab
// or any Version >= 2 DescendantBlock still holds an unrehydrated non-empty
// stripped tag-26 witness placeholder (preventing P2P BlocksMsg from ever
// serving stripped v2 blocks whose [0x11] sidecars are absent).
func EnsureBlockWitnessRehydrated(ab *AccountBlock) error {
	if ab == nil {
		return ErrNilAccountBlock
	}
	stack := []*AccountBlock{ab}
	for len(stack) > 0 {
		cur := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		if cur.Version >= 2 && cur.HasStoredWitnessCommitment {
			if cur.StoredWitnessCommitment == EmptyWitnessCommitment {
				cur.PublicKey = nil
				cur.Signature = nil
				cur.ProofWitness = nil
				cur.EquiXSolution = nil
				cur.HasStoredWitnessCommitment = false
				cur.StoredWitnessCommitment = types.ZeroHash
			} else {
				return ErrMissingWitnessSidecar
			}
		}
		for _, d := range cur.DescendantBlocks {
			if d != nil {
				stack = append(stack, d)
			}
		}
	}
	return nil
}

// ValidateAccountBlockWitnessCaps enforces Stage-1 wire witness bounds across
// ab and all nested DescendantBlocks iteratively up to MaxDescendantDepth
// (ZNN-SPEC-PHASE1-v4 §3.1, ZNN-IMP-PQ-V1 §4.3.3, M02).
func ValidateAccountBlockWitnessCaps(ab *AccountBlock) error {
	if ab == nil {
		return ErrNilAccountBlock
	}
	type frame struct {
		blk   *AccountBlock
		depth int
	}
	stack := []frame{{blk: ab, depth: 0}}
	for len(stack) > 0 {
		f := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		cur := f.blk
		if cur == nil {
			return ErrNilAccountBlock
		}
		if len(cur.DescendantBlocks) > 0 && f.depth >= MaxDescendantDepth {
			return ErrMaxDescendantDepth
		}
		if err := validateSingleBlockWitnessCaps(cur); err != nil {
			return err
		}
		for _, d := range cur.DescendantBlocks {
			stack = append(stack, frame{blk: d, depth: f.depth + 1})
		}
	}
	return nil
}

func validateSingleBlockWitnessCaps(b *AccountBlock) error {
	if b.Version < 2 {
		if len(b.ProofWitness) != 0 || len(b.EquiXSolution) != 0 {
			return ErrInvalidAccountBlockWitnessCaps
		}
		return nil
	}

	// Embedded / unsigned system block types carry zero witness bytes on v2.
	if types.IsEmbeddedAddress(b.Address) ||
		b.BlockType == BlockTypeGenesisReceive ||
		b.BlockType == BlockTypeContractSend {
		if len(b.PublicKey) != 0 ||
			len(b.Signature) != 0 ||
			len(b.ProofWitness) != 0 ||
			len(b.EquiXSolution) != 0 {
			return ErrInvalidAccountBlockWitnessCaps
		}
		return nil
	}

	if len(b.PublicKey) > 0 {
		wantPK, ok := crypto.ExpectedWirePubKeySize(b.PublicKey[0])
		if !ok || wantPK <= 0 || len(b.PublicKey) != wantPK {
			return ErrInvalidAccountBlockWitnessCaps
		}
	}

	if len(b.Signature) == 0 {
		return ErrInvalidAccountBlockWitnessCaps
	}
	wantSig, ok := crypto.ExpectedWireSigSize(b.Signature[0])
	if !ok || wantSig <= 0 || len(b.Signature) != wantSig {
		return ErrInvalidAccountBlockWitnessCaps
	}
	if len(b.PublicKey) > 0 && b.PublicKey[0] != b.Signature[0] {
		return ErrInvalidAccountBlockWitnessCaps
	}

	if len(b.ProofWitness) > 0 {
		if b.BlockType != BlockTypeUserSend ||
			(b.ToAddress != types.SettlementContract && b.ToAddress != types.AuthRegistryContract) {
			return ErrInvalidAccountBlockWitnessCaps
		}
		if len(b.ProofWitness) > crypto.MaxSingleProofWitnessBytes ||
			b.ProofWitness[0] != crypto.AlgProofWHIRSha3V1 {
			return ErrInvalidAccountBlockWitnessCaps
		}
	}

	if b.Difficulty > 0 {
		if len(b.EquiXSolution) != crypto.EquiXSolutionSize {
			return ErrInvalidAccountBlockWitnessCaps
		}
	} else if len(b.EquiXSolution) != 0 {
		return ErrInvalidAccountBlockWitnessCaps
	}

	return nil
}

// ExceedsMaxWitnessBounds reports whether ab or any nested DescendantBlock
// carries oversized or malformed uncommitted witness bytes for wrapIfBodyTampered
// (verifier/momentum.go Landmine #1).
func ExceedsMaxWitnessBounds(ab *AccountBlock) bool {
	if ab == nil {
		return true
	}
	type frame struct {
		blk   *AccountBlock
		depth int
	}
	stack := []frame{{blk: ab, depth: 0}}
	for len(stack) > 0 {
		f := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		cur := f.blk
		if cur == nil {
			return true
		}
		if len(cur.DescendantBlocks) > 0 && f.depth >= MaxDescendantDepth {
			return true
		}
		if cur.Version < 2 {
			if len(cur.PublicKey) > 32 || len(cur.Signature) > 64 ||
				len(cur.ProofWitness) > 0 || len(cur.EquiXSolution) > 0 {
				return true
			}
		} else {
			if validateSingleBlockWitnessCaps(cur) != nil {
				return true
			}
		}
		for _, d := range cur.DescendantBlocks {
			stack = append(stack, frame{blk: d, depth: f.depth + 1})
		}
	}
	return false
}
