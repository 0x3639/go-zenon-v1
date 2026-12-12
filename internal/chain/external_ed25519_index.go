package chain

import (
	"encoding/binary"
	"errors"
	"fmt"
	"slices"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/codec/abi"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

const ptlcPointTypeEd25519 uint8 = 0

var (
	ptlcSelCreate                = [4]byte{0x22, 0xce, 0xc8, 0xee} // Create(int64,uint8,bytes,address)
	ptlcSelCreateWithReclaimLock = [4]byte{0x58, 0x9d, 0x76, 0x0a} // CreateWithReclaimLock(int64,uint8,bytes,address,uint8,bytes)
)

const ptlcExtractABIJSON = `[
	{"type":"function","name":"Create","inputs":[
		{"name":"expirationTime","type":"int64"},
		{"name":"pointType","type":"uint8"},
		{"name":"pointLock","type":"bytes"},
		{"name":"destination","type":"address"}
	]},
	{"type":"function","name":"CreateWithReclaimLock","inputs":[
		{"name":"expirationTime","type":"int64"},
		{"name":"pointType","type":"uint8"},
		{"name":"pointLock","type":"bytes"},
		{"name":"destination","type":"address"},
		{"name":"reclaimPointType","type":"uint8"},
		{"name":"reclaimPointLock","type":"bytes"}
	]}
]`

var ptlcExtractABI = sync.OnceValue(func() abi.ABI {
	parsed, err := abi.ParseJSON([]byte(ptlcExtractABIJSON))
	if err != nil {
		panic(fmt.Sprintf("chain: invalid static PTLC extract ABI: %v", err))
	}
	return parsed
})

// ExternalEd25519Reveal represents a verified non-AccountBlock classical Ed25519
// public-key reveal (Momentum 0x00 producer header or succeeded PtlcContract
// PointTypeEd25519 Create / CreateWithReclaimLock pointLock) with
// PubKeyToAddress(PubKey) == Address (D-5, F-04.c, R4-02).
type ExternalEd25519Reveal struct {
	Address     types.Address
	PubKey      [crypto.Ed25519PubKeySize]byte
	FirstHeight uint64
}

type ptlcScanMilestone struct {
	momHeight  uint64
	ptlcHeight uint64
}

// ExternalEd25519RevealIndex incrementally accumulates all external (non-AccountBlock)
// 32-byte Ed25519 public-key reveals in O(1) amortized time per Momentum during
// Phase 0 / 1.0 sync, enabling deterministic seeding of AuthRegistryContract[0x03]
// inside smt-v1 at H_spork10 Step 0 (D-5, F-04.c, R4-02).
//
// Both incremental commit paths (ApplyMomentumView / ApplyCoalescedView) and
// startup / historical reconstruction (RebuildFromStore / RebuildFromReader) derive
// reveals from the exact same two canonical sources:
//  1. Canonical Momentum headers at height >= 2 carrying a 32B raw or 33B 0x00-tagged
//     Ed25519 producer public key.
//  2. Succeeded PtlcContract ContractReceive blocks (Data == be_u64(1)) whose
//     originating UserSend called Create or CreateWithReclaimLock with
//     PointTypeEd25519 (0).
//
// Lock rank: L6 (leaf). Never calls out while holding mu.
type ExternalEd25519RevealIndex struct {
	mu                  sync.RWMutex
	height              uint64
	tipHash             types.Hash
	ptlcScanned         uint64
	byAddr              map[types.Address]ExternalEd25519Reveal
	byPubKey            map[[crypto.Ed25519PubKeySize]byte]types.Address
	byHeight            map[uint64][]types.Address
	milestones          []ptlcScanMilestone
	cachedAnchorHeight  uint64
	cachedAnchorEntries []ExternalEd25519Reveal
}

// NewExternalEd25519RevealIndex constructs an empty ExternalEd25519RevealIndex.
func NewExternalEd25519RevealIndex() *ExternalEd25519RevealIndex {
	return &ExternalEd25519RevealIndex{
		byAddr:   make(map[types.Address]ExternalEd25519Reveal),
		byPubKey: make(map[[crypto.Ed25519PubKeySize]byte]types.Address),
		byHeight: make(map[uint64][]types.Address),
	}
}

// Clone returns an independent deep copy of idx.
func (idx *ExternalEd25519RevealIndex) Clone() *ExternalEd25519RevealIndex {
	if idx == nil {
		return NewExternalEd25519RevealIndex()
	}
	idx.mu.RLock()
	defer idx.mu.RUnlock()

	addrCopy := make(map[types.Address]ExternalEd25519Reveal, len(idx.byAddr))
	pkCopy := make(map[[crypto.Ed25519PubKeySize]byte]types.Address, len(idx.byPubKey))
	for addr, rev := range idx.byAddr {
		addrCopy[addr] = rev
		pkCopy[rev.PubKey] = addr
	}
	heightCopy := make(map[uint64][]types.Address, len(idx.byHeight))
	for h, list := range idx.byHeight {
		cp := make([]types.Address, len(list))
		copy(cp, list)
		heightCopy[h] = cp
	}
	msCopy := make([]ptlcScanMilestone, len(idx.milestones))
	copy(msCopy, idx.milestones)

	return &ExternalEd25519RevealIndex{
		height:      idx.height,
		tipHash:     idx.tipHash,
		ptlcScanned: idx.ptlcScanned,
		byAddr:      addrCopy,
		byPubKey:    pkCopy,
		byHeight:    heightCopy,
		milestones:  msCopy,
	}
}

// Identifier returns the latest canonical momentum (Hash, Height) reflected by idx.
func (idx *ExternalEd25519RevealIndex) Identifier() types.HashHeight {
	if idx == nil {
		return types.ZeroHashHeight
	}
	idx.mu.RLock()
	hh := types.HashHeight{Hash: idx.tipHash, Height: idx.height}
	idx.mu.RUnlock()
	return hh
}

// Height returns the latest momentum height reflected by idx.
func (idx *ExternalEd25519RevealIndex) Height() uint64 {
	if idx == nil {
		return 0
	}
	idx.mu.RLock()
	h := idx.height
	idx.mu.RUnlock()
	return h
}

// Hash returns the latest momentum hash reflected by idx.
func (idx *ExternalEd25519RevealIndex) Hash() types.Hash {
	if idx == nil {
		return types.ZeroHash
	}
	idx.mu.RLock()
	h := idx.tipHash
	idx.mu.RUnlock()
	return h
}

// Len returns the number of unique revealed 0x00 addresses currently tracked.
func (idx *ExternalEd25519RevealIndex) Len() int {
	if idx == nil {
		return 0
	}
	idx.mu.RLock()
	n := len(idx.byAddr)
	idx.mu.RUnlock()
	return n
}

// Lookup returns the 32-byte Ed25519 public key recorded for addr, if present.
func (idx *ExternalEd25519RevealIndex) Lookup(addr types.Address) ([crypto.Ed25519PubKeySize]byte, bool) {
	if idx == nil {
		return [crypto.Ed25519PubKeySize]byte{}, false
	}
	idx.mu.RLock()
	rev, ok := idx.byAddr[addr]
	idx.mu.RUnlock()
	if !ok {
		return [crypto.Ed25519PubKeySize]byte{}, false
	}
	return rev.PubKey, true
}

// Entries returns a fresh copy of all recorded reveals sorted strictly ascending by Address.
func (idx *ExternalEd25519RevealIndex) Entries() []ExternalEd25519Reveal {
	if idx == nil {
		return nil
	}
	idx.mu.RLock()
	if len(idx.byAddr) == 0 {
		idx.mu.RUnlock()
		return nil
	}
	out := make([]ExternalEd25519Reveal, 0, len(idx.byAddr))
	for _, rev := range idx.byAddr {
		out = append(out, rev)
	}
	idx.mu.RUnlock()

	slices.SortFunc(out, func(a, b ExternalEd25519Reveal) int {
		return a.Address.Cmp(b.Address)
	})
	return out
}

// EntriesAtOrBefore returns a fresh copy of all reveals whose FirstHeight <= maxHeight,
// sorted strictly ascending by 20-byte Address (ready for deterministic AuthRegistry[0x03]
// smt-v1 flush at H_spork10 Step 0).
func (idx *ExternalEd25519RevealIndex) EntriesAtOrBefore(maxHeight uint64) []ExternalEd25519Reveal {
	if idx == nil || maxHeight == 0 {
		return nil
	}
	idx.mu.RLock()
	if len(idx.byAddr) == 0 {
		idx.mu.RUnlock()
		return nil
	}
	out := make([]ExternalEd25519Reveal, 0, len(idx.byAddr))
	for _, rev := range idx.byAddr {
		if rev.FirstHeight <= maxHeight {
			out = append(out, rev)
		}
	}
	idx.mu.RUnlock()
	if len(out) == 0 {
		return nil
	}
	slices.SortFunc(out, func(a, b ExternalEd25519Reveal) int {
		return a.Address.Cmp(b.Address)
	})
	return out
}

// EntriesBatchAtOrBefore returns up to maxBatch sorted reveals with
// FirstHeight <= maxHeight starting at startOffset, along with the total count
// of reveals at or before maxHeight.
//
// Caches the immutable sorted snapshot for maxHeight so amortized Step-0
// catch-up across consecutive momentums (even with hundreds of thousands of
// historical PTLC reveals) slices O(maxBatch) entries in < 1 µs without
// re-scanning or re-sorting idx.byAddr (Round-2 M-1).
func (idx *ExternalEd25519RevealIndex) EntriesBatchAtOrBefore(
	maxHeight uint64,
	startOffset uint64,
	maxBatch int,
) (batch []ExternalEd25519Reveal, total uint64) {
	if idx == nil || maxHeight == 0 {
		return nil, 0
	}
	if maxBatch <= 0 {
		maxBatch = 256
	}
	sliceWindow := func(sorted []ExternalEd25519Reveal) ([]ExternalEd25519Reveal, uint64) {
		tot := uint64(len(sorted))
		if startOffset >= tot {
			return nil, tot
		}
		end := startOffset + uint64(maxBatch)
		if end > tot {
			end = tot
		}
		out := make([]ExternalEd25519Reveal, end-startOffset)
		copy(out, sorted[startOffset:end])
		return out, tot
	}

	idx.mu.RLock()
	if idx.cachedAnchorHeight == maxHeight {
		out, tot := sliceWindow(idx.cachedAnchorEntries)
		idx.mu.RUnlock()
		return out, tot
	}
	idx.mu.RUnlock()

	idx.mu.Lock()
	if idx.cachedAnchorHeight == maxHeight {
		out, tot := sliceWindow(idx.cachedAnchorEntries)
		idx.mu.Unlock()
		return out, tot
	}
	var sorted []ExternalEd25519Reveal
	if len(idx.byAddr) > 0 {
		sorted = make([]ExternalEd25519Reveal, 0, len(idx.byAddr))
		for _, rev := range idx.byAddr {
			if rev.FirstHeight <= maxHeight {
				sorted = append(sorted, rev)
			}
		}
		slices.SortFunc(sorted, func(a, b ExternalEd25519Reveal) int {
			return a.Address.Cmp(b.Address)
		})
	}
	if idx.height >= maxHeight {
		idx.cachedAnchorHeight = maxHeight
		idx.cachedAnchorEntries = sorted
	}
	out, tot := sliceWindow(sorted)
	idx.mu.Unlock()
	return out, tot
}

// ClearAnchorCache releases any cached sorted anchor snapshot for anchorHeight
// once amortized Step-0 seeding completes so the snapshot does not remain in RAM.
func (idx *ExternalEd25519RevealIndex) ClearAnchorCache(anchorHeight uint64) {
	if idx == nil || anchorHeight == 0 {
		return
	}
	idx.mu.Lock()
	if idx.cachedAnchorHeight == anchorHeight {
		idx.cachedAnchorHeight = 0
		idx.cachedAnchorEntries = nil
	}
	idx.mu.Unlock()
}

func parseCanonicalEd25519Reveal(rawPK []byte, height uint64) (ExternalEd25519Reveal, bool) {
	if len(rawPK) != crypto.Ed25519PubKeySize || height <= 1 {
		return ExternalEd25519Reveal{}, false
	}
	if err := crypto.ValidateEd25519PublicKey(rawPK); err != nil {
		return ExternalEd25519Reveal{}, false
	}
	var pk32 [crypto.Ed25519PubKeySize]byte
	copy(pk32[:], rawPK)
	addr := types.PubKeyToAddress(pk32[:])
	return ExternalEd25519Reveal{
		Address:     addr,
		PubKey:      pk32,
		FirstHeight: height,
	}, true
}

// ExtractMomentumProducerEd25519PK extracts a 32-byte raw Ed25519 public key from
// either a 32-byte Phase-0/v1..v3 Momentum.PublicKey or a 33-byte [0x00]||pk32
// wire-tagged Momentum v3 PublicKey.
func ExtractMomentumProducerEd25519PK(pubKey []byte) ([]byte, bool) {
	return extractMomentumProducerEd25519PK(pubKey)
}

func extractMomentumProducerEd25519PK(pubKey []byte) ([]byte, bool) {
	switch len(pubKey) {
	case crypto.Ed25519PubKeySize:
		return pubKey, true
	case crypto.WireEd25519PubSize:
		if pubKey[0] == crypto.AlgEd25519 {
			return pubKey[1:], true
		}
	}
	return nil, false
}

// IsSucceededContractReceiveData matches VM-emitted succeeded ContractReceive
// status bytes (be_u64(1); rolled-back receives carry be_u64(2), spec/05 §4).
func IsSucceededContractReceiveData(data []byte) bool {
	return isSucceededContractReceiveData(data)
}

// isSucceededContractReceiveData matches VM-emitted succeeded ContractReceive
// status bytes (be_u64(1); rolled-back receives carry be_u64(2), spec/05 §4).
func isSucceededContractReceiveData(data []byte) bool {
	return len(data) == 8 && binary.BigEndian.Uint64(data) == 1
}

// ExtractPtlcCallDataEd25519PKs extracts any 32-byte PointTypeEd25519 pointLock /
// reclaimPointLock slices from Ptlc.Create or Ptlc.CreateWithReclaimLock calldata.
func ExtractPtlcCallDataEd25519PKs(data []byte) [][]byte {
	return extractPtlcCallDataEd25519PKs(data)
}

func extractPtlcCallDataEd25519PKs(data []byte) [][]byte {
	if len(data) < 4 {
		return nil
	}
	var sel [4]byte
	copy(sel[:], data[:4])
	switch sel {
	case ptlcSelCreate:
		vals, err := ptlcExtractABI().Methods["Create"].Inputs.UnpackValues(data[4:])
		if err != nil || len(vals) != 4 {
			return nil
		}
		pt, ok0 := vals[1].(uint8)
		pl, ok1 := vals[2].([]byte)
		if ok0 && ok1 && pt == ptlcPointTypeEd25519 && len(pl) == crypto.Ed25519PubKeySize {
			return [][]byte{pl}
		}
	case ptlcSelCreateWithReclaimLock:
		vals, err := ptlcExtractABI().Methods["CreateWithReclaimLock"].Inputs.UnpackValues(data[4:])
		if err != nil || len(vals) != 6 {
			return nil
		}
		var out [][]byte
		pt, ok0 := vals[1].(uint8)
		pl, ok1 := vals[2].([]byte)
		if ok0 && ok1 && pt == ptlcPointTypeEd25519 && len(pl) == crypto.Ed25519PubKeySize {
			out = append(out, pl)
		}
		rpt, rok0 := vals[4].(uint8)
		rpl, rok1 := vals[5].([]byte)
		if rok0 && rok1 && rpt == ptlcPointTypeEd25519 && len(rpl) == crypto.Ed25519PubKeySize {
			out = append(out, rpl)
		}
		return out
	}
	return nil
}

func readPtlcFrontierHeight(r storage.KVReader) (uint64, error) {
	if r == nil {
		return 0, nil
	}
	var key [1 + types.AddressSize + 1]byte
	key[0] = PrefixMomentumAccountStore
	copy(key[1:1+types.AddressSize], types.PtlcContract[:])
	key[1+types.AddressSize] = KeyFrontierIdentifier

	if view, ok := r.(*storage.FrontierView); ok && view != nil {
		var h uint64
		found, err := view.ViewValue(key[:], func(raw []byte) error {
			hh, decErr := nom.DecodeHashHeightProto(raw)
			if decErr != nil {
				return decErr
			}
			h = hh.Height
			return nil
		})
		if err != nil || !found {
			return 0, err
		}
		return h, nil
	}

	raw, closer, err := r.Get(key[:])
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		if errors.Is(err, storage.ErrNotFound) {
			return 0, nil
		}
		return 0, err
	}
	hh, decErr := nom.DecodeHashHeightProto(raw)
	closeErr := closer.Close()
	if decErr != nil {
		return 0, decErr
	}
	if closeErr != nil {
		return 0, closeErr
	}
	return hh.Height, nil
}

func (idx *ExternalEd25519RevealIndex) lookupPubKey(pk [crypto.Ed25519PubKeySize]byte) (types.Address, bool) {
	if idx == nil {
		return types.Address{}, false
	}
	idx.mu.RLock()
	addr, ok := idx.byPubKey[pk]
	idx.mu.RUnlock()
	return addr, ok
}

// parseOrReuseEd25519Reveal checks baseLookup and localKnown first to avoid
// expensive Edwards25519 point decompression (~9.6 µs) and SHA3-256 hashing on
// already-validated keys without copying idx.byPubKey (R2-01, R3-01).
func parseOrReuseEd25519Reveal(
	rawPK []byte,
	height uint64,
	baseLookup func([crypto.Ed25519PubKeySize]byte) (types.Address, bool),
	localKnown *map[[crypto.Ed25519PubKeySize]byte]types.Address,
	badPK *map[[crypto.Ed25519PubKeySize]byte]struct{},
) (ExternalEd25519Reveal, bool) {
	if len(rawPK) != crypto.Ed25519PubKeySize || height <= 1 {
		return ExternalEd25519Reveal{}, false
	}
	var pk32 [crypto.Ed25519PubKeySize]byte
	copy(pk32[:], rawPK)
	if baseLookup != nil {
		if addr, ok := baseLookup(pk32); ok {
			return ExternalEd25519Reveal{
				Address:     addr,
				PubKey:      pk32,
				FirstHeight: height,
			}, true
		}
	}
	if localKnown != nil && *localKnown != nil {
		if addr, ok := (*localKnown)[pk32]; ok {
			return ExternalEd25519Reveal{
				Address:     addr,
				PubKey:      pk32,
				FirstHeight: height,
			}, true
		}
	}
	if badPK != nil && *badPK != nil {
		if _, bad := (*badPK)[pk32]; bad {
			return ExternalEd25519Reveal{}, false
		}
	}
	rev, ok := parseCanonicalEd25519Reveal(pk32[:], height)
	if !ok {
		if badPK != nil {
			if *badPK == nil {
				*badPK = make(map[[crypto.Ed25519PubKeySize]byte]struct{})
			}
			(*badPK)[pk32] = struct{}{}
		}
		return ExternalEd25519Reveal{}, false
	}
	if localKnown != nil {
		if *localKnown == nil {
			*localKnown = make(map[[crypto.Ed25519PubKeySize]byte]types.Address)
		}
		(*localKnown)[pk32] = rev.Address
	}
	return rev, true
}

// scanPtlcRevealsFromReader is the single canonical extractor shared by live
// single-momentum commits, live coalesced-batch commits, and startup/historical
// RebuildFromReader so live state and rebuilt state can never diverge (H-1).
func scanPtlcRevealsFromReader(
	r storage.KVReader,
	fromPtlcH, toPtlcH uint64,
	maxMomHeight uint64,
	baseLookup func([crypto.Ed25519PubKeySize]byte) (types.Address, bool),
	localKnown *map[[crypto.Ed25519PubKeySize]byte]types.Address,
) (reveals []ExternalEd25519Reveal, milestones []ptlcScanMilestone, scannedThrough uint64, err error) {
	if r == nil || fromPtlcH == 0 || toPtlcH < fromPtlcH {
		return nil, nil, 0, nil
	}
	ms := NewMomentumStoreReader(r, nil, nil, nil)
	ptlcAS := ms.GetAccountStore(types.PtlcContract)
	var badPK map[[crypto.Ed25519PubKeySize]byte]struct{}

	for ph := fromPtlcH; ph <= toPtlcH; ph++ {
		recvBlk, bErr := ptlcAS.ByHeight(ph)
		if bErr != nil {
			return nil, nil, 0, bErr
		}
		if recvBlk == nil {
			continue
		}
		confH, confOK, cErr := ms.GetBlockConfirmationHeight(recvBlk.Hash)
		if cErr != nil {
			return nil, nil, 0, cErr
		}
		if !confOK || confH == 0 {
			continue
		}
		if confH > maxMomHeight {
			// PtlcContract heights are strictly monotonic in confirmation height.
			break
		}
		scannedThrough = ph
		if len(milestones) > 0 && milestones[len(milestones)-1].momHeight == confH {
			milestones[len(milestones)-1].ptlcHeight = ph
		} else {
			milestones = append(milestones, ptlcScanMilestone{
				momHeight:  confH,
				ptlcHeight: ph,
			})
		}

		if recvBlk.BlockType != nom.BlockTypeContractReceive || !isSucceededContractReceiveData(recvBlk.Data) {
			continue
		}
		senderHdr, hErr := ms.GetAccountHeaderByHash(recvBlk.FromBlockHash)
		if hErr != nil {
			return nil, nil, 0, hErr
		}
		if senderHdr == nil {
			continue
		}
		sendBlk, sErr := ms.GetAccountStore(senderHdr.Address).ByHeight(senderHdr.Height)
		if sErr != nil {
			return nil, nil, 0, sErr
		}
		if sendBlk == nil || sendBlk.ToAddress != types.PtlcContract {
			continue
		}
		for _, rawPK := range extractPtlcCallDataEd25519PKs(sendBlk.Data) {
			if rev, valid := parseOrReuseEd25519Reveal(rawPK, confH, baseLookup, localKnown, &badPK); valid {
				reveals = append(reveals, rev)
			}
		}
	}
	return reveals, milestones, scannedThrough, nil
}

func (idx *ExternalEd25519RevealIndex) recordRevealLocked(rev ExternalEd25519Reveal) {
	if idx.cachedAnchorHeight > 0 && rev.FirstHeight <= idx.cachedAnchorHeight {
		idx.cachedAnchorHeight = 0
		idx.cachedAnchorEntries = nil
	}
	if existing, exists := idx.byAddr[rev.Address]; exists {
		if rev.FirstHeight < existing.FirstHeight {
			// Remove from old FirstHeight bucket and re-index under earlier FirstHeight.
			oldList := idx.byHeight[existing.FirstHeight]
			for i, a := range oldList {
				if a == rev.Address {
					oldList[i] = oldList[len(oldList)-1]
					oldList = oldList[:len(oldList)-1]
					break
				}
			}
			if len(oldList) == 0 {
				delete(idx.byHeight, existing.FirstHeight)
			} else {
				idx.byHeight[existing.FirstHeight] = oldList
			}
			existing.FirstHeight = rev.FirstHeight
			idx.byAddr[rev.Address] = existing
			idx.byHeight[rev.FirstHeight] = append(idx.byHeight[rev.FirstHeight], rev.Address)
		}
		return
	}
	idx.byAddr[rev.Address] = rev
	idx.byPubKey[rev.PubKey] = rev.Address
	idx.byHeight[rev.FirstHeight] = append(idx.byHeight[rev.FirstHeight], rev.Address)
}

func (idx *ExternalEd25519RevealIndex) appendMilestoneLocked(m ptlcScanMilestone) {
	if m.ptlcHeight <= idx.ptlcScanned {
		return
	}
	if n := len(idx.milestones); n > 0 && idx.milestones[n-1].momHeight == m.momHeight {
		idx.milestones[n-1].ptlcHeight = m.ptlcHeight
	} else {
		idx.milestones = append(idx.milestones, m)
	}
	idx.ptlcScanned = m.ptlcHeight
}

// ApplyMomentum records any newly revealed 32-byte Ed25519 Momentum producer key
// at height when no post-commit KVReader is supplied (standalone unit helper).
// MomentumPool commit paths MUST call ApplyMomentumView / ApplyCoalescedView.
func (idx *ExternalEd25519RevealIndex) ApplyMomentum(height uint64, momentumPubKey []byte, _ *storage.Patch) error {
	return idx.ApplyMomentumView(height, types.ZeroHash, momentumPubKey, nil)
}

// ApplyMomentumView records any newly revealed 32-byte Ed25519 Momentum producer
// key and any newly confirmed succeeded PtlcContract PointTypeEd25519 reveals
// at (height, hash) in O(1) amortized time with 0 map clones or sorting.
func (idx *ExternalEd25519RevealIndex) ApplyMomentumView(
	height uint64,
	hash types.Hash,
	momentumPubKey []byte,
	r storage.KVReader,
) error {
	if idx == nil {
		return nil
	}
	if height == 0 {
		return fmt.Errorf("%w: height must be > 0", ErrInvalidHeight)
	}

	var prodRawPK [crypto.Ed25519PubKeySize]byte
	var hasProdRawPK bool
	if height > 1 {
		if rawPK, ok := extractMomentumProducerEd25519PK(momentumPubKey); ok {
			copy(prodRawPK[:], rawPK)
			hasProdRawPK = true
		}
	}

	idx.mu.RLock()
	curIdxH := idx.height
	prevPtlcH := idx.ptlcScanned
	var prodKnownAddr types.Address
	var prodAlreadyKnown bool
	if hasProdRawPK {
		prodKnownAddr, prodAlreadyKnown = idx.byPubKey[prodRawPK]
	}
	idx.mu.RUnlock()

	if height < curIdxH {
		return fmt.Errorf("%w: reveal index height %d < current %d", ErrInvalidHeight, height, curIdxH)
	}

	var prodCand ExternalEd25519Reveal
	var hasProdCand bool
	if hasProdRawPK {
		if prodAlreadyKnown {
			prodCand = ExternalEd25519Reveal{
				Address:     prodKnownAddr,
				PubKey:      prodRawPK,
				FirstHeight: height,
			}
			hasProdCand = true
		} else {
			prodCand, hasProdCand = parseCanonicalEd25519Reveal(prodRawPK[:], height)
		}
	}

	var ptlcReveals []ExternalEd25519Reveal
	var ptlcMilestones []ptlcScanMilestone
	if r != nil && height > 1 {
		curPtlcH, pErr := readPtlcFrontierHeight(r)
		if pErr != nil {
			return pErr
		}
		if curPtlcH > prevPtlcH {
			var localKnown map[[crypto.Ed25519PubKeySize]byte]types.Address
			if hasProdCand && !prodAlreadyKnown {
				localKnown = map[[crypto.Ed25519PubKeySize]byte]types.Address{
					prodCand.PubKey: prodCand.Address,
				}
			}
			var sErr error
			ptlcReveals, ptlcMilestones, _, sErr = scanPtlcRevealsFromReader(r, prevPtlcH+1, curPtlcH, height, idx.lookupPubKey, &localKnown)
			if sErr != nil {
				return sErr
			}
		}
	}

	idx.mu.Lock()
	defer idx.mu.Unlock()

	if height < idx.height {
		return fmt.Errorf("%w: reveal index height %d < current %d", ErrInvalidHeight, height, idx.height)
	}
	if hasProdCand {
		idx.recordRevealLocked(prodCand)
	}
	for _, rev := range ptlcReveals {
		idx.recordRevealLocked(rev)
	}
	for _, ms := range ptlcMilestones {
		idx.appendMilestoneLocked(ms)
	}
	idx.height = height
	idx.tipHash = hash
	return nil
}

// ApplyCoalescedView records all external Ed25519 reveals across a committed
// coalesced momentum batch against the post-commit snapshot r in O(batch + new_ptlcs).
func (idx *ExternalEd25519RevealIndex) ApplyCoalescedView(items []CoalescedMomentumItem, r storage.KVReader) error {
	if idx == nil || len(items) == 0 {
		return nil
	}
	firstH := items[0].Detailed.Momentum.Height
	lastM := items[len(items)-1].Detailed.Momentum
	lastH := lastM.Height
	if firstH == 0 || lastH < firstH {
		return ErrInvalidHeight
	}

	idx.mu.RLock()
	curIdxH := idx.height
	prevPtlcH := idx.ptlcScanned
	idx.mu.RUnlock()

	if firstH < curIdxH {
		return fmt.Errorf("%w: coalesced reveal batch starts at %d < current %d", ErrInvalidHeight, firstH, curIdxH)
	}

	var prodReveals []ExternalEd25519Reveal
	var localKnown map[[crypto.Ed25519PubKeySize]byte]types.Address
	var badPK map[[crypto.Ed25519PubKeySize]byte]struct{}
	for _, item := range items {
		m := item.Detailed.Momentum
		if m.Height > 1 {
			if rawPK, ok := extractMomentumProducerEd25519PK(m.PublicKey); ok {
				if rev, valid := parseOrReuseEd25519Reveal(rawPK, m.Height, idx.lookupPubKey, &localKnown, &badPK); valid {
					prodReveals = append(prodReveals, rev)
				}
			}
		}
	}

	var ptlcReveals []ExternalEd25519Reveal
	var ptlcMilestones []ptlcScanMilestone
	if r != nil && lastH > 1 {
		curPtlcH, pErr := readPtlcFrontierHeight(r)
		if pErr != nil {
			return pErr
		}
		if curPtlcH > prevPtlcH {
			var sErr error
			ptlcReveals, ptlcMilestones, _, sErr = scanPtlcRevealsFromReader(r, prevPtlcH+1, curPtlcH, lastH, idx.lookupPubKey, &localKnown)
			if sErr != nil {
				return sErr
			}
		}
	}

	idx.mu.Lock()
	defer idx.mu.Unlock()

	if firstH < idx.height {
		return fmt.Errorf("%w: coalesced reveal batch starts at %d < current %d", ErrInvalidHeight, firstH, idx.height)
	}
	for _, rev := range prodReveals {
		idx.recordRevealLocked(rev)
	}
	for _, rev := range ptlcReveals {
		idx.recordRevealLocked(rev)
	}
	for _, ms := range ptlcMilestones {
		idx.appendMilestoneLocked(ms)
	}
	idx.height = lastH
	idx.tipHash = lastM.Hash
	return nil
}

// RollbackTo unwinds all external Ed25519 reveals whose FirstHeight > targetHeight.
func (idx *ExternalEd25519RevealIndex) RollbackTo(targetHeight uint64) {
	idx.RollbackToHash(targetHeight, types.ZeroHash)
}

// RollbackToHash unwinds all external Ed25519 reveals whose FirstHeight > targetHeight
// and updates the tracked tip identifier to (targetHeight, targetHash).
func (idx *ExternalEd25519RevealIndex) RollbackToHash(targetHeight uint64, targetHash types.Hash) {
	if idx == nil {
		return
	}
	idx.mu.Lock()
	defer idx.mu.Unlock()

	if targetHeight > idx.height {
		return
	}
	if targetHeight == idx.height {
		if targetHash != types.ZeroHash && targetHash != idx.tipHash {
			if idx.cachedAnchorHeight >= targetHeight {
				idx.cachedAnchorHeight = 0
				idx.cachedAnchorEntries = nil
			}
			idx.tipHash = targetHash
		}
		return
	}
	if idx.cachedAnchorHeight > targetHeight {
		idx.cachedAnchorHeight = 0
		idx.cachedAnchorEntries = nil
	}

	if idx.height-targetHeight <= uint64(len(idx.byHeight)) {
		for h := idx.height; h > targetHeight; h-- {
			if addrs, ok := idx.byHeight[h]; ok {
				for _, addr := range addrs {
					if rev, exists := idx.byAddr[addr]; exists {
						delete(idx.byPubKey, rev.PubKey)
						delete(idx.byAddr, addr)
					}
				}
				delete(idx.byHeight, h)
			}
		}
	} else {
		for h, addrs := range idx.byHeight {
			if h > targetHeight {
				for _, addr := range addrs {
					if rev, exists := idx.byAddr[addr]; exists {
						delete(idx.byPubKey, rev.PubKey)
						delete(idx.byAddr, addr)
					}
				}
				delete(idx.byHeight, h)
			}
		}
	}

	keepMS := len(idx.milestones)
	for keepMS > 0 && idx.milestones[keepMS-1].momHeight > targetHeight {
		keepMS--
	}
	clear(idx.milestones[keepMS:])
	idx.milestones = idx.milestones[:keepMS]
	if keepMS > 0 {
		idx.ptlcScanned = idx.milestones[keepMS-1].ptlcHeight
	} else {
		idx.ptlcScanned = 0
	}

	idx.height = targetHeight
	if targetHeight == 0 {
		idx.tipHash = types.ZeroHash
	} else {
		idx.tipHash = targetHash
	}
}

// Reset clears idx back to height 0.
func (idx *ExternalEd25519RevealIndex) Reset() {
	if idx == nil {
		return
	}
	idx.mu.Lock()
	clear(idx.byAddr)
	clear(idx.byPubKey)
	clear(idx.byHeight)
	clear(idx.milestones)
	idx.milestones = idx.milestones[:0]
	idx.ptlcScanned = 0
	idx.height = 0
	idx.tipHash = types.ZeroHash
	idx.cachedAnchorHeight = 0
	idx.cachedAnchorEntries = nil
	idx.mu.Unlock()
}

// RebuildFromStore reconstructs the exact ExternalEd25519RevealIndex (including
// historical rotated Pillar producer keys and already-unlocked PTLC Ed25519 locks,
// with exact minimum FirstHeight and tipHash) from a committed FrontierView so
// mid-sync node restarts produce 100% bit-identical H_spork10 AuthRegistry[0x03] flushes.
func (idx *ExternalEd25519RevealIndex) RebuildFromStore(view *storage.FrontierView) error {
	if view == nil {
		return storage.ErrClosed
	}
	if err := idx.RebuildFromReader(view, view.Height); err != nil {
		return err
	}
	if idx != nil {
		idx.mu.Lock()
		if idx.height == view.Height {
			idx.tipHash = view.Hash
		}
		idx.mu.Unlock()
	}
	return nil
}

// RebuildFromReader reconstructs idx from r up to height using the exact same
// canonical Momentum-header and succeeded-PtlcContract-receive extraction rules
// as ApplyMomentumView / ApplyCoalescedView.
func (idx *ExternalEd25519RevealIndex) RebuildFromReader(r storage.KVReader, height uint64) error {
	if idx == nil {
		return nil
	}
	if r == nil {
		return storage.ErrClosed
	}
	if height == 0 {
		idx.Reset()
		return nil
	}

	var tipHash types.Hash
	if height == 1 {
		ms := NewMomentumStoreReader(r, nil, nil, nil)
		if m1, err := ms.HeaderByHeight(1); err != nil {
			return err
		} else if m1 != nil {
			tipHash = m1.Hash
		}
		idx.mu.Lock()
		clear(idx.byAddr)
		clear(idx.byPubKey)
		clear(idx.byHeight)
		clear(idx.milestones)
		idx.milestones = idx.milestones[:0]
		idx.ptlcScanned = 0
		idx.height = 1
		idx.tipHash = tipHash
		idx.cachedAnchorHeight = 0
		idx.cachedAnchorEntries = nil
		idx.mu.Unlock()
		return nil
	}

	rebuilt := NewExternalEd25519RevealIndex()
	var badPK map[[crypto.Ed25519PubKeySize]byte]struct{}

	// 1. Scan canonical [0x02] || be_u64(h) Momentum headers (2..height) for 0x00 producer keys.
	var momLower, momUpper [9]byte
	momLower[0] = PrefixEntryByHeight
	binary.BigEndian.PutUint64(momLower[1:9], 2)
	momUpper[0] = PrefixEntryByHeight
	if height == ^uint64(0) {
		momUpper[0] = PrefixEntryByHeight + 1
	} else {
		binary.BigEndian.PutUint64(momUpper[1:9], height+1)
	}
	it, err := r.NewIter(momLower[:], momUpper[:])
	if err != nil {
		return err
	}
	for ok := it.First(); ok; ok = it.Next() {
		k := it.Key()
		if len(k) != 9 || k[0] != PrefixEntryByHeight {
			continue
		}
		mh := binary.BigEndian.Uint64(k[1:9])
		if mh <= 1 || mh > height {
			continue
		}
		m, decErr := nom.DeserializeMomentumProto(it.Value())
		if decErr != nil {
			_ = it.Close()
			return decErr
		}
		if mh == height {
			tipHash = m.Hash
		}
		if rawPK, ok := extractMomentumProducerEd25519PK(m.PublicKey); ok {
			var pk32 [crypto.Ed25519PubKeySize]byte
			copy(pk32[:], rawPK)
			// Momentums are scanned in strictly ascending height order (2..height),
			// so an already-recorded producer key cannot yield a smaller FirstHeight.
			if _, already := rebuilt.byPubKey[pk32]; already {
				continue
			}
			if rev, valid := parseOrReuseEd25519Reveal(pk32[:], mh, nil, &rebuilt.byPubKey, &badPK); valid {
				rebuilt.recordRevealLocked(rev)
			}
		}
	}
	iterErr := it.Error()
	closeErr := it.Close()
	if iterErr != nil {
		return iterErr
	}
	if closeErr != nil {
		return closeErr
	}

	// 2. Scan PtlcContract's committed ContractReceive chain through height using
	// the exact same scanPtlcRevealsFromReader helper as incremental commits.
	// Passing rebuilt.byPubKey avoids re-decompressing curve points while still
	// allowing an earlier PTLC FirstHeight to supersede a later Momentum FirstHeight.
	curPtlcH, pErr := readPtlcFrontierHeight(r)
	if pErr != nil {
		return pErr
	}
	if curPtlcH > 0 {
		ptlcReveals, ptlcMilestones, scannedThrough, sErr := scanPtlcRevealsFromReader(r, 1, curPtlcH, height, nil, &rebuilt.byPubKey)
		if sErr != nil {
			return sErr
		}
		for _, rev := range ptlcReveals {
			rebuilt.recordRevealLocked(rev)
		}
		for _, ms := range ptlcMilestones {
			rebuilt.appendMilestoneLocked(ms)
		}
		rebuilt.ptlcScanned = scannedThrough
	}

	idx.mu.Lock()
	idx.height = height
	idx.tipHash = tipHash
	idx.ptlcScanned = rebuilt.ptlcScanned
	idx.byAddr = rebuilt.byAddr
	idx.byPubKey = rebuilt.byPubKey
	idx.byHeight = rebuilt.byHeight
	idx.milestones = rebuilt.milestones
	idx.cachedAnchorHeight = 0
	idx.cachedAnchorEntries = nil
	idx.mu.Unlock()
	return nil
}
