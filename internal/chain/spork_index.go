package chain

import (
	"bytes"
	"errors"
	"fmt"
	"slices"
	"sync"
	"sync/atomic"

	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
	"github.com/0x3639/go-zenon-v1/internal/codec/abi"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// Spork index sentinel errors.
var (
	ErrInvalidSporkRecord     = errors.New("chain: invalid spork record encoding")
	ErrInvalidHeight          = errors.New("chain: invalid momentum height")
	ErrSporkRollbackBelowBase = errors.New("chain: cannot roll back spork index below rebuild base height")
)

const (
	// nomKeyLenSpork is [0x03] || SporkContract[20] || [0x04] || [0x01] || sporkId[32] (55 bytes).
	nomKeyLenSpork = 1 + types.AddressSize + 1 + 1 + types.HashSize

	// sporkInfoStoragePrefix is the 1-byte key prefix for SporkInfo inside SporkContract storage.
	sporkInfoStoragePrefix byte = 0x01

	// maxSporkRecentHashes bounds the trailing (height, hash) window retained for
	// exact frontier hash restoration across RollbackTo (exceeds FinalityRollbackWindow=360).
	maxSporkRecentHashes = 512
)

// sporkInfoABIArgs returns the immutable ABI argument schema for SporkContract's
// sporkInfo(hash id, string name, string description, bool activated, uint64 enforcementHeight)
// storage variable (spec/06 §7).
var sporkInfoABIArgs = sync.OnceValue(func() abi.Arguments {
	hashTy, err := abi.NewType("hash")
	if err != nil {
		panic(err)
	}
	strTy, err := abi.NewType("string")
	if err != nil {
		panic(err)
	}
	boolTy, err := abi.NewType("bool")
	if err != nil {
		panic(err)
	}
	u64Ty, err := abi.NewType("uint64")
	if err != nil {
		panic(err)
	}
	return abi.Arguments{
		{Name: "id", Type: hashTy},
		{Name: "name", Type: strTy},
		{Name: "description", Type: strTy},
		{Name: "activated", Type: boolTy},
		{Name: "enforcementHeight", Type: u64Ty},
	}
})

// ImplementedSporks returns a fresh slice containing all 8 canonical Zenon
// implemented spork IDs from spec/05 §1.1.
func ImplementedSporks() []types.SporkId {
	return types.ImplementedSporksList()
}

// ImplementedSporksMap returns a fresh map containing all 8 canonical Zenon
// implemented spork IDs from spec/05 §1.1.
func ImplementedSporksMap() map[types.Hash]bool {
	list := types.ImplementedSporksList()
	m := make(map[types.Hash]bool, len(list))
	for _, id := range list {
		m[id] = true
	}
	return m
}

// ImplementedSporksMapFromParams builds a fresh map of implemented spork IDs
// from an immutable *common.ProtocolParams (defaulting to AlphanetParams when nil).
func ImplementedSporksMapFromParams(params *common.ProtocolParams) map[types.Hash]bool {
	if params == nil {
		return ImplementedSporksMap()
	}
	defs := params.ImplementedSporks()
	m := make(map[types.Hash]bool, len(defs))
	for i := range defs {
		m[types.Hash(defs[i].ID)] = true
	}
	return m
}

// SporkRecord represents an on-chain SporkContract sporkInfo entry (spec/06 §7).
type SporkRecord struct {
	ID                types.Hash
	Name              string
	Description       string
	Activated         bool
	EnforcementHeight uint64
}

// EncodeABI encodes rec using the canonical Zenon ABI layout for
// sporkInfo(hash,string,string,bool,uint64).
func (rec SporkRecord) EncodeABI() ([]byte, error) {
	return sporkInfoABIArgs().Pack(
		rec.ID,
		rec.Name,
		rec.Description,
		rec.Activated,
		rec.EnforcementHeight,
	)
}

// DecodeSporkRecord decodes canonical ABI-packed sporkInfo variable bytes into a SporkRecord.
func DecodeSporkRecord(data []byte) (SporkRecord, error) {
	if len(data) == 0 {
		return SporkRecord{}, fmt.Errorf("%w: empty payload", ErrInvalidSporkRecord)
	}
	vals, err := sporkInfoABIArgs().UnpackValues(data)
	if err != nil {
		return SporkRecord{}, fmt.Errorf("%w: %v", ErrInvalidSporkRecord, err)
	}
	if len(vals) != 5 {
		return SporkRecord{}, fmt.Errorf("%w: got %d fields, want 5", ErrInvalidSporkRecord, len(vals))
	}
	id, ok0 := vals[0].(types.Hash)
	name, ok1 := vals[1].(string)
	desc, ok2 := vals[2].(string)
	activated, ok3 := vals[3].(bool)
	enfHeight, ok4 := vals[4].(uint64)
	if !ok0 || !ok1 || !ok2 || !ok3 || !ok4 {
		return SporkRecord{}, fmt.Errorf("%w: unexpected decoded field types", ErrInvalidSporkRecord)
	}
	return SporkRecord{
		ID:                id,
		Name:              name,
		Description:       desc,
		Activated:         activated,
		EnforcementHeight: enfHeight,
	}, nil
}

// sporkEntryFast stores the hot-path activation fields for a single known spork
// so sporkSnapshot.maskAt and isActiveAt avoid map lookups on hot paths.
type sporkEntryFast struct {
	activated bool
	enfHeight uint64
}

func (f sporkEntryFast) activeAt(height uint64) bool {
	return f.activated && f.enfHeight <= height
}

// sporkSnapshot is an immutable point-in-time snapshot published via atomic.Pointer
// so concurrent readers perform lock-free O(1) spork lookups with exact frontier
// (Height, Hash) MVCC verification.
type sporkSnapshot struct {
	height    uint64
	hash      types.Hash
	records   []SporkRecord // sorted ascending by ID
	byID      map[types.Hash]SporkRecord
	accel     sporkEntryFast
	bridgeLiq sporkEntryFast
	htlc      sporkEntryFast
	dynPlasma sporkEntryFast
	ptlc      sporkEntryFast
}

func newSporkSnapshot(height uint64, hash types.Hash, byID map[types.Hash]SporkRecord) *sporkSnapshot {
	clonedMap := make(map[types.Hash]SporkRecord, len(byID))
	recs := make([]SporkRecord, 0, len(byID))
	var accel, bridgeLiq, htlc, dynPlasma, ptlc sporkEntryFast
	for id, rec := range byID {
		clonedMap[id] = rec
		recs = append(recs, rec)
		fe := sporkEntryFast{activated: rec.Activated, enfHeight: rec.EnforcementHeight}
		switch id {
		case types.AcceleratorSpork:
			accel = fe
		case types.BridgeAndLiquiditySpork:
			bridgeLiq = fe
		case types.HtlcSpork:
			htlc = fe
		case types.DynamicPlasmaSpork:
			dynPlasma = fe
		case types.PtlcSpork:
			ptlc = fe
		}
	}
	slices.SortFunc(recs, func(a, b SporkRecord) int {
		return a.ID.Cmp(b.ID)
	})
	return &sporkSnapshot{
		height:    height,
		hash:      hash,
		records:   recs,
		byID:      clonedMap,
		accel:     accel,
		bridgeLiq: bridgeLiq,
		htlc:      htlc,
		dynPlasma: dynPlasma,
		ptlc:      ptlc,
	}
}

func (s *sporkSnapshot) withFrontier(height uint64, hash types.Hash) *sporkSnapshot {
	cp := *s
	cp.height = height
	cp.hash = hash
	return &cp
}

func (s *sporkSnapshot) matchesFrontier(frontier types.HashHeight) bool {
	return frontier.Height > 1 &&
		s.height == frontier.Height &&
		s.hash != types.ZeroHash &&
		s.hash == frontier.Hash
}

func (s *sporkSnapshot) isActiveAt(height uint64, id types.Hash) bool {
	if height <= 1 {
		return false
	}
	switch id {
	case types.AcceleratorSpork:
		return s.accel.activeAt(height)
	case types.BridgeAndLiquiditySpork:
		return s.bridgeLiq.activeAt(height)
	case types.HtlcSpork:
		return s.htlc.activeAt(height)
	case types.DynamicPlasmaSpork:
		return s.dynPlasma.activeAt(height)
	case types.PtlcSpork:
		return s.ptlc.activeAt(height)
	}
	rec, ok := s.byID[id]
	return ok && rec.Activated && rec.EnforcementHeight <= height
}

func (s *sporkSnapshot) maskAt(height uint64) uint8 {
	if height <= 1 {
		return 0
	}
	return common.SporkVariantKey(
		s.accel.activeAt(height),
		s.bridgeLiq.activeAt(height),
		s.htlc.activeAt(height),
		s.dynPlasma.activeAt(height),
		s.ptlc.activeAt(height),
	)
}

func (s *sporkSnapshot) enforcedAt(height uint64) []SporkRecord {
	if height <= 1 {
		return nil
	}
	var out []SporkRecord
	for _, rec := range s.records {
		if rec.Activated && rec.EnforcementHeight <= height {
			out = append(out, rec)
		}
	}
	return out
}

type sporkUndoEntry struct {
	id      types.Hash
	hadPrev bool
	prev    SporkRecord
}

type sporkUndoBlock struct {
	height  uint64
	changes []sporkUndoEntry
}

type sporkHeightHash struct {
	height uint64
	hash   types.Hash
}

// SporkIndex maintains an in-memory copy-on-write snapshot of all on-chain
// SporkContract entries, supporting lock-free O(1) height-indexed queries and
// exact rollback across chain reorganizations (spec/02 §4.3, spec/05 §1.1-1.2).
//
// Lock rank: L6 (leaf). Readers are completely lock-free via atomic.Pointer.
type SporkIndex struct {
	implemented map[types.Hash]bool // immutable after construction
	snap        atomic.Pointer[sporkSnapshot]

	mu           sync.RWMutex
	baseHeight   uint64
	baseHash     types.Hash
	height       uint64
	hash         types.Hash
	current      map[types.Hash]SporkRecord
	history      []sporkUndoBlock
	recentHashes []sporkHeightHash
}

// Clone returns an independent deep copy of idx (O(number of sporks), zero DB
// scans) suitable for speculative batch validation or Stage-4 sync staging.
func (idx *SporkIndex) Clone() *SporkIndex {
	if idx == nil {
		return NewSporkIndex(nil)
	}
	idx.mu.RLock()
	defer idx.mu.RUnlock()

	implCopy := make(map[types.Hash]bool, len(idx.implemented))
	for id, ok := range idx.implemented {
		if ok {
			implCopy[id] = true
		}
	}
	curCopy := make(map[types.Hash]SporkRecord, len(idx.current))
	for id, rec := range idx.current {
		curCopy[id] = rec
	}
	var histCopy []sporkUndoBlock
	if len(idx.history) > 0 {
		histCopy = make([]sporkUndoBlock, len(idx.history))
		for i, blk := range idx.history {
			ch := make([]sporkUndoEntry, len(blk.changes))
			copy(ch, blk.changes)
			histCopy[i] = sporkUndoBlock{height: blk.height, changes: ch}
		}
	}
	var recentCopy []sporkHeightHash
	if len(idx.recentHashes) > 0 {
		recentCopy = make([]sporkHeightHash, len(idx.recentHashes))
		copy(recentCopy, idx.recentHashes)
	}
	cp := &SporkIndex{
		implemented:  implCopy,
		baseHeight:   idx.baseHeight,
		baseHash:     idx.baseHash,
		height:       idx.height,
		hash:         idx.hash,
		current:      curCopy,
		history:      histCopy,
		recentHashes: recentCopy,
	}
	cp.snap.Store(idx.snap.Load())
	return cp
}

// NewSporkIndex constructs an empty SporkIndex configured with the implemented
// spork registry from params (defaulting to common.AlphanetParams() when nil).
func NewSporkIndex(params *common.ProtocolParams) *SporkIndex {
	return NewSporkIndexWithImplemented(ImplementedSporksMapFromParams(params))
}

// NewSporkIndexWithImplemented constructs an empty SporkIndex with an explicit
// custom set of implemented spork IDs (cloned defensively so caller mutations
// cannot affect the index).
func NewSporkIndexWithImplemented(implemented map[types.Hash]bool) *SporkIndex {
	implCopy := make(map[types.Hash]bool, len(implemented))
	for id, ok := range implemented {
		if ok {
			implCopy[id] = true
		}
	}
	idx := &SporkIndex{
		implemented: implCopy,
		current:     make(map[types.Hash]SporkRecord),
	}
	idx.snap.Store(newSporkSnapshot(0, types.ZeroHash, nil))
	return idx
}

// Height returns the highest momentum height currently reflected by idx.
func (idx *SporkIndex) Height() uint64 {
	return idx.snap.Load().height
}

// Identifier returns the frontier (Hash, Height) currently reflected by idx.
func (idx *SporkIndex) Identifier() types.HashHeight {
	s := idx.snap.Load()
	return types.HashHeight{Hash: s.hash, Height: s.height}
}

// BaseHeight returns the lowest height reachable via RollbackTo without a
// full RebuildFromStore (0 for an index built from genesis; set to view.Height
// by RebuildFromStore / RebuildFromReader).
func (idx *SporkIndex) BaseHeight() uint64 {
	idx.mu.RLock()
	defer idx.mu.RUnlock()
	return idx.baseHeight
}

// IsSporkActiveAtHistoricalHeight verifies that idx's live state matches
// frontier (Height, Hash) and that targetHeight lies within idx's retained undo
// history [baseHeight, frontier.Height], then evaluates whether spork id was
// recorded, activated, and enforced as of targetHeight's own state without
// mutating idx (0 DB reads, 0 allocs). Returns (false, false) if frontier does
// not match or targetHeight < baseHeight so callers can fall back to ChainCache
// or historical MomentumStore reconstruction.
func (idx *SporkIndex) IsSporkActiveAtHistoricalHeight(
	frontier types.HashHeight,
	targetHeight uint64,
	id types.Hash,
) (active bool, matched bool) {
	if idx == nil || frontier.Height == 0 || frontier.Hash == types.ZeroHash {
		return false, false
	}
	idx.mu.RLock()
	defer idx.mu.RUnlock()

	if idx.height != frontier.Height || idx.hash == types.ZeroHash || idx.hash != frontier.Hash {
		return false, false
	}
	if targetHeight > idx.height || targetHeight < idx.baseHeight {
		return false, false
	}
	if targetHeight <= 1 {
		return false, true
	}

	rec, present := idx.current[id]
	for bIdx := len(idx.history) - 1; bIdx >= 0 && idx.history[bIdx].height > targetHeight; bIdx-- {
		changes := idx.history[bIdx].changes
		for cIdx := len(changes) - 1; cIdx >= 0; cIdx-- {
			u := changes[cIdx]
			if u.id != id {
				continue
			}
			if u.hadPrev {
				rec = u.prev
				present = true
			} else {
				rec = SporkRecord{}
				present = false
			}
		}
	}
	return present && rec.Activated && rec.EnforcementHeight <= targetHeight, true
}

// GetSpork returns the latest recorded SporkRecord for id, if present.
func (idx *SporkIndex) GetSpork(id types.Hash) (SporkRecord, bool) {
	rec, ok := idx.snap.Load().byID[id]
	return rec, ok
}

// AllSporks returns a fresh slice of all recorded SporkRecords sorted by ID.
func (idx *SporkIndex) AllSporks() []SporkRecord {
	recs := idx.snap.Load().records
	if len(recs) == 0 {
		return nil
	}
	out := make([]SporkRecord, len(recs))
	copy(out, recs)
	return out
}

// IsSporkActiveAt reports whether spork id is active and enforced at momentum height.
// Per spec/05 §1.2, sporks are NEVER active at height <= 1.
func (idx *SporkIndex) IsSporkActiveAt(height uint64, id types.Hash) bool {
	return idx.snap.Load().isActiveAt(height, id)
}

// IsSporkActiveForFrontier atomically verifies that idx's current snapshot
// matches frontier (Height, Hash) and evaluates IsSporkActiveAt on that exact
// snapshot (preventing cross-fork MVCC reads under concurrent reorgs).
func (idx *SporkIndex) IsSporkActiveForFrontier(frontier types.HashHeight, id types.Hash) (active bool, matched bool) {
	s := idx.snap.Load()
	if !s.matchesFrontier(frontier) {
		return false, false
	}
	return s.isActiveAt(frontier.Height, id), true
}

// SporkMaskAt returns the canonical 5-bit embedded contract variant mask at height
// with mandatory downward closure (spec/05 §1.2):
//
//	bit 0 (1):  AcceleratorSpork
//	bit 1 (2):  BridgeAndLiquiditySpork (implies bit 0)
//	bit 2 (4):  HtlcSpork (implies bits 1 and 0)
//	bit 3 (8):  DynamicPlasmaSpork
//	bit 4 (16): PtlcSpork
//
// Always returns 0 when height <= 1.
func (idx *SporkIndex) SporkMaskAt(height uint64) uint8 {
	return idx.snap.Load().maskAt(height)
}

// SporkMaskForFrontier atomically verifies that idx's current snapshot matches
// frontier (Height, Hash) and computes the 5-bit variant mask on that exact snapshot.
func (idx *SporkIndex) SporkMaskForFrontier(frontier types.HashHeight) (mask uint8, matched bool) {
	s := idx.snap.Load()
	if !s.matchesFrontier(frontier) {
		return 0, false
	}
	return s.maskAt(frontier.Height), true
}

// EnforcedSporksAt returns a fresh slice of all sporks active and enforced at height,
// sorted deterministically by ascending ID. Returns nil when height <= 1.
func (idx *SporkIndex) EnforcedSporksAt(height uint64) []SporkRecord {
	return idx.snap.Load().enforcedAt(height)
}

// EnforcedSporksForFrontier atomically verifies that idx's current snapshot
// matches frontier (Height, Hash) and returns enforced sporks from that exact snapshot.
func (idx *SporkIndex) EnforcedSporksForFrontier(frontier types.HashHeight) (enforced []SporkRecord, matched bool) {
	s := idx.snap.Load()
	if !s.matchesFrontier(frontier) {
		return nil, false
	}
	return s.enforcedAt(frontier.Height), true
}

// GotAllActiveSporksImplemented reports whether every spork active and enforced
// at height is present in this node's implemented sporks registry (spec/04 §3.2,
// spec/05 §1.1). If any unknown spork is active at height, returns (false, unknownID).
func (idx *SporkIndex) GotAllActiveSporksImplemented(height uint64) (bool, types.Hash) {
	if height <= 1 {
		return true, types.ZeroHash
	}
	for _, rec := range idx.snap.Load().records {
		if rec.Activated && rec.EnforcementHeight <= height {
			if !idx.implemented[rec.ID] {
				return false, rec.ID
			}
		}
	}
	return true, types.ZeroHash
}

// IsImplemented reports whether id is present in idx's implemented sporks registry.
func (idx *SporkIndex) IsImplemented(id types.Hash) bool {
	return idx.implemented[id]
}

// parseNomSporkKey checks whether key is a 55-byte MomentumStore SporkContract
// sporkInfo key ([0x03] || SporkContract[20] || [0x04] || [0x01] || id[32]).
func parseNomSporkKey(key []byte) (types.Hash, bool) {
	if len(key) != nomKeyLenSpork {
		return types.ZeroHash, false
	}
	if key[0] != PrefixMomentumAccountStore ||
		key[21] != PrefixAccountContractStorage ||
		key[22] != sporkInfoStoragePrefix ||
		!bytes.Equal(key[1:21], types.SporkContract[:]) {
		return types.ZeroHash, false
	}
	var id types.Hash
	copy(id[:], key[23:55])
	return id, true
}

// ApplyPatch extracts any SporkContract sporkInfo mutations from a momentum's
// logical patch at height, records undo deltas for RollbackTo, and publishes
// a fresh immutable snapshot atomically.
func (idx *SporkIndex) ApplyPatch(height uint64, patch *storage.Patch) error {
	if height == 0 {
		return fmt.Errorf("%w: height must be > 0", ErrInvalidHeight)
	}

	idx.mu.Lock()
	defer idx.mu.Unlock()

	if height <= idx.height {
		return fmt.Errorf("%w: patch height %d <= current index height %d", ErrInvalidHeight, height, idx.height)
	}

	// Parse and validate all spork entries (and optional [0x00] frontier identifier)
	// BEFORE mutating idx.current so errors leave the index strictly unchanged.
	type parsedMutation struct {
		id      types.Hash
		deleted bool
		rec     SporkRecord
	}
	var muts []parsedMutation
	var nextHash types.Hash
	if patch != nil && patch.Len() > 0 {
		for _, entry := range patch.Entries() {
			if !entry.Deleted && len(entry.Key) == 1 && entry.Key[0] == KeyFrontierIdentifier {
				hh, err := nom.DecodeHashHeightProto(entry.Value)
				if err != nil {
					return fmt.Errorf("%w: frontier identifier in spork patch: %v", ErrCorruptEncoding, err)
				}
				if hh.Height != height {
					return fmt.Errorf("%w: frontier identifier height %d != patch height %d", ErrInvalidHeight, hh.Height, height)
				}
				nextHash = hh.Hash
				continue
			}
			id, ok := parseNomSporkKey(entry.Key)
			if !ok {
				continue
			}
			if entry.Deleted {
				muts = append(muts, parsedMutation{id: id, deleted: true})
				continue
			}
			rec, err := DecodeSporkRecord(entry.Value)
			if err != nil {
				return err
			}
			if rec.ID != id {
				return fmt.Errorf("%w: key id %s != payload id %s", ErrInvalidSporkRecord, id, rec.ID)
			}
			muts = append(muts, parsedMutation{id: id, rec: rec})
		}
	}

	idx.height = height
	idx.hash = nextHash
	if len(muts) == 0 {
		idx.recordRecentHashLocked(height, nextHash)
		// Fast path: advance snapshot height/hash without rebuilding spork map/slice.
		prevSnap := idx.snap.Load()
		idx.snap.Store(prevSnap.withFrontier(height, nextHash))
		return nil
	}

	undo := make([]sporkUndoEntry, 0, len(muts))
	for _, m := range muts {
		prev, hadPrev := idx.current[m.id]
		undo = append(undo, sporkUndoEntry{
			id:      m.id,
			hadPrev: hadPrev,
			prev:    prev,
		})
		if m.deleted {
			delete(idx.current, m.id)
		} else {
			idx.current[m.id] = m.rec
		}
	}
	idx.history = append(idx.history, sporkUndoBlock{
		height:  height,
		changes: undo,
	})
	idx.recordRecentHashLocked(height, nextHash)
	idx.snap.Store(newSporkSnapshot(height, nextHash, idx.current))
	return nil
}

func (idx *SporkIndex) recordRecentHashLocked(height uint64, hash types.Hash) {
	if hash == types.ZeroHash {
		return
	}
	idx.recentHashes = append(idx.recentHashes, sporkHeightHash{height: height, hash: hash})
	if len(idx.recentHashes) > maxSporkRecentHashes {
		excess := len(idx.recentHashes) - maxSporkRecentHashes
		lastDropped := idx.recentHashes[excess-1]
		if lastDropped.height > idx.baseHeight {
			idx.baseHeight = lastDropped.height
			idx.baseHash = lastDropped.hash
			dropHist := 0
			for dropHist < len(idx.history) && idx.history[dropHist].height <= idx.baseHeight {
				dropHist++
			}
			if dropHist > 0 {
				copy(idx.history, idx.history[dropHist:])
				clear(idx.history[len(idx.history)-dropHist:])
				idx.history = idx.history[:len(idx.history)-dropHist]
			}
		}
		copy(idx.recentHashes, idx.recentHashes[excess:])
		idx.recentHashes = idx.recentHashes[:maxSporkRecentHashes]
	}
}

func (idx *SporkIndex) lookupHashLocked(height uint64) types.Hash {
	if height == idx.baseHeight {
		return idx.baseHash
	}
	for i := len(idx.recentHashes) - 1; i >= 0; i-- {
		if idx.recentHashes[i].height == height {
			return idx.recentHashes[i].hash
		}
		if idx.recentHashes[i].height < height {
			break
		}
	}
	return types.ZeroHash
}

func (idx *SporkIndex) unwindLocked(targetHeight uint64) {
	changed := false
	for len(idx.history) > 0 && idx.history[len(idx.history)-1].height > targetHeight {
		blk := idx.history[len(idx.history)-1]
		idx.history = idx.history[:len(idx.history)-1]
		for i := len(blk.changes) - 1; i >= 0; i-- {
			u := blk.changes[i]
			if u.hadPrev {
				idx.current[u.id] = u.prev
			} else {
				delete(idx.current, u.id)
			}
		}
		changed = true
	}

	for len(idx.recentHashes) > 0 && idx.recentHashes[len(idx.recentHashes)-1].height > targetHeight {
		idx.recentHashes = idx.recentHashes[:len(idx.recentHashes)-1]
	}

	restoredHash := idx.lookupHashLocked(targetHeight)
	idx.height = targetHeight
	idx.hash = restoredHash
	if changed {
		idx.snap.Store(newSporkSnapshot(targetHeight, restoredHash, idx.current))
		return
	}
	prevSnap := idx.snap.Load()
	idx.snap.Store(prevSnap.withFrontier(targetHeight, restoredHash))
}

// RollbackTo rewinds all spork mutations applied above targetHeight and
// atomically publishes the restored snapshot.
//
// If targetHeight < BaseHeight() (meaning undo history was cleared by an
// earlier RebuildFromStore / RebuildFromReader at a higher height), RollbackTo
// fails closed with ErrSporkRollbackBelowBase without mutating index state;
// callers should use RollbackToView or RebuildFromStore in that case.
func (idx *SporkIndex) RollbackTo(targetHeight uint64) error {
	idx.mu.Lock()
	defer idx.mu.Unlock()

	if targetHeight < idx.baseHeight {
		return fmt.Errorf("%w: target=%d < base=%d", ErrSporkRollbackBelowBase, targetHeight, idx.baseHeight)
	}
	if targetHeight >= idx.height {
		return nil
	}
	idx.unwindLocked(targetHeight)
	return nil
}

// RollbackToView synchronizes idx to view's committed frontier (Height, Hash).
// It fast-unwinds via undo history ONLY when view.Height >= BaseHeight() and
// view.Hash matches idx's verified recorded hash at view.Height, automatically
// falling back to RebuildFromStore(view) whenever ancestry is unverified or
// divergent.
func (idx *SporkIndex) RollbackToView(view *storage.FrontierView) error {
	if view == nil {
		return storage.ErrClosed
	}

	idx.mu.Lock()
	if view.Height == idx.height && view.Hash != types.ZeroHash && view.Hash == idx.hash {
		idx.mu.Unlock()
		return nil
	}
	if view.Height >= idx.baseHeight && view.Height < idx.height {
		knownHash := idx.lookupHashLocked(view.Height)
		if knownHash != types.ZeroHash && knownHash == view.Hash {
			idx.unwindLocked(view.Height)
			idx.mu.Unlock()
			return nil
		}
	}
	idx.mu.Unlock()

	return idx.RebuildFromStore(view)
}

// RebuildFromStore scans all SporkContract sporkInfo entries from a committed
// FrontierView snapshot and atomically replaces the index state, anchoring
// BaseHeight to view.Height and frontier hash to view.Hash.
func (idx *SporkIndex) RebuildFromStore(view *storage.FrontierView) error {
	if view == nil {
		return storage.ErrClosed
	}
	return idx.rebuildFromReaderWithHash(view, view.Height, view.Hash)
}

// RebuildFromReader scans all SporkContract sporkInfo entries from r at height
// and atomically replaces the index state, anchoring BaseHeight to height.
func (idx *SporkIndex) RebuildFromReader(r storage.KVReader, height uint64) error {
	if r == nil {
		return storage.ErrClosed
	}
	var frontierHash types.Hash
	raw, closer, err := r.Get([]byte{KeyFrontierIdentifier})
	if err == nil {
		hh, decErr := nom.DecodeHashHeightProto(raw)
		closeErr := closer.Close()
		if closeErr != nil {
			return closeErr
		}
		if decErr == nil && hh.Height == height {
			frontierHash = hh.Hash
		}
	} else {
		if closer != nil {
			_ = closer.Close()
		}
		if !errors.Is(err, storage.ErrNotFound) {
			return err
		}
	}
	return idx.rebuildFromReaderWithHash(r, height, frontierHash)
}

func (idx *SporkIndex) rebuildFromReaderWithHash(r storage.KVReader, height uint64, hash types.Hash) error {
	prefix := nomSporkPrefix()
	it, err := r.NewIter(prefix[:], storage.PrefixUpperBound(prefix[:]))
	if err != nil {
		return err
	}

	rebuilt := make(map[types.Hash]SporkRecord)
	for ok := it.First(); ok; ok = it.Next() {
		id, validKey := parseNomSporkKey(it.Key())
		if !validKey {
			continue
		}
		rec, decErr := DecodeSporkRecord(it.Value())
		if decErr != nil {
			_ = it.Close()
			return decErr
		}
		if rec.ID != id {
			_ = it.Close()
			return fmt.Errorf("%w: key id %s != payload id %s", ErrInvalidSporkRecord, id, rec.ID)
		}
		rebuilt[id] = rec
	}
	iterErr := it.Error()
	closeErr := it.Close()
	if iterErr != nil {
		return iterErr
	}
	if closeErr != nil {
		return closeErr
	}

	idx.mu.Lock()
	defer idx.mu.Unlock()
	idx.baseHeight = height
	idx.baseHash = hash
	idx.height = height
	idx.hash = hash
	idx.current = rebuilt
	idx.history = nil
	idx.recentHashes = nil
	idx.snap.Store(newSporkSnapshot(height, hash, rebuilt))
	return nil
}

// nomSporkPrefix builds the 23-byte MomentumStore prefix
// [0x03] || SporkContract[20] || [0x04] || [0x01].
func nomSporkPrefix() [23]byte {
	var out [23]byte
	out[0] = PrefixMomentumAccountStore
	copy(out[1:21], types.SporkContract[:])
	out[21] = PrefixAccountContractStorage
	out[22] = sporkInfoStoragePrefix
	return out
}

// NomSporkKey returns the canonical 55-byte MomentumStore key for spork id.
func NomSporkKey(id types.Hash) [nomKeyLenSpork]byte {
	return cache.NomSporkKey(id)
}
