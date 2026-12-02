package storage

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
	"slices"
	"sync"
	"sync/atomic"

	"github.com/0x3639/go-zenon-v1/internal/types"
)

// Physical top-level key prefixes in VersionedStore (spec/03 §4.2).
const (
	PrefixFrontier byte = 0x55 // [0x55] || logicalKey
	PrefixPatch    byte = 0x66 // [0x66] || be_u64(height)
	PrefixRollback byte = 0x77 // [0x77] || be_u64(height)
	PrefixMetadata byte = 0x6d // [0x6d] || metaKey

	frontierLiveTag byte = 0x01 // tag prefix when PreserveEmptyValues is enabled
)

// Internal metadata keys live under [PrefixMetadata, 0x00, ...] so they never
// collide with user metadata keys such as "genesis-spork-address".
var metaFrontierKey = []byte{PrefixMetadata, 0x00, 'f'}

func makeHeightKey(prefix byte, height uint64) [9]byte {
	var buf [9]byte
	buf[0] = prefix
	binary.BigEndian.PutUint64(buf[1:9], height)
	return buf
}

func makeHeightHashMetaKey(height uint64) [11]byte {
	var buf [11]byte
	buf[0] = PrefixMetadata
	buf[1] = 0x00
	buf[2] = 'h'
	binary.BigEndian.PutUint64(buf[3:11], height)
	return buf
}

// VersionedOptions configures a VersionedStore instance.
type VersionedOptions struct {
	// FullDelete translates logical Delete(k) into native physical
	// Batch.Delete([0x55]||k) so LSM compactions reclaim tombstones.
	// Default: true (via DefaultVersionedOptions).
	FullDelete bool

	// PreserveEmptyValues tags every live frontier value as [0x01 || payload]
	// while using native physical Delete([0x55]||k), making live 0-byte values
	// (such as ChainCache delete markers) 100% unambiguous from absent keys.
	PreserveEmptyValues bool

	// StoreForwardPatches persists [0x66]||be_u64(h) forward patches on Add.
	// Default: true (via DefaultVersionedOptions).
	StoreForwardPatches bool

	// RollbackLimit bounds how many trailing rollback patches [0x77] are kept
	// (0 keeps all patches/rollbacks for nom; 100 for ChainCache).
	RollbackLimit uint64

	// SyncWrites controls whether batch commits request fsync on the KVEngine.
	SyncWrites bool

	// HotCache is an optional write-through HotStateCache kept strictly
	// coherent across Add, Pop, and BatchCommitter.Commit.
	HotCache *HotStateCache
}

// DefaultVersionedOptions returns the standard options for nom VersionedStore
// (native physical deletes enabled, forward patches persisted, unlimited history).
func DefaultVersionedOptions() VersionedOptions {
	return VersionedOptions{
		FullDelete:          true,
		StoreForwardPatches: true,
	}
}

// FrontierView is a refcounted, lock-free MVCC read view over a committed
// frontier height of VersionedStore. Readers acquire a view via AcquireView()
// and MUST call Release() promptly (never defer Release() inside a loop).
//
// FrontierView implements KVReader over the logical frontier keyspace
// (transparently prepending PrefixFrontier and decoding PreserveEmptyValues tags).
type FrontierView struct {
	Height              uint64
	Hash                types.Hash
	epoch               uint64
	snap                KVSnapshot
	preserveEmptyValues bool
	fullDelete          bool
	refs                atomic.Int64
}

// Retain increments the reference count on v. Callers must already hold a live
// reference to v.
func (v *FrontierView) Retain() {
	for {
		cur := v.refs.Load()
		if cur <= 0 {
			panic("storage: Retain called on released FrontierView")
		}
		if v.refs.CompareAndSwap(cur, cur+1) {
			return
		}
	}
}

// Release decrements the reference count on v and closes its underlying
// KVSnapshot when the last reference drops to zero.
func (v *FrontierView) Release() {
	if v == nil {
		return
	}
	next := v.refs.Add(-1)
	if next < 0 {
		panic("storage: FrontierView released more times than retained")
	}
	if next == 0 && v.snap != nil {
		_ = v.snap.Close()
	}
}

// Get retrieves logicalKey from [PrefixFrontier] || logicalKey on this snapshot.
// Callers MUST close the returned io.Closer promptly.
func (v *FrontierView) Get(logicalKey []byte) ([]byte, io.Closer, error) {
	if v == nil || v.snap == nil || v.refs.Load() <= 0 {
		return nil, nil, ErrClosed
	}
	var stackBuf [128]byte
	physKey := AppendPrefixedKey(stackBuf[:0], []byte{PrefixFrontier}, logicalKey)
	raw, closer, err := v.snap.Get(physKey)
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		return nil, nil, err
	}
	if v.preserveEmptyValues {
		if len(raw) == 0 || raw[0] != frontierLiveTag {
			_ = closer.Close()
			return nil, nil, ErrNotFound
		}
		return raw[1:], closer, nil
	}
	if !v.fullDelete && len(raw) == 0 {
		_ = closer.Close()
		return nil, nil, ErrNotFound
	}
	return raw, closer, nil
}

// GetBytes reads logicalKey, copies its value bytes, and immediately closes the
// underlying io.Closer. Returns (val, true, nil) when found or (nil, false, nil)
// when absent.
func (v *FrontierView) GetBytes(logicalKey []byte) ([]byte, bool, error) {
	raw, closer, err := v.Get(logicalKey)
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		if errors.Is(err, ErrNotFound) {
			return nil, false, nil
		}
		return nil, false, err
	}
	out := cloneBytes(raw)
	if closeErr := closer.Close(); closeErr != nil {
		return nil, false, closeErr
	}
	return out, true, nil
}

// NewIter opens a lexicographical iterator over logical keys in [lower, upper),
// stripping PrefixFrontier and decoding PreserveEmptyValues tags transparently.
func (v *FrontierView) NewIter(lower, upper []byte) (KVIterator, error) {
	if v == nil || v.snap == nil || v.refs.Load() <= 0 {
		return nil, ErrClosed
	}
	physLower := AppendPrefixedKey(nil, []byte{PrefixFrontier}, lower)
	var physUpper []byte
	if upper != nil {
		physUpper = AppendPrefixedKey(nil, []byte{PrefixFrontier}, upper)
	} else {
		physUpper = []byte{PrefixFrontier + 1}
	}
	inner, err := v.snap.NewIter(physLower, physUpper)
	if err != nil {
		return nil, err
	}
	return &frontierIterator{
		inner:               inner,
		preserveEmptyValues: v.preserveEmptyValues,
		fullDelete:          v.fullDelete,
	}, nil
}

// NewPrefixIter opens a lexicographical iterator over all logical keys starting
// with prefix.
func (v *FrontierView) NewPrefixIter(prefix []byte) (KVIterator, error) {
	return v.NewIter(prefix, PrefixUpperBound(prefix))
}

type frontierIterator struct {
	inner               KVIterator
	preserveEmptyValues bool
	fullDelete          bool
}

func (it *frontierIterator) entryHidden() bool {
	if !it.inner.Valid() {
		return false
	}
	val := it.inner.Value()
	if it.preserveEmptyValues {
		return len(val) == 0 || val[0] != frontierLiveTag
	}
	if !it.fullDelete && len(val) == 0 {
		return true
	}
	return false
}

func (it *frontierIterator) skipForward() bool {
	for it.inner.Valid() && it.entryHidden() {
		it.inner.Next()
	}
	return it.inner.Valid()
}

func (it *frontierIterator) skipBackward() bool {
	for it.inner.Valid() && it.entryHidden() {
		it.inner.Prev()
	}
	return it.inner.Valid()
}

func (it *frontierIterator) First() bool {
	if !it.inner.First() {
		return false
	}
	return it.skipForward()
}

func (it *frontierIterator) Last() bool {
	if !it.inner.Last() {
		return false
	}
	return it.skipBackward()
}

func (it *frontierIterator) Next() bool {
	if !it.inner.Next() {
		return false
	}
	return it.skipForward()
}

func (it *frontierIterator) Prev() bool {
	if !it.inner.Prev() {
		return false
	}
	return it.skipBackward()
}

func (it *frontierIterator) SeekGE(key []byte) bool {
	var buf [128]byte
	if !it.inner.SeekGE(AppendPrefixedKey(buf[:0], []byte{PrefixFrontier}, key)) {
		return false
	}
	return it.skipForward()
}

func (it *frontierIterator) SeekLT(key []byte) bool {
	var buf [128]byte
	if !it.inner.SeekLT(AppendPrefixedKey(buf[:0], []byte{PrefixFrontier}, key)) {
		return false
	}
	return it.skipBackward()
}

func (it *frontierIterator) Valid() bool {
	return it.inner.Valid() && !it.entryHidden()
}

func (it *frontierIterator) Key() []byte {
	if !it.Valid() {
		return nil
	}
	k := it.inner.Key()
	if len(k) < 1 {
		return nil
	}
	return k[1:]
}

func (it *frontierIterator) Value() []byte {
	if !it.Valid() {
		return nil
	}
	v := it.inner.Value()
	if it.preserveEmptyValues {
		return v[1:]
	}
	return v
}

func (it *frontierIterator) Error() error {
	return it.inner.Error()
}

func (it *frontierIterator) Close() error {
	return it.inner.Close()
}

// VersionedStore manages a height-indexed frontier ([0x55]), forward patches
// ([0x66]), inverse rollback patches ([0x77]), metadata ([0x6d]), finality
// watermark, optional write-through HotStateCache, and lock-free MVCC
// FrontierView snapshots over a KVEngine.
//
// Concurrency model (OWNERSHIP.tsv):
//   - Mutations (Add, Pop, PopTo, BatchCommitter.Commit, Close) serialize on
//     commitMu (lock rank L5).
//   - Readers call AcquireView() without ever acquiring commitMu. A tiny leaf
//     viewMu guards only the 2-instruction pointer load + refcount Retain so
//     an old FrontierView snapshot can never be closed while a reader retains it.
type VersionedStore struct {
	engine KVEngine
	opts   VersionedOptions

	commitMu   sync.Mutex // lock rank L5: serializes writes & Pop
	closed     bool
	closedFlag atomic.Bool
	height     uint64
	hash       types.Hash

	viewMu          sync.RWMutex // leaf lock guarding only current pointer + Retain
	current         *FrontierView
	frontierPtr     atomic.Pointer[FrontierView]
	mutationSeq     atomic.Uint64 // even when quiescent, odd while updating HotCache + FrontierView
	finalizedHeight atomic.Uint64
}

// NewVersionedStore opens or initializes a VersionedStore over engine.
// If frontier metadata already exists in engine, the committed height and hash
// are restored automatically.
func NewVersionedStore(engine KVEngine, opts VersionedOptions) (*VersionedStore, error) {
	if engine == nil {
		return nil, errors.New("storage: nil KVEngine")
	}
	// PreserveEmptyValues always relies on native physical Delete([0x55]||k).
	if opts.PreserveEmptyValues {
		opts.FullDelete = true
	}

	s := &VersionedStore{
		engine: engine,
		opts:   opts,
	}

	// Restore persisted frontier metadata if present.
	raw, closer, err := engine.Get(metaFrontierKey)
	if err == nil {
		hhBytes := cloneBytes(raw)
		closeErr := closer.Close()
		if closeErr != nil {
			return nil, closeErr
		}
		hh, decErr := types.HashHeightFromBytes(hhBytes)
		if decErr != nil {
			return nil, decErr
		}
		s.height = hh.Height
		s.hash = hh.Hash
	} else {
		if closer != nil {
			_ = closer.Close()
		}
		if !errors.Is(err, ErrNotFound) {
			return nil, err
		}
	}

	view := &FrontierView{
		Height:              s.height,
		Hash:                s.hash,
		snap:                engine.NewSnapshot(),
		preserveEmptyValues: opts.PreserveEmptyValues,
		fullDelete:          opts.FullDelete,
	}
	view.refs.Store(1)
	s.current = view
	s.frontierPtr.Store(view)
	return s, nil
}

// HotCache returns the configured HotStateCache (may be nil).
func (s *VersionedStore) HotCache() *HotStateCache {
	return s.opts.HotCache
}

// HotEpochValid reports whether HotStateCache currently matches view's commit
// epoch and no store mutation is in progress.
func (s *VersionedStore) HotEpochValid(view *FrontierView) bool {
	if s == nil || view == nil || s.closedFlag.Load() {
		return false
	}
	seq := s.mutationSeq.Load()
	return seq == view.epoch && seq&1 == 0
}

// HotEpochCheck returns a closure reporting whether HotStateCache remains
// coherent with view's commit epoch (suitable for FlatOverlay.SetHotEpochCheck).
func (s *VersionedStore) HotEpochCheck(view *FrontierView) func() bool {
	return func() bool {
		return s.HotEpochValid(view)
	}
}

func (s *VersionedStore) beginHotMutation() uint64 {
	return s.mutationSeq.Add(1) + 1
}

func (s *VersionedStore) endHotMutation(nextEpoch uint64) {
	s.mutationSeq.Store(nextEpoch)
}

// AcquireView returns the current committed FrontierView with its reference
// count incremented. Readers NEVER block on commitMu. Callers MUST call
// view.Release() once finished. Returns nil if the store has been closed.
func (s *VersionedStore) AcquireView() *FrontierView {
	s.viewMu.RLock()
	v := s.current
	if v != nil {
		v.Retain()
	}
	s.viewMu.RUnlock()
	return v
}

// Frontier returns the current committed (Hash, Height) without taking commitMu.
func (s *VersionedStore) Frontier() types.HashHeight {
	v := s.frontierPtr.Load()
	if v == nil {
		return types.ZeroHashHeight
	}
	return types.HashHeight{Hash: v.Hash, Height: v.Height}
}

// Height returns the current committed frontier height.
func (s *VersionedStore) Height() uint64 {
	return s.Frontier().Height
}

// SetFinalizedHeight advances the monotonic FinalityWatermark (spec/02 §5.3
// Seam 4). Pop and PopTo refuse to roll back below this height with
// ErrBelowFinalizedHeight.
func (s *VersionedStore) SetFinalizedHeight(height uint64) {
	for {
		cur := s.finalizedHeight.Load()
		if height <= cur {
			return
		}
		if s.finalizedHeight.CompareAndSwap(cur, height) {
			return
		}
	}
}

// FinalizedHeight returns the current FinalityWatermark height.
func (s *VersionedStore) FinalizedHeight() uint64 {
	return s.finalizedHeight.Load()
}

func (s *VersionedStore) publishViewLocked(height uint64, hash types.Hash, epoch uint64) {
	newView := &FrontierView{
		Height:              height,
		Hash:                hash,
		epoch:               epoch,
		snap:                s.engine.NewSnapshot(),
		preserveEmptyValues: s.opts.PreserveEmptyValues,
		fullDelete:          s.opts.FullDelete,
	}
	newView.refs.Store(1)

	s.viewMu.Lock()
	old := s.current
	s.current = newView
	s.frontierPtr.Store(newView)
	s.viewMu.Unlock()

	s.height = height
	s.hash = hash

	if old != nil {
		old.Release()
	}
}

// isEffectiveDelete reports whether e represents a logical deletion under the
// store's deletion/empty-value mode. In legacy tombstone mode
// (!FullDelete && !PreserveEmptyValues), 0-byte values are tombstones.
func (s *VersionedStore) isEffectiveDelete(e PatchEntry) bool {
	if e.Deleted {
		return true
	}
	return !s.opts.FullDelete && !s.opts.PreserveEmptyValues && len(e.Value) == 0
}

func (s *VersionedStore) applyHotCachePatch(p *Patch) {
	if s.opts.HotCache == nil || p == nil || p.Len() == 0 {
		return
	}
	for _, e := range p.rawEntries() {
		if s.isEffectiveDelete(e) {
			s.opts.HotCache.Delete(e.Key)
		} else {
			s.opts.HotCache.Put(e.Key, e.Value)
		}
	}
}

func (s *VersionedStore) pruneRollbackMetadata(dst KVBatch, height uint64) error {
	if s.opts.RollbackLimit == 0 {
		return nil
	}
	if height > s.opts.RollbackLimit {
		pruneH := height - s.opts.RollbackLimit
		prk := makeHeightKey(PrefixRollback, pruneH)
		if err := dst.Delete(prk[:]); err != nil {
			return err
		}
	}
	// Retain heightHash for (height - RollbackLimit .. height) so popping all
	// RollbackLimit heights still recovers the boundary height's hash.
	if height > s.opts.RollbackLimit+1 {
		pruneHashH := height - s.opts.RollbackLimit - 1
		phk := makeHeightHashMetaKey(pruneHashH)
		if err := dst.Delete(phk[:]); err != nil {
			return err
		}
	}
	return nil
}

func validateMetadataKey(key []byte) error {
	if len(key) == 0 || key[0] == 0x00 {
		return ErrInvalidMetadataKey
	}
	return nil
}

func (s *VersionedStore) writeFrontierEntry(dst KVBatch, logicalKey []byte, val []byte, deleted bool) error {
	var keyBuf [128]byte
	physKey := AppendPrefixedKey(keyBuf[:0], []byte{PrefixFrontier}, logicalKey)
	if deleted {
		if s.opts.FullDelete || s.opts.PreserveEmptyValues {
			return dst.Delete(physKey)
		}
		return dst.Set(physKey, []byte{})
	}
	if s.opts.PreserveEmptyValues {
		var valBuf [128]byte
		tagged := AppendPrefixedKey(valBuf[:0], []byte{frontierLiveTag}, val)
		return dst.Set(physKey, tagged)
	}
	return dst.Set(physKey, val)
}

func (s *VersionedStore) applyFrontierPatch(dst KVBatch, p *Patch) error {
	for _, e := range p.rawEntries() {
		if err := s.writeFrontierEntry(dst, e.Key, e.Value, e.Deleted); err != nil {
			return err
		}
	}
	return nil
}

// lookupFrontierLocked reads logicalKey from HotStateCache first, falling back
// to the current committed FrontierView snapshot. Must be called under commitMu.
func (s *VersionedStore) lookupFrontierLocked(logicalKey []byte) ([]byte, bool, error) {
	if s.opts.HotCache != nil {
		if val, ok := s.opts.HotCache.Get(logicalKey); ok {
			return val, true, nil
		}
	}
	return s.current.GetBytes(logicalKey)
}

// Add commits height == currentHeight + 1 with forward patch p, computing and
// storing the exact inverse rollback patch [0x77], optional forward patch [0x66],
// updating HotStateCache deterministically, and publishing a new FrontierView.
func (s *VersionedStore) Add(height uint64, hash types.Hash, patch *Patch) error {
	s.commitMu.Lock()
	defer s.commitMu.Unlock()

	if s.closed {
		return ErrClosed
	}
	if height != s.height+1 {
		return ErrHeightMismatch
	}
	if patch == nil {
		patch = NewPatch()
	}

	entries := patch.rawEntries()
	rollback := NewPatchWithCap(len(entries))
	for _, e := range entries {
		oldVal, existed, err := s.lookupFrontierLocked(e.Key)
		if err != nil {
			return err
		}
		if s.isEffectiveDelete(e) {
			if existed {
				rollback.Put(e.Key, oldVal)
			}
			// Deleting a nonexistent key leaves prior state unchanged (no-op rollback).
		} else {
			if existed {
				rollback.Put(e.Key, oldVal)
			} else {
				rollback.Delete(e.Key)
			}
		}
	}

	batch := s.engine.NewBatch()
	defer batch.Close()

	if err := s.applyFrontierPatch(batch, patch); err != nil {
		return err
	}
	if s.opts.StoreForwardPatches {
		pk := makeHeightKey(PrefixPatch, height)
		if err := batch.Set(pk[:], patch.Dump()); err != nil {
			return err
		}
	}
	rk := makeHeightKey(PrefixRollback, height)
	if err := batch.Set(rk[:], rollback.Dump()); err != nil {
		return err
	}
	hk := makeHeightHashMetaKey(height)
	if err := batch.Set(hk[:], hash[:]); err != nil {
		return err
	}

	if err := s.pruneRollbackMetadata(batch, height); err != nil {
		return err
	}

	hhBytes := (types.HashHeight{Hash: hash, Height: height}).Bytes()
	if err := batch.Set(metaFrontierKey, hhBytes[:]); err != nil {
		return err
	}

	if err := batch.Commit(s.opts.SyncWrites); err != nil {
		return err
	}

	// Seqlock: odd during HotCache update + FrontierView swap, even once both
	// are coherent so concurrent BatchCommitter.Get never reads mid-mutation.
	nextEpoch := s.beginHotMutation()
	s.applyHotCachePatch(patch)
	s.publishViewLocked(height, hash, nextEpoch)
	s.endHotMutation(nextEpoch)
	return nil
}

// Pop reverts the current frontier height by one using its stored inverse
// rollback patch [0x77], deletes [0x66] and [0x77] for the reverted height,
// updates HotStateCache deterministically, and publishes the rolled-back view.
func (s *VersionedStore) Pop() error {
	s.commitMu.Lock()
	defer s.commitMu.Unlock()

	if s.closed {
		return ErrClosed
	}
	return s.popLocked()
}

// PopTo reverts the store down to targetHeight in a single coalesced KVBatch
// and single FrontierView publication, atomically verifying FinalityWatermark
// and decoding every required rollback patch before mutating any state.
func (s *VersionedStore) PopTo(targetHeight uint64) error {
	s.commitMu.Lock()
	defer s.commitMu.Unlock()

	if s.closed {
		return ErrClosed
	}
	if targetHeight > s.height {
		return ErrHeightMismatch
	}
	if targetHeight == s.height {
		return nil
	}
	return s.popToLocked(targetHeight)
}

func (s *VersionedStore) popLocked() error {
	if s.height == 0 {
		return ErrEmptyStore
	}
	return s.popToLocked(s.height - 1)
}

func (s *VersionedStore) readHeightHashMetaLocked(height uint64) (types.Hash, error) {
	if height == 0 {
		return types.ZeroHash, nil
	}
	phk := makeHeightHashMetaKey(height)
	rawHash, hCloser, hErr := s.engine.Get(phk[:])
	if hErr != nil {
		if hCloser != nil {
			_ = hCloser.Close()
		}
		if errors.Is(hErr, ErrNotFound) {
			return types.ZeroHash, nil
		}
		return types.ZeroHash, hErr
	}
	hCopy := cloneBytes(rawHash)
	if closeErr := hCloser.Close(); closeErr != nil {
		return types.ZeroHash, closeErr
	}
	return types.BytesToHash(hCopy)
}

func (s *VersionedStore) popToLocked(targetHeight uint64) error {
	if targetHeight < s.finalizedHeight.Load() {
		return ErrBelowFinalizedHeight
	}

	var coalescedRollback *Patch
	var targetHash types.Hash
	for h := s.height; h > targetHeight; h-- {
		rk := makeHeightKey(PrefixRollback, h)
		rawRollback, closer, err := s.engine.Get(rk[:])
		if err != nil {
			if closer != nil {
				_ = closer.Close()
			}
			return err
		}
		rollbackBytes := cloneBytes(rawRollback)
		if closeErr := closer.Close(); closeErr != nil {
			return closeErr
		}
		rollbackPatch, err := DecodePatch(rollbackBytes)
		if err != nil {
			return err
		}
		if coalescedRollback == nil {
			coalescedRollback = rollbackPatch
		} else {
			coalescedRollback.Merge(rollbackPatch)
		}

		prevH := h - 1
		if prevH > 0 {
			parsedHash, hashErr := s.readHeightHashMetaLocked(prevH)
			if hashErr != nil {
				return hashErr
			}
			if prevH == targetHeight {
				targetHash = parsedHash
			}
		}
	}

	batch := s.engine.NewBatch()
	defer batch.Close()

	if err := s.applyFrontierPatch(batch, coalescedRollback); err != nil {
		return err
	}
	for h := targetHeight + 1; h <= s.height; h++ {
		pk := makeHeightKey(PrefixPatch, h)
		if err := batch.Delete(pk[:]); err != nil {
			return err
		}
		rk := makeHeightKey(PrefixRollback, h)
		if err := batch.Delete(rk[:]); err != nil {
			return err
		}
		hk := makeHeightHashMetaKey(h)
		if err := batch.Delete(hk[:]); err != nil {
			return err
		}
	}

	if targetHeight == 0 {
		if err := batch.Delete(metaFrontierKey); err != nil {
			return err
		}
	} else {
		hhBytes := (types.HashHeight{Hash: targetHash, Height: targetHeight}).Bytes()
		if err := batch.Set(metaFrontierKey, hhBytes[:]); err != nil {
			return err
		}
	}

	if err := batch.Commit(s.opts.SyncWrites); err != nil {
		return err
	}

	// Rewind HotStateCache BEFORE publishing rolled-back FrontierView under a
	// single seqlock epoch pair so no caller observes intermediate heights or
	// stale post-Pop cache entries.
	nextEpoch := s.beginHotMutation()
	s.applyHotCachePatch(coalescedRollback)
	s.publishViewLocked(targetHeight, targetHash, nextEpoch)
	s.endHotMutation(nextEpoch)
	return nil
}

// GetForwardPatch retrieves and decodes [PrefixPatch] || be_u64(height).
func (s *VersionedStore) GetForwardPatch(height uint64) (*Patch, error) {
	return s.getPatchByPrefix(PrefixPatch, height)
}

// GetRollbackPatch retrieves and decodes [PrefixRollback] || be_u64(height).
func (s *VersionedStore) GetRollbackPatch(height uint64) (*Patch, error) {
	return s.getPatchByPrefix(PrefixRollback, height)
}

// HashAtHeight returns the committed hash recorded for height if still retained
// (always available for the current frontier height and for heights within
// RollbackLimit of the frontier; returns types.ZeroHash for height 0).
func (s *VersionedStore) HashAtHeight(height uint64) (types.Hash, error) {
	view := s.AcquireView()
	if view == nil {
		return types.ZeroHash, ErrClosed
	}
	defer view.Release()

	if height == 0 {
		return types.ZeroHash, nil
	}
	if height > view.Height {
		return types.ZeroHash, ErrNotFound
	}
	if height == view.Height {
		return view.Hash, nil
	}

	hk := makeHeightHashMetaKey(height)
	raw, closer, err := view.snap.Get(hk[:])
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		return types.ZeroHash, err
	}
	buf := cloneBytes(raw)
	if closeErr := closer.Close(); closeErr != nil {
		return types.ZeroHash, closeErr
	}
	return types.BytesToHash(buf)
}

// PruneFrontierKeys physically removes obsolete logical keys from the frontier
// without advancing height or recording rollback entries (used by ChainCache
// baseline-preserving pruning). HotStateCache is invalidated and a fresh
// FrontierView at the same (height, hash) is published atomically under the
// mutation seqlock.
func (s *VersionedStore) PruneFrontierKeys(keys [][]byte) error {
	s.commitMu.Lock()
	defer s.commitMu.Unlock()

	if s.closed {
		return ErrClosed
	}
	if len(keys) == 0 {
		return nil
	}

	batch := s.engine.NewBatch()
	defer batch.Close()

	for _, k := range keys {
		if err := s.writeFrontierEntry(batch, k, nil, true); err != nil {
			return err
		}
	}
	if err := batch.Commit(s.opts.SyncWrites); err != nil {
		return err
	}

	oddSeq := s.mutationSeq.Add(1)
	nextEpoch := oddSeq + 1
	if s.opts.HotCache != nil {
		for _, k := range keys {
			s.opts.HotCache.Delete(k)
		}
	}
	s.publishViewLocked(s.height, s.hash, nextEpoch)
	s.mutationSeq.Store(nextEpoch)
	return nil
}

// PruneFrontierEntry describes an obsolete logical frontier key to delete along
// with the superseding height whose rollback patch (if still within RollbackLimit)
// must restore Key -> Value on Pop / PopTo.
type PruneFrontierEntry struct {
	Key          []byte
	Value        []byte
	SupersededAt uint64
}

// PruneFrontierKeysWithUndo atomically deletes obsolete logical keys from the
// frontier AND augments the on-disk rollback patch at each entry's SupersededAt
// height (if still retained within RollbackLimit) in the same KVEngine batch.
// Thus Pop / PopTo (even after crash + reopen) restores pruned keys whenever
// rolling back past SupersededAt while keeping height <= target < SupersededAt
// bit-for-bit identical to an unpruned store.
func (s *VersionedStore) PruneFrontierKeysWithUndo(entries []PruneFrontierEntry) error {
	s.commitMu.Lock()
	defer s.commitMu.Unlock()

	if s.closed {
		return ErrClosed
	}
	if len(entries) == 0 {
		return nil
	}

	rollbackUpdates := make(map[uint64]*Patch)
	for _, e := range entries {
		if e.SupersededAt == 0 {
			continue
		}
		rp, loaded := rollbackUpdates[e.SupersededAt]
		if !loaded {
			rk := makeHeightKey(PrefixRollback, e.SupersededAt)
			rawRollback, closer, err := s.engine.Get(rk[:])
			if err != nil {
				if closer != nil {
					_ = closer.Close()
				}
				if errors.Is(err, ErrNotFound) {
					rollbackUpdates[e.SupersededAt] = nil
					continue
				}
				return err
			}
			rollbackBytes := cloneBytes(rawRollback)
			if closeErr := closer.Close(); closeErr != nil {
				return closeErr
			}
			decoded, err := DecodePatch(rollbackBytes)
			if err != nil {
				return err
			}
			rp = decoded
			rollbackUpdates[e.SupersededAt] = rp
		}
		if rp != nil {
			rp.Put(e.Key, e.Value)
		}
	}

	batch := s.engine.NewBatch()
	defer batch.Close()

	for supH, rp := range rollbackUpdates {
		if rp == nil {
			continue
		}
		rk := makeHeightKey(PrefixRollback, supH)
		dumped := rp.Dump()
		if dumped == nil {
			dumped = []byte{}
		}
		if err := batch.Set(rk[:], dumped); err != nil {
			return err
		}
	}
	for _, e := range entries {
		if err := s.writeFrontierEntry(batch, e.Key, nil, true); err != nil {
			return err
		}
	}
	if err := batch.Commit(s.opts.SyncWrites); err != nil {
		return err
	}

	nextEpoch := s.beginHotMutation()
	if s.opts.HotCache != nil {
		for _, e := range entries {
			s.opts.HotCache.Delete(e.Key)
		}
	}
	s.publishViewLocked(s.height, s.hash, nextEpoch)
	s.endHotMutation(nextEpoch)
	return nil
}

// ResetAll wipes all frontier, forward-patch, rollback-patch, and internal
// store metadata entries and resets the store to height 0 (used by ChainCache
// startup Init when divergence exceeds RollbackLimit). Refuses with
// ErrBelowFinalizedHeight if a non-zero FinalityWatermark is active.
func (s *VersionedStore) ResetAll() error {
	s.commitMu.Lock()
	defer s.commitMu.Unlock()

	if s.closed {
		return ErrClosed
	}
	if s.finalizedHeight.Load() > 0 {
		return ErrBelowFinalizedHeight
	}

	batch := s.engine.NewBatch()
	defer batch.Close()

	if err := batch.DeleteRange([]byte{PrefixFrontier}, []byte{PrefixFrontier + 1}); err != nil {
		return err
	}
	if err := batch.DeleteRange([]byte{PrefixPatch}, []byte{PrefixPatch + 1}); err != nil {
		return err
	}
	if err := batch.DeleteRange([]byte{PrefixRollback}, []byte{PrefixRollback + 1}); err != nil {
		return err
	}
	if err := batch.DeleteRange([]byte{PrefixMetadata, 0x00}, []byte{PrefixMetadata, 0x01}); err != nil {
		return err
	}
	if err := batch.Commit(s.opts.SyncWrites); err != nil {
		return err
	}

	oddSeq := s.mutationSeq.Add(1)
	nextEpoch := oddSeq + 1
	if s.opts.HotCache != nil {
		s.opts.HotCache.Clear()
	}
	s.publishViewLocked(0, types.ZeroHash, nextEpoch)
	s.mutationSeq.Store(nextEpoch)
	return nil
}

// GetForwardPatch retrieves and decodes [PrefixPatch] || be_u64(height) directly
// from this pinned MVCC FrontierView snapshot (lock-free, immune to concurrent reorgs).
func (v *FrontierView) GetForwardPatch(height uint64) (*Patch, error) {
	return v.getPatchByPrefix(PrefixPatch, height)
}

// GetRollbackPatch retrieves and decodes [PrefixRollback] || be_u64(height)
// directly from this pinned MVCC FrontierView snapshot (lock-free, immune to
// concurrent reorgs).
func (v *FrontierView) GetRollbackPatch(height uint64) (*Patch, error) {
	return v.getPatchByPrefix(PrefixRollback, height)
}

func (v *FrontierView) getPatchByPrefix(prefix byte, height uint64) (*Patch, error) {
	if v == nil || v.snap == nil || v.refs.Load() <= 0 {
		return nil, ErrClosed
	}
	k := makeHeightKey(prefix, height)
	raw, closer, err := v.snap.Get(k[:])
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		return nil, err
	}
	buf := cloneBytes(raw)
	if closeErr := closer.Close(); closeErr != nil {
		return nil, closeErr
	}
	return DecodePatch(buf)
}

func (s *VersionedStore) getPatchByPrefix(prefix byte, height uint64) (*Patch, error) {
	view := s.AcquireView()
	if view == nil {
		return nil, ErrClosed
	}
	defer view.Release()
	return view.getPatchByPrefix(prefix, height)
}

// GetMetadata reads an unversioned metadata entry at [PrefixMetadata] || key.
// Keys must be non-empty and must not start with 0x00 (reserved for internal store metadata).
func (s *VersionedStore) GetMetadata(key []byte) ([]byte, error) {
	if err := validateMetadataKey(key); err != nil {
		return nil, err
	}
	if s.closedFlag.Load() {
		return nil, ErrClosed
	}
	var buf [128]byte
	fullKey := AppendPrefixedKey(buf[:0], []byte{PrefixMetadata}, key)
	raw, closer, err := s.engine.Get(fullKey)
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		return nil, err
	}
	out := cloneBytes(raw)
	if closeErr := closer.Close(); closeErr != nil {
		return nil, closeErr
	}
	return out, nil
}

// PutMetadata writes an unversioned metadata entry at [PrefixMetadata] || key.
// Keys must be non-empty and must not start with 0x00 (reserved for internal store metadata).
func (s *VersionedStore) PutMetadata(key, val []byte) error {
	if err := validateMetadataKey(key); err != nil {
		return err
	}
	s.commitMu.Lock()
	defer s.commitMu.Unlock()
	if s.closed {
		return ErrClosed
	}
	var buf [128]byte
	fullKey := AppendPrefixedKey(buf[:0], []byte{PrefixMetadata}, key)
	batch := s.engine.NewBatch()
	defer batch.Close()
	if err := batch.Set(fullKey, val); err != nil {
		return err
	}
	return batch.Commit(s.opts.SyncWrites)
}

// DeleteMetadata removes an unversioned metadata entry at [PrefixMetadata] || key.
// Keys must be non-empty and must not start with 0x00 (reserved for internal store metadata).
func (s *VersionedStore) DeleteMetadata(key []byte) error {
	if err := validateMetadataKey(key); err != nil {
		return err
	}
	s.commitMu.Lock()
	defer s.commitMu.Unlock()
	if s.closed {
		return ErrClosed
	}
	var buf [128]byte
	fullKey := AppendPrefixedKey(buf[:0], []byte{PrefixMetadata}, key)
	batch := s.engine.NewBatch()
	defer batch.Close()
	if err := batch.Delete(fullKey); err != nil {
		return err
	}
	return batch.Commit(s.opts.SyncWrites)
}

// Close detaches and releases the store's own reference to its FrontierView.
// Any active reader FrontierViews remain valid until their callers invoke
// Release(), at which point the last snapshot closes cleanly. Does not close
// the underlying KVEngine (owned by caller/Node lifecycle).
func (s *VersionedStore) Close() error {
	s.commitMu.Lock()
	if s.closed {
		s.commitMu.Unlock()
		return nil
	}
	s.closed = true
	s.closedFlag.Store(true)
	s.viewMu.Lock()
	old := s.current
	s.current = nil
	s.frontierPtr.Store(nil)
	s.viewMu.Unlock()
	s.commitMu.Unlock()

	if old != nil {
		old.Release()
	}
	return nil
}

// -----------------------------------------------------------------------------
// Coalesced Multi-Height BatchCommitter (Stage-4 Sync Pipeline Group Commit)
// -----------------------------------------------------------------------------

type stagedHeight struct {
	height   uint64
	hash     types.Hash
	forward  *Patch
	rollback *Patch
}

// BatchCommitter stages sequential heights (h+1 .. h+k) in memory and commits
// them in a single coalesced KVBatch, producing bit-identical frontier state,
// forward patches, rollback patches, metadata, and HotStateCache updates as
// committing each height individually via VersionedStore.Add.
type BatchCommitter struct {
	store       *VersionedStore
	baseView    *FrontierView
	startHeight uint64
	startHash   types.Hash
	startSeq    uint64
	curHeight   uint64
	curHash     types.Hash
	staged      map[string]OverlayEntry
	heights     []stagedHeight
	done        bool
}

// NewBatchCommitter begins a coalesced group commit anchored at the store's
// current frontier height and commit epoch. Callers must invoke Commit() or
// Abort() to release the anchored FrontierView snapshot.
func (s *VersionedStore) NewBatchCommitter() (*BatchCommitter, error) {
	view := s.AcquireView()
	if view == nil {
		return nil, ErrClosed
	}
	return &BatchCommitter{
		store:       s,
		baseView:    view,
		startHeight: view.Height,
		startHash:   view.Hash,
		startSeq:    view.epoch,
		curHeight:   view.Height,
		curHash:     view.Hash,
		staged:      make(map[string]OverlayEntry, 64),
	}, nil
}

// Len returns the number of heights currently staged in the batch.
func (bc *BatchCommitter) Len() int {
	return len(bc.heights)
}

// CurrentHeight returns the latest staged height (or startHeight if empty).
func (bc *BatchCommitter) CurrentHeight() uint64 {
	return bc.curHeight
}

// Get reads logicalKey from the cumulative staged state, falling back to the
// store's HotStateCache (only when mutationSeq matches startSeq before and
// after the lookup, preventing mid-commit or Pop+Add ABA dirty reads) and then
// to the immutable anchored base FrontierView snapshot.
func (bc *BatchCommitter) Get(logicalKey []byte) ([]byte, bool, error) {
	if bc.done {
		return nil, false, ErrClosed
	}
	if entry, ok := bc.staged[string(logicalKey)]; ok {
		if entry.Deleted {
			return nil, false, nil
		}
		return cloneBytes(entry.Value), true, nil
	}
	if bc.store.opts.HotCache != nil {
		if seq1 := bc.store.mutationSeq.Load(); seq1 == bc.startSeq && seq1&1 == 0 {
			if val, ok := bc.store.opts.HotCache.Get(logicalKey); ok {
				if bc.store.mutationSeq.Load() == bc.startSeq {
					return val, true, nil
				}
			}
		}
	}
	return bc.baseView.GetBytes(logicalKey)
}

// Stage appends height == CurrentHeight()+1 with its forward patch, computing
// its exact per-height inverse rollback patch against cumulative staged state.
func (bc *BatchCommitter) Stage(height uint64, hash types.Hash, patch *Patch) error {
	if bc.done {
		return ErrClosed
	}
	if height != bc.curHeight+1 {
		return ErrHeightMismatch
	}
	if patch == nil {
		patch = NewPatch()
	}

	entries := patch.rawEntries()
	rollback := NewPatchWithCap(len(entries))
	for _, e := range entries {
		oldVal, existed, err := bc.Get(e.Key)
		if err != nil {
			return err
		}
		if bc.store.isEffectiveDelete(e) {
			if existed {
				rollback.Put(e.Key, oldVal)
			}
		} else {
			if existed {
				rollback.Put(e.Key, oldVal)
			} else {
				rollback.Delete(e.Key)
			}
		}
	}

	// Update cumulative staged frontier map after computing rollback.
	for _, e := range entries {
		kStr := string(e.Key)
		if bc.store.isEffectiveDelete(e) {
			bc.staged[kStr] = OverlayEntry{Value: nil, Deleted: true}
		} else {
			bc.staged[kStr] = OverlayEntry{Value: cloneBytes(e.Value), Deleted: false}
		}
	}

	bc.heights = append(bc.heights, stagedHeight{
		height:   height,
		hash:     hash,
		forward:  patch.Clone(),
		rollback: rollback,
	})
	bc.curHeight = height
	bc.curHash = hash
	return nil
}

// Commit writes all staged frontier mutations, per-height forward/rollback
// patches, and metadata in one coalesced KVBatch, updates HotStateCache, and
// publishes the final FrontierView atomically. Always releases the base view.
func (bc *BatchCommitter) Commit() error {
	if bc.done {
		return ErrClosed
	}
	defer bc.Abort()

	if len(bc.heights) == 0 {
		return nil
	}

	s := bc.store
	s.commitMu.Lock()
	defer s.commitMu.Unlock()

	if s.closed {
		return ErrClosed
	}
	if s.height != bc.startHeight || s.hash != bc.startHash || s.mutationSeq.Load() != bc.startSeq {
		return ErrHeightMismatch
	}

	// Sort coalesced frontier keys canonically for deterministic batch writes.
	coalesced := make([]PatchEntry, 0, len(bc.staged))
	for k, e := range bc.staged {
		pe := PatchEntry{
			Key:     []byte(k),
			Deleted: e.Deleted,
		}
		if !e.Deleted {
			pe.Value = e.Value
		}
		coalesced = append(coalesced, pe)
	}
	slices.SortFunc(coalesced, func(a, b PatchEntry) int {
		return bytes.Compare(a.Key, b.Key)
	})
	coalescedPatch := newPreorderedPatch(coalesced)

	batch := s.engine.NewBatch()
	defer batch.Close()

	if err := s.applyFrontierPatch(batch, coalescedPatch); err != nil {
		return err
	}

	for _, sh := range bc.heights {
		if s.opts.StoreForwardPatches {
			pk := makeHeightKey(PrefixPatch, sh.height)
			if err := batch.Set(pk[:], sh.forward.Dump()); err != nil {
				return err
			}
		}
		rk := makeHeightKey(PrefixRollback, sh.height)
		if err := batch.Set(rk[:], sh.rollback.Dump()); err != nil {
			return err
		}
		hk := makeHeightHashMetaKey(sh.height)
		if err := batch.Set(hk[:], sh.hash[:]); err != nil {
			return err
		}
		if err := s.pruneRollbackMetadata(batch, sh.height); err != nil {
			return err
		}
	}

	hhBytes := (types.HashHeight{Hash: bc.curHash, Height: bc.curHeight}).Bytes()
	if err := batch.Set(metaFrontierKey, hhBytes[:]); err != nil {
		return err
	}

	if err := batch.Commit(s.opts.SyncWrites); err != nil {
		return err
	}

	oddSeq := s.mutationSeq.Add(1)
	nextEpoch := oddSeq + 1
	s.applyHotCachePatch(coalescedPatch)
	s.publishViewLocked(bc.curHeight, bc.curHash, nextEpoch)
	s.mutationSeq.Store(nextEpoch)
	return nil
}

// Abort discards any uncommitted staged heights and releases the anchored view.
// Safe to call multiple times (including after Commit).
func (bc *BatchCommitter) Abort() {
	if bc.done {
		return
	}
	bc.done = true
	if bc.baseView != nil {
		bc.baseView.Release()
		bc.baseView = nil
	}
	clear(bc.staged)
	bc.staged = nil
	bc.heights = nil
}
