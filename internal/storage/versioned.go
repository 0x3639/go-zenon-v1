package storage

import (
	"bytes"
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"math"
	"runtime"
	"slices"
	"sync"
	"sync/atomic"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// Physical top-level key prefixes in VersionedStore (spec/03 §4.2, ZNN-IMP-PQ-V1 §4.3.1).
// Note: 0x10 is reserved for smt-v1 Sparse Merkle Tree nodes/metadata; 0x11 is
// reserved for write-once AccountBlock v2 witness sidecar records.
const (
	PrefixWitnessSidecar byte = 0x11 // [0x11] || blockHash[32] (or || witnessCommitment[32])
	PrefixFrontier       byte = 0x55 // [0x55] || logicalKey
	PrefixPatch          byte = 0x66 // [0x66] || be_u64(height)
	PrefixRollback       byte = 0x77 // [0x77] || be_u64(height)
	PrefixMetadata       byte = 0x6d // [0x6d] || metaKey

	frontierLiveTag byte = 0x01 // tag prefix when PreserveEmptyValues is enabled

	viewStripeMask  = 31
	viewStripeCount = viewStripeMask + 1

	pendingDrainSoftLimit  = 256
	pendingDrainHardLimit  = 512
	pendingMaxYieldAttempt = 4

	idleCloserQuietPeriod    = 100 * time.Millisecond
	idleCloserRetryPeriod    = 25 * time.Millisecond
	idleCloserMaxRetryPeriod = 100 * time.Millisecond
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

	// KnownNewKey, when non-nil, classifies logical keys guaranteed by the
	// caller's storage protocol to never exist in the committed store prior to
	// a Put mutation (such as Zenon's write-once hash/height indexes). For Put
	// mutations matching KnownNewKey (when not already staged in BatchCommitter),
	// Add and BatchCommitter.Stage record rollback Delete(k) directly without
	// probing HotStateCache or the backing KVEngine snapshot.
	//
	// The predicate must never match a key that can be overwritten: Pop would
	// then delete the key instead of restoring its prior value. A classifier is
	// therefore only valid for the key layout it was written for; the nom store
	// sets IsNomKnownNewKey explicitly.
	//
	// Add calls it while holding commitMu (BatchCommitter.Stage does not), so
	// it must be a pure predicate: it must not call SetFinalizedHeight or any
	// mutating method on the same VersionedStore, since commitMu is not
	// reentrant.
	// Default: nil (via DefaultVersionedOptions), so every Put reads the prior
	// value and the rollback patch is exact for any key layout.
	KnownNewKey func(logicalKey []byte) bool
}

// DefaultVersionedOptions returns the standard VersionedStore options (native
// physical deletes enabled, forward patches persisted, unlimited history).
//
// KnownNewKey stays nil: a layout-specific classifier would silently drop the
// prior value of any key it misclassifies (for example a 33-byte key starting
// with 0x05 in a non-nom store). The nom store opts in with
// KnownNewKey = IsNomKnownNewKey.
func DefaultVersionedOptions() VersionedOptions {
	return VersionedOptions{
		FullDelete:          true,
		StoreForwardPatches: true,
	}
}

type viewRefStripe struct {
	count atomic.Int64
	_     [56]byte // 64-byte cache-line padding
}

type viewAcquireSlot struct {
	active [2]atomic.Int64
	_      [48]byte // 64-byte cache-line padding
}

// FrontierView is a lock-free striped-refcount MVCC read view over a committed
// frontier height of VersionedStore. Readers acquire a view via AcquireView()
// with zero mutexes and zero cross-core cache-line bouncing, and MUST call
// Release() promptly (never defer Release() inside a loop).
//
// FrontierView implements KVReader over the logical frontier keyspace
// (transparently prepending PrefixFrontier and decoding PreserveEmptyValues tags).
type FrontierView struct {
	Height              uint64
	Hash                types.Hash
	epoch               uint64
	snap                KVSnapshot
	prefReader          PrefixedKVReader
	prefViewer          PrefixedKVViewer
	store               *VersionedStore // back-pointer for writer-side snapshot close handoff
	nextClose           *FrontierView   // intrusive lock-free stack link on store.readyClose
	preserveEmptyValues bool
	fullDelete          bool

	// Isolated read-mostly retirement flags (written once when superseded).
	_          [64]byte
	retired    atomic.Bool
	closedFlag atomic.Bool
	closeMu    sync.Mutex // touched ONLY after retirement or on explicit Retain
	closed     bool
	_          [40]byte

	// Per-P cache-line-padded reader reference count deltas.
	stripes [viewStripeCount]viewRefStripe
}

func newFrontierView(store *VersionedStore, height uint64, hash types.Hash, epoch uint64, snap KVSnapshot, preserveEmpty, fullDelete bool) *FrontierView {
	v := &FrontierView{
		Height:              height,
		Hash:                hash,
		epoch:               epoch,
		snap:                snap,
		store:               store,
		preserveEmptyValues: preserveEmpty,
		fullDelete:          fullDelete,
	}
	if pr, ok := snap.(PrefixedKVReader); ok {
		v.prefReader = pr
	}
	if pv, ok := snap.(PrefixedKVViewer); ok {
		v.prefViewer = pv
	}
	return v
}

// Epoch returns the monotonic commit epoch of this FrontierView (0 if nil).
// Every frontier publication (Commit or Pop) on a VersionedStore bumps its epoch.
func (v *FrontierView) Epoch() uint64 {
	if v == nil {
		return 0
	}
	return v.epoch
}

// Retain increments the reference count on v. Callers must already hold a live
// reference to v.
func (v *FrontierView) Retain() {
	if v == nil {
		panic("storage: Retain called on nil FrontierView")
	}
	v.closeMu.Lock()
	if v.closed {
		v.closeMu.Unlock()
		panic("storage: Retain called on released FrontierView")
	}
	if v.retired.Load() {
		var sum int64
		for i := range v.stripes {
			sum += v.stripes[i].count.Load()
		}
		if sum <= 0 {
			v.closeMu.Unlock()
			panic("storage: Retain called on released FrontierView")
		}
	}
	v.stripes[0].count.Add(1)
	v.closeMu.Unlock()
}

// Release decrements the reference count on v and hands its underlying
// KVSnapshot off for closing once retired and the last reader reference drops
// to zero. Handing off to the writer's lock-free readyClose stack while the
// store is open prevents preempted readers from holding Pebble's DB mutex
// across scheduler quanta.
func (v *FrontierView) Release() {
	if v == nil {
		return
	}
	idx := acquireStripeIdx(viewStripeMask)
	v.stripes[idx].count.Add(-1)
	if !v.retired.Load() {
		return
	}
	v.tryCloseRetired(true)
}

// releaseDirect decrements v's refcount and closes v.snap synchronously if v
// is already retired and this was the final reference. Used by BatchCommitter
// so single-goroutine Commit/Abort error paths drop Snapshots.Count immediately.
func (v *FrontierView) releaseDirect() {
	if v == nil {
		return
	}
	idx := acquireStripeIdx(viewStripeMask)
	v.stripes[idx].count.Add(-1)
	if !v.retired.Load() {
		return
	}
	v.tryCloseRetired(false)
}

// retire marks v as superseded by a newer view (or store Close) after all
// in-flight AcquireView slots have drained, then closes v.snap if no readers
// remain.
func (v *FrontierView) retire() {
	v.retired.Swap(true)
	v.tryCloseRetired(false)
}

func (v *FrontierView) tryCloseRetired(fromReader bool) {
	if v.closedFlag.Load() {
		return
	}
	// Lock-free pre-check avoids closeMu contention when many readers release a
	// newly retired view simultaneously. Safe because every Release decrements
	// its stripe before scanning, so the final releasing goroutine observes sum == 0.
	var fastSum int64
	for i := range v.stripes {
		fastSum += v.stripes[i].count.Load()
	}
	if fastSum > 0 {
		return
	}
	v.closeMu.Lock()
	var sum int64
	for i := range v.stripes {
		sum += v.stripes[i].count.Load()
	}
	if sum < 0 {
		v.closeMu.Unlock()
		panic("storage: FrontierView released more times than retained")
	}
	if v.closed || sum > 0 {
		v.closeMu.Unlock()
		return
	}
	v.closed = true
	v.closedFlag.Store(true)
	snap := v.snap
	v.closeMu.Unlock()
	if snap == nil {
		return
	}
	if fromReader {
		if s := v.store; s != nil && !s.closedFlag.Load() {
			s.pushReadyClose(v)
			if s.closedFlag.Load() {
				s.drainReadyClose()
			}
			return
		}
	}
	_ = snap.Close()
}

func (v *FrontierView) rawGetFrontier(logicalKey []byte) ([]byte, io.Closer, error) {
	if v.prefReader != nil {
		return v.prefReader.GetPrefixed(PrefixFrontier, logicalKey)
	}
	buf := borrowKeyBuf()
	physKey := append(buf[:0], PrefixFrontier)
	physKey = append(physKey, logicalKey...)
	raw, closer, err := v.snap.Get(physKey)
	releaseKeyBuf(buf)
	return raw, closer, err
}

// Get retrieves logicalKey from [PrefixFrontier] || logicalKey on this snapshot
// with zero heap allocations on Pebble and MemEngine snapshots.
// Callers MUST close the returned io.Closer promptly.
func (v *FrontierView) Get(logicalKey []byte) ([]byte, io.Closer, error) {
	if v == nil || v.snap == nil || v.closedFlag.Load() {
		return nil, nil, ErrClosed
	}
	raw, closer, err := v.rawGetFrontier(logicalKey)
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

// GetInto reads logicalKey into dst[:0] with zero heap allocations when
// cap(dst) fits the value, and immediately closes the underlying io.Closer.
func (v *FrontierView) GetInto(logicalKey, dst []byte) ([]byte, bool, error) {
	if v == nil || v.snap == nil || v.closedFlag.Load() {
		return nil, false, ErrClosed
	}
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
	out := copyInto(dst, raw)
	if closeErr := closer.Close(); closeErr != nil {
		return nil, false, closeErr
	}
	return out, true, nil
}

// ViewValue invokes fn directly on logicalKey's value bytes under the
// snapshot's closer with zero value copies and zero heap allocations. The slice
// passed to fn is read-only and valid only during fn.
func (v *FrontierView) ViewValue(logicalKey []byte, fn func([]byte) error) (bool, error) {
	if v == nil || v.snap == nil || v.closedFlag.Load() {
		return false, ErrClosed
	}
	raw, closer, err := v.Get(logicalKey)
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		if errors.Is(err, ErrNotFound) {
			return false, nil
		}
		return false, err
	}
	fnErr := fn(raw)
	closeErr := closer.Close()
	if fnErr != nil {
		return true, fnErr
	}
	if closeErr != nil {
		return true, closeErr
	}
	return true, nil
}

// NewIter opens a lexicographical iterator over logical keys in [lower, upper),
// stripping PrefixFrontier and decoding PreserveEmptyValues tags transparently.
func (v *FrontierView) NewIter(lower, upper []byte) (KVIterator, error) {
	if v == nil || v.snap == nil || v.closedFlag.Load() {
		return nil, ErrClosed
	}
	physLower := make([]byte, 1+len(lower))
	physLower[0] = PrefixFrontier
	copy(physLower[1:], lower)
	var physUpper []byte
	if upper != nil {
		physUpper = make([]byte, 1+len(upper))
		physUpper[0] = PrefixFrontier
		copy(physUpper[1:], upper)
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
	seekBuf             [128]byte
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
	k := append(it.seekBuf[:0], PrefixFrontier)
	k = append(k, key...)
	if !it.inner.SeekGE(k) {
		return false
	}
	return it.skipForward()
}

func (it *frontierIterator) SeekLT(key []byte) bool {
	k := append(it.seekBuf[:0], PrefixFrontier)
	k = append(k, key...)
	if !it.inner.SeekLT(k) {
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
//   - Mutations (Add, Pop, PopTo, BatchCommitter.Commit, Prune*, ResetAll,
//     Close) and FinalityWatermark advancement (SetFinalizedHeight) serialize
//     on commitMu (lock rank L5).
//   - Readers call AcquireView() completely lock-free using atomic.Pointer and
//     per-P cache-line-padded acquire slots + striped refcounts (zero mutexes,
//     zero shared cache-line bouncing).
type VersionedStore struct {
	engine KVEngine
	opts   VersionedOptions

	commitMu sync.Mutex // lock rank L5: serializes writes & Pop
	closed   bool
	height   uint64
	hash     types.Hash
	current  *FrontierView // writer-owned mirror of frontierPtr under commitMu

	// Writer-only scratch buffers and deferred 2-phase QSBR retirement queues
	// guarded by commitMu (drained synchronously only in Close after closed=true).
	writeKeyBuf   [128]byte
	writeValBuf   [128]byte
	lookupScratch []byte
	heightKeyBuf  [9]byte
	hashMetaBuf   [11]byte
	hhBuf         [40]byte
	pending       [2][]*FrontierView

	// Read-mostly lock-free frontier publication & epoch state (own cache line).
	_               [64]byte
	frontierPtr     atomic.Pointer[FrontierView]
	curPhase        atomic.Uint64 // 0 or 1; flipped only under commitMu (or Close)
	closedFlag      atomic.Bool
	mutationSeq     atomic.Uint64 // even when quiescent, odd while updating HotCache + FrontierView
	finalizedHeight atomic.Uint64 // stored only under commitMu; lock-free loads
	_               [24]byte

	// Intrusive lock-free Treiber stack of retired views whose refcount reached 0
	// on a reader goroutine, paired with an idle-debounced TaskGroup closer so
	// active commits never contend with the closer on Pebble's DB mutex while
	// idle stores drain both pending QSBR views and readyClose promptly.
	readyClose      atomic.Pointer[FrontierView]
	lastPublishNano atomic.Int64 // monotonic ns since startTime (0 = no publish yet)
	activeWriters   atomic.Int32 // >0 while Add/Pop/PopTo/Commit is in flight
	hasPending      atomic.Bool  // true iff pending[0] or pending[1] non-empty
	startTime       time.Time
	closerTG        *common.TaskGroup
	closeNotify     chan struct{} // buffered(1), non-blocking wakeup for idleCloserLoop
	_               [12]byte

	// Per-P cache-line-padded two-phase reader acquire-section counters.
	slots [viewStripeCount]viewAcquireSlot

	// finalityTestHook is a test-only seam and is always nil in production.
	// In-package tests set it before sharing the store; SetFinalizedHeight
	// calls it at each finalityStage so tests can order a finality advance
	// against a concurrent commit without sleeping. Kept last so it does not
	// shift the padded hot fields above.
	finalityTestHook func(stage finalityStage, height uint64)
}

// finalityStage identifies where SetFinalizedHeight calls finalityTestHook.
type finalityStage uint8

const (
	// finalityStageLocking: past the lock-free no-op fast path, immediately
	// before commitMu.Lock.
	finalityStageLocking finalityStage = iota + 1
	// finalityStageDecided: holding commitMu, after the advance was applied
	// or ignored.
	finalityStageDecided
)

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
		engine:        engine,
		opts:          opts,
		lookupScratch: make([]byte, 0, 128),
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

	view := newFrontierView(s, s.height, s.hash, 0, engine.NewSnapshot(), opts.PreserveEmptyValues, opts.FullDelete)
	s.current = view
	s.frontierPtr.Store(view)
	s.startTime = time.Now()
	s.closeNotify = make(chan struct{}, 1)
	s.closerTG = common.NewTaskGroup(context.Background())
	s.closerTG.Go(s.idleCloserLoop)
	return s, nil
}

// Engine returns the underlying KVEngine backing s (used by sibling physical
// namespaces such as [0x10] smt-v1 StateTree; nil only when s is nil).
func (s *VersionedStore) Engine() KVEngine {
	if s == nil {
		return nil
	}
	return s.engine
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

// AcquireView returns the current committed FrontierView with its striped
// reference count incremented. Completely lock-free: zero mutexes and zero
// shared atomic cache-line bouncing across cores. Callers MUST call
// view.Release() once finished. Returns nil if the store has been closed.
func (s *VersionedStore) AcquireView() *FrontierView {
	if s.closedFlag.Load() {
		return nil
	}
	idx := acquireStripeIdx(viewStripeMask)
	slot := &s.slots[idx]
	var p uint64
	for {
		p = s.curPhase.Load() & 1
		slot.active[p].Add(1)
		if s.curPhase.Load()&1 == p {
			break
		}
		slot.active[p].Add(-1)
		if s.closedFlag.Load() {
			return nil
		}
	}
	v := s.frontierPtr.Load()
	if v != nil {
		v.stripes[idx].count.Add(1)
	}
	slot.active[p].Add(-1)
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
// ErrBelowFinalizedHeight, and ResetAll refuses while it is non-zero.
//
// The watermark moves to height iff FinalizedHeight() < height <= Height(),
// evaluated atomically under commitMu; every other call is a no-op that keeps
// the current watermark (spec model Law 19, vs_set_finalized). Together with
// Pop/PopTo/ResetAll never moving the frontier below the watermark, this keeps
// FinalizedHeight() <= Height() for as long as the store is open, so a
// finalized height always names a committed momentum (HashAtHeight succeeds
// for it).
//
// Advancement serializes on commitMu (LUP-210, #83). Pop, PopTo and ResetAll
// check the watermark and commit their batch inside one commitMu critical
// section, so an advance can never land between that check and that commit.
// It is ordered either before the rollback, which is then refused if it would
// cross the new watermark, or after the rollback has committed, in which case
// it is checked against the rolled-back height. A finality notification
// computed from a frontier that a rollback has since removed is therefore
// ignored: if PopTo(95) wins commitMu at height 100 with the watermark at 90,
// a waiting SetFinalizedHeight(98) leaves the watermark at 90 instead of
// finalizing a height that no longer exists.
//
// Lock order (OWNERSHIP.tsv): this takes only commitMu (rank L5), so callers
// may hold locks ordered before it, such as chainInsertMu (L1) or
// MomentumPool.opMu. commitMu is not reentrant and is not the leaf: mutations
// take HotStateCache shard locks (rank L6, the leaf) while holding it, and Add
// also calls the configurable VersionedOptions.KnownNewKey while holding it.
// Code that runs under commitMu, KnownNewKey predicates included, must not
// call SetFinalizedHeight or any mutating method on the same store.
func (s *VersionedStore) SetFinalizedHeight(height uint64) {
	// Lock-free no-op fast path: the watermark only ever grows, so a height at
	// or below an observed value can never become an advance. Duplicate and
	// stale finality notifications therefore never wait behind a commit.
	if height <= s.finalizedHeight.Load() {
		return
	}
	hook := s.finalityTestHook
	if hook != nil {
		hook(finalityStageLocking, height)
	}
	s.commitMu.Lock()
	// All writers of finalizedHeight and s.height hold commitMu, so this check
	// and store are atomic with respect to every rollback and commit.
	if height > s.finalizedHeight.Load() && height <= s.height {
		s.finalizedHeight.Store(height)
	}
	if hook != nil {
		hook(finalityStageDecided, height)
	}
	s.commitMu.Unlock()
}

// FinalizedHeight returns the current FinalityWatermark height via a lock-free
// atomic load. The value is monotonic, but outside commitMu it is only a
// snapshot: Pop, PopTo and ResetAll re-check it under commitMu before mutating.
// It is not loaded atomically with Height(), so a lock-free caller comparing
// the two must allow for a concurrent commit between the loads.
func (s *VersionedStore) FinalizedHeight() uint64 {
	return s.finalizedHeight.Load()
}

func (s *VersionedStore) allSlotsZero(phase uint64) bool {
	for i := range s.slots {
		if s.slots[i].active[phase].Load() != 0 {
			return false
		}
	}
	return true
}

// stepDrainPendingLocked advances the non-blocking 2-phase QSBR retirement
// state machine with ZERO spinning, yielding, or reader-side mutex contention.
// Caller must hold commitMu (or own exclusive writer state in Close).
func (s *VersionedStore) stepDrainPendingLocked(dst []*FrontierView) []*FrontierView {
	p := s.curPhase.Load() & 1
	other := p ^ 1

	if s.allSlotsZero(other) {
		if len(s.pending[other]) > 0 {
			dst = append(dst, s.pending[other]...)
			clear(s.pending[other])
			if cap(s.pending[other]) > pendingDrainHardLimit*2 {
				s.pending[other] = nil
			} else {
				s.pending[other] = s.pending[other][:0]
			}
		}
		if len(s.pending[p]) > 0 {
			s.curPhase.Store(other)
			if s.allSlotsZero(p) {
				dst = append(dst, s.pending[p]...)
				clear(s.pending[p])
				if cap(s.pending[p]) > pendingDrainHardLimit*2 {
					s.pending[p] = nil
				} else {
					s.pending[p] = s.pending[p][:0]
				}
			}
		}
	}
	s.hasPending.Store(len(s.pending[0]) > 0 || len(s.pending[1]) > 0)
	return dst
}

func (s *VersionedStore) signalCloser() {
	if s.closeNotify != nil {
		select {
		case s.closeNotify <- struct{}{}:
		default:
		}
	}
}

func (s *VersionedStore) stampWriterActivity() {
	now := int64(time.Since(s.startTime))
	if now <= 0 {
		now = 1
	}
	s.lastPublishNano.Store(now)
}

func (s *VersionedStore) beginWriter() {
	s.activeWriters.Add(1)
	s.stampWriterActivity()
}

func (s *VersionedStore) endWriter() {
	s.stampWriterActivity()
	s.activeWriters.Add(-1)
}

func (s *VersionedStore) quietRemaining() time.Duration {
	last := s.lastPublishNano.Load()
	if last == 0 {
		return 0
	}
	elapsed := time.Duration(int64(time.Since(s.startTime)) - last)
	if elapsed >= idleCloserQuietPeriod {
		return 0
	}
	return idleCloserQuietPeriod - elapsed
}

// drainIdleOnce performs one non-blocking idle reclamation pass: proves no
// writer is actively committing via activeWriters + commitMu.TryLock() +
// quietRemaining(), steps quiescent QSBR pending views under commitMu (retiring
// them outside commitMu), and drains readyClose. Returns (moreWork, contended).
func (s *VersionedStore) drainIdleOnce() (moreWork, contended bool) {
	if s.closedFlag.Load() {
		return false, false
	}
	if s.activeWriters.Load() > 0 {
		return true, true
	}
	if !s.commitMu.TryLock() {
		return true, true
	}
	if s.closed {
		s.commitMu.Unlock()
		return false, false
	}
	if s.activeWriters.Load() > 0 || s.quietRemaining() > 0 {
		s.commitMu.Unlock()
		return true, true
	}

	var buf [8]*FrontierView
	var toRetire []*FrontierView
	if s.hasPending.Load() {
		toRetire = s.stepDrainPendingLocked(buf[:0])
		if len(s.pending[0]) > 0 || len(s.pending[1]) > 0 {
			toRetire = s.stepDrainPendingLocked(toRetire)
		}
	}
	stillPending := len(s.pending[0]) > 0 || len(s.pending[1]) > 0
	s.commitMu.Unlock()

	for _, v := range toRetire {
		v.retire()
	}
	s.drainReadyClose()
	return stillPending || s.hasPending.Load() || s.readyClose.Load() != nil, false
}

// idleCloserLoop runs under s.closerTG (common.TaskGroup) and reclaims deferred
// readyClose/pending snapshots ONLY when no writer is active and the store has
// been quiet for at least idleCloserQuietPeriod, backing off (25ms -> 50ms ->
// 100ms) while writers are active so it never contends on Pebble's DB mutex.
func (s *VersionedStore) idleCloserLoop(ctx context.Context) {
	var timer *time.Timer
	var timerC <-chan time.Time
	retryDelay := idleCloserRetryPeriod
	stopTimer := func() {
		if timer != nil {
			if !timer.Stop() {
				select {
				case <-timer.C:
				default:
				}
			}
			timerC = nil
		}
	}
	armTimer := func(d time.Duration) {
		if timer == nil {
			timer = time.NewTimer(d)
		} else {
			if !timer.Stop() {
				select {
				case <-timer.C:
				default:
				}
			}
			timer.Reset(d)
		}
		timerC = timer.C
	}
	nextBackoff := func() time.Duration {
		d := retryDelay
		if retryDelay < idleCloserMaxRetryPeriod {
			retryDelay *= 2
			if retryDelay > idleCloserMaxRetryPeriod {
				retryDelay = idleCloserMaxRetryPeriod
			}
		}
		return d
	}
	defer stopTimer()

	for {
		select {
		case <-ctx.Done():
			return
		case <-s.closeNotify:
			if timerC == nil {
				if s.activeWriters.Load() > 0 {
					armTimer(nextBackoff())
					continue
				}
				rem := s.quietRemaining()
				if rem <= 0 {
					more, contended := s.drainIdleOnce()
					if contended {
						armTimer(nextBackoff())
					} else {
						retryDelay = idleCloserRetryPeriod
						if more {
							armTimer(retryDelay)
						}
					}
				} else {
					armTimer(rem)
				}
			}
		case <-timerC:
			timerC = nil
			if s.activeWriters.Load() > 0 {
				armTimer(nextBackoff())
				continue
			}
			rem := s.quietRemaining()
			if rem > 0 {
				armTimer(rem)
				continue
			}
			more, contended := s.drainIdleOnce()
			if contended {
				armTimer(nextBackoff())
			} else {
				retryDelay = idleCloserRetryPeriod
				if more {
					armTimer(retryDelay)
				}
			}
		}
	}
}

func (s *VersionedStore) pushReadyClose(v *FrontierView) {
	for {
		head := s.readyClose.Load()
		v.nextClose = head
		if s.readyClose.CompareAndSwap(head, v) {
			break
		}
	}
	s.signalCloser()
}

func (s *VersionedStore) drainReadyClose() {
	head := s.readyClose.Swap(nil)
	for head != nil {
		next := head.nextClose
		head.nextClose = nil
		if head.snap != nil {
			_ = head.snap.Close()
		}
		head = next
	}
}

func (s *VersionedStore) publishViewLocked(height uint64, hash types.Hash, epoch uint64) {
	s.stampWriterActivity()

	s.drainReadyClose()
	newView := newFrontierView(s, height, hash, epoch, s.engine.NewSnapshot(), s.opts.PreserveEmptyValues, s.opts.FullDelete)

	old := s.frontierPtr.Swap(newView)
	s.current = newView
	s.height = height
	s.hash = hash

	if old != nil {
		var buf [4]*FrontierView
		p := s.curPhase.Load() & 1
		s.pending[p] = append(s.pending[p], old)
		s.hasPending.Store(true)
		toRetire := s.stepDrainPendingLocked(buf[:0])
		for _, v := range toRetire {
			v.retire()
		}
		// P1-10: bound deferred-retirement backlog if an unusually long reader
		// preemption accumulated many views, without re-introducing unbounded
		// busy-yield stalls under oversubscription.
		if len(s.pending[0])+len(s.pending[1]) > pendingDrainSoftLimit {
			toRetire = s.stepDrainPendingLocked(buf[:0])
			for _, v := range toRetire {
				v.retire()
			}
			for attempts := 0; attempts < pendingMaxYieldAttempt && len(s.pending[0])+len(s.pending[1]) > pendingDrainHardLimit; attempts++ {
				runtime.Gosched()
				toRetire = s.stepDrainPendingLocked(buf[:0])
				for _, v := range toRetire {
					v.retire()
				}
			}
		}
		if len(s.pending[0]) > 0 || len(s.pending[1]) > 0 {
			s.signalCloser()
		}
	}
	s.drainReadyClose()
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

func (s *VersionedStore) heightKeyLocked(prefix byte, height uint64) []byte {
	s.heightKeyBuf[0] = prefix
	binary.BigEndian.PutUint64(s.heightKeyBuf[1:9], height)
	return s.heightKeyBuf[:]
}

func (s *VersionedStore) hashMetaKeyLocked(height uint64) []byte {
	s.hashMetaBuf[0] = PrefixMetadata
	s.hashMetaBuf[1] = 0x00
	s.hashMetaBuf[2] = 'h'
	binary.BigEndian.PutUint64(s.hashMetaBuf[3:11], height)
	return s.hashMetaBuf[:]
}

func (s *VersionedStore) hashHeightBytesLocked(hash types.Hash, height uint64) []byte {
	hh := (types.HashHeight{Hash: hash, Height: height}).Bytes()
	copy(s.hhBuf[:], hh[:])
	return s.hhBuf[:]
}

func (s *VersionedStore) pruneRollbackMetadata(dst KVBatch, height uint64) error {
	if s.opts.RollbackLimit == 0 {
		return nil
	}
	if height > s.opts.RollbackLimit {
		pruneH := height - s.opts.RollbackLimit
		if err := dst.Delete(s.heightKeyLocked(PrefixRollback, pruneH)); err != nil {
			return err
		}
	}
	// Retain heightHash for (height - RollbackLimit .. height) so popping all
	// RollbackLimit heights still recovers the boundary height's hash.
	if height > s.opts.RollbackLimit+1 {
		pruneHashH := height - s.opts.RollbackLimit - 1
		if err := dst.Delete(s.hashMetaKeyLocked(pruneHashH)); err != nil {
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
	physKey := append(s.writeKeyBuf[:0], PrefixFrontier)
	physKey = append(physKey, logicalKey...)
	if deleted {
		if s.opts.FullDelete || s.opts.PreserveEmptyValues {
			return dst.Delete(physKey)
		}
		return dst.Set(physKey, []byte{})
	}
	if s.opts.PreserveEmptyValues {
		tagged := append(s.writeValBuf[:0], frontierLiveTag)
		tagged = append(tagged, val...)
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
// to the current committed FrontierView snapshot into s.lookupScratch.
// Returned slice is valid until the next lookupFrontierLocked call (Patch.Put
// copies it immediately). Must be called under commitMu.
func (s *VersionedStore) lookupFrontierLocked(logicalKey []byte) ([]byte, bool, error) {
	if s.opts.HotCache != nil {
		if val, ok := s.opts.HotCache.GetInto(logicalKey, s.lookupScratch); ok {
			s.lookupScratch = val
			return val, true, nil
		}
	}
	val, ok, err := s.current.GetInto(logicalKey, s.lookupScratch)
	if err != nil || !ok {
		return nil, ok, err
	}
	s.lookupScratch = val
	return val, true, nil
}

// SidecarEntry describes one write-once [PrefixWitnessSidecar] || RelKey -> Value
// record committed atomically inside the same KVBatch as a height's frontier
// and patch writes without entering Momentum.ChangesHash or [0x77] rollbacks.
type SidecarEntry struct {
	RelKey []byte
	Value  []byte
}

// ErrInvalidSidecarKey is returned when a SidecarEntry carries an empty RelKey.
var ErrInvalidSidecarKey = errors.New("storage: empty witness sidecar key")

// Add commits height == currentHeight + 1 with forward patch p, computing and
// storing the exact inverse rollback patch [0x77], optional forward patch [0x66],
// updating HotStateCache deterministically, and publishing a new FrontierView.
func (s *VersionedStore) Add(height uint64, hash types.Hash, patch *Patch) error {
	return s.AddWithSidecars(height, hash, patch, nil)
}

// AddWithSidecars commits height == currentHeight + 1 identically to Add while
// atomically writing any [0x11] || entry.RelKey -> entry.Value witness sidecar
// records inside the exact same KVEngine batch prior to publishing FrontierView.
func (s *VersionedStore) AddWithSidecars(height uint64, hash types.Hash, patch *Patch, sidecars []SidecarEntry) error {
	for i := range sidecars {
		if len(sidecars[i].RelKey) == 0 {
			return ErrInvalidSidecarKey
		}
	}

	s.beginWriter()
	defer s.endWriter()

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
	knownNew := s.opts.KnownNewKey
	for _, e := range entries {
		if s.isEffectiveDelete(e) {
			oldVal, existed, err := s.lookupFrontierLocked(e.Key)
			if err != nil {
				return err
			}
			if existed {
				rollback.Put(e.Key, oldVal)
			}
			// Deleting a nonexistent key leaves prior state unchanged (no-op rollback).
			continue
		}
		if knownNew != nil && knownNew(e.Key) {
			rollback.Delete(e.Key)
			continue
		}
		oldVal, existed, err := s.lookupFrontierLocked(e.Key)
		if err != nil {
			return err
		}
		if existed {
			rollback.Put(e.Key, oldVal)
		} else {
			rollback.Delete(e.Key)
		}
	}

	batch := s.engine.NewBatch()
	defer batch.Close()

	for i := range sidecars {
		physKey := append(s.writeKeyBuf[:0], PrefixWitnessSidecar)
		physKey = append(physKey, sidecars[i].RelKey...)
		if err := batch.Set(physKey, sidecars[i].Value); err != nil {
			return err
		}
	}

	if err := s.applyFrontierPatch(batch, patch); err != nil {
		return err
	}
	if s.opts.StoreForwardPatches {
		if err := batch.Set(s.heightKeyLocked(PrefixPatch, height), patch.Dump()); err != nil {
			return err
		}
	}
	if err := batch.Set(s.heightKeyLocked(PrefixRollback, height), rollback.Dump()); err != nil {
		return err
	}
	if err := batch.Set(s.hashMetaKeyLocked(height), hash[:]); err != nil {
		return err
	}

	if err := s.pruneRollbackMetadata(batch, height); err != nil {
		return err
	}

	if err := batch.Set(metaFrontierKey, s.hashHeightBytesLocked(hash, height)); err != nil {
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
	s.beginWriter()
	defer s.endWriter()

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
	s.beginWriter()
	defer s.endWriter()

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
	rawHash, hCloser, hErr := s.engine.Get(s.hashMetaKeyLocked(height))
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

// popToLocked must be called with commitMu held. SetFinalizedHeight also takes
// commitMu, so the watermark checked here cannot advance before the rollback
// batch below commits (LUP-210).
func (s *VersionedStore) popToLocked(targetHeight uint64) error {
	if targetHeight < s.finalizedHeight.Load() {
		return ErrBelowFinalizedHeight
	}

	var coalescedRollback *Patch
	var targetHash types.Hash
	for h := s.height; h > targetHeight; h-- {
		rawRollback, closer, err := s.engine.Get(s.heightKeyLocked(PrefixRollback, h))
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
		if err := batch.Delete(s.heightKeyLocked(PrefixPatch, h)); err != nil {
			return err
		}
		if err := batch.Delete(s.heightKeyLocked(PrefixRollback, h)); err != nil {
			return err
		}
		if err := batch.Delete(s.hashMetaKeyLocked(h)); err != nil {
			return err
		}
	}

	if targetHeight == 0 {
		if err := batch.Delete(metaFrontierKey); err != nil {
			return err
		}
	} else {
		if err := batch.Set(metaFrontierKey, s.hashHeightBytesLocked(targetHash, targetHeight)); err != nil {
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

// RollbackPatchCheck validates a single height's inverse rollback patch raw
// bytes (already verified as canonical Patch.Dump() wire format) against its
// recorded hash curHash and immediate predecessor hash prevHash (ZeroHash when
// height == 1). rawPatch aliases the iterator buffer and must not be retained.
type RollbackPatchCheck func(height uint64, curHash, prevHash types.Hash, rawPatch []byte) error

// VerifyRollbackRange checks without mutating any state that the store holds
// every inverse rollback patch [PrefixRollback] for (targetHeight, Height()]
// with valid canonical patch encoding and every height-hash metadata record for
// [max(1, targetHeight), Height()-1] with valid 32-byte hashes.
//
// Callers (such as offline CLI rollback and dry-run verification) can invoke
// this before mutating the store to detect missing/pruned rollback history or
// corrupt patches atomically upfront.
func (s *VersionedStore) VerifyRollbackRange(ctx context.Context, targetHeight uint64) error {
	return s.VerifyRollbackRangeWithCheck(ctx, targetHeight, nil)
}

// VerifyRollbackRangeWithCheck runs VerifyRollbackRange and, when check is
// non-nil, invokes check in ascending height order for every height in
// (targetHeight, Height()] with its validated raw rollback patch and adjacent
// hashes (curHash, prevHash).
func (s *VersionedStore) VerifyRollbackRangeWithCheck(ctx context.Context, targetHeight uint64, check RollbackPatchCheck) error {
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return err
	}

	view := s.AcquireView()
	if view == nil {
		return ErrClosed
	}
	defer view.Release()

	if targetHeight > view.Height {
		return ErrHeightMismatch
	}
	if targetHeight < s.finalizedHeight.Load() {
		return ErrBelowFinalizedHeight
	}
	if targetHeight == view.Height {
		return nil
	}

	// Open rollback-patch iterator for [targetHeight+1, view.Height].
	rbLower := makeHeightKey(PrefixRollback, targetHeight+1)
	var rbUpper []byte
	if view.Height == math.MaxUint64 {
		rbUpper = []byte{PrefixRollback + 1}
	} else {
		u := makeHeightKey(PrefixRollback, view.Height+1)
		rbUpper = u[:]
	}

	rbIt, err := view.snap.NewIter(rbLower[:], rbUpper)
	if err != nil {
		return err
	}
	defer func() {
		if rbIt != nil {
			_ = rbIt.Close()
		}
	}()

	// Open height-hash metadata iterator for [max(1, targetHeight), view.Height-1]
	// when needed (every height in this range is required to restore metaFrontierKey
	// across chunked PopTo and to supply adjacent hashes to check).
	startHashH := targetHeight
	if startHashH == 0 {
		startHashH = 1
	}
	var hIt KVIterator
	var hStarted bool
	if startHashH < view.Height {
		hLower := makeHeightHashMetaKey(startHashH)
		hUpper := makeHeightHashMetaKey(view.Height)
		hIt, err = view.snap.NewIter(hLower[:], hUpper[:])
		if err != nil {
			return err
		}
		defer func() {
			if hIt != nil {
				_ = hIt.Close()
			}
		}()
	}

	nextHashMeta := func(wantH uint64) (types.Hash, error) {
		var ok bool
		if !hStarted {
			hStarted = true
			ok = hIt.First()
		} else {
			ok = hIt.Next()
		}
		for ok {
			k := hIt.Key()
			if len(k) == 11 && k[0] == PrefixMetadata && k[1] == 0x00 && k[2] == 'h' {
				got := binary.BigEndian.Uint64(k[3:11])
				if got != wantH {
					return types.ZeroHash, fmt.Errorf("%w: missing height hash metadata at height %d", ErrNotFound, wantH)
				}
				val := hIt.Value()
				if len(val) != types.HashSize {
					return types.ZeroHash, fmt.Errorf("%w: invalid height hash metadata at height %d (len=%d)", types.ErrInvalidHashLength, wantH, len(val))
				}
				var out types.Hash
				copy(out[:], val)
				return out, nil
			}
			ok = hIt.Next()
		}
		if err := hIt.Error(); err != nil {
			return types.ZeroHash, err
		}
		return types.ZeroHash, fmt.Errorf("%w: missing height hash metadata at height %d", ErrNotFound, wantH)
	}

	var prevHash types.Hash
	if targetHeight > 0 {
		prevHash, err = nextHashMeta(targetHeight)
		if err != nil {
			return err
		}
	}

	expected := targetHeight + 1
	wantCount := view.Height - targetHeight
	rbStarted := false
	for verified := uint64(0); verified < wantCount; verified++ {
		if verified&0x3ff == 0 {
			if err := ctx.Err(); err != nil {
				return err
			}
		}

		var ok bool
		if !rbStarted {
			rbStarted = true
			ok = rbIt.First()
		} else {
			ok = rbIt.Next()
		}
		var rawPatch []byte
		found := false
		for ok {
			k := rbIt.Key()
			if len(k) == 9 && k[0] == PrefixRollback {
				got := binary.BigEndian.Uint64(k[1:9])
				if got != expected {
					return fmt.Errorf("%w: missing rollback patch at height %d", ErrNotFound, expected)
				}
				rawPatch = rbIt.Value()
				found = true
				break
			}
			ok = rbIt.Next()
		}
		if !found {
			if err := rbIt.Error(); err != nil {
				return err
			}
			return fmt.Errorf("%w: missing rollback patch at height %d", ErrNotFound, expected)
		}

		if err := ValidatePatchBytes(rawPatch); err != nil {
			return fmt.Errorf("%w: corrupt rollback patch at height %d", err, expected)
		}

		var curHash types.Hash
		if expected == view.Height {
			curHash = view.Hash
		} else {
			curHash, err = nextHashMeta(expected)
			if err != nil {
				return err
			}
		}

		if check != nil {
			if err := check(expected, curHash, prevHash, rawPatch); err != nil {
				return err
			}
		}

		prevHash = curHash
		expected++
	}

	if err := rbIt.Error(); err != nil {
		return err
	}
	rbCloseErr := rbIt.Close()
	rbIt = nil
	if rbCloseErr != nil {
		return rbCloseErr
	}
	if hIt != nil {
		if err := hIt.Error(); err != nil {
			return err
		}
		hCloseErr := hIt.Close()
		hIt = nil
		if hCloseErr != nil {
			return hCloseErr
		}
	}
	return nil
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

	buf := borrowKeyBuf()
	buf[0] = PrefixMetadata
	buf[1] = 0x00
	buf[2] = 'h'
	binary.BigEndian.PutUint64(buf[3:11], height)
	raw, closer, err := view.snap.Get(buf[:11])
	releaseKeyBuf(buf)
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		return types.ZeroHash, err
	}
	var out types.Hash
	validLen := len(raw) == types.HashSize
	if validLen {
		copy(out[:], raw)
	}
	if closeErr := closer.Close(); closeErr != nil {
		return types.ZeroHash, closeErr
	}
	if !validLen {
		return types.ZeroHash, types.ErrInvalidHashLength
	}
	return out, nil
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

	nextEpoch := s.beginHotMutation()
	if s.opts.HotCache != nil {
		for _, k := range keys {
			s.opts.HotCache.Delete(k)
		}
	}
	s.publishViewLocked(s.height, s.hash, nextEpoch)
	s.endHotMutation(nextEpoch)
	return nil
}

// PruneFrontierEntry describes an obsolete logical frontier key to delete along
// with its current Value so the current frontier height's rollback patch
// ([0x77] || be_u64(s.height)) can restore Key -> Value on Pop / PopTo.
type PruneFrontierEntry struct {
	Key          []byte
	Value        []byte
	SupersededAt uint64 // deprecated: undo is always anchored to current frontier s.height
}

// PruneFrontierKeysWithUndo atomically deletes obsolete logical keys from the
// frontier AND anchors their restoration into the current frontier height
// s.height's on-disk rollback patch ([0x77] || be_u64(s.height)) in the same
// KVEngine batch (preserving any pre-existing entry in rollback[s.height]).
// Thus Pop / PopTo from s.height restores pruned keys immediately, while
// deeper PopTo past a key's creation height cleanly applies that height's
// rollback Delete(key).
func (s *VersionedStore) PruneFrontierKeysWithUndo(entries []PruneFrontierEntry) error {
	s.commitMu.Lock()
	defer s.commitMu.Unlock()

	if s.closed {
		return ErrClosed
	}
	if len(entries) == 0 {
		return nil
	}

	var frontierRollback *Patch
	if s.height > 0 {
		rawRollback, closer, err := s.engine.Get(s.heightKeyLocked(PrefixRollback, s.height))
		if err != nil {
			if closer != nil {
				_ = closer.Close()
			}
			if !errors.Is(err, ErrNotFound) {
				return err
			}
		} else {
			rollbackBytes := cloneBytes(rawRollback)
			if closeErr := closer.Close(); closeErr != nil {
				return closeErr
			}
			decoded, err := DecodePatch(rollbackBytes)
			if err != nil {
				return err
			}
			frontierRollback = decoded
		}
	}

	if frontierRollback != nil {
		for _, e := range entries {
			// Never overwrite an existing rollback entry at s.height (which
			// already captures the exact pre-s.height state of e.Key).
			if !frontierRollback.Has(e.Key) {
				frontierRollback.Put(e.Key, e.Value)
			}
		}
	}

	batch := s.engine.NewBatch()
	defer batch.Close()

	if frontierRollback != nil {
		dumped := frontierRollback.Dump()
		if dumped == nil {
			dumped = []byte{}
		}
		if err := batch.Set(s.heightKeyLocked(PrefixRollback, s.height), dumped); err != nil {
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

	if err := batch.DeleteRange([]byte{PrefixWitnessSidecar}, []byte{PrefixWitnessSidecar + 1}); err != nil {
		return err
	}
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

	nextEpoch := s.beginHotMutation()
	if s.opts.HotCache != nil {
		s.opts.HotCache.Clear()
	}
	s.publishViewLocked(0, types.ZeroHash, nextEpoch)
	s.endHotMutation(nextEpoch)
	return nil
}

// GetSidecar reads [PrefixWitnessSidecar] || relKey directly from this pinned
// MVCC FrontierView snapshot (lock-free, zero-alloc via PrefixedKVReader when
// supported by the underlying engine). Callers MUST close the returned Closer.
func (v *FrontierView) GetSidecar(relKey []byte) ([]byte, io.Closer, error) {
	if len(relKey) == 0 {
		return nil, nil, ErrInvalidSidecarKey
	}
	if v == nil || v.snap == nil || v.closedFlag.Load() {
		return nil, nil, ErrClosed
	}
	if v.prefReader != nil {
		return v.prefReader.GetPrefixed(PrefixWitnessSidecar, relKey)
	}
	buf := borrowKeyBuf()
	fullKey := append(buf[:0], PrefixWitnessSidecar)
	fullKey = append(fullKey, relKey...)
	raw, closer, err := v.snap.Get(fullKey)
	releaseKeyBuf(buf)
	return raw, closer, err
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
	if v == nil || v.snap == nil || v.closedFlag.Load() {
		return nil, ErrClosed
	}
	buf := borrowKeyBuf()
	buf[0] = prefix
	binary.BigEndian.PutUint64(buf[1:9], height)
	raw, closer, err := v.snap.Get(buf[:9])
	releaseKeyBuf(buf)
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		return nil, err
	}
	decoded, decErr := DecodePatch(raw)
	closeErr := closer.Close()
	if decErr != nil {
		return nil, decErr
	}
	if closeErr != nil {
		return nil, closeErr
	}
	return decoded, nil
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
	var raw []byte
	var closer io.Closer
	var err error
	if pr, ok := s.engine.(PrefixedKVReader); ok {
		raw, closer, err = pr.GetPrefixed(PrefixMetadata, key)
	} else {
		buf := borrowKeyBuf()
		fullKey := append(buf[:0], PrefixMetadata)
		fullKey = append(fullKey, key...)
		raw, closer, err = s.engine.Get(fullKey)
		releaseKeyBuf(buf)
	}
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
	fullKey := append(s.writeKeyBuf[:0], PrefixMetadata)
	fullKey = append(fullKey, key...)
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
	fullKey := append(s.writeKeyBuf[:0], PrefixMetadata)
	fullKey = append(fullKey, key...)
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
	old := s.frontierPtr.Swap(nil)
	s.current = nil
	s.commitMu.Unlock()

	// Deterministically stop and join the TaskGroup-managed idle closer goroutine
	// before Close()'s final synchronous drain so zero goroutines remain active
	// when Close() returns.
	if s.closerTG != nil {
		s.closerTG.Stop()
	}

	// After closed=true under commitMu, no writer can mutate s.pending and
	// closedFlag prevents any new reader from entering AcquireView slots.
	// Synchronously drain both phases so Snapshots.Count == 0 is deterministic.
	if old != nil {
		p := s.curPhase.Load() & 1
		s.pending[p] = append(s.pending[p], old)
	}
	var buf [8]*FrontierView
	for len(s.pending[0]) > 0 || len(s.pending[1]) > 0 {
		toRetire := s.stepDrainPendingLocked(buf[:0])
		for _, v := range toRetire {
			v.retire()
		}
		if len(s.pending[0]) > 0 || len(s.pending[1]) > 0 {
			runtime.Gosched()
		}
	}
	s.drainReadyClose()
	return nil
}

// -----------------------------------------------------------------------------
// Coalesced Multi-Height BatchCommitter (Stage-4 Sync Pipeline Group Commit)
// -----------------------------------------------------------------------------

type stagedHeight struct {
	height      uint64
	hash        types.Hash
	forwardDump []byte // serialized only when StoreForwardPatches == true
	rollback    *Patch
}

// BatchCommitter stages sequential heights (h+1 .. h+k) in memory and commits
// them in a single coalesced KVBatch, producing bit-identical frontier state,
// forward patches, rollback patches, metadata, and HotStateCache updates as
// committing each height individually via VersionedStore.Add.
type BatchCommitter struct {
	store         *VersionedStore
	baseView      *FrontierView
	startHeight   uint64
	startHash     types.Hash
	startSeq      uint64
	curHeight     uint64
	curHash       types.Hash
	staged        map[string]OverlayEntry
	sidecars      map[string][]byte
	heights       []stagedHeight
	lookupScratch []byte
	done          bool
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
		store:         s,
		baseView:      view,
		startHeight:   view.Height,
		startHash:     view.Hash,
		startSeq:      view.epoch,
		curHeight:     view.Height,
		curHash:       view.Hash,
		staged:        make(map[string]OverlayEntry, 64),
		lookupScratch: make([]byte, 0, 128),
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

// IsClosed reports whether bc can no longer be staged into or committed: it
// is nil, or Commit or Abort has already run and released the anchored
// snapshot.
func (bc *BatchCommitter) IsClosed() bool {
	return bc == nil || bc.done
}

// Base returns the (Hash, Height) of the committed frontier bc was anchored on
// by NewBatchCommitter, i.e. the parent of the first staged height. The anchor
// is fixed for bc's lifetime, so it is still the original anchor (not the new
// frontier) after Commit or Abort. A nil bc returns types.ZeroHashHeight.
func (bc *BatchCommitter) Base() types.HashHeight {
	if bc == nil {
		return types.ZeroHashHeight
	}
	return types.HashHeight{Hash: bc.startHash, Height: bc.startHeight}
}

// StagedIdentifiers returns the (Hash, Height) of every staged height in
// staging order, i.e. exactly the per-height hash metadata Commit would write.
// The slice is freshly allocated on each call, so callers may mutate it
// without affecting bc. It returns nil when nothing is staged, when bc is nil,
// or when bc is closed (Commit and Abort discard the staged heights).
func (bc *BatchCommitter) StagedIdentifiers() []types.HashHeight {
	if bc == nil || bc.done || len(bc.heights) == 0 {
		return nil
	}
	ids := make([]types.HashHeight, len(bc.heights))
	for i := range bc.heights {
		ids[i] = types.HashHeight{Hash: bc.heights[i].hash, Height: bc.heights[i].height}
	}
	return ids
}

// AnchoredOn reports whether bc is open and was anchored on exactly the
// committed frontier publication that view captures: the same VersionedStore,
// the same commit epoch (mutationSeq), and the same (Hash, Height). This is
// the precondition Commit itself enforces against the live store, so a caller
// holding a freshly acquired view (store.AcquireView()) can check it before
// doing any work that depends on Commit succeeding.
//
// Matching (Hash, Height) alone is not enough. A committer created on a
// different store at the same (Hash, Height) would commit to that other store,
// and a Pop followed by re-adding the identical momentum restores (Hash,
// Height) while bumping the epoch, so Commit would reject the committer. Every
// frontier publication on a store bumps its epoch, so a fresh view has the
// same epoch as bc's base only when nothing has been published since bc was
// anchored. A nil view, a nil bc, or a closed bc never matches.
func (bc *BatchCommitter) AnchoredOn(view *FrontierView) bool {
	if bc == nil || bc.done || view == nil {
		return false
	}
	return view.store == bc.store &&
		view.epoch == bc.startSeq &&
		view.Height == bc.startHeight &&
		view.Hash == bc.startHash
}

// BaseView returns the immutable MVCC FrontierView snapshot anchored when this
// BatchCommitter was created (nil after Commit/Abort). Callers MUST NOT call
// Release on the returned view (owned by BatchCommitter).
func (bc *BatchCommitter) BaseView() *FrontierView {
	if bc.done {
		return nil
	}
	return bc.baseView
}

func (bc *BatchCommitter) getFromBaseInto(logicalKey []byte) ([]byte, bool, error) {
	if bc.store.opts.HotCache != nil {
		if seq1 := bc.store.mutationSeq.Load(); seq1 == bc.startSeq && seq1&1 == 0 {
			if val, ok := bc.store.opts.HotCache.GetInto(logicalKey, bc.lookupScratch); ok {
				if bc.store.mutationSeq.Load() == bc.startSeq {
					bc.lookupScratch = val
					return val, true, nil
				}
			}
		}
	}
	val, ok, err := bc.baseView.GetInto(logicalKey, bc.lookupScratch)
	if err != nil || !ok {
		return nil, ok, err
	}
	bc.lookupScratch = val
	return val, true, nil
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
	val, ok, err := bc.getFromBaseInto(logicalKey)
	if err != nil || !ok {
		return nil, ok, err
	}
	return cloneBytes(val), true, nil
}

// Stage appends height == CurrentHeight()+1 with its forward patch, computing
// its exact per-height inverse rollback patch against cumulative staged state.
// Safe if the caller mutates patch after Stage returns.
func (bc *BatchCommitter) Stage(height uint64, hash types.Hash, patch *Patch) error {
	return bc.stageInternal(height, hash, patch, false)
}

// StageOwned appends height == CurrentHeight()+1 when the caller transfers
// read-only ownership of patch (will not mutate patch before Commit/Abort),
// avoiding redundant value cloning into the cumulative staged map.
func (bc *BatchCommitter) StageOwned(height uint64, hash types.Hash, patch *Patch) error {
	return bc.stageInternal(height, hash, patch, true)
}

func (bc *BatchCommitter) stageInternal(height uint64, hash types.Hash, patch *Patch, owned bool) error {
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
	knownNew := bc.store.opts.KnownNewKey
	for _, e := range entries {
		if bc.store.isEffectiveDelete(e) {
			if entry, inStaged := bc.staged[string(e.Key)]; inStaged {
				if !entry.Deleted {
					rollback.Put(e.Key, entry.Value)
				}
				continue
			}
			oldVal, existed, err := bc.getFromBaseInto(e.Key)
			if err != nil {
				return err
			}
			if existed {
				rollback.Put(e.Key, oldVal)
			}
			continue
		}
		if entry, inStaged := bc.staged[string(e.Key)]; inStaged {
			if entry.Deleted {
				rollback.Delete(e.Key)
			} else {
				rollback.Put(e.Key, entry.Value)
			}
			continue
		}
		if knownNew != nil && knownNew(e.Key) {
			rollback.Delete(e.Key)
			continue
		}
		oldVal, existed, err := bc.getFromBaseInto(e.Key)
		if err != nil {
			return err
		}
		if existed {
			rollback.Put(e.Key, oldVal)
		} else {
			rollback.Delete(e.Key)
		}
	}

	// Update cumulative staged frontier map after computing rollback.
	for _, e := range entries {
		kStr := string(e.Key)
		if bc.store.isEffectiveDelete(e) {
			bc.staged[kStr] = OverlayEntry{Value: nil, Deleted: true}
		} else if owned {
			bc.staged[kStr] = OverlayEntry{Value: e.Value, Deleted: false}
		} else {
			bc.staged[kStr] = OverlayEntry{Value: cloneBytes(e.Value), Deleted: false}
		}
	}

	var fwdDump []byte
	if bc.store.opts.StoreForwardPatches {
		fwdDump = patch.Dump()
	}
	bc.heights = append(bc.heights, stagedHeight{
		height:      height,
		hash:        hash,
		forwardDump: fwdDump,
		rollback:    rollback,
	})
	bc.curHeight = height
	bc.curHash = hash
	return nil
}

// StageSidecars stages [PrefixWitnessSidecar] || entry.RelKey -> entry.Value
// records to be written atomically inside Commit()'s coalesced KVBatch.
func (bc *BatchCommitter) StageSidecars(entries []SidecarEntry) error {
	if bc == nil || bc.done {
		return ErrClosed
	}
	if len(entries) == 0 {
		return nil
	}
	for i := range entries {
		if len(entries[i].RelKey) == 0 {
			return ErrInvalidSidecarKey
		}
	}
	if bc.sidecars == nil {
		bc.sidecars = make(map[string][]byte, len(entries))
	}
	for i := range entries {
		bc.sidecars[string(entries[i].RelKey)] = cloneBytes(entries[i].Value)
	}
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
	s.beginWriter()
	defer s.endWriter()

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

	if len(bc.sidecars) > 0 {
		scKeys := make([]string, 0, len(bc.sidecars))
		for k := range bc.sidecars {
			scKeys = append(scKeys, k)
		}
		slices.Sort(scKeys)
		for _, k := range scKeys {
			physKey := append(s.writeKeyBuf[:0], PrefixWitnessSidecar)
			physKey = append(physKey, k...)
			if err := batch.Set(physKey, bc.sidecars[k]); err != nil {
				return err
			}
		}
	}

	if err := s.applyFrontierPatch(batch, coalescedPatch); err != nil {
		return err
	}

	for i := range bc.heights {
		sh := &bc.heights[i]
		if s.opts.StoreForwardPatches {
			if err := batch.Set(s.heightKeyLocked(PrefixPatch, sh.height), sh.forwardDump); err != nil {
				return err
			}
		}
		if err := batch.Set(s.heightKeyLocked(PrefixRollback, sh.height), sh.rollback.Dump()); err != nil {
			return err
		}
		if err := batch.Set(s.hashMetaKeyLocked(sh.height), sh.hash[:]); err != nil {
			return err
		}
		if err := s.pruneRollbackMetadata(batch, sh.height); err != nil {
			return err
		}
	}

	if err := batch.Set(metaFrontierKey, s.hashHeightBytesLocked(bc.curHash, bc.curHeight)); err != nil {
		return err
	}

	if err := batch.Commit(s.opts.SyncWrites); err != nil {
		return err
	}

	// Release bc.baseView before publishing the new frontier so publishViewLocked
	// retires and closes the superseded snapshot synchronously (ensuring
	// Snapshots.Count == 1 immediately when Commit returns on an idle store).
	if bc.baseView != nil {
		bc.baseView.Release()
		bc.baseView = nil
	}

	nextEpoch := s.beginHotMutation()
	s.applyHotCachePatch(coalescedPatch)
	s.publishViewLocked(bc.curHeight, bc.curHash, nextEpoch)
	s.endHotMutation(nextEpoch)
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
		bc.baseView.releaseDirect()
		bc.baseView = nil
	}
	clear(bc.staged)
	bc.staged = nil
	clear(bc.sidecars)
	bc.sidecars = nil
	bc.heights = nil
}
