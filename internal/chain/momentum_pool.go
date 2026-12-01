package chain

import (
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"sync"
	"sync/atomic"

	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// MomentumPool sentinel errors.
var (
	ErrNilMomentumTransaction  = errors.New("chain: nil momentum transaction")
	ErrUnknownActiveSpork      = errors.New("chain: unknown active spork enforced at momentum height")
	ErrMomentumNotFound        = errors.New("chain: momentum not found")
	ErrMomentumPoolClosed      = errors.New("chain: momentum pool closed")
	ErrCanonicalStateUncertain = errors.New("chain: canonical state uncertain after failed rollback")
)

// MomentumTransaction pairs a verified DetailedMomentum with its momentum state
// patch. Changes may either already include the momentum's own 3 SetFrontier
// keys ([0x00], [0x01]||hash, [0x02]||be_u64(h)) (as returned by
// MomentumStore.FullChanges()) OR omit them (as returned by
// MomentumStore.MomentumChanges()); AddMomentumTransaction guarantees all 3
// momentum SetFrontier keys are written canonically before committing.
type MomentumTransaction struct {
	Detailed *nom.DetailedMomentum
	Changes  *storage.Patch
}

// ChainEventListener receives committed momentum insert and rollback events.
// Callbacks are ALWAYS invoked outside MomentumPool locks (spec/02 §6
// Unlock-Before-Callback Law).
type ChainEventListener interface {
	InsertMomentum(m *nom.Momentum)
	DeleteMomentum(m *nom.Momentum)
}

// MomentumPoolConfig configures a MomentumPool instance.
type MomentumPoolConfig struct {
	NomStore        *storage.VersionedStore
	ChainCache      *cache.ChainCache
	SporkIndex      *SporkIndex
	TimestampIndex  *TimestampIndex
	DelegationIndex *DelegationIndex
	AccountPool     *AccountPool
	Params          *common.ProtocolParams
}

// MomentumPool coordinates canonical momentum commits, rollbacks, finality
// watermarks, fail-closed unknown-spork halting, lock-free MVCC readers, and
// index/cache/account-pool synchronization (spec/02 §6–7, spec/04 §3.2).
//
// Concurrency model (OWNERSHIP.tsv):
//   - insertMu (L1): pipeline-level write serialization acquired via AcquireInsert/ReleaseInsert.
//   - opMu: internal mutation lock serializing AddMomentumTransaction, Pop, RollbackTo, Close,
//     and historical (< frontier) [0x77] rollback-patch reconstruction in GetMomentumStoreAt.
//   - listenersMu (L2): copied under RLock and released BEFORE invoking listener callbacks.
//   - Frontier readers (GetFrontierMomentumStore, Frontier, Height, Hash, and the frontier
//     fast path of GetMomentumStoreAt) never acquire insertMu or opMu.
type MomentumPool struct {
	nomStore    *storage.VersionedStore
	chainCache  *cache.ChainCache
	sporkIdx    *SporkIndex
	timeIdx     *TimestampIndex
	delegIdx    *DelegationIndex
	accountPool *AccountPool
	params      *common.ProtocolParams

	insertMu sync.Mutex // L1: external pipeline lock (AcquireInsert / ReleaseInsert)
	opMu     sync.Mutex // internal mutation serializer (safe with or without AcquireInsert)
	closed   atomic.Bool

	listenersMu sync.RWMutex
	listeners   []ChainEventListener
}

// NewMomentumPool constructs a MomentumPool backed by cfg.NomStore and
// reconciles any nil or out-of-sync SporkIndex, TimestampIndex,
// DelegationIndex, and ChainCache against NomStore's committed frontier.
func NewMomentumPool(cfg MomentumPoolConfig) (*MomentumPool, error) {
	if cfg.NomStore == nil {
		return nil, ErrNilStore
	}
	params := cfg.Params
	if params == nil {
		params = common.AlphanetParams()
	}

	sporkIdx := cfg.SporkIndex
	if sporkIdx == nil {
		sporkIdx = NewSporkIndex(params)
	}
	timeIdx := cfg.TimestampIndex
	if timeIdx == nil {
		timeIdx = NewTimestampIndex()
	}
	delegIdx := cfg.DelegationIndex
	if delegIdx == nil {
		delegIdx = NewDelegationIndex()
	}

	view := cfg.NomStore.AcquireView()
	if view == nil {
		return nil, storage.ErrClosed
	}
	if view.Height == 0 {
		if sporkIdx.Height() > 0 || len(sporkIdx.AllSporks()) > 0 {
			if err := sporkIdx.RebuildFromStore(view); err != nil {
				view.Release()
				return nil, err
			}
		}
		if timeIdx.Height() > 0 {
			timeIdx.Reset()
		}
		delegIdx.Reset()
	} else {
		frontierHH := types.HashHeight{Hash: view.Hash, Height: view.Height}
		if sporkIdx.Identifier() != frontierHH {
			if err := sporkIdx.RebuildFromStore(view); err != nil {
				view.Release()
				return nil, err
			}
		}
		if timeIdx.Height() != view.Height {
			if err := timeIdx.RebuildFromReader(view, view.Height); err != nil {
				view.Release()
				return nil, err
			}
		}
		if delegIdx.Identifier() != frontierHH {
			if err := delegIdx.RebuildFromStore(view); err != nil {
				view.Release()
				return nil, err
			}
		}
		// Fail closed on startup if an unknown active spork is already enforced at frontier (spec/02 §7).
		if ok, unknownID := sporkIdx.GotAllActiveSporksImplemented(view.Height); !ok {
			h := view.Height
			view.Release()
			return nil, fmt.Errorf("%w: height=%d spork=%s", ErrUnknownActiveSpork, h, unknownID)
		}
	}
	view.Release()

	if cfg.ChainCache != nil {
		if cfg.ChainCache.Height() != cfg.NomStore.Height() || cfg.ChainCache.Hash() != cfg.NomStore.Frontier().Hash {
			if _, err := cfg.ChainCache.Init(&nomMomentumSource{store: cfg.NomStore}); err != nil {
				return nil, err
			}
		}
	}

	return &MomentumPool{
		nomStore:    cfg.NomStore,
		chainCache:  cfg.ChainCache,
		sporkIdx:    sporkIdx,
		timeIdx:     timeIdx,
		delegIdx:    delegIdx,
		accountPool: cfg.AccountPool,
		params:      params,
	}, nil
}

// AcquireInsert acquires the L1 pipeline write lock.
func (mp *MomentumPool) AcquireInsert() {
	mp.insertMu.Lock()
}

// ReleaseInsert releases the L1 pipeline write lock.
func (mp *MomentumPool) ReleaseInsert() {
	mp.insertMu.Unlock()
}

// RegisterListener registers l for momentum insert and delete notifications.
func (mp *MomentumPool) RegisterListener(l ChainEventListener) {
	if l == nil {
		return
	}
	mp.listenersMu.Lock()
	mp.listeners = append(mp.listeners, l)
	mp.listenersMu.Unlock()
}

// UnregisterListener removes l from the registered listeners list.
func (mp *MomentumPool) UnregisterListener(l ChainEventListener) {
	if l == nil {
		return
	}
	mp.listenersMu.Lock()
	for i := len(mp.listeners) - 1; i >= 0; i-- {
		if mp.listeners[i] == l {
			mp.listeners = append(mp.listeners[:i], mp.listeners[i+1:]...)
		}
	}
	mp.listenersMu.Unlock()
}

func (mp *MomentumPool) snapshotListeners() []ChainEventListener {
	mp.listenersMu.RLock()
	if len(mp.listeners) == 0 {
		mp.listenersMu.RUnlock()
		return nil
	}
	out := make([]ChainEventListener, len(mp.listeners))
	copy(out, mp.listeners)
	mp.listenersMu.RUnlock()
	return out
}

func (mp *MomentumPool) notifyInsert(m *nom.Momentum) {
	if m == nil {
		return
	}
	for _, l := range mp.snapshotListeners() {
		l.InsertMomentum(m.Copy())
	}
}

func (mp *MomentumPool) notifyDelete(m *nom.Momentum) {
	if m == nil {
		return
	}
	for _, l := range mp.snapshotListeners() {
		l.DeleteMomentum(m.Copy())
	}
}

// SporkIndex returns mp's height-indexed SporkIndex.
func (mp *MomentumPool) SporkIndex() *SporkIndex {
	return mp.sporkIdx
}

// TimestampIndex returns mp's in-memory TimestampIndex.
func (mp *MomentumPool) TimestampIndex() *TimestampIndex {
	return mp.timeIdx
}

// DelegationIndex returns mp's incrementally maintained DelegationIndex.
func (mp *MomentumPool) DelegationIndex() *DelegationIndex {
	return mp.delegIdx
}

// AccountPool returns mp's attached AccountPool (may be nil).
func (mp *MomentumPool) AccountPool() *AccountPool {
	return mp.accountPool
}

// ChainCache returns mp's attached ChainCache (may be nil).
func (mp *MomentumPool) ChainCache() *cache.ChainCache {
	return mp.chainCache
}

// Height returns the current committed frontier momentum height (lock-free).
func (mp *MomentumPool) Height() uint64 {
	return mp.nomStore.Height()
}

// Hash returns the current committed frontier momentum hash (lock-free).
func (mp *MomentumPool) Hash() types.Hash {
	return mp.nomStore.Frontier().Hash
}

// SetFinalizedHeight advances the monotonic FinalityWatermark on NomStore.
func (mp *MomentumPool) SetFinalizedHeight(height uint64) {
	mp.nomStore.SetFinalizedHeight(height)
}

// FinalizedHeight returns the current FinalityWatermark height.
func (mp *MomentumPool) FinalizedHeight() uint64 {
	return mp.nomStore.FinalizedHeight()
}

// Frontier returns the current committed frontier Momentum, or (nil, nil) if empty.
func (mp *MomentumPool) Frontier() (*nom.Momentum, error) {
	ms, release := mp.GetFrontierMomentumStore()
	if ms == nil {
		return nil, ErrMomentumPoolClosed
	}
	defer release()
	return ms.Frontier()
}

// GetFrontierMomentumStore acquires a lock-free MVCC FrontierView snapshot and
// returns a read-only MomentumStore along with its release function.
// Never acquires insertMu or opMu. Callers MUST call release() promptly.
func (mp *MomentumPool) GetFrontierMomentumStore() (*MomentumStore, func()) {
	if mp.closed.Load() {
		return nil, func() {}
	}
	view := mp.nomStore.AcquireView()
	if view == nil {
		return nil, func() {}
	}
	// Pass nil HotStateCache so pinned MVCC snapshots stay 100% isolated from
	// concurrent Add/Pop mutations on live HotStateCache.
	return NewMomentumStoreReaderWithIndexes(view, nil, mp.sporkIdx, mp.timeIdx, mp.delegIdx), view.Release
}

// GetMomentumStoreAt returns a read-only MomentumStore positioned at historical
// canonical momentum hh together with its release function.
//
// For hh matching the live frontier, returns the lock-free MVCC FrontierView
// directly. For an earlier canonical height, reconstructs the exact historical
// snapshot by applying inverse rollback patches [0x77] onto a read-only overlay
// over the pinned FrontierView without mutating NomStore.
func (mp *MomentumPool) GetMomentumStoreAt(hh types.HashHeight) (*MomentumStore, func(), error) {
	if mp.closed.Load() {
		return nil, func() {}, ErrMomentumPoolClosed
	}
	if hh.Height == 0 || hh.Hash == types.ZeroHash {
		return nil, func() {}, ErrMomentumNotFound
	}
	view := mp.nomStore.AcquireView()
	if view == nil {
		return nil, func() {}, ErrMomentumPoolClosed
	}

	if view.Height == hh.Height && view.Hash == hh.Hash {
		return NewMomentumStoreReaderWithIndexes(view, nil, mp.sporkIdx, mp.timeIdx, mp.delegIdx), view.Release, nil
	}
	view.Release()

	// Historical reconstruction (< frontier) serializes with opMu while reading
	// [0x77] rollback patches so a concurrent reorg cannot overwrite [0x77]
	// entries underneath the pinned FrontierView.
	mp.opMu.Lock()
	if mp.closed.Load() {
		mp.opMu.Unlock()
		return nil, func() {}, ErrMomentumPoolClosed
	}
	view = mp.nomStore.AcquireView()
	if view == nil {
		mp.opMu.Unlock()
		return nil, func() {}, ErrMomentumPoolClosed
	}
	if view.Height == hh.Height && view.Hash == hh.Hash {
		mp.opMu.Unlock()
		return NewMomentumStoreReaderWithIndexes(view, nil, mp.sporkIdx, mp.timeIdx, mp.delegIdx), view.Release, nil
	}

	liveMS := NewMomentumStoreReader(view, nil, nil, nil)
	canon, err := liveMS.IsCanonical(hh)
	if err != nil {
		mp.opMu.Unlock()
		view.Release()
		return nil, func() {}, err
	}
	if !canon {
		mp.opMu.Unlock()
		view.Release()
		return nil, func() {}, ErrMomentumNotFound
	}

	ov := storage.NewFlatOverlay(view, nil, nil)
	for h := view.Height; h > hh.Height; h-- {
		rb, err := mp.nomStore.GetRollbackPatch(h)
		if err != nil {
			mp.opMu.Unlock()
			view.Release()
			return nil, func() {}, fmt.Errorf("chain: reconstruct historical store at height %d (rollback %d): %w", hh.Height, h, err)
		}
		applyPatchToOverlay(ov, rb)
	}
	mp.opMu.Unlock()

	histMS := NewMomentumStoreReader(&overlayKVReader{ov: ov}, nil, nil, nil)
	histID, err := histMS.Identifier()
	if err != nil {
		view.Release()
		return nil, func() {}, err
	}
	if histID != hh {
		view.Release()
		return nil, func() {}, ErrMomentumNotFound
	}
	return histMS, view.Release, nil
}

// CoalescedMomentumItem holds one staged momentum and its complete frontier
// state patch (including Store Version Keys) for MomentumPool.CommitCoalescedBatch.
type CoalescedMomentumItem struct {
	Detailed  *nom.DetailedMomentum
	FullPatch *storage.Patch
}

// DeferredChainEvents captures MomentumPool and AccountPool listener
// notifications produced while L1 AcquireInsert() is held so callers can
// invoke Notify() strictly AFTER releasing L1 (Unlock-Before-Callback Law,
// spec/02 §6) and discard tentative side-chain notifications if a reorg rolls back.
type DeferredChainEvents struct {
	mp        *MomentumPool
	deleted   []*nom.Momentum
	inserted  []*nom.Momentum
	apBatches []accountDeletionBatch
}

// Append merges other's captured events into d. Safe on nil receiver or argument.
func (d *DeferredChainEvents) Append(other *DeferredChainEvents) {
	if d == nil || other == nil {
		return
	}
	if d.mp == nil {
		d.mp = other.mp
	}
	d.deleted = append(d.deleted, other.deleted...)
	d.apBatches = append(d.apBatches, other.apBatches...)
	d.inserted = append(d.inserted, other.inserted...)
}

// Notify delivers all captured DeleteMomentum, AccountPool deletion, and
// InsertMomentum notifications in order. Callers MUST NOT hold opMu or L1
// AcquireInsert(). Safe on nil receiver.
func (d *DeferredChainEvents) Notify() {
	if d == nil || d.mp == nil {
		return
	}
	for _, m := range d.deleted {
		d.mp.notifyDelete(m)
	}
	if d.mp.accountPool != nil && len(d.apBatches) > 0 {
		d.mp.accountPool.notifyDeletionBatches(d.apBatches)
	}
	for _, m := range d.inserted {
		d.mp.notifyInsert(m)
	}
}

// AddMomentumTransaction commits tx atomically at height == Height() + 1,
// updates SporkIndex, enforces fail-closed GotAllActiveSporksImplemented
// (immediately Pop()-ing back to h-1 on any unknown active spork; spec/04 §3.2),
// updates TimestampIndex and ChainCache, reconciles AccountPool, and notifies
// InsertMomentum listeners outside all locks.
func (mp *MomentumPool) AddMomentumTransaction(tx *MomentumTransaction) error {
	ev, err := mp.AddMomentumTransactionDeferred(tx)
	if err != nil {
		return err
	}
	ev.Notify()
	return nil
}

// AddMomentumTransactionDeferred performs the exact same atomic state commit as
// AddMomentumTransaction under opMu, returning DeferredChainEvents so callers
// holding L1 AcquireInsert() can fire listeners strictly after ReleaseInsert().
func (mp *MomentumPool) AddMomentumTransactionDeferred(tx *MomentumTransaction) (*DeferredChainEvents, error) {
	if tx == nil || tx.Detailed == nil || tx.Detailed.Momentum == nil {
		return nil, ErrNilMomentumTransaction
	}
	m := tx.Detailed.Momentum.Copy()
	if m.Height == 0 {
		return nil, ErrInvalidHeight
	}

	fullPatch, err := ensureMomentumFrontierPatch(m, tx.Changes)
	if err != nil {
		return nil, err
	}

	mp.opMu.Lock()
	if mp.closed.Load() {
		mp.opMu.Unlock()
		return nil, ErrMomentumPoolClosed
	}

	curFrontier := mp.nomStore.Frontier()
	curH := curFrontier.Height
	if m.Height != curH+1 {
		mp.opMu.Unlock()
		return nil, fmt.Errorf("%w: momentum height %d, want %d", storage.ErrHeightMismatch, m.Height, curH+1)
	}
	if m.PreviousHash != curFrontier.Hash {
		mp.opMu.Unlock()
		return nil, fmt.Errorf("%w: momentum previous hash %s != frontier hash %s", storage.ErrHeightMismatch, m.PreviousHash, curFrontier.Hash)
	}

	if err := mp.nomStore.Add(m.Height, m.Hash, fullPatch); err != nil {
		mp.opMu.Unlock()
		return nil, err
	}

	if err := mp.sporkIdx.ApplyPatch(m.Height, fullPatch); err != nil {
		rbErr := mp.rollbackNomAndIndexesLocked(curH)
		mp.opMu.Unlock()
		return nil, joinRollbackErr(err, rbErr)
	}

	if err := mp.delegIdx.ApplyPatch(m.Height, fullPatch); err != nil {
		rbErr := mp.rollbackNomAndIndexesLocked(curH)
		mp.opMu.Unlock()
		return nil, joinRollbackErr(err, rbErr)
	}

	// Fail-closed unknown spork guard (spec/02 §7, spec/04 §3.2):
	// if any active enforced spork at m.Height is absent from ImplementedSporks,
	// immediately Pop() m.Height back to m.Height-1 across all stores/indexes!
	if ok, unknownID := mp.sporkIdx.GotAllActiveSporksImplemented(m.Height); !ok {
		rbErr := mp.rollbackNomAndIndexesLocked(curH)
		mp.opMu.Unlock()
		orig := fmt.Errorf("%w: height=%d spork=%s", ErrUnknownActiveSpork, m.Height, unknownID)
		return nil, joinRollbackErr(orig, rbErr)
	}

	if err := mp.timeIdx.Append(m.Height, m.TimestampUnix); err != nil {
		rbErr := mp.rollbackNomAndIndexesLocked(curH)
		mp.opMu.Unlock()
		return nil, joinRollbackErr(err, rbErr)
	}

	if mp.chainCache != nil {
		if err := mp.chainCache.Add(m.Height, m.Hash, fullPatch); err != nil {
			rbErr := mp.rollbackNomAndIndexesLocked(curH)
			mp.opMu.Unlock()
			return nil, joinRollbackErr(err, rbErr)
		}
	}

	var apBatches []accountDeletionBatch
	if mp.accountPool != nil && len(tx.Detailed.AccountBlocks) > 0 {
		apBatches = mp.accountPool.reconcileMomentumCommitted(tx.Detailed.AccountBlocks)
	}

	mp.opMu.Unlock()

	return &DeferredChainEvents{
		mp:        mp,
		inserted:  []*nom.Momentum{m},
		apBatches: apBatches,
	}, nil
}

// CommitCoalescedBatch atomically commits a staged VersionedStore.BatchCommitter
// and updates SporkIndex, DelegationIndex, TimestampIndex, ChainCache, and
// AccountPool strictly under opMu (serializing cleanly with GetMomentumStoreAt
// and Close), returning DeferredChainEvents so callers invoke Notify() outside
// both opMu and L1 AcquireInsert() (Unlock-Before-Callback Law, spec/02 §6).
func (mp *MomentumPool) CommitCoalescedBatch(
	bc *storage.BatchCommitter,
	items []CoalescedMomentumItem,
) (*DeferredChainEvents, error) {
	if len(items) == 0 {
		return nil, nil
	}
	if bc == nil {
		return nil, ErrNilMomentumTransaction
	}
	if bc.Len() != len(items) {
		return nil, fmt.Errorf("%w: coalesced batch length %d != staged %d", storage.ErrHeightMismatch, len(items), bc.Len())
	}
	for i, item := range items {
		if item.Detailed == nil || item.Detailed.Momentum == nil {
			return nil, ErrNilMomentumTransaction
		}
		m := item.Detailed.Momentum
		if m.Height == 0 {
			return nil, ErrInvalidHeight
		}
		if i > 0 {
			prev := items[i-1].Detailed.Momentum
			if m.Height != prev.Height+1 || m.PreviousHash != prev.Hash {
				return nil, fmt.Errorf("%w: coalesced item %d does not extend %d", storage.ErrHeightMismatch, i, i-1)
			}
		}
	}

	mp.opMu.Lock()
	if mp.closed.Load() {
		mp.opMu.Unlock()
		return nil, ErrMomentumPoolClosed
	}

	curFrontier := mp.nomStore.Frontier()
	first := items[0].Detailed.Momentum
	if first.Height != curFrontier.Height+1 || first.PreviousHash != curFrontier.Hash {
		mp.opMu.Unlock()
		return nil, fmt.Errorf("%w: coalesced batch starts at (%d,%s), frontier (%d,%s)",
			storage.ErrHeightMismatch, first.Height, first.PreviousHash, curFrontier.Height, curFrontier.Hash)
	}

	if err := bc.Commit(); err != nil {
		mp.opMu.Unlock()
		return nil, err
	}

	inserted := make([]*nom.Momentum, 0, len(items))
	var allBlocks []*nom.AccountBlock
	for _, item := range items {
		m := item.Detailed.Momentum
		if err := mp.sporkIdx.ApplyPatch(m.Height, item.FullPatch); err != nil {
			mp.opMu.Unlock()
			return nil, errors.Join(ErrCanonicalStateUncertain, err)
		}
		if ok, unknownID := mp.sporkIdx.GotAllActiveSporksImplemented(m.Height); !ok {
			popErr := mp.nomStore.PopTo(curFrontier.Height)
			syncErr := mp.syncIndexesAfterPopLocked(curFrontier.Height)
			mp.opMu.Unlock()
			orig := fmt.Errorf("%w: height=%d spork=%s", ErrUnknownActiveSpork, m.Height, unknownID)
			return nil, joinRollbackErr(orig, errors.Join(popErr, syncErr))
		}
		if err := mp.delegIdx.ApplyPatch(m.Height, item.FullPatch); err != nil {
			mp.opMu.Unlock()
			return nil, errors.Join(ErrCanonicalStateUncertain, err)
		}
		if err := mp.timeIdx.Append(m.Height, m.TimestampUnix); err != nil {
			mp.opMu.Unlock()
			return nil, errors.Join(ErrCanonicalStateUncertain, err)
		}
		if mp.chainCache != nil {
			if err := mp.chainCache.Add(m.Height, m.Hash, item.FullPatch); err != nil {
				mp.opMu.Unlock()
				return nil, errors.Join(ErrCanonicalStateUncertain, err)
			}
		}
		if len(item.Detailed.AccountBlocks) > 0 {
			allBlocks = append(allBlocks, item.Detailed.AccountBlocks...)
		}
		inserted = append(inserted, m.Copy())
	}

	var apBatches []accountDeletionBatch
	if mp.accountPool != nil && len(allBlocks) > 0 {
		apBatches = mp.accountPool.reconcileMomentumCommitted(allBlocks)
	}

	mp.opMu.Unlock()

	return &DeferredChainEvents{
		mp:        mp,
		inserted:  inserted,
		apBatches: apBatches,
	}, nil
}

func joinRollbackErr(origErr, rbErr error) error {
	if rbErr == nil {
		return origErr
	}
	return errors.Join(ErrCanonicalStateUncertain, rbErr, origErr)
}

func (mp *MomentumPool) rollbackNomAndIndexesLocked(prevHeight uint64) error {
	if err := mp.nomStore.Pop(); err != nil {
		return err
	}
	view := mp.nomStore.AcquireView()
	if view == nil {
		return storage.ErrClosed
	}
	sporkErr := mp.sporkIdx.RollbackToView(view)
	delegErr := mp.delegIdx.RollbackToView(view)
	view.Release()
	mp.timeIdx.TruncateTo(prevHeight)
	return errors.Join(sporkErr, delegErr)
}

// Pop reverts the frontier momentum by 1 height, enforcing FinalityWatermark
// across NomStore, SporkIndex, TimestampIndex, and ChainCache, and notifying
// DeleteMomentum listeners outside all locks.
func (mp *MomentumPool) Pop() error {
	mp.opMu.Lock()
	if mp.closed.Load() {
		mp.opMu.Unlock()
		return ErrMomentumPoolClosed
	}

	curH := mp.nomStore.Height()
	if curH == 0 {
		mp.opMu.Unlock()
		return storage.ErrEmptyStore
	}
	if curH <= mp.nomStore.FinalizedHeight() {
		mp.opMu.Unlock()
		return storage.ErrBelowFinalizedHeight
	}

	popped, err := mp.loadMomentumAtLocked(curH)
	if err != nil {
		mp.opMu.Unlock()
		return err
	}

	if err := mp.nomStore.Pop(); err != nil {
		mp.opMu.Unlock()
		return err
	}

	targetH := curH - 1
	if err := mp.syncIndexesAfterPopLocked(targetH); err != nil {
		mp.opMu.Unlock()
		return errors.Join(ErrCanonicalStateUncertain, err)
	}
	mp.opMu.Unlock()

	mp.notifyDelete(popped)
	return nil
}

// RollbackTo reverts the canonical chain down to targetHeight, enforcing
// FinalityWatermark before mutating any state, synchronizing SporkIndex,
// TimestampIndex, and ChainCache, and notifying DeleteMomentum listeners in
// descending height order outside all locks.
func (mp *MomentumPool) RollbackTo(targetHeight uint64) error {
	ev, err := mp.RollbackToDeferred(targetHeight)
	if err != nil {
		return err
	}
	ev.Notify()
	return nil
}

// RollbackToDeferred performs the exact same canonical rollback as RollbackTo
// under opMu, returning DeferredChainEvents so callers holding L1 AcquireInsert()
// can fire listeners strictly after ReleaseInsert() or discard them if the
// rollback is subsequently reversed.
func (mp *MomentumPool) RollbackToDeferred(targetHeight uint64) (*DeferredChainEvents, error) {
	mp.opMu.Lock()
	if mp.closed.Load() {
		mp.opMu.Unlock()
		return nil, ErrMomentumPoolClosed
	}

	curH := mp.nomStore.Height()
	if targetHeight >= curH {
		mp.opMu.Unlock()
		return nil, nil
	}
	if targetHeight < mp.nomStore.FinalizedHeight() {
		mp.opMu.Unlock()
		return nil, storage.ErrBelowFinalizedHeight
	}

	popped := make([]*nom.Momentum, 0, curH-targetHeight)
	for h := curH; h > targetHeight; h-- {
		m, err := mp.loadMomentumAtLocked(h)
		if err != nil {
			mp.opMu.Unlock()
			return nil, err
		}
		popped = append(popped, m)
	}

	if err := mp.nomStore.PopTo(targetHeight); err != nil {
		mp.opMu.Unlock()
		return nil, err
	}

	if err := mp.syncIndexesAfterPopLocked(targetHeight); err != nil {
		mp.opMu.Unlock()
		return nil, errors.Join(ErrCanonicalStateUncertain, err)
	}
	mp.opMu.Unlock()

	return &DeferredChainEvents{
		mp:      mp,
		deleted: popped,
	}, nil
}

func (mp *MomentumPool) loadMomentumAtLocked(height uint64) (*nom.Momentum, error) {
	view := mp.nomStore.AcquireView()
	if view == nil {
		return nil, ErrMomentumPoolClosed
	}
	defer view.Release()
	ms := NewMomentumStoreReader(view, nil, nil, nil)
	return ms.ByHeight(height)
}

func (mp *MomentumPool) syncIndexesAfterPopLocked(targetHeight uint64) error {
	view := mp.nomStore.AcquireView()
	if view == nil {
		return ErrMomentumPoolClosed
	}
	sporkErr := mp.sporkIdx.RollbackToView(view)
	delegErr := mp.delegIdx.RollbackToView(view)
	view.Release()
	if err := errors.Join(sporkErr, delegErr); err != nil {
		return err
	}

	mp.timeIdx.TruncateTo(targetHeight)

	if mp.chainCache != nil {
		if err := mp.chainCache.PopTo(targetHeight); err != nil {
			if errors.Is(err, storage.ErrNotFound) {
				if _, initErr := mp.chainCache.Init(&nomMomentumSource{store: mp.nomStore}); initErr != nil {
					return initErr
				}
			} else {
				return err
			}
		}
	}
	return nil
}

// Close marks mp closed and releases underlying VersionedStore / ChainCache
// snapshot references idempotently (without closing caller-owned KVEngines).
func (mp *MomentumPool) Close() error {
	mp.opMu.Lock()
	defer mp.opMu.Unlock()
	if mp.closed.Swap(true) {
		return nil
	}
	var firstErr error
	if mp.chainCache != nil {
		if err := mp.chainCache.Close(); err != nil && firstErr == nil {
			firstErr = err
		}
	}
	if mp.nomStore != nil {
		if err := mp.nomStore.Close(); err != nil && firstErr == nil {
			firstErr = err
		}
	}
	return firstErr
}

// ensureMomentumFrontierPatch clones changes (or allocates an empty patch) and
// writes the momentum's 3 canonical Store Version Keys ([0x00], [0x01]||hash,
// [0x02]||be_u64(height)) so VersionedStore.Add always persists complete state.
func ensureMomentumFrontierPatch(m *nom.Momentum, changes *storage.Patch) (*storage.Patch, error) {
	p := storage.NewPatch()
	if changes != nil {
		p = changes.Clone()
	}

	momBytes, err := m.SerializeProto()
	if err != nil {
		return nil, err
	}
	hhBytes := nom.SerializeHashHeightProto(m.Identifier())

	var hashKey [1 + types.HashSize]byte
	hashKey[0] = PrefixHeightByHash
	copy(hashKey[1:], m.Hash[:])

	var heightVal [8]byte
	binary.BigEndian.PutUint64(heightVal[:], m.Height)

	var heightKey [9]byte
	heightKey[0] = PrefixEntryByHeight
	copy(heightKey[1:9], heightVal[:])

	p.Put([]byte{KeyFrontierIdentifier}, hhBytes)
	p.Put(hashKey[:], heightVal[:])
	p.Put(heightKey[:], momBytes)
	return p, nil
}

// nomMomentumSource adapts *storage.VersionedStore to cache.MomentumSource.
type nomMomentumSource struct {
	store *storage.VersionedStore
}

func (s *nomMomentumSource) FrontierHeight() uint64 {
	return s.store.Height()
}

func (s *nomMomentumSource) HashAtHeight(height uint64) (types.Hash, error) {
	return s.store.HashAtHeight(height)
}

func (s *nomMomentumSource) ForwardPatchAtHeight(height uint64) (*storage.Patch, error) {
	return s.store.GetForwardPatch(height)
}

// overlayKVReader adapts a *storage.FlatOverlay into a read-only storage.KVReader
// so reconstructed historical or uncommitted views cannot be mutated by callers.
type overlayKVReader struct {
	ov *storage.FlatOverlay
}

type nopCloser struct{}

func (nopCloser) Close() error { return nil }

var sharedNopCloser io.Closer = nopCloser{}

func (r *overlayKVReader) Get(key []byte) ([]byte, io.Closer, error) {
	val, ok, err := r.ov.Get(key)
	if err != nil {
		return nil, nil, err
	}
	if !ok {
		return nil, nil, storage.ErrNotFound
	}
	return val, sharedNopCloser, nil
}

func (r *overlayKVReader) NewIter(lower, upper []byte) (storage.KVIterator, error) {
	return r.ov.NewIter(lower, upper)
}
