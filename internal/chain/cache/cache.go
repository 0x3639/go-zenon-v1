package cache

import (
	"encoding/binary"
	"errors"
	"math"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

const backfillBatchChunkSize = 256

// MomentumSource supplies canonical nom momentum metadata and forward patches
// during ChainCache startup Init backfill and divergence recovery.
type MomentumSource interface {
	FrontierHeight() uint64
	HashAtHeight(height uint64) (types.Hash, error)
	ForwardPatchAtHeight(height uint64) (*storage.Patch, error)
}

// ChainCache maintains height-versioned historical lookups for beneficiary
// fused QSR ([0x03, 0x00]), account cumulative ChainPlasma ([0x03, 0x01]), and
// spork state ([0x04, 0x00]) over a storage.VersionedStore with RollbackLimit=100
// and PreserveEmptyValues=true (spec/03 §4.2, spec/04 §3.2).
//
// Concurrency model (OWNERSHIP.tsv):
//   - Mutations (Init, Add, AddCoalescedBatch, Pop, PopTo, PruneAccountCache, Close) serialize on mu.
//   - Readers (GetBeneficiaryFusedQsr, GetChainPlasma, GetSporkRaw, GetAllSporksRaw,
//     Height, Hash, HashAt) acquire lock-free MVCC FrontierViews without taking mu.
type ChainCache struct {
	engine storage.KVEngine
	store  *storage.VersionedStore
	mu     sync.Mutex
	closed bool
}

// NewChainCache opens or initializes a ChainCache backed by engine.
func NewChainCache(engine storage.KVEngine) (*ChainCache, error) {
	if engine == nil {
		return nil, ErrNilEngine
	}
	store, err := storage.NewVersionedStore(engine, storage.VersionedOptions{
		FullDelete:          true,
		PreserveEmptyValues: true,
		StoreForwardPatches: false,
		RollbackLimit:       RollbackCacheSize,
	})
	if err != nil {
		return nil, err
	}
	return &ChainCache{
		engine: engine,
		store:  store,
	}, nil
}

// Height returns the current committed cache frontier height.
func (c *ChainCache) Height() uint64 {
	return c.store.Height()
}

// Hash returns the current committed cache frontier hash.
func (c *ChainCache) Hash() types.Hash {
	return c.store.Frontier().Hash
}

// HashAt returns the hash retained by ChainCache at height (within RollbackCacheSize
// of the frontier; returns types.ZeroHash for height 0).
func (c *ChainCache) HashAt(height uint64) (types.Hash, error) {
	return c.store.HashAtHeight(height)
}

// CoalescedCacheStep holds a sequential momentum height, hash, and forward
// nom MomentumStore patch to extract and stage inside AddCoalescedBatch.
type CoalescedCacheStep struct {
	Height uint64
	Hash   types.Hash
	Patch  *storage.Patch
}

// Add extracts cache mutations from nomPatch at height == Height()+1 and commits
// them atomically to the underlying VersionedStore.
func (c *ChainCache) Add(height uint64, hash types.Hash, nomPatch *storage.Patch) error {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.closed {
		return storage.ErrClosed
	}
	cachePatch, err := ExtractPatch(height, nomPatch)
	if err != nil {
		return err
	}
	return c.store.Add(height, hash, cachePatch)
}

// AddCoalescedBatch extracts cache mutations for each sequential step in order
// and commits all steps to VersionedStore in a single coalesced KVBatch.
func (c *ChainCache) AddCoalescedBatch(steps []CoalescedCacheStep) error {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.closed {
		return storage.ErrClosed
	}
	if len(steps) == 0 {
		return nil
	}

	bc, err := c.store.NewBatchCommitter()
	if err != nil {
		return err
	}
	defer bc.Abort()

	for _, step := range steps {
		if step.Height != bc.CurrentHeight()+1 {
			return storage.ErrHeightMismatch
		}
		cachePatch, err := ExtractPatch(step.Height, step.Patch)
		if err != nil {
			return err
		}
		if err := bc.Stage(step.Height, step.Hash, cachePatch); err != nil {
			return err
		}
	}
	return bc.Commit()
}

// Pop reverts the cache frontier by one momentum height.
func (c *ChainCache) Pop() error {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.closed {
		return storage.ErrClosed
	}
	return c.store.Pop()
}

// PopTo reverts the cache frontier down to targetHeight atomically.
func (c *ChainCache) PopTo(targetHeight uint64) error {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.closed {
		return storage.ErrClosed
	}
	return c.store.PopTo(targetHeight)
}

// Close releases the ChainCache's VersionedStore frontier view reference
// (idempotent; does not close the caller-owned KVEngine).
func (c *ChainCache) Close() error {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.closed {
		return nil
	}
	c.closed = true
	return c.store.Close()
}

// findValue reverse-searches keys under prefix for the newest entry whose
// trailing big-endian uint64 height is <= targetHeight. Never returns an entry
// with height > targetHeight.
func findValue(view *storage.FrontierView, prefix []byte, targetHeight uint64) ([]byte, bool, error) {
	it, err := view.NewPrefixIter(prefix)
	if err != nil {
		return nil, false, err
	}
	defer it.Close()

	var ok bool
	if targetHeight == math.MaxUint64 {
		ok = it.Last()
	} else {
		var seekBuf [64]byte
		seekKey := append(seekBuf[:0], prefix...)
		var hBuf [8]byte
		binary.BigEndian.PutUint64(hBuf[:], targetHeight+1)
		seekKey = append(seekKey, hBuf[:]...)
		ok = it.SeekLT(seekKey)
	}

	wantLen := len(prefix) + 8
	for ; ok; ok = it.Prev() {
		k := it.Key()
		if len(k) != wantLen {
			continue
		}
		h := binary.BigEndian.Uint64(k[len(prefix):])
		if h <= targetHeight {
			v := it.Value()
			if len(v) == 0 {
				return []byte{}, true, nil
			}
			cp := make([]byte, len(v))
			copy(cp, v)
			return cp, true, nil
		}
	}

	if err := it.Error(); err != nil {
		return nil, false, err
	}
	return nil, false, nil
}

// GetBeneficiaryFusedQsr returns the fused QSR amount for beneficiary addr at
// targetHeight (returning 0 if absent or if a zero-balance delete marker applies).
func (c *ChainCache) GetBeneficiaryFusedQsr(addr types.Address, height uint64) (common.Uint256, error) {
	view := c.store.AcquireView()
	if view == nil {
		return common.ZeroUint256(), storage.ErrClosed
	}
	defer view.Release()

	pref := BeneficiaryQsrPrefix(addr)
	val, found, err := findValue(view, pref[:], height)
	if err != nil || !found || len(val) == 0 {
		return common.ZeroUint256(), err
	}
	return common.FromBytes(val)
}

// GetChainPlasma returns the cumulative ChainPlasma spent by addr at height
// (returning 0 if absent or if an empty-slice zero-marker applies).
func (c *ChainCache) GetChainPlasma(addr types.Address, height uint64) (common.Uint256, error) {
	view := c.store.AcquireView()
	if view == nil {
		return common.ZeroUint256(), storage.ErrClosed
	}
	defer view.Release()

	pref := ChainPlasmaPrefix(addr)
	val, found, err := findValue(view, pref[:], height)
	if err != nil || !found || len(val) == 0 {
		return common.ZeroUint256(), err
	}
	return common.FromBytes(val)
}

// GetSporkRaw returns the ABI-packed SporkInfo bytes for spork id at height,
// reporting (nil, false, nil) if absent or overridden by a delete marker.
func (c *ChainCache) GetSporkRaw(id types.Hash, height uint64) ([]byte, bool, error) {
	view := c.store.AcquireView()
	if view == nil {
		return nil, false, storage.ErrClosed
	}
	defer view.Release()

	pref := SporkPrefix(id)
	val, found, err := findValue(view, pref[:], height)
	if err != nil || !found || len(val) == 0 {
		return nil, false, err
	}
	return val, true, nil
}

// GetAllSporksRaw returns the latest non-deleted raw SporkInfo bytes at or
// before height for every spork present in the cache.
func (c *ChainCache) GetAllSporksRaw(height uint64) (map[types.Hash][]byte, error) {
	view := c.store.AcquireView()
	if view == nil {
		return nil, storage.ErrClosed
	}
	defer view.Release()

	it, err := view.NewPrefixIter(PrefixSpork[:])
	if err != nil {
		return nil, err
	}
	defer it.Close()

	out := make(map[types.Hash][]byte)
	for ok := it.First(); ok; ok = it.Next() {
		k := it.Key()
		if len(k) != cacheKeyLenSporkHeight {
			continue
		}
		h := binary.BigEndian.Uint64(k[2+types.HashSize:])
		if h > height {
			continue
		}
		var id types.Hash
		copy(id[:], k[2:2+types.HashSize])
		v := it.Value()
		if len(v) == 0 {
			delete(out, id)
		} else {
			cp := make([]byte, len(v))
			copy(cp, v)
			out[id] = cp
		}
	}
	if err := it.Error(); err != nil {
		return nil, err
	}
	return out, nil
}

// pruneAccountCache deletes historical height entries <= ackHeight under prefix
// strictly preserving the single newest baseline entry <= ackHeight (entries[:len-1])
// and never touching entries > ackHeight or other prefixes (spec/04 §3.2, spec/09 §3.2).
// Each pruned entry's value is atomically recorded in the rollback patch of its
// superseding height so Pop / PopTo within RollbackCacheSize restores it cleanly.
func (c *ChainCache) pruneAccountCache(prefix []byte, ackHeight uint64) error {
	view := c.store.AcquireView()
	if view == nil {
		return storage.ErrClosed
	}
	it, err := view.NewPrefixIter(prefix)
	if err != nil {
		view.Release()
		return err
	}

	type rawHeightEntry struct {
		key    []byte
		val    []byte
		height uint64
	}
	wantLen := len(prefix) + 8
	var found []rawHeightEntry
	for ok := it.First(); ok; ok = it.Next() {
		k := it.Key()
		if len(k) != wantLen {
			continue
		}
		h := binary.BigEndian.Uint64(k[len(prefix):])
		if h > ackHeight {
			break
		}
		kc := make([]byte, len(k))
		copy(kc, k)
		v := it.Value()
		vc := make([]byte, len(v))
		copy(vc, v)
		found = append(found, rawHeightEntry{key: kc, val: vc, height: h})
	}
	iterErr := it.Error()
	closeErr := it.Close()
	view.Release()

	if iterErr != nil {
		return iterErr
	}
	if closeErr != nil {
		return closeErr
	}
	pruneCount := len(found) - 1
	if pruneCount <= 0 {
		return nil
	}

	pruneEntries := make([]storage.PruneFrontierEntry, pruneCount)
	for i := 0; i < pruneCount; i++ {
		var supH uint64
		if i+1 < len(found) {
			supH = found[i+1].height
		}
		pruneEntries[i] = storage.PruneFrontierEntry{
			Key:          found[i].key,
			Value:        found[i].val,
			SupersededAt: supH,
		}
	}
	return c.store.PruneFrontierKeysWithUndo(pruneEntries)
}

// PruneAccountCache prunes redundant historical entries <= ackHeight for addr
// across both BeneficiaryFusedQsr ([0x03, 0x00]) and ChainPlasma ([0x03, 0x01])
// while strictly preserving each prefix's newest baseline entry <= ackHeight
// and augmenting superseding rollback patches so Pop / PopTo within
// RollbackCacheSize remains rollback-safe.
func (c *ChainCache) PruneAccountCache(addr types.Address, ackHeight uint64) error {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.closed {
		return storage.ErrClosed
	}

	qsrPref := BeneficiaryQsrPrefix(addr)
	if err := c.pruneAccountCache(qsrPref[:], ackHeight); err != nil {
		return err
	}
	plasmaPref := ChainPlasmaPrefix(addr)
	return c.pruneAccountCache(plasmaPref[:], ackHeight)
}

// Init reconciles ChainCache against src at startup (spec/04 §3.2):
//  1. If cache height == 0: backfills 1 .. src.FrontierHeight().
//  2. If cache height > 0: walks backward up to RollbackCacheSize (100) heights
//     to locate the highest common ancestor with src; if found within <= 100
//     rollbacks, pops to that ancestor and backfills forward.
//  3. If divergence exceeds 100 heights (or a required rollback patch is absent),
//     wipes the cache cleanly via ResetAll() and rebuilds from height 1.
//  4. If backfilled > 0, invokes engine.Compact(nil, nil) strictly once (PR #344).
func (c *ChainCache) Init(src MomentumSource) (uint64, error) {
	if src == nil {
		return 0, ErrNilSource
	}

	c.mu.Lock()
	defer c.mu.Unlock()
	if c.closed {
		return 0, storage.ErrClosed
	}

	srcHeight := src.FrontierHeight()
	cacheHeight := c.store.Height()

	var ancestor uint64
	if cacheHeight > 0 {
		found := false
		startH := cacheHeight
		if srcHeight < startH {
			startH = srcHeight
		}
		var minReachable uint64
		if cacheHeight > RollbackCacheSize {
			minReachable = cacheHeight - RollbackCacheSize
		}

		if startH >= minReachable {
			for h := startH; ; h-- {
				if h == 0 {
					ancestor = 0
					found = true
					break
				}
				cacheHash, errC := c.store.HashAtHeight(h)
				if errC != nil && !errors.Is(errC, storage.ErrNotFound) {
					return 0, errC
				}
				srcHash, errS := src.HashAtHeight(h)
				if errS != nil {
					return 0, errS
				}
				if errC == nil && cacheHash == srcHash {
					ancestor = h
					found = true
					break
				}
				if h == minReachable {
					break
				}
			}
		}

		if found && ancestor < cacheHeight {
			if err := c.store.PopTo(ancestor); err != nil {
				if errors.Is(err, storage.ErrNotFound) {
					found = false
				} else {
					return 0, err
				}
			}
		}

		if !found {
			if err := c.store.ResetAll(); err != nil {
				return 0, err
			}
			ancestor = 0
		}
	}

	var backfilled uint64
	if srcHeight > ancestor {
		var err error
		backfilled, err = c.backfillLocked(src, ancestor+1, srcHeight)
		if err != nil {
			return backfilled, err
		}
	}

	if backfilled > 0 {
		if err := c.engine.Compact(nil, nil); err != nil {
			return backfilled, err
		}
	}
	return backfilled, nil
}

func (c *ChainCache) backfillLocked(src MomentumSource, fromHeight, toHeight uint64) (uint64, error) {
	var backfilled uint64
	h := fromHeight
	for h <= toHeight {
		bc, err := c.store.NewBatchCommitter()
		if err != nil {
			return backfilled, err
		}
		chunkEnd := h + backfillBatchChunkSize - 1
		if chunkEnd > toHeight {
			chunkEnd = toHeight
		}
		for cur := h; cur <= chunkEnd; cur++ {
			hash, err := src.HashAtHeight(cur)
			if err != nil {
				bc.Abort()
				return backfilled, err
			}
			nomPatch, err := src.ForwardPatchAtHeight(cur)
			if err != nil {
				bc.Abort()
				return backfilled, err
			}
			cachePatch, err := ExtractPatch(cur, nomPatch)
			if err != nil {
				bc.Abort()
				return backfilled, err
			}
			if err := bc.Stage(cur, hash, cachePatch); err != nil {
				bc.Abort()
				return backfilled, err
			}
		}
		if err := bc.Commit(); err != nil {
			return backfilled, err
		}
		backfilled += chunkEnd - h + 1
		h = chunkEnd + 1
	}
	return backfilled, nil
}
