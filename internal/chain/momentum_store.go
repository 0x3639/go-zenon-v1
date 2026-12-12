package chain

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"slices"
	"sync/atomic"

	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/storage/smt"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// MomentumStore logical key prefixes (under nom physical prefix 0x55; spec/03 §4.2).
// Top-level [0x00], [0x01], [0x02] are excluded from Momentum.ChangesHash;
// all keys under [0x03], [0x04], [0x05], [0x08], [0x09] (INCLUDING account
// SetFrontier keys [0x03]||addr||[0x00/0x01/0x02]) ARE included in Momentum.ChangesHash.
const (
	PrefixMomentumAccountStore        byte = 0x03 // [0x03] || addr[20] || acctKey
	PrefixMomentumAccountMailbox      byte = 0x04 // [0x04] || addr[20] || mboxKey
	PrefixMomentumBlockConfHeight     byte = 0x05 // [0x05] || blockHash[32] -> be_u64(momHeight) (8B)
	PrefixMomentumZnnBalance          byte = 0x08 // [0x08] || addr[20] -> 32B BE BigIntToBytes (32 zeros when 0!)
	PrefixMomentumAccountHeaderByHash byte = 0x09 // [0x09] || blockHash[32] -> AccountHeaderProto
)

// ErrHistoricalSporkStateUnavailable is returned when an acknowledgement recency
// check requires historical spork state at M < P on a MomentumStore whose
// SporkIndex, storeLoader, ChainCache, and canonical store cannot determine M's
// state, including an isolated overlay-only store (fail closed, P2-01/P2-16,
// LUP-142). It is a local error, never a validation verdict: the block must not
// pass, but its sender is not at fault.
var ErrHistoricalSporkStateUnavailable = errors.New("chain: historical spork state unavailable for acknowledgement check")

// cachedMomentumHeader pairs a canonical frontier (epoch, Hash, Height) with its
// decoded header-only Momentum (Content == nil) and optional immediate parent
// Dynamic Plasma resource prices. Scoping hits by the pinned FrontierView's
// monotonic commit epoch prevents a reader pinned before a Pop from serving
// stale Signature or price bytes if the same (Hash, Height) is re-added.
type cachedMomentumHeader struct {
	epoch          uint64
	hh             types.HashHeight
	hdr            *nom.Momentum
	hasParentPrice bool
	parentPF       uint64
	parentPW       uint64
}

// MomentumStore provides typed read and staged-write access to global Zenon
// momentum state (momentums, account stores, mailboxes, confirmation heights,
// cached ZNN balances, account headers, sporks, and timestamp binary search).
type MomentumStore struct {
	reader           storage.KVReader
	hot              *storage.HotStateCache
	overlay          *storage.FlatOverlay
	sporkIdx         *SporkIndex
	timeIdx          *TimestampIndex
	delegIdx         *DelegationIndex
	chainCache       *cache.ChainCache
	storeLoader      func(types.HashHeight) (*MomentumStore, func(), error)
	anchorTip        types.HashHeight
	canonStore       *storage.VersionedStore
	pinnedView       *storage.FrontierView
	witnesses        nom.WitnessReader
	witnessMem       *nom.WitnessMemStore
	stateTree        *smt.Tree
	extRevIdx        *ExternalEd25519RevealIndex
	keyCache         *ActiveKeyCache
	rollbackSeq      *atomic.Uint64
	frontierHdrCache *atomic.Pointer[cachedMomentumHeader]
	localFrontierHdr atomic.Pointer[cachedMomentumHeader]
	hdrCacheDisabled bool
}

// NewMomentumStoreReader constructs a read-only MomentumStore over reader
// (typically a *storage.FrontierView) with optional HotStateCache, SporkIndex,
// and TimestampIndex accelerators.
func NewMomentumStoreReader(
	reader storage.KVReader,
	hot *storage.HotStateCache,
	sporkIdx *SporkIndex,
	timeIdx *TimestampIndex,
) *MomentumStore {
	return NewMomentumStoreReaderWithIndexes(reader, hot, sporkIdx, timeIdx, nil)
}

// NewMomentumStoreReaderWithIndexes constructs a read-only MomentumStore over
// reader with optional HotStateCache, SporkIndex, TimestampIndex, and
// DelegationIndex accelerators.
func NewMomentumStoreReaderWithIndexes(
	reader storage.KVReader,
	hot *storage.HotStateCache,
	sporkIdx *SporkIndex,
	timeIdx *TimestampIndex,
	delegIdx *DelegationIndex,
) *MomentumStore {
	var wr nom.WitnessReader
	if sg, ok := reader.(nom.SidecarGetter); ok && sg != nil {
		wr = nom.NewSidecarGetterWitnessReader(sg)
	}
	return &MomentumStore{
		reader:    reader,
		hot:       hot,
		sporkIdx:  sporkIdx,
		timeIdx:   timeIdx,
		delegIdx:  delegIdx,
		witnesses: wr,
	}
}

// NewMomentumStoreOverlay constructs a writable MomentumStore backed by a
// momentum-level FlatOverlay (with optional SporkIndex and TimestampIndex).
func NewMomentumStoreOverlay(
	overlay *storage.FlatOverlay,
	sporkIdx *SporkIndex,
	timeIdx *TimestampIndex,
) *MomentumStore {
	return &MomentumStore{
		overlay:  overlay,
		sporkIdx: sporkIdx,
		timeIdx:  timeIdx,
	}
}

// ReadOnly reports whether ms forbids mutations.
func (ms *MomentumStore) ReadOnly() bool {
	return ms.overlay == nil
}

// Overlay returns the underlying momentum FlatOverlay when writable, or nil.
func (ms *MomentumStore) Overlay() *storage.FlatOverlay {
	return ms.overlay
}

// DelegationIndex returns the attached DelegationIndex accelerator, or nil.
func (ms *MomentumStore) DelegationIndex() *DelegationIndex {
	if ms == nil {
		return nil
	}
	return ms.delegIdx
}

// SetChainCache attaches an optional ChainCache accelerator for O(1) historical
// spork lookups at arbitrary acknowledged heights.
func (ms *MomentumStore) SetChainCache(cc *cache.ChainCache) {
	if ms == nil {
		return
	}
	ms.chainCache = cc
}

// ChainCache returns the attached ChainCache accelerator, or nil.
func (ms *MomentumStore) ChainCache() *cache.ChainCache {
	if ms == nil {
		return nil
	}
	return ms.chainCache
}

// SetStoreLoader attaches an optional historical/staged MomentumStore resolver
// (e.g. during Stage-4 coalesced sync before BatchCommitter.Commit).
func (ms *MomentumStore) SetStoreLoader(fn func(types.HashHeight) (*MomentumStore, func(), error)) {
	if ms == nil {
		return
	}
	ms.storeLoader = fn
}

// SetAnchorTip records the committed canonical tip (Hash, Height) of the
// underlying FrontierView from which a non-frontier historical MomentumStore
// was reconstructed, enabling O(1) SporkIndex / ChainCache historical spork
// lookups without linear rollback scans (P2-01/P2-16).
func (ms *MomentumStore) SetAnchorTip(hh types.HashHeight) {
	if ms == nil {
		return
	}
	ms.anchorTip = hh
}

// AnchorTip returns the anchored canonical tip recorded via SetAnchorTip, or
// types.ZeroHashHeight if unset.
func (ms *MomentumStore) AnchorTip() types.HashHeight {
	if ms == nil {
		return types.ZeroHashHeight
	}
	return ms.anchorTip
}

// SetCanonicalStore attaches the owning *storage.VersionedStore so pinned
// snapshots that fall >512 heights behind the canonical tip can verify
// canonicality in O(1) and query SporkIndex/ChainCache without linear rollback
// scans (P2-01/P2-16 Case B).
func (ms *MomentumStore) SetCanonicalStore(vs *storage.VersionedStore) {
	if ms == nil {
		return
	}
	ms.canonStore = vs
}

// SetPinnedView records the underlying pinned *storage.FrontierView held alive
// by a historical or wrapped MomentumStore so an abandoned non-canonical branch
// can still reconstruct its own historical spork state cleanly (P2-01/P2-16 Case C).
func (ms *MomentumStore) SetPinnedView(v *storage.FrontierView) {
	if ms == nil {
		return
	}
	ms.pinnedView = v
	if v != nil && ms.witnesses == nil {
		ms.witnesses = nom.NewSidecarGetterWitnessReader(v)
	}
}

// SetWitnessReader attaches a [0x11] WitnessReader to ms for transparent
// rehydration of stripped Version >= 2 AccountBlocks across GetAccountStore,
// WithReader, and WithAccountOverlay.
func (ms *MomentumStore) SetWitnessReader(r nom.WitnessReader) {
	if ms == nil {
		return
	}
	ms.witnesses = r
}

// WitnessReader returns ms's active WitnessReader (including any staged
// overlay witnesses on writable MomentumStores), or nil.
func (ms *MomentumStore) WitnessReader() nom.WitnessReader {
	if ms == nil {
		return nil
	}
	if ms.witnessMem != nil {
		return ms.witnessMem
	}
	if ms.witnesses != nil {
		return ms.witnesses
	}
	if pv := ms.resolvePinnedView(); pv != nil {
		return nom.NewSidecarGetterWitnessReader(pv)
	}
	return nil
}

// SetStateTree attaches an optional persistent smt-v1 Tree for O(|patch|)
// StateRoot staging in MomentumVM.
func (ms *MomentumStore) SetStateTree(tree *smt.Tree) {
	if ms == nil {
		return
	}
	ms.stateTree = tree
}

// StateTree returns the attached persistent smt-v1 Tree, or nil.
func (ms *MomentumStore) StateTree() *smt.Tree {
	if ms == nil {
		return nil
	}
	return ms.stateTree
}

// SetExternalRevealIndex attaches the owning MomentumPool's ExternalEd25519RevealIndex
// so MomentumVM can seed AuthRegistry[0x03] deterministically at H_spork10 Step 0 (D-5).
func (ms *MomentumStore) SetExternalRevealIndex(idx *ExternalEd25519RevealIndex) {
	if ms == nil {
		return
	}
	ms.extRevIdx = idx
}

// ExternalRevealIndex returns the attached ExternalEd25519RevealIndex, or nil.
func (ms *MomentumStore) ExternalRevealIndex() *ExternalEd25519RevealIndex {
	if ms == nil {
		return nil
	}
	return ms.extRevIdx
}

// SetActiveKeyCache attaches the 512 MiB sharded ActiveKeyCache holding
// pre-expanded PQ verifier keys (D-4, F-08).
func (ms *MomentumStore) SetActiveKeyCache(kc *ActiveKeyCache) {
	if ms == nil {
		return
	}
	ms.keyCache = kc
}

// ActiveKeyCache returns the attached ActiveKeyCache, or nil.
func (ms *MomentumStore) ActiveKeyCache() *ActiveKeyCache {
	if ms == nil {
		return nil
	}
	return ms.keyCache
}

// SetRollbackSeq attaches the owning MomentumPool's monotonic rollback seqlock
// counter (odd while a rollback is in flight, even at rest) so ChainCache spork
// reads can detect any concurrent rollback (including identical-branch ABA) and
// fall back cleanly to the pinned FrontierView.
func (ms *MomentumStore) SetRollbackSeq(seq *atomic.Uint64) {
	if ms == nil {
		return
	}
	ms.rollbackSeq = seq
}

func (ms *MomentumStore) resolvePinnedView() *storage.FrontierView {
	if ms == nil {
		return nil
	}
	if ms.pinnedView != nil {
		return ms.pinnedView
	}
	if v, ok := ms.reader.(*storage.FrontierView); ok {
		return v
	}
	return nil
}

// setFrontierHeaderCache attaches a shared content-addressed frontier header
// cache (owned by MomentumPool) so repeated FrontierHeader lookups across fresh
// FrontierView-backed MomentumStores avoid redundant protobuf decoding.
func (ms *MomentumStore) setFrontierHeaderCache(c *atomic.Pointer[cachedMomentumHeader]) {
	if ms == nil {
		return
	}
	ms.frontierHdrCache = c
}

// WithReader returns a read-only MomentumStore over reader that inherits ms's
// metadata accelerators (SporkIndex, TimestampIndex, DelegationIndex,
// ChainCache, storeLoader, anchorTip, canonStore, pinnedView, rollbackSeq) without
// inheriting ms's HotStateCache, FlatOverlay, or cached frontier headers (since
// an arbitrary replacement reader may mask or override momentum records).
// Callers overlaying only a single account's keys should use WithAccountOverlay,
// which preserves momentum keys and reuses the frontier header cache safely.
func (ms *MomentumStore) WithReader(reader storage.KVReader) *MomentumStore {
	if ms == nil {
		return NewMomentumStoreReader(reader, nil, nil, nil)
	}
	wr := ms.WitnessReader()
	if sg, ok := reader.(nom.SidecarGetter); ok && sg != nil {
		wr = nom.NewSidecarGetterWitnessReader(sg)
	}
	return &MomentumStore{
		reader:           reader,
		sporkIdx:         ms.sporkIdx,
		timeIdx:          ms.timeIdx,
		delegIdx:         ms.delegIdx,
		chainCache:       ms.chainCache,
		storeLoader:      ms.storeLoader,
		anchorTip:        ms.anchorTip,
		canonStore:       ms.canonStore,
		pinnedView:       ms.resolvePinnedView(),
		witnesses:        wr,
		stateTree:        ms.stateTree,
		extRevIdx:        ms.extRevIdx,
		keyCache:         ms.keyCache,
		rollbackSeq:      ms.rollbackSeq,
		hdrCacheDisabled: true,
	}
}

// WithAccountOverlay returns a read-only MomentumStore that redirects reads
// under [0x03]||addr to acctOverlay while delegating all other keys (including
// all momentum headers [0x00]/[0x02] and other accounts) to ms. Because
// momentum keys are preserved unchanged, read-only snapshot header caches are
// safely inherited.
func (ms *MomentumStore) WithAccountOverlay(addr types.Address, acctOverlay *storage.FlatOverlay) *MomentumStore {
	if ms == nil || acctOverlay == nil {
		return ms
	}
	ovReader := &accountOverrideKVReader{
		parent:      ms.KVReader(),
		addrPrefix:  AccountStorePrefix(addr),
		acctOverlay: acctOverlay,
	}
	child := ms.WithReader(ovReader)
	if !ms.hdrCacheDisabled && ms.overlay == nil {
		child.hdrCacheDisabled = false
		child.frontierHdrCache = ms.frontierHdrCache
		if c := ms.localFrontierHdr.Load(); c != nil {
			child.localFrontierHdr.Store(c)
		}
	}
	return child
}

// accountOverrideKVReader redirects reads under [0x03]||addr to an in-momentum
// per-account FlatOverlay while delegating all other keys to parent.
type accountOverrideKVReader struct {
	parent      storage.KVReader
	addrPrefix  [1 + types.AddressSize]byte
	acctOverlay *storage.FlatOverlay
}

func (r *accountOverrideKVReader) Get(key []byte) ([]byte, io.Closer, error) {
	if bytes.HasPrefix(key, r.addrPrefix[:]) {
		val, ok, err := r.acctOverlay.Get(key[len(r.addrPrefix):])
		if err != nil {
			return nil, nopCloser{}, err
		}
		if !ok {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		return val, nopCloser{}, nil
	}
	return r.parent.Get(key)
}

func (r *accountOverrideKVReader) NewIter(lower, upper []byte) (storage.KVIterator, error) {
	if len(lower) > 0 && len(upper) > 0 && bytes.Compare(lower, upper) >= 0 {
		return emptyIterator{}, nil
	}
	addrEnd := storage.PrefixUpperBound(r.addrPrefix[:])
	// Disjoint from [addrPrefix, addrEnd): delegate directly to parent.
	if (len(upper) > 0 && bytes.Compare(upper, r.addrPrefix[:]) <= 0) ||
		(len(addrEnd) > 0 && len(lower) > 0 && bytes.Compare(lower, addrEnd) >= 0) {
		return r.parent.NewIter(lower, upper)
	}
	// Fast path: range contained entirely within [addrPrefix, addrEnd).
	if bytes.HasPrefix(lower, r.addrPrefix[:]) && len(upper) > 0 && len(addrEnd) > 0 && bytes.Compare(upper, addrEnd) <= 0 {
		return r.newAccountIter(lower, upper, addrEnd)
	}

	// Cross-prefix range overlapping [addrPrefix, addrEnd): partition into up to
	// 3 disjoint ordered segments so ranges starting before or ending after
	// addrPrefix still observe overlay writes and deletes.
	segs := make([]concatIterSegment, 0, 3)
	closeSegs := func() {
		for _, s := range segs {
			_ = s.it.Close()
		}
	}

	if len(lower) == 0 || bytes.Compare(lower, r.addrPrefix[:]) < 0 {
		beforeIt, err := r.parent.NewIter(lower, r.addrPrefix[:])
		if err != nil {
			closeSegs()
			return nil, err
		}
		segs = append(segs, concatIterSegment{
			it:    beforeIt,
			lower: append([]byte(nil), lower...),
			upper: append([]byte(nil), r.addrPrefix[:]...),
		})
	}

	midLower := r.addrPrefix[:]
	if len(lower) > 0 && bytes.Compare(lower, r.addrPrefix[:]) > 0 {
		midLower = lower
	}
	midUpper := addrEnd
	if len(upper) > 0 && (len(addrEnd) == 0 || bytes.Compare(upper, addrEnd) < 0) {
		midUpper = upper
	}
	midIt, err := r.newAccountIter(midLower, midUpper, addrEnd)
	if err != nil {
		closeSegs()
		return nil, err
	}
	segs = append(segs, concatIterSegment{
		it:    midIt,
		lower: append([]byte(nil), midLower...),
		upper: append([]byte(nil), midUpper...),
	})

	if len(addrEnd) > 0 && (len(upper) == 0 || bytes.Compare(upper, addrEnd) > 0) {
		afterIt, err := r.parent.NewIter(addrEnd, upper)
		if err != nil {
			closeSegs()
			return nil, err
		}
		segs = append(segs, concatIterSegment{
			it:    afterIt,
			lower: append([]byte(nil), addrEnd...),
			upper: append([]byte(nil), upper...),
		})
	}

	if len(segs) == 1 {
		return segs[0].it, nil
	}
	return &concatKVIterator{segs: segs, cur: -1}, nil
}

func (r *accountOverrideKVReader) newAccountIter(lower, upper, addrEnd []byte) (storage.KVIterator, error) {
	relLower := lower[len(r.addrPrefix):]
	var relUpper []byte
	if len(upper) >= len(r.addrPrefix) && bytes.HasPrefix(upper, r.addrPrefix[:]) {
		relUpper = upper[len(r.addrPrefix):]
	} else if len(upper) > 0 && (len(addrEnd) == 0 || bytes.Compare(upper, addrEnd) < 0) {
		// Unreachable for valid bounds >= addrPrefix, defensive empty bound.
		return emptyIterator{}, nil
	}
	inner, err := r.acctOverlay.NewIter(relLower, relUpper)
	if err != nil {
		return nil, err
	}
	return &accountOverridePrefixIter{
		inner:  inner,
		prefix: r.addrPrefix[:],
		lower:  append([]byte(nil), lower...),
		upper:  append([]byte(nil), upper...),
	}, nil
}

type concatIterSegment struct {
	it    storage.KVIterator
	lower []byte
	upper []byte
}

type concatKVIterator struct {
	segs []concatIterSegment
	cur  int
}

func (c *concatKVIterator) First() bool {
	for i := range c.segs {
		if c.segs[i].it.First() {
			c.cur = i
			return true
		}
	}
	c.cur = -1
	return false
}

func (c *concatKVIterator) Last() bool {
	for i := len(c.segs) - 1; i >= 0; i-- {
		if c.segs[i].it.Last() {
			c.cur = i
			return true
		}
	}
	c.cur = -1
	return false
}

func (c *concatKVIterator) Next() bool {
	if c.cur < 0 || c.cur >= len(c.segs) {
		return false
	}
	if c.segs[c.cur].it.Next() {
		return true
	}
	for i := c.cur + 1; i < len(c.segs); i++ {
		if c.segs[i].it.First() {
			c.cur = i
			return true
		}
	}
	c.cur = -1
	return false
}

func (c *concatKVIterator) Prev() bool {
	if c.cur < 0 || c.cur >= len(c.segs) {
		return false
	}
	if c.segs[c.cur].it.Prev() {
		return true
	}
	for i := c.cur - 1; i >= 0; i-- {
		if c.segs[i].it.Last() {
			c.cur = i
			return true
		}
	}
	c.cur = -1
	return false
}

func (c *concatKVIterator) SeekGE(key []byte) bool {
	start := len(c.segs)
	for i := range c.segs {
		if len(c.segs[i].upper) == 0 || bytes.Compare(key, c.segs[i].upper) < 0 {
			start = i
			break
		}
	}
	for i := start; i < len(c.segs); i++ {
		var ok bool
		if i == start && (len(c.segs[i].lower) == 0 || bytes.Compare(key, c.segs[i].lower) >= 0) {
			ok = c.segs[i].it.SeekGE(key)
		} else {
			ok = c.segs[i].it.First()
		}
		if ok {
			c.cur = i
			return true
		}
	}
	c.cur = -1
	return false
}

func (c *concatKVIterator) SeekLT(key []byte) bool {
	start := -1
	for i := len(c.segs) - 1; i >= 0; i-- {
		if len(c.segs[i].lower) == 0 || bytes.Compare(key, c.segs[i].lower) > 0 {
			start = i
			break
		}
	}
	for i := start; i >= 0; i-- {
		var ok bool
		if i == start && (len(c.segs[i].upper) == 0 || bytes.Compare(key, c.segs[i].upper) <= 0) {
			ok = c.segs[i].it.SeekLT(key)
		} else {
			ok = c.segs[i].it.Last()
		}
		if ok {
			c.cur = i
			return true
		}
	}
	c.cur = -1
	return false
}

func (c *concatKVIterator) Valid() bool {
	return c.cur >= 0 && c.cur < len(c.segs) && c.segs[c.cur].it.Valid()
}

func (c *concatKVIterator) Key() []byte {
	if !c.Valid() {
		return nil
	}
	return c.segs[c.cur].it.Key()
}

func (c *concatKVIterator) Value() []byte {
	if !c.Valid() {
		return nil
	}
	return c.segs[c.cur].it.Value()
}

func (c *concatKVIterator) Error() error {
	for i := range c.segs {
		if err := c.segs[i].it.Error(); err != nil {
			return err
		}
	}
	return nil
}

func (c *concatKVIterator) Close() error {
	c.cur = -1
	var firstErr error
	for i := range c.segs {
		if err := c.segs[i].it.Close(); err != nil && firstErr == nil {
			firstErr = err
		}
	}
	return firstErr
}

type accountOverridePrefixIter struct {
	inner  storage.KVIterator
	prefix []byte
	lower  []byte
	upper  []byte
	keyBuf []byte
	valid  bool
}

func (it *accountOverridePrefixIter) currentFullKey() []byte {
	if !it.inner.Valid() {
		return nil
	}
	ik := it.inner.Key()
	it.keyBuf = append(it.keyBuf[:0], it.prefix...)
	it.keyBuf = append(it.keyBuf, ik...)
	return it.keyBuf
}

func (it *accountOverridePrefixIter) inBounds() bool {
	if !it.inner.Valid() {
		return false
	}
	k := it.currentFullKey()
	if len(it.lower) > 0 && bytes.Compare(k, it.lower) < 0 {
		return false
	}
	if len(it.upper) > 0 && bytes.Compare(k, it.upper) >= 0 {
		return false
	}
	return true
}

func (it *accountOverridePrefixIter) First() bool {
	if !it.inner.First() {
		it.valid = false
		return false
	}
	for it.inner.Valid() {
		k := it.currentFullKey()
		if len(it.lower) > 0 && bytes.Compare(k, it.lower) < 0 {
			it.inner.Next()
			continue
		}
		if len(it.upper) > 0 && bytes.Compare(k, it.upper) >= 0 {
			it.valid = false
			return false
		}
		it.valid = true
		return true
	}
	it.valid = false
	return false
}

func (it *accountOverridePrefixIter) Last() bool {
	if !it.inner.Last() {
		it.valid = false
		return false
	}
	for it.inner.Valid() {
		k := it.currentFullKey()
		if len(it.upper) > 0 && bytes.Compare(k, it.upper) >= 0 {
			it.inner.Prev()
			continue
		}
		if len(it.lower) > 0 && bytes.Compare(k, it.lower) < 0 {
			it.valid = false
			return false
		}
		it.valid = true
		return true
	}
	it.valid = false
	return false
}

func (it *accountOverridePrefixIter) Next() bool {
	if !it.valid {
		return false
	}
	if !it.inner.Next() {
		it.valid = false
		return false
	}
	it.valid = it.inBounds()
	return it.valid
}

func (it *accountOverridePrefixIter) Prev() bool {
	if !it.valid {
		return false
	}
	if !it.inner.Prev() {
		it.valid = false
		return false
	}
	it.valid = it.inBounds()
	return it.valid
}

func (it *accountOverridePrefixIter) SeekGE(key []byte) bool {
	if len(it.upper) > 0 && bytes.Compare(key, it.upper) >= 0 {
		it.valid = false
		return false
	}
	if len(it.lower) > 0 && bytes.Compare(key, it.lower) < 0 {
		key = it.lower
	}
	if !bytes.HasPrefix(key, it.prefix) {
		if bytes.Compare(key, it.prefix) < 0 {
			return it.First()
		}
		it.valid = false
		return false
	}
	if !it.inner.SeekGE(key[len(it.prefix):]) {
		it.valid = false
		return false
	}
	it.valid = it.inBounds()
	return it.valid
}

func (it *accountOverridePrefixIter) SeekLT(key []byte) bool {
	if len(it.lower) > 0 && bytes.Compare(key, it.lower) <= 0 {
		it.valid = false
		return false
	}
	if len(it.upper) > 0 && bytes.Compare(key, it.upper) > 0 {
		key = it.upper
	}
	if !bytes.HasPrefix(key, it.prefix) {
		if bytes.Compare(key, it.prefix) > 0 {
			return it.Last()
		}
		it.valid = false
		return false
	}
	if !it.inner.SeekLT(key[len(it.prefix):]) {
		it.valid = false
		return false
	}
	it.valid = it.inBounds()
	return it.valid
}

func (it *accountOverridePrefixIter) Valid() bool { return it.valid }
func (it *accountOverridePrefixIter) Key() []byte {
	if !it.valid {
		return nil
	}
	return it.keyBuf
}
func (it *accountOverridePrefixIter) Value() []byte {
	if !it.valid {
		return nil
	}
	return it.inner.Value()
}
func (it *accountOverridePrefixIter) Error() error { return it.inner.Error() }
func (it *accountOverridePrefixIter) Close() error {
	it.valid = false
	return it.inner.Close()
}

// KVReader returns a read-only storage.KVReader over ms's raw logical keyspace
// (respecting ms's FlatOverlay, HotStateCache, and underlying reader without
// decoding or re-encoding stored protobuf values).
func (ms *MomentumStore) KVReader() storage.KVReader {
	if ms == nil {
		return emptyKVReader{}
	}
	if ms.overlay == nil && ms.hot == nil && ms.reader != nil {
		return ms.reader
	}
	return &momentumStoreRawKVReader{ms: ms}
}

type emptyKVReader struct{}

func (emptyKVReader) Get([]byte) ([]byte, io.Closer, error) {
	return nil, nopCloser{}, storage.ErrNotFound
}

func (emptyKVReader) NewIter(_, _ []byte) (storage.KVIterator, error) {
	return emptyIterator{}, nil
}

type momentumStoreRawKVReader struct {
	ms *MomentumStore
}

func (r *momentumStoreRawKVReader) Get(key []byte) ([]byte, io.Closer, error) {
	if r == nil || r.ms == nil {
		return nil, nopCloser{}, storage.ErrNotFound
	}
	val, ok, err := r.ms.get(key)
	if err != nil {
		return nil, nopCloser{}, err
	}
	if !ok {
		return nil, nopCloser{}, storage.ErrNotFound
	}
	return val, nopCloser{}, nil
}

func (r *momentumStoreRawKVReader) NewIter(lower, upper []byte) (storage.KVIterator, error) {
	if r == nil || r.ms == nil {
		return emptyIterator{}, nil
	}
	return r.ms.newIter(lower, upper)
}

// HasStoreLoader reports whether ms has a custom storeLoader attached.
func (ms *MomentumStore) HasStoreLoader() bool {
	return ms != nil && ms.storeLoader != nil
}

// LoadStoreAt invokes ms's attached storeLoader for hh when present, returning
// (store, release, true, err). Returns (nil, nil, false, nil) when unset.
func (ms *MomentumStore) LoadStoreAt(hh types.HashHeight) (*MomentumStore, func(), bool, error) {
	if ms != nil && ms.storeLoader != nil {
		s, rel, err := ms.storeLoader(hh)
		return s, rel, true, err
	}
	return nil, nil, false, nil
}

// ComputePillarDelegations returns sorted active PillarDelegations for ms,
// using the lock-free DelegationIndex snapshot when ms is a read-only store
// matching the index's exact frontier (Height, Hash) and falling back to
// ComputePillarDelegationsFullScan otherwise.
func (ms *MomentumStore) ComputePillarDelegations() ([]types.PillarDelegation, error) {
	return ms.delegIdx.ComputePillarDelegations(ms)
}

// ComputePillarBackers returns the backer -> ZNN balance map for pillarName at
// ms, using the attached DelegationIndex on exact frontier match and falling
// back to ComputePillarBackersFullScan otherwise.
func (ms *MomentumStore) ComputePillarBackers(pillarName string) (map[types.Address]common.Uint256, error) {
	return ms.delegIdx.ComputePillarBackers(ms, pillarName)
}

func (ms *MomentumStore) get(key []byte) ([]byte, bool, error) {
	if ms.overlay != nil {
		return ms.overlay.Get(key)
	}
	if ms.hot != nil {
		if val, ok := ms.hot.Get(key); ok {
			return val, true, nil
		}
	}
	if ms.reader == nil {
		return nil, false, nil
	}
	raw, closer, err := ms.reader.Get(key)
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		if errors.Is(err, storage.ErrNotFound) {
			return nil, false, nil
		}
		return nil, false, err
	}
	out := make([]byte, len(raw))
	copy(out, raw)
	if closeErr := closer.Close(); closeErr != nil {
		return nil, false, closeErr
	}
	return out, true, nil
}

func (ms *MomentumStore) put(key, val []byte) error {
	if ms.overlay == nil {
		return ErrReadOnly
	}
	ms.overlay.Put(key, val)
	return nil
}

func (ms *MomentumStore) newIter(lower, upper []byte) (storage.KVIterator, error) {
	if ms.overlay != nil {
		return ms.overlay.NewIter(lower, upper)
	}
	if ms.reader != nil {
		return ms.reader.NewIter(lower, upper)
	}
	return emptyIterator{}, nil
}

// viewValue invokes fn on the raw value bytes for key without cloning when
// reading from a FrontierView, FlatOverlay, HotStateCache, or KVReader.
func (ms *MomentumStore) viewValue(key []byte, fn func([]byte) error) (bool, error) {
	if ms.overlay != nil {
		return ms.overlay.ViewValue(key, fn)
	}
	if ms.hot != nil {
		if ok, err := ms.hot.ViewValue(key, fn); ok {
			return true, err
		}
	}
	if ms.reader == nil {
		return false, nil
	}
	if view, ok := ms.reader.(*storage.FrontierView); ok && view != nil {
		return view.ViewValue(key, fn)
	}
	raw, closer, err := ms.reader.Get(key)
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		if errors.Is(err, storage.ErrNotFound) {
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

// Identifier returns the frontier momentum's (Hash, Height) from [0x00].
// Returns (ZeroHashHeight, nil) when the store is empty.
func (ms *MomentumStore) Identifier() (types.HashHeight, error) {
	var hh types.HashHeight
	ok, err := ms.viewValue(frontierIdentifierKey[:], func(raw []byte) error {
		var decErr error
		hh, decErr = nom.DecodeHashHeightProto(raw)
		if decErr != nil {
			return fmt.Errorf("%w: momentum frontier identifier: %v", ErrCorruptEncoding, decErr)
		}
		return nil
	})
	if err != nil || !ok {
		return types.ZeroHashHeight, err
	}
	return hh, nil
}

// Frontier returns the frontier Momentum, or (nil, nil) if empty.
func (ms *MomentumStore) Frontier() (*nom.Momentum, error) {
	hh, err := ms.Identifier()
	if err != nil || hh.Height == 0 {
		return nil, err
	}
	return ms.ByHeight(hh.Height)
}

// FrontierHeader returns the frontier Momentum with Content omitted (nil), or
// (nil, nil) if empty.
//
// On immutable MVCC snapshot stores (read-only FrontierView or WithAccountOverlay
// wrappers over one), the decoded header is memoized lock-free keyed by exact
// frontier (epoch, Hash, Height) so repeated hot-path callers (block verification,
// AccountPool admission, MomentumVM execution) pay zero Content decoding or
// full-momentum storage read overhead on high-TPS momentums.
//
// Callers MUST NOT mutate the returned *nom.Momentum and MUST NOT call
// ComputeHash() or SerializeProto() on it (both depend on Content and silently
// produce mismatched hashes/bytes when Content is omitted).
func (ms *MomentumStore) FrontierHeader() (*nom.Momentum, error) {
	hh, err := ms.Identifier()
	if err != nil || hh.Height == 0 {
		return nil, err
	}
	pv := ms.resolvePinnedView()
	cacheable := ms.overlay == nil && !ms.hdrCacheDisabled && pv != nil
	if cacheable {
		epoch := pv.Epoch()
		if c := ms.localFrontierHdr.Load(); c != nil && c.epoch == epoch && c.hh == hh {
			return c.hdr, nil
		}
		if ms.frontierHdrCache != nil {
			if c := ms.frontierHdrCache.Load(); c != nil && c.epoch == epoch && c.hh == hh {
				ms.localFrontierHdr.Store(c)
				return c.hdr, nil
			}
		}
	}
	hdr, err := ms.HeaderByHeight(hh.Height)
	if err != nil || hdr == nil {
		return hdr, err
	}
	if cacheable && hdr.Identifier() == hh {
		epoch := pv.Epoch()
		entry := &cachedMomentumHeader{epoch: epoch, hh: hh, hdr: hdr}
		ms.localFrontierHdr.Store(entry)
		if ms.frontierHdrCache != nil {
			if cur := ms.frontierHdrCache.Load(); cur == nil || epoch > cur.epoch || (epoch == cur.epoch && cur.hh != hh) {
				ms.frontierHdrCache.CompareAndSwap(cur, entry)
			}
		}
	}
	return hdr, nil
}

// FrontierParentPrices returns the active Dynamic Plasma (FusionPrice, WorkPrice)
// supplied by the immediate parent momentum (frontier.Height - 1) when
// frontier.Height > 1 and parent.Hash == frontier.PreviousHash.
//
// On immutable FrontierView-backed stores, the result is memoized lock-free
// alongside FrontierHeader() so high-TPS gossip admission never re-reads or
// decodes the parent momentum on every transaction (including inside
// AccountPool's write-locked admission path).
func (ms *MomentumStore) FrontierParentPrices() (pF, pW uint64, ok bool, err error) {
	hh, err := ms.Identifier()
	if err != nil || hh.Height <= 1 {
		return 0, 0, false, err
	}
	pv := ms.resolvePinnedView()
	cacheable := ms.overlay == nil && !ms.hdrCacheDisabled && pv != nil
	var epoch uint64
	if cacheable {
		epoch = pv.Epoch()
		if c := ms.localFrontierHdr.Load(); c != nil && c.epoch == epoch && c.hh == hh && c.hasParentPrice {
			return c.parentPF, c.parentPW, true, nil
		}
		if ms.frontierHdrCache != nil {
			if c := ms.frontierHdrCache.Load(); c != nil && c.epoch == epoch && c.hh == hh && c.hasParentPrice {
				ms.localFrontierHdr.Store(c)
				return c.parentPF, c.parentPW, true, nil
			}
		}
	}

	fm, err := ms.FrontierHeader()
	if err != nil || fm == nil || fm.Height <= 1 {
		return 0, 0, false, err
	}
	parent, err := ms.HeaderByHeight(fm.Height - 1)
	if err != nil || parent == nil || parent.Hash != fm.PreviousHash {
		return 0, 0, false, err
	}
	pF, pW = pow.ActivePrices(parent.Version, parent.NextFusionPrice, parent.NextWorkPrice)
	if cacheable && fm.Identifier() == hh {
		entry := &cachedMomentumHeader{
			epoch:          epoch,
			hh:             hh,
			hdr:            fm,
			hasParentPrice: true,
			parentPF:       pF,
			parentPW:       pW,
		}
		ms.localFrontierHdr.Store(entry)
		if ms.frontierHdrCache != nil {
			if cur := ms.frontierHdrCache.Load(); cur == nil || epoch > cur.epoch || (epoch == cur.epoch && (cur.hh != hh || !cur.hasParentPrice)) {
				ms.frontierHdrCache.CompareAndSwap(cur, entry)
			}
		}
	}
	return pF, pW, true, nil
}

// ByHeight returns the Momentum stored at [0x02] || be_u64(height),
// or (nil, nil) if absent or height == 0.
func (ms *MomentumStore) ByHeight(height uint64) (*nom.Momentum, error) {
	if height == 0 {
		return nil, nil
	}
	var key [9]byte
	key[0] = PrefixEntryByHeight
	binary.BigEndian.PutUint64(key[1:9], height)

	var m *nom.Momentum
	ok, err := ms.viewValue(key[:], func(raw []byte) error {
		var decErr error
		m, decErr = nom.DeserializeMomentumProto(raw)
		if decErr != nil {
			return fmt.Errorf("%w: momentum height %d: %v", ErrCorruptEncoding, height, decErr)
		}
		return nil
	})
	if err != nil || !ok {
		return nil, err
	}
	return m, nil
}

// HeaderByHeight returns the Momentum stored at [0x02] || be_u64(height) with
// Content omitted (nil), or (nil, nil) if absent or height == 0.
//
// Callers MUST NOT call ComputeHash() or SerializeProto() on the returned
// header-only *nom.Momentum (both depend on Content and silently produce
// mismatched hashes/bytes when Content is omitted).
func (ms *MomentumStore) HeaderByHeight(height uint64) (*nom.Momentum, error) {
	if height == 0 {
		return nil, nil
	}
	var key [9]byte
	key[0] = PrefixEntryByHeight
	binary.BigEndian.PutUint64(key[1:9], height)

	var m *nom.Momentum
	ok, err := ms.viewValue(key[:], func(raw []byte) error {
		var decErr error
		m, decErr = nom.DeserializeMomentumHeaderProto(raw)
		if decErr != nil {
			return fmt.Errorf("%w: momentum height %d: %v", ErrCorruptEncoding, height, decErr)
		}
		return nil
	})
	if err != nil || !ok {
		return nil, err
	}
	return m, nil
}

// ByHash looks up the momentum height at [0x01] || hash[32] and returns the
// corresponding Momentum, or (nil, nil) if absent.
func (ms *MomentumStore) ByHash(hash types.Hash) (*nom.Momentum, error) {
	h, ok, err := ms.heightByHash(hash)
	if err != nil || !ok {
		return nil, err
	}
	return ms.ByHeight(h)
}

// HeaderByHash looks up the momentum height at [0x01] || hash[32] and returns
// the corresponding header-only Momentum (Content == nil), or (nil, nil) if absent.
//
// Callers MUST NOT call ComputeHash() or SerializeProto() on the returned value.
func (ms *MomentumStore) HeaderByHash(hash types.Hash) (*nom.Momentum, error) {
	h, ok, err := ms.heightByHash(hash)
	if err != nil || !ok {
		return nil, err
	}
	return ms.HeaderByHeight(h)
}

func (ms *MomentumStore) heightByHash(hash types.Hash) (uint64, bool, error) {
	var key [1 + types.HashSize]byte
	key[0] = PrefixHeightByHash
	copy(key[1:], hash[:])

	raw, ok, err := ms.get(key[:])
	if err != nil || !ok {
		return 0, false, err
	}
	if len(raw) != 8 {
		return 0, false, fmt.Errorf("%w: momentum height-by-hash len=%d", ErrCorruptEncoding, len(raw))
	}
	h := binary.BigEndian.Uint64(raw)
	if h == 0 {
		return 0, false, fmt.Errorf("%w: momentum height-by-hash stored zero height", ErrCorruptEncoding)
	}
	return h, true, nil
}

// IsCanonical reports whether hh refers to a canonical momentum present in ms
// at exact (Hash, Height) <= frontier height.
func (ms *MomentumStore) IsCanonical(hh types.HashHeight) (bool, error) {
	if hh.Height == 0 || hh.Hash == types.ZeroHash {
		return false, nil
	}
	frontier, err := ms.Identifier()
	if err != nil {
		return false, err
	}
	if hh.Height > frontier.Height {
		return false, nil
	}
	var key [1 + types.HashSize]byte
	key[0] = PrefixHeightByHash
	copy(key[1:], hh.Hash[:])

	raw, ok, err := ms.get(key[:])
	if err != nil || !ok {
		return false, err
	}
	if len(raw) != 8 {
		return false, fmt.Errorf("%w: momentum height-by-hash len=%d", ErrCorruptEncoding, len(raw))
	}
	storedHeight := binary.BigEndian.Uint64(raw)
	return storedHeight == hh.Height, nil
}

// GetMomentumBeforeTime returns the highest canonical momentum m in ms whose
// timestamp is STRICTLY less than tUnix (m.TimestampUnix < tUnix, NEVER <=;
// spec/04 §2.4, spec/09 §3.4). Uses O(log H) RAM TimestampIndex when available
// and verifies the boundary against ms's own MVCC snapshot before returning,
// falling back to exact store binary search on any fork/snapshot divergence.
func (ms *MomentumStore) GetMomentumBeforeTime(tUnix uint64) (*nom.Momentum, error) {
	hh, err := ms.Identifier()
	if err != nil || hh.Height == 0 {
		return nil, err
	}
	if ms.timeIdx != nil && ms.overlay == nil {
		h, ok, frontierMatched := ms.timeIdx.GetHeightBeforeTimeForFrontier(tUnix, hh)
		if ok {
			m, err := ms.ByHeight(h)
			if err != nil {
				return nil, err
			}
			if m != nil && m.TimestampUnix < tUnix {
				if frontierMatched || h == hh.Height {
					return m, nil
				}
				nextM, err := ms.HeaderByHeight(h + 1)
				if err != nil {
					return nil, err
				}
				if nextM != nil && nextM.TimestampUnix >= tUnix {
					return m, nil
				}
			}
		} else if frontierMatched {
			return nil, nil
		} else {
			m1, err := ms.HeaderByHeight(1)
			if err != nil {
				return nil, err
			}
			if m1 != nil && m1.TimestampUnix >= tUnix {
				return nil, nil
			}
		}
	}
	return ms.getMomentumBeforeTimeByStore(tUnix, hh.Height)
}

func (ms *MomentumStore) getMomentumBeforeTimeByStore(tUnix uint64, maxHeight uint64) (*nom.Momentum, error) {
	lo := uint64(1)
	hi := maxHeight
	var bestHeight uint64
	for lo <= hi {
		mid := lo + (hi-lo)/2
		m, err := ms.HeaderByHeight(mid)
		if err != nil {
			return nil, err
		}
		if m == nil {
			return nil, fmt.Errorf("%w: missing momentum at height %d", ErrCorruptEncoding, mid)
		}
		if m.TimestampUnix < tUnix {
			bestHeight = mid
			lo = mid + 1
		} else {
			hi = mid - 1
		}
	}
	if bestHeight == 0 {
		return nil, nil
	}
	return ms.ByHeight(bestHeight)
}

// GetAccountStore returns an AccountStore scoped to [0x03] || addr[20].
// Read-only when ms is read-only; writable into ms's overlay when ms is writable.
func (ms *MomentumStore) GetAccountStore(addr types.Address) *AccountStore {
	pref := AccountStorePrefix(addr)
	if ms.overlay != nil {
		as := NewAccountStorePrefixedOverlay(addr, ms.overlay, pref[:])
		if ms.witnessMem == nil {
			ms.witnessMem = nom.NewWitnessMemStore(ms.WitnessReader())
		}
		as.setSharedWitnessMem(ms.witnessMem)
		return as
	}
	as := NewAccountStoreReader(addr, ms.reader, ms.hot, pref[:])
	if as.witnesses == nil {
		as.SetWitnessReader(ms.WitnessReader())
	}
	return as
}

// GetAccountMailbox returns an AccountMailbox scoped to [0x04] || addr[20].
// Read-only when ms is read-only; writable into ms's overlay when ms is writable.
func (ms *MomentumStore) GetAccountMailbox(addr types.Address) *AccountMailbox {
	pref := AccountMailboxPrefix(addr)
	if ms.overlay != nil {
		return NewAccountMailboxOverlay(addr, ms.overlay, pref[:])
	}
	return NewAccountMailboxReader(addr, ms.reader, ms.hot, pref[:])
}

// SetBlockConfirmationHeight writes [0x05] || blockHash[32] -> be_u64(momHeight).
func (ms *MomentumStore) SetBlockConfirmationHeight(blockHash types.Hash, momHeight uint64) error {
	var key [1 + types.HashSize]byte
	key[0] = PrefixMomentumBlockConfHeight
	copy(key[1:], blockHash[:])
	var val [8]byte
	binary.BigEndian.PutUint64(val[:], momHeight)
	return ms.put(key[:], val[:])
}

// GetBlockConfirmationHeight reads the momentum height that confirmed blockHash
// from [0x05] || blockHash[32]. Returns (0, false, nil) if unconfirmed.
func (ms *MomentumStore) GetBlockConfirmationHeight(blockHash types.Hash) (uint64, bool, error) {
	var key [1 + types.HashSize]byte
	key[0] = PrefixMomentumBlockConfHeight
	copy(key[1:], blockHash[:])

	raw, ok, err := ms.get(key[:])
	if err != nil || !ok {
		return 0, false, err
	}
	if len(raw) != 8 {
		return 0, false, fmt.Errorf("%w: confirmation height len=%d", ErrCorruptEncoding, len(raw))
	}
	return binary.BigEndian.Uint64(raw), true, nil
}

// SetZnnBalance writes addr's cached ZNN balance to [0x08] || addr[20] as exact
// 32-byte big-endian BigIntToBytes (32 zero bytes when 0, never deleted; spec/03 §4.2).
func (ms *MomentumStore) SetZnnBalance(addr types.Address, balance common.Uint256) error {
	var key [1 + types.AddressSize]byte
	key[0] = PrefixMomentumZnnBalance
	copy(key[1:], addr[:])
	b32 := balance.ToBytes32()
	return ms.put(key[:], b32[:])
}

// GetZnnBalance reads addr's cached 32-byte BE ZNN balance from [0x08] || addr[20].
// Returns zero Uint256 when absent.
func (ms *MomentumStore) GetZnnBalance(addr types.Address) (common.Uint256, error) {
	var key [1 + types.AddressSize]byte
	key[0] = PrefixMomentumZnnBalance
	copy(key[1:], addr[:])

	raw, ok, err := ms.get(key[:])
	if err != nil || !ok {
		return common.Uint256{}, err
	}
	if len(raw) != 32 {
		return common.Uint256{}, fmt.Errorf("%w: momentum znn balance len=%d, want 32", ErrCorruptEncoding, len(raw))
	}
	var b32 [32]byte
	copy(b32[:], raw)
	return common.FromBytes32(b32), nil
}

// SetAccountHeaderByHash writes [0x09] || hdr.Hash[32] -> AccountHeaderProto.
func (ms *MomentumStore) SetAccountHeaderByHash(hdr types.AccountHeader) error {
	var key [1 + types.HashSize]byte
	key[0] = PrefixMomentumAccountHeaderByHash
	copy(key[1:], hdr.Hash[:])
	return ms.put(key[:], nom.SerializeAccountHeaderProto(hdr))
}

// GetAccountHeaderByHash reads the confirmed AccountHeader for blockHash from
// [0x09] || blockHash[32], or returns (nil, nil) if absent.
func (ms *MomentumStore) GetAccountHeaderByHash(blockHash types.Hash) (*types.AccountHeader, error) {
	var key [1 + types.HashSize]byte
	key[0] = PrefixMomentumAccountHeaderByHash
	copy(key[1:], blockHash[:])

	raw, ok, err := ms.get(key[:])
	if err != nil || !ok {
		return nil, err
	}
	hdr, err := nom.DecodeAccountHeaderProto(raw)
	if err != nil {
		return nil, fmt.Errorf("%w: account header by hash: %v", ErrCorruptEncoding, err)
	}
	return &hdr, nil
}

// GetAccountBlockByHash resolves blockHash via [0x09] || blockHash[32] and
// loads the full AccountBlock from the owning AccountStore.
func (ms *MomentumStore) GetAccountBlockByHash(blockHash types.Hash) (*nom.AccountBlock, error) {
	hdr, err := ms.GetAccountHeaderByHash(blockHash)
	if err != nil || hdr == nil {
		return nil, err
	}
	return ms.GetAccountStore(hdr.Address).ByHeight(hdr.Height)
}

// frontierIdentifierKey is a read-only 1-byte key avoiding slice heap escapes on hot reads.
var frontierIdentifierKey = [1]byte{KeyFrontierIdentifier}

// frontierFromPinnedView extracts (Hash, Height) directly from an immutable
// *storage.FrontierView with 0 store reads and 0 heap allocations.
func (ms *MomentumStore) frontierFromPinnedView() (types.HashHeight, bool) {
	if ms.overlay != nil {
		return types.ZeroHashHeight, false
	}
	if view, ok := ms.reader.(*storage.FrontierView); ok && view != nil {
		return types.HashHeight{Hash: view.Hash, Height: view.Height}, true
	}
	return types.ZeroHashHeight, false
}

// IsSporkActiveErr reports whether spork id is active and enforced at ms's
// frontier height (height > 1 && Activated && EnforcementHeight <= height;
// spec/05 §1.2), propagating any underlying storage or decoding errors instead
// of swallowing them as "inactive".
//
// On a FrontierView-backed read-only store whose frontier matches SporkIndex,
// this executes with 0 store reads and 0 heap allocations.
func (ms *MomentumStore) IsSporkActiveErr(id types.Hash) (bool, error) {
	if hh, ok := ms.frontierFromPinnedView(); ok {
		if hh.Height <= 1 {
			return false, nil
		}
		if ms.sporkIdx != nil {
			if active, matched := ms.sporkIdx.IsSporkActiveForFrontier(hh, id); matched {
				return active, nil
			}
		}
	}
	hh, err := ms.Identifier()
	if err != nil || hh.Height <= 1 {
		return false, err
	}
	if ms.sporkIdx != nil && ms.overlay == nil {
		if active, matched := ms.sporkIdx.IsSporkActiveForFrontier(hh, id); matched {
			return active, nil
		}
	}
	return ms.isSporkActiveFromStoreErr(hh.Height, id)
}

// IsSporkActive reports whether spork id is active at ms's frontier height.
// Per spec/05 §1.2, returns false when frontier height <= 1.
// Uses SporkIndex ONLY when its immutable snapshot atomically matches ms's
// exact frontier (Height, Hash), falling back to ms's own MVCC snapshot otherwise.
// Callers that must fail closed on historical storage I/O errors should use IsSporkActiveErr.
func (ms *MomentumStore) IsSporkActive(id types.Hash) bool {
	active, err := ms.IsSporkActiveErr(id)
	return err == nil && active
}

func (ms *MomentumStore) isSporkActiveFromStoreErr(height uint64, id types.Hash) (bool, error) {
	if height <= 1 {
		return false, nil
	}
	key := NomSporkKey(id)
	var rec SporkRecord
	ok, err := ms.viewValue(key[:], func(raw []byte) error {
		var decErr error
		rec, decErr = DecodeSporkRecord(raw)
		return decErr
	})
	if err != nil || !ok {
		return false, err
	}
	return rec.Activated && rec.EnforcementHeight <= height, nil
}

// SporkMaskErr returns the canonical 64-bit pow/VM spork variant mask with
// downward closure at ms's frontier height (0 when frontier height <= 1),
// propagating any storage or decoding errors on historical reads.
//
// On a FrontierView-backed read-only store whose frontier matches SporkIndex,
// this executes with 0 store reads and 0 heap allocations.
func (ms *MomentumStore) SporkMaskErr() (uint64, error) {
	if hh, ok := ms.frontierFromPinnedView(); ok {
		if hh.Height <= 1 {
			return 0, nil
		}
		if ms.sporkIdx != nil {
			if mask, matched := ms.sporkIdx.SporkMaskForFrontier(hh); matched {
				return mask, nil
			}
		}
	}
	hh, err := ms.Identifier()
	if err != nil || hh.Height <= 1 {
		return 0, err
	}
	if ms.sporkIdx != nil && ms.overlay == nil {
		if mask, matched := ms.sporkIdx.SporkMaskForFrontier(hh); matched {
			return mask, nil
		}
	}
	ids := [11]types.Hash{
		types.AcceleratorSpork,
		types.BridgeAndLiquiditySpork,
		types.HtlcSpork,
		types.DynamicPlasmaSpork,
		types.PtlcSpork,
		types.StateRootSpork,
		types.PQAccountsSpork,
		types.MomentumMahiPQSpork,
		types.ProofFirstZenoSpork,
		types.BitcoinAndEdgeSpork,
		types.LegacyCryptoSunsetSpork,
	}
	var vals [11]bool
	for i, id := range ids {
		v, sErr := ms.isSporkActiveFromStoreErr(hh.Height, id)
		if sErr != nil {
			return 0, sErr
		}
		vals[i] = v
	}
	return common.SporkVariantKey64(
		vals[0], vals[1], vals[2], vals[3], vals[4],
		vals[5], vals[6], vals[7], vals[8], vals[9], vals[10],
	), nil
}

// SporkMask returns the canonical 64-bit pow/VM spork variant mask with
// downward closure at ms's frontier height (0 when frontier height <= 1).
// Callers that must fail closed on historical storage I/O errors should use SporkMaskErr.
func (ms *MomentumStore) SporkMask() uint64 {
	mask, err := ms.SporkMaskErr()
	if err != nil {
		return 0
	}
	return mask
}

// EnforcedSporks returns all sporks active and enforced at ms's frontier height,
// sorted deterministically by ascending ID. Returns (nil, nil) when height <= 1.
func (ms *MomentumStore) EnforcedSporks() ([]SporkRecord, error) {
	if hh, ok := ms.frontierFromPinnedView(); ok {
		if hh.Height <= 1 {
			return nil, nil
		}
		if ms.sporkIdx != nil {
			if enforced, matched := ms.sporkIdx.EnforcedSporksForFrontier(hh); matched {
				return enforced, nil
			}
		}
	}
	hh, err := ms.Identifier()
	if err != nil || hh.Height <= 1 {
		return nil, err
	}
	if ms.sporkIdx != nil && ms.overlay == nil {
		if enforced, matched := ms.sporkIdx.EnforcedSporksForFrontier(hh); matched {
			return enforced, nil
		}
	}
	prefix := nomSporkPrefix()
	it, err := ms.newIter(prefix[:], storage.PrefixUpperBound(prefix[:]))
	if err != nil {
		return nil, err
	}

	var enforced []SporkRecord
	for ok := it.First(); ok; ok = it.Next() {
		id, valid := parseNomSporkKey(it.Key())
		if !valid {
			continue
		}
		rec, decErr := DecodeSporkRecord(it.Value())
		if decErr != nil {
			_ = it.Close()
			return nil, decErr
		}
		if rec.ID != id {
			_ = it.Close()
			return nil, fmt.Errorf("%w: spork key %s != payload %s", ErrInvalidSporkRecord, id, rec.ID)
		}
		if rec.Activated && rec.EnforcementHeight <= hh.Height {
			enforced = append(enforced, rec)
		}
	}
	iterErr := it.Error()
	closeErr := it.Close()
	if iterErr != nil {
		return nil, iterErr
	}
	if closeErr != nil {
		return nil, closeErr
	}
	slices.SortFunc(enforced, func(a, b SporkRecord) int {
		return a.ID.Cmp(b.ID)
	})
	return enforced, nil
}

// isCanonicalInView checks in O(1) (single 33-byte point lookup) whether hh is
// canonical in view's committed snapshot.
func isCanonicalInView(view *storage.FrontierView, hh types.HashHeight) (bool, error) {
	if view == nil || hh.Height == 0 || hh.Hash == types.ZeroHash || hh.Height > view.Height {
		return false, nil
	}
	if hh.Height == view.Height {
		return hh.Hash == view.Hash, nil
	}
	var key [1 + types.HashSize]byte
	key[0] = PrefixHeightByHash
	copy(key[1:], hh.Hash[:])
	raw, closer, err := view.Get(key[:])
	if err != nil {
		if closer != nil {
			_ = closer.Close()
		}
		if errors.Is(err, storage.ErrNotFound) {
			return false, nil
		}
		return false, err
	}
	var gotH uint64
	if len(raw) == 8 {
		gotH = binary.BigEndian.Uint64(raw)
	}
	if closeErr := closer.Close(); closeErr != nil {
		return false, closeErr
	}
	return len(raw) == 8 && gotH == hh.Height, nil
}

func hasDefaultSporkIDs(params *common.ProtocolParams) bool {
	if params == nil {
		return true
	}
	cfg := params.Config()
	return types.Hash(cfg.AcceleratorSporkID) == types.AcceleratorSpork &&
		types.Hash(cfg.BridgeAndLiquiditySporkID) == types.BridgeAndLiquiditySpork &&
		types.Hash(cfg.HtlcSporkID) == types.HtlcSpork &&
		types.Hash(cfg.DynamicPlasmaSporkID) == types.DynamicPlasmaSpork &&
		types.Hash(cfg.PtlcSporkID) == types.PtlcSpork &&
		types.Hash(cfg.StateRootSporkID) == types.StateRootSpork &&
		types.Hash(cfg.PQAccountsSporkID) == types.PQAccountsSpork &&
		types.Hash(cfg.MomentumMahiPQSporkID) == types.MomentumMahiPQSpork &&
		types.Hash(cfg.ProofFirstZenoSporkID) == types.ProofFirstZenoSpork &&
		types.Hash(cfg.BitcoinAndEdgeSporkID) == types.BitcoinAndEdgeSpork &&
		types.Hash(cfg.LegacyCryptoSunsetSporkID) == types.LegacyCryptoSunsetSpork
}

// IsSporkActiveAtHeight reports whether spork id was BOTH recorded/landed on
// chain at or before height (activatedAt <= height) AND enforced at height
// (height > 1 && Activated && EnforcementHeight <= height; spec/05 §1.2,
// Phase 2 Finding 3).
//
// For height >= ms's frontier height (e.g. evaluating child height parentH+1
// on parentStore), evaluates ms's frontier spork record against height.
// For height < ms's frontier height, evaluates the exact historical state as of
// height in O(1) via SporkIndex landing heights (falling back to storeLoader,
// canonical ChainCache, or abandoned pinned-view rollback patches) and fails
// closed on storage/decode errors or unavailable history on bare read-only stores.
func (ms *MomentumStore) IsSporkActiveAtHeight(id types.Hash, height uint64) (bool, error) {
	if ms == nil {
		return false, ErrNilStore
	}
	if height <= 1 {
		return false, nil
	}
	frontierHH, ok := ms.frontierFromPinnedView()
	if !ok {
		var err error
		frontierHH, err = ms.Identifier()
		if err != nil {
			return false, err
		}
	}
	if frontierHH.Height == 0 {
		return false, nil
	}
	if height >= frontierHH.Height {
		if ms.sporkIdx != nil && ms.overlay == nil {
			if active, matched := ms.sporkIdx.IsSporkActiveForFrontierAtHeight(frontierHH, height, id); matched {
				return active, nil
			}
		}
		return ms.isSporkActiveFromStoreErr(height, id)
	}

	var single [1]types.Hash
	single[0] = id
	actives, known, err := ms.evalSporksAtHistoricalHeight(frontierHH, types.ZeroHashHeight, height, single[:])
	if err != nil {
		return false, err
	}
	if !known {
		// Isolated synthetic single-snapshot overlay: evaluate against overlay record.
		return ms.isSporkActiveFromStoreErr(height, id)
	}
	return len(actives) == 1 && actives[0], nil
}

// SporkMaskAtHeight returns the canonical 64-bit pow/VM spork variant mask
// with downward closure as of height (always 0 when height <= 1), routing spork
// IDs through params (defaulting to common.AlphanetParams() when nil) and
// requiring each spork to have BOTH landed at or before height AND
// EnforcementHeight <= height (spec/05 §1.2, Phase 2 Finding 3, ZNN-IMP-PQ-V1 §4.4).
func (ms *MomentumStore) SporkMaskAtHeight(height uint64, params *common.ProtocolParams) (uint64, error) {
	if ms == nil {
		return 0, ErrNilStore
	}
	if height <= 1 {
		return 0, nil
	}
	frontierHH, ok := ms.frontierFromPinnedView()
	if !ok {
		var err error
		frontierHH, err = ms.Identifier()
		if err != nil {
			return 0, err
		}
	}
	if frontierHH.Height == 0 {
		return 0, nil
	}

	defaultIDs := hasDefaultSporkIDs(params)
	if defaultIDs && ms.sporkIdx != nil && ms.overlay == nil {
		if height >= frontierHH.Height {
			if mask, matched := ms.sporkIdx.SporkMaskForFrontierAtHeight(frontierHH, height); matched {
				return mask, nil
			}
		} else {
			anchor := frontierHH
			if ms.anchorTip.Height >= frontierHH.Height && ms.anchorTip.Hash != types.ZeroHash {
				anchor = ms.anchorTip
			}
			if mask, matched := ms.sporkIdx.SporkMaskForFrontierAtHeight(anchor, height); matched {
				return mask, nil
			}
		}
	}

	if params == nil {
		params = common.AlphanetParams()
	}
	pCfg := params.Config()
	ids := [11]types.Hash{
		types.Hash(pCfg.AcceleratorSporkID),
		types.Hash(pCfg.BridgeAndLiquiditySporkID),
		types.Hash(pCfg.HtlcSporkID),
		types.Hash(pCfg.DynamicPlasmaSporkID),
		types.Hash(pCfg.PtlcSporkID),
		types.Hash(pCfg.StateRootSporkID),
		types.Hash(pCfg.PQAccountsSporkID),
		types.Hash(pCfg.MomentumMahiPQSporkID),
		types.Hash(pCfg.ProofFirstZenoSporkID),
		types.Hash(pCfg.BitcoinAndEdgeSporkID),
		types.Hash(pCfg.LegacyCryptoSunsetSporkID),
	}

	if height >= frontierHH.Height {
		var vals [11]bool
		for i, id := range ids {
			v, err := ms.IsSporkActiveAtHeight(id, height)
			if err != nil {
				return 0, err
			}
			vals[i] = v
		}
		return common.SporkVariantKey64(
			vals[0], vals[1], vals[2], vals[3], vals[4],
			vals[5], vals[6], vals[7], vals[8], vals[9], vals[10],
		), nil
	}

	actives, known, err := ms.evalSporksAtHistoricalHeight(frontierHH, types.ZeroHashHeight, height, ids[:])
	if err != nil {
		return 0, err
	}
	if !known {
		// Isolated synthetic single-snapshot overlay: evaluate against overlay records.
		var vals [11]bool
		for i, id := range ids {
			v, sErr := ms.isSporkActiveFromStoreErr(height, id)
			if sErr != nil {
				return 0, sErr
			}
			vals[i] = v
		}
		return common.SporkVariantKey64(
			vals[0], vals[1], vals[2], vals[3], vals[4],
			vals[5], vals[6], vals[7], vals[8], vals[9], vals[10],
		), nil
	}
	return common.SporkVariantKey64(
		actives[0], actives[1], actives[2], actives[3], actives[4],
		actives[5], actives[6], actives[7], actives[8], actives[9], actives[10],
	), nil
}

// evalSporksAtHistoricalHeight evaluates whether each spork in ids was BOTH
// recorded/landed on chain and enforced as of targetHeight (< frontierHH.Height).
//
// Resolution order (P2-01/P2-16):
//  1. SporkIndex landing heights / undo history (O(1) lock-free on tip or recentHashes).
//  2. Attached storeLoader (e.g. Stage-4 coalesced sync staged heights).
//  3. Canonicality verification via canonStore + O(1) SporkIndex / O(log H) ChainCache
//     (handles pinned views > 512 heights behind canonical tip without linear rewind).
//  4. Non-bare pinned FrontierView rollback patches (strictly for abandoned non-canonical
//     branches after reorg, or unanchored index/cache-backed views > 512 behind tip;
//     NEVER triggered on bare NewMomentumStoreReader(kv, nil, nil, nil)).
//  5. Isolated synthetic single-snapshot overlay -> (nil, false, nil); the
//     callers decide (AcknowledgementRequirement.Check fails closed on it).
//  6. Bare read-only store -> fail closed with ErrHistoricalSporkStateUnavailable.
func (ms *MomentumStore) evalSporksAtHistoricalHeight(
	frontierHH types.HashHeight,
	targetHH types.HashHeight,
	targetHeight uint64,
	ids []types.Hash,
) (actives []bool, known bool, err error) {
	if len(ids) == 0 {
		return nil, true, nil
	}
	if targetHeight <= 1 {
		return make([]bool, len(ids)), true, nil
	}

	anchor := frontierHH
	if ms.anchorTip.Height >= frontierHH.Height && ms.anchorTip.Hash != types.ZeroHash {
		anchor = ms.anchorTip
	}

	// Path 1: O(1) pure-RAM check via SporkIndex landing heights / undo history.
	if ms.sporkIdx != nil && ms.overlay == nil {
		out := make([]bool, len(ids))
		allMatched := true
		for i, id := range ids {
			active, matched := ms.sporkIdx.IsSporkActiveAtHistoricalHeight(anchor, targetHeight, id)
			if !matched {
				allMatched = false
				break
			}
			out[i] = active
		}
		if allMatched {
			return out, true, nil
		}
	}

	// Path 2: Attached historical/staged store loader (e.g. Stage-4 coalesced sync).
	if ms.storeLoader != nil {
		hh := targetHH
		if hh.Height == 0 || hh.Hash == types.ZeroHash {
			m, mErr := ms.ByHeight(targetHeight)
			if mErr != nil {
				return nil, true, mErr
			}
			if m == nil {
				return nil, true, ErrMomentumNotFound
			}
			hh = m.Identifier()
		}
		histMS, rel, ok, loadErr := ms.LoadStoreAt(hh)
		if loadErr != nil {
			if rel != nil {
				rel()
			}
			return nil, true, loadErr
		}
		if ok && histMS != nil {
			defer rel()
			out := make([]bool, len(ids))
			for i, id := range ids {
				active, activeErr := histMS.IsSporkActiveErr(id)
				if activeErr != nil {
					return nil, true, activeErr
				}
				out[i] = active
			}
			return out, true, nil
		}
	}

	// Path 3: Canonical verification + O(1) SporkIndex / O(log H) ChainCache.
	if ms.overlay == nil {
		// Only consult shared ChainCache when protected by rollbackSeq OR when
		// no pinned FrontierView exists for Path 4 fallback. Hand-built stores
		// carrying a pinned FrontierView without rollbackSeq skip directly to
		// Path 4 (evalSporksFromPinnedRollback) so even identical-branch ABA
		// cannot produce a torn ChainCache read.
		canUseChainCache := ms.chainCache != nil && (ms.rollbackSeq != nil || ms.resolvePinnedView() == nil)

		// Path 3a: Verify anchor canonicality in owning VersionedStore (O(1) point lookup),
		// unlocking O(1) SporkIndex landing heights and O(log H) ChainCache even for views
		// pinned >512 heights behind tip (P2-01/P2-16 Case B).
		if ms.canonStore != nil && anchor.Height > 0 && anchor.Hash != types.ZeroHash {
			for attempt := 0; attempt < 2; attempt++ {
				var seqBefore uint64
				if ms.rollbackSeq != nil {
					seqBefore = ms.rollbackSeq.Load()
					if seqBefore&1 != 0 {
						// Concurrent rollback in flight: skip shared caches and
						// read directly from ms's immutable pinned view (Path 4).
						break
					}
				}
				liveView := ms.canonStore.AcquireView()
				if liveView == nil {
					break
				}
				canon, cErr := isCanonicalInView(liveView, anchor)
				if cErr != nil {
					liveView.Release()
					return nil, true, cErr
				}
				if !canon {
					// Anchor is NOT on the live canonical chain (abandoned branch);
					// never consult lagging ChainCache — jump straight to Path 4.
					liveView.Release()
					break
				}
				liveTip := types.HashHeight{Hash: liveView.Hash, Height: liveView.Height}
				if ms.sporkIdx != nil {
					out := make([]bool, len(ids))
					allMatched := true
					for i, id := range ids {
						active, matched := ms.sporkIdx.IsSporkActiveAtHistoricalHeight(liveTip, targetHeight, id)
						if !matched {
							allMatched = false
							break
						}
						out[i] = active
					}
					if allMatched {
						liveView.Release()
						return out, true, nil
					}
				}
				if !canUseChainCache {
					liveView.Release()
					break
				}
				ccTip, tipOK := readChainCacheTipStable(ms.chainCache)
				ccCanon := false
				if tipOK && ccTip.Height >= anchor.Height {
					if ccTip == liveTip {
						ccCanon = true
					} else if ok, err := isCanonicalInView(liveView, ccTip); err == nil && ok {
						ccCanon = true
					}
				}
				liveView.Release()
				if !ccCanon {
					break
				}
				out, valid, ccErr := ms.evalSporksFromChainCacheValidated(anchor, targetHeight, ids, ccTip, seqBefore)
				if ccErr != nil {
					return nil, true, ccErr
				}
				if valid {
					return out, true, nil
				}
				// If a rollback occurred (not just a pure forward commit), stop
				// retrying and fall straight through to Path 4.
				if ms.rollbackSeq != nil && ms.rollbackSeq.Load() != seqBefore {
					break
				}
			}
		} else if ms.canonStore == nil && canUseChainCache && anchor.Height > 0 && anchor.Hash != types.ZeroHash {
			// Path 3b: Direct ChainCache canonical match strictly when canonStore is
			// unset and either rollbackSeq is attached (ABA-safe) or no pinned
			// FrontierView exists. Re-validates rollbackSeq and tip stability before
			// and after reads so concurrent rollbacks never return torn results.
			for attempt := 0; attempt < 2; attempt++ {
				var seqBefore uint64
				if ms.rollbackSeq != nil {
					seqBefore = ms.rollbackSeq.Load()
					if seqBefore&1 != 0 {
						break
					}
				}
				ccTip, tipOK := readChainCacheTipStable(ms.chainCache)
				if !tipOK {
					break
				}
				ccMatch := ccTip == anchor
				if !ccMatch && anchor.Height < ccTip.Height {
					if h, hErr := ms.chainCache.HashAt(anchor.Height); hErr == nil && h == anchor.Hash {
						ccMatch = true
					}
				}
				if !ccMatch {
					break
				}
				out, valid, ccErr := ms.evalSporksFromChainCacheValidated(anchor, targetHeight, ids, ccTip, seqBefore)
				if ccErr != nil {
					return nil, true, ccErr
				}
				if valid {
					return out, true, nil
				}
				if ms.rollbackSeq != nil && ms.rollbackSeq.Load() != seqBefore {
					break
				}
			}
		}

		// Path 4 (P2-01/P2-16 Case C): Non-bare pinned FrontierView rollback fallback.
		// Handles abandoned reorged branches (not canonical on live tip), concurrent
		// rollbacks racing ChainCache, and manually constructed index/cache-backed
		// views >512 behind tip without canonStore. Strictly gated on
		// (sporkIdx != nil || chainCache != nil || canonStore != nil) so bare
		// NewMomentumStoreReader(kv, nil, nil, nil) always fails closed.
		if ms.sporkIdx != nil || ms.chainCache != nil || ms.canonStore != nil {
			if view := ms.resolvePinnedView(); view != nil && targetHeight < frontierHH.Height && frontierHH.Height <= view.Height {
				return ms.evalSporksFromPinnedRollback(view, frontierHH.Height, targetHeight, ids)
			}
		}
	}

	// Path 5: Isolated single-snapshot synthetic overlay with no backing store.
	if ms.overlay != nil && ms.reader == nil && ms.storeLoader == nil && ms.chainCache == nil && ms.canonStore == nil {
		return nil, false, nil
	}

	// Path 6: Fail closed on bare read-only stores where history cannot be proven.
	return nil, true, ErrHistoricalSporkStateUnavailable
}

func readChainCacheTipStable(cc *cache.ChainCache) (types.HashHeight, bool) {
	if cc == nil {
		return types.ZeroHashHeight, false
	}
	h1 := cc.Height()
	hash := cc.Hash()
	h2 := cc.Height()
	if h1 != h2 || h1 == 0 || hash == types.ZeroHash {
		return types.ZeroHashHeight, false
	}
	return types.HashHeight{Hash: hash, Height: h1}, true
}

func (ms *MomentumStore) isAnchorCanonicalNow(anchor types.HashHeight) (bool, error) {
	if ms.canonStore == nil {
		return true, nil
	}
	liveView := ms.canonStore.AcquireView()
	if liveView == nil {
		return false, nil
	}
	defer liveView.Release()
	return isCanonicalInView(liveView, anchor)
}

// evalSporksFromChainCacheValidated reads spork records at targetHeight from
// ms.chainCache using seqlock-style pre/post validation against rollbackSeq,
// ChainCache's tip (Height, Hash), and canonStore canonicality. Whenever a
// concurrent rollback or tip move invalidates the read window, returns
// (nil, false, nil) so callers discard the read and fall through cleanly to
// evalSporksFromPinnedRollback.
func (ms *MomentumStore) evalSporksFromChainCacheValidated(
	anchor types.HashHeight,
	targetHeight uint64,
	ids []types.Hash,
	expectedTip types.HashHeight,
	seqBefore uint64,
) ([]bool, bool, error) {
	cc := ms.chainCache
	if cc == nil {
		return nil, false, nil
	}
	if ms.rollbackSeq == nil && ms.resolvePinnedView() != nil {
		return nil, false, nil
	}
	if ms.rollbackSeq != nil {
		if seqBefore&1 != 0 || ms.rollbackSeq.Load() != seqBefore {
			return nil, false, nil
		}
	}

	out := make([]bool, len(ids))
	for i, id := range ids {
		raw, found, cacheErr := cc.GetSporkRaw(id, targetHeight)
		if cacheErr != nil {
			return nil, false, cacheErr
		}
		if !found {
			out[i] = false
			continue
		}
		rec, decErr := DecodeSporkRecord(raw)
		if decErr != nil {
			return nil, false, decErr
		}
		out[i] = IsSporkEnforcedAt(rec.Activated, rec.EnforcementHeight, targetHeight)
	}

	if ms.rollbackSeq != nil && ms.rollbackSeq.Load() != seqBefore {
		return nil, false, nil
	}
	tipAfter, ok := readChainCacheTipStable(cc)
	if !ok || tipAfter != expectedTip {
		return nil, false, nil
	}
	if ms.canonStore != nil {
		canon, cErr := ms.isAnchorCanonicalNow(anchor)
		if cErr != nil {
			return nil, false, cErr
		}
		if !canon {
			return nil, false, nil
		}
	}
	return out, true, nil
}

func (ms *MomentumStore) evalSporksFromPinnedRollback(
	view *storage.FrontierView,
	fromHeight uint64,
	targetHeight uint64,
	ids []types.Hash,
) ([]bool, bool, error) {
	type sporkState struct {
		present bool
		raw     []byte
	}
	states := make(map[types.Hash]sporkState, len(ids))
	for _, id := range ids {
		k := NomSporkKey(id)
		raw, found, getErr := ms.get(k[:])
		if getErr != nil {
			return nil, true, getErr
		}
		states[id] = sporkState{present: found, raw: raw}
	}
	for h := fromHeight; h > targetHeight; h-- {
		rb, rbErr := view.GetRollbackPatch(h)
		if rbErr != nil {
			return nil, true, rbErr
		}
		if rb == nil || rb.Len() == 0 {
			continue
		}
		for _, entry := range rb.Entries() {
			id, valid := parseNomSporkKey(entry.Key)
			if !valid {
				continue
			}
			if _, tracked := states[id]; !tracked {
				continue
			}
			if entry.Deleted {
				states[id] = sporkState{present: false}
			} else {
				states[id] = sporkState{present: true, raw: entry.Value}
			}
		}
	}
	out := make([]bool, len(ids))
	for i, id := range ids {
		st := states[id]
		if !st.present {
			out[i] = false
			continue
		}
		rec, decErr := DecodeSporkRecord(st.raw)
		if decErr != nil {
			return nil, true, decErr
		}
		out[i] = IsSporkEnforcedAt(rec.Activated, rec.EnforcementHeight, targetHeight)
	}
	return out, true, nil
}

// areAllSporksActiveAtHistoricalHeight verifies whether every spork in ids was
// recorded, activated, and enforced as of targetHH's own state on the canonical
// chain ending at frontierHH. known is false (with allActive false and a nil
// error) when ms has no source for targetHH's spork state (Path 5 of
// evalSporksAtHistoricalHeight); callers must treat that as undecidable.
func (ms *MomentumStore) areAllSporksActiveAtHistoricalHeight(
	frontierHH types.HashHeight,
	targetHH types.HashHeight,
	ids []types.Hash,
) (allActive bool, known bool, err error) {
	if len(ids) == 0 {
		return true, true, nil
	}
	if targetHH.Height <= 1 {
		return false, true, nil
	}
	if targetHH == frontierHH {
		for _, id := range ids {
			active, err := ms.IsSporkActiveErr(id)
			if err != nil {
				return false, true, err
			}
			if !active {
				return false, true, nil
			}
		}
		return true, true, nil
	}

	// Zero-alloc hot fast path on SporkIndex before delegating to unified evaluator.
	if ms.sporkIdx != nil && ms.overlay == nil {
		anchor := frontierHH
		if ms.anchorTip.Height >= frontierHH.Height && ms.anchorTip.Hash != types.ZeroHash {
			anchor = ms.anchorTip
		}
		allMatched := true
		for _, id := range ids {
			active, matched := ms.sporkIdx.IsSporkActiveAtHistoricalHeight(anchor, targetHH.Height, id)
			if !matched {
				allMatched = false
				break
			}
			if !active {
				return false, true, nil
			}
		}
		if allMatched {
			return true, true, nil
		}
	}

	actives, known, err := ms.evalSporksAtHistoricalHeight(frontierHH, targetHH, targetHH.Height, ids)
	if err != nil || !known {
		// Never report allActive when the state is unknown: callers must
		// check known and fail closed (AcknowledgementRequirement.Check).
		return false, known, err
	}
	for _, a := range actives {
		if !a {
			return false, true, nil
		}
	}
	return true, true, nil
}

// ApplyAccountBlockCommit replays an account block's stored AccountPool patch
// (which INCLUDES the account's [0x00], [0x01], [0x02] SetFrontier keys!) into
// ms's momentum overlay under [0x03] || block.Address || acctKey, mirrors any
// ZNN balance update into [0x08] || block.Address (32B BE padded), and updates
// confirmation heights ([0x05]), account headers ([0x09]), and mailboxes ([0x04])
// for every descendant block (in slice order) and block itself (spec/03 §4.1-4.2,
// spec/04 §3.1).
func (ms *MomentumStore) ApplyAccountBlockCommit(block *nom.AccountBlock, accountPatch *storage.Patch, momHeight uint64) error {
	if ms.overlay == nil {
		return ErrReadOnly
	}
	if block == nil {
		return nom.ErrNilAccountBlock
	}
	if momHeight == 0 {
		return ErrInvalidHeight
	}
	if nom.HasAnyV2Witnesses([]*nom.AccountBlock{block}) {
		if ms.witnessMem == nil {
			ms.witnessMem = nom.NewWitnessMemStore(ms.WitnessReader())
		}
		if err := ms.witnessMem.StageBlock(block); err != nil {
			return err
		}
	}

	acctPref := AccountStorePrefix(block.Address)
	if accountPatch != nil && accountPatch.Len() > 0 {
		var keyBuf [128]byte
		for _, entry := range accountPatch.Entries() {
			fullKey := storage.AppendPrefixedKey(keyBuf[:0], acctPref[:], entry.Key)
			if entry.Deleted {
				ms.overlay.Delete(fullKey)
				continue
			}
			ms.overlay.Put(fullKey, entry.Value)
		}
	}

	// Unconditionally mirror the account's post-block ZNN balance into
	// MomentumStore [0x08] || addr[20] preserving exact 32-byte BE left-padding
	// (32 zero bytes when absent/0), matching canonical Momentum.ChangesHash
	// (go-zenon chain/momentum/ledger_store.go).
	znnBal, err := ms.GetAccountStore(block.Address).GetBalance(types.ZnnTokenStandard)
	if err != nil {
		return err
	}
	if err := ms.SetZnnBalance(block.Address, znnBal); err != nil {
		return err
	}

	// Confirm descendants in slice order, followed by the parent block itself.
	for _, desc := range block.DescendantBlocks {
		if desc == nil {
			return nom.ErrNilAccountBlock
		}
		if err := ms.confirmSingleBlock(desc, momHeight); err != nil {
			return err
		}
	}
	return ms.confirmSingleBlock(block, momHeight)
}

func (ms *MomentumStore) confirmSingleBlock(b *nom.AccountBlock, momHeight uint64) error {
	if err := ms.SetBlockConfirmationHeight(b.Hash, momHeight); err != nil {
		return err
	}
	if err := ms.SetAccountHeaderByHash(b.Header()); err != nil {
		return err
	}

	if b.IsSendBlock() {
		return ms.GetAccountMailbox(b.ToAddress).ConfirmSend(b)
	}
	if b.BlockType == nom.BlockTypeUserReceive || b.BlockType == nom.BlockTypeContractReceive {
		sendHdr, err := ms.GetAccountHeaderByHash(b.FromBlockHash)
		if err != nil {
			return err
		}
		if sendHdr == nil {
			return ErrABFromBlockMissing
		}
		return ms.GetAccountMailbox(b.Address).ConfirmReceive(
			ms.GetAccountMailbox(sendHdr.Address),
			b.FromBlockHash,
			b.Header(),
		)
	}
	return nil
}

// SetFrontier writes the momentum's own 3 Store Version Keys:
//   - [0x00] -> HashHeightProto
//   - [0x01] || m.Hash[32] -> be_u64(m.Height)
//   - [0x02] || be_u64(m.Height) -> MomentumProto
//
// These 3 top-level keys are EXCLUDED from Momentum.ChangesHash (spec/03 §4.1),
// while confirmed accounts' [0x03]||addr||[0x00/0x01/0x02] keys ARE INCLUDED.
func (ms *MomentumStore) SetFrontier(m *nom.Momentum) error {
	if ms.overlay == nil {
		return ErrReadOnly
	}
	if m == nil {
		return nom.ErrNilMomentum
	}
	if m.Height == 0 {
		return ErrInvalidHeight
	}

	momBytes, err := m.SerializeProto()
	if err != nil {
		return err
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

	if err := ms.put([]byte{KeyFrontierIdentifier}, hhBytes); err != nil {
		return err
	}
	if err := ms.put(hashKey[:], heightVal[:]); err != nil {
		return err
	}
	return ms.put(heightKey[:], momBytes)
}

// MomentumChanges exports the canonical sorted Patch for Momentum.ChangesHash:
// INCLUDES all account state (including account SetFrontier keys under [0x03]),
// mailboxes ([0x04]), confirmation heights ([0x05]), ZNN balances ([0x08]), and
// account headers ([0x09]), while EXCLUDING the momentum's own top-level
// [0x00], [0x01]||hash, and [0x02]||be_u64(height) keys (spec/03 §4.1).
func (ms *MomentumStore) MomentumChanges() *storage.Patch {
	if ms.overlay == nil {
		return storage.NewPatch()
	}
	return ms.overlay.ChangesExcludingPrefixes(
		[]byte{KeyFrontierIdentifier},
		[]byte{PrefixHeightByHash},
		[]byte{PrefixEntryByHeight},
	)
}

// MomentumChangesHash computes Momentum.ChangesHash = PatchHash(ms.MomentumChanges()).
func (ms *MomentumStore) MomentumChangesHash() types.Hash {
	return ms.MomentumChanges().PatchHash()
}

// FullChanges exports the complete sorted Patch including the momentum's own
// SetFrontier keys, ready for VersionedStore.Add(m.Height, m.Hash, fullPatch).
func (ms *MomentumStore) FullChanges() *storage.Patch {
	if ms.overlay == nil {
		return storage.NewPatch()
	}
	return ms.overlay.Changes()
}
