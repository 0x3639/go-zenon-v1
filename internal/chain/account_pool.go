package chain

import (
	"bytes"
	"container/list"
	"encoding/binary"
	"errors"
	"fmt"
	"slices"
	"sync"
	"sync/atomic"

	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// AccountPool bounds (spec/04 §3.2, OWNERSHIP.tsv).
const (
	// MaxUncommittedBlocksPerAccount caps fast-forward uncommitted user blocks
	// per address. Embedded contract blocks and ForceAdd are exempt.
	MaxUncommittedBlocksPerAccount = 500

	// DefaultMaxUncommittedAccounts caps distinct uncommitted account managers
	// globally, evicting the oldest non-embedded manager on overflow.
	DefaultMaxUncommittedAccounts = 16_384

	// DefaultMaxUncommittedBlocksTotal caps total uncommitted blocks across all
	// accounts globally, evicting the oldest non-embedded manager(s) on overflow.
	DefaultMaxUncommittedBlocksTotal = 65_536

	// OversizedReportedLRUCap bounds the LRU tracking addresses whose
	// uncommitted pool reached MaxUncommittedBlocksPerAccount.
	OversizedReportedLRUCap = 1024
)

// AccountPool sentinel errors.
var (
	ErrNilAccountTransaction         = errors.New("chain: nil account block transaction")
	ErrUncommittedPoolFull           = errors.New("chain: account uncommitted pool limit reached")
	ErrEmbeddedBlockImmutable        = errors.New("chain: embedded block with non-zero changes hash cannot be replaced")
	ErrForkLostTieBreak              = errors.New("chain: competing block lost uncommitted fork tie-break")
	ErrAccountBlockGap               = errors.New("chain: uncommitted block does not link to account chain")
	ErrAccountHeightAlreadyConfirmed = errors.New("chain: block height is already confirmed")
	ErrBlockAlreadyInPool            = errors.New("chain: identical account block already in pool")
)

// AccountBlockTransaction pairs an AccountBlock (and optional DescendantBlocks)
// with the AccountStore mutations produced during VM execution.
type AccountBlockTransaction struct {
	Block   *nom.AccountBlock
	Changes *storage.Patch
}

// AccountEventListener receives notifications whenever uncommitted blocks are
// inserted into or evicted from AccountPool. Callbacks are ALWAYS invoked
// outside AccountPool locks (spec/02 §6 Unlock-Before-Callback Law).
type AccountEventListener interface {
	InsertAccountBlock(addr types.Address, block *nom.AccountBlock)
	DeleteAccountBlock(addr types.Address, block *nom.AccountBlock)
}

// StableStateProvider supplies lock-free MVCC FrontierViews of committed chain
// state (*storage.VersionedStore satisfies this interface directly).
type StableStateProvider interface {
	AcquireView() *storage.FrontierView
}

type uncommittedEntry struct {
	block       *nom.AccountBlock
	storedPatch *storage.Patch // includes SetFrontier keys for descendants (in order) + block
}

func (e uncommittedEntry) clone() uncommittedEntry {
	return uncommittedEntry{
		block:       e.block.Copy(),
		storedPatch: e.storedPatch.Clone(),
	}
}

type accountManager struct {
	addr      types.Address
	entries   []uncommittedEntry // strictly ascending contiguous uncommitted entries
	orderElem *list.Element      // element in AccountPool.evictOrder (nil for embedded addresses)
}

// AccountPoolSnapshot holds a deep-copied snapshot of uncommitted account state
// captured by SnapshotUncommitted and restored bit-for-bit by RestoreUncommitted.
type AccountPoolSnapshot struct {
	full     bool
	accounts map[types.Address][]uncommittedEntry
}

// addrLRU is a bounded O(1) LRU set of types.Address with zero external deps.
type addrLRU struct {
	cap   int
	ll    *list.List
	items map[types.Address]*list.Element
}

func newAddrLRU(capacity int) *addrLRU {
	if capacity <= 0 {
		capacity = OversizedReportedLRUCap
	}
	return &addrLRU{
		cap:   capacity,
		ll:    list.New(),
		items: make(map[types.Address]*list.Element, min(capacity, 64)),
	}
}

func (l *addrLRU) add(addr types.Address) (newlyAdded bool) {
	if elem, ok := l.items[addr]; ok {
		l.ll.MoveToFront(elem)
		return false
	}
	elem := l.ll.PushFront(addr)
	l.items[addr] = elem
	if l.ll.Len() > l.cap {
		oldest := l.ll.Back()
		if oldest != nil {
			l.ll.Remove(oldest)
			delete(l.items, oldest.Value.(types.Address))
		}
	}
	return true
}

func (l *addrLRU) contains(addr types.Address) bool {
	_, ok := l.items[addr]
	return ok
}

func (l *addrLRU) len() int {
	return l.ll.Len()
}

// AccountPoolConfig configures per-account and global uncommitted caps on AccountPool.
// Zero or negative caps default to MaxUncommittedBlocksPerAccount (500),
// DefaultMaxUncommittedAccounts (16,384), and DefaultMaxUncommittedBlocksTotal (65,536).
type AccountPoolConfig struct {
	Stable                    StableStateProvider
	MaxUncommittedPerAccount  int
	MaxUncommittedAccounts    int
	MaxUncommittedBlocksTotal int
}

type cachedViewRelease struct {
	view *storage.FrontierView
	fn   func()
}

type accountPoolMomentumHelpers struct {
	sporkIdx    *SporkIndex
	chainCache  *cache.ChainCache
	rollbackSeq *atomic.Uint64
}

func noopRelease() {}

// AccountPool manages per-account uncommitted transaction chains on top of the
// committed StableStateProvider (spec/01 §4.2, spec/04 §3.2, spec/09 §3.3).
//
// Invariants:
//   - Zero-Alloc Read Misses: read-only queries NEVER insert into managers.
//   - Lock rank: L4 (mu). Never holds mu while invoking listener callbacks.
//   - Uncommitted fork replacement breaks priority ties in favor of strictly
//     SMALLER 32-byte Hash (spec/10 §3 #9).
type AccountPool struct {
	stable                    StableStateProvider
	maxUncommitted            int
	maxUncommittedAccounts    int
	maxUncommittedBlocksTotal int

	cachedRel  atomic.Pointer[cachedViewRelease]
	momHelpers atomic.Pointer[accountPoolMomentumHelpers]
	// forceAddDirty asks MomentumPool to run a recency prune on its next commit.
	// It is set when blocks enter without the admission recency check (force-add,
	// snapshot restore) and when a prune keeps a block it could not judge.
	forceAddDirty atomic.Bool

	mu                sync.RWMutex
	managers          map[types.Address]*accountManager
	evictOrder        *list.List // front = oldest non-embedded manager, back = newest
	totalBlocks       int
	oversizedReported *addrLRU

	listenersMu sync.RWMutex
	listeners   []AccountEventListener
}

func (ap *AccountPool) consumeForceAddDirty() bool {
	if ap == nil {
		return false
	}
	return ap.forceAddDirty.Swap(false)
}

// attachMomentumHelpers wires MomentumPool's SporkIndex and ChainCache into ap
// so non-forced AddAccountBlockTransaction recency checks stay lock-free/O(1).
func (ap *AccountPool) attachMomentumHelpers(sporkIdx *SporkIndex, cc *cache.ChainCache) {
	ap.attachMomentumHelpersWithRollbackSeq(sporkIdx, cc, nil)
}

func (ap *AccountPool) attachMomentumHelpersWithRollbackSeq(sporkIdx *SporkIndex, cc *cache.ChainCache, rollbackSeq *atomic.Uint64) {
	if ap == nil {
		return
	}
	ap.momHelpers.Store(&accountPoolMomentumHelpers{
		sporkIdx:    sporkIdx,
		chainCache:  cc,
		rollbackSeq: rollbackSeq,
	})
}

// NewAccountPool constructs an AccountPool backed by stable (which may be nil
// for standalone mempool tests with an empty committed chain).
func NewAccountPool(stable StableStateProvider) *AccountPool {
	return NewAccountPoolWithConfig(AccountPoolConfig{Stable: stable})
}

// NewAccountPoolWithLimit constructs an AccountPool with a custom per-account
// uncommitted user-block depth cap (defaults to MaxUncommittedBlocksPerAccount if <= 0).
func NewAccountPoolWithLimit(stable StableStateProvider, maxUncommitted int) *AccountPool {
	return NewAccountPoolWithConfig(AccountPoolConfig{
		Stable:                   stable,
		MaxUncommittedPerAccount: maxUncommitted,
	})
}

// NewAccountPoolWithConfig constructs an AccountPool with explicit per-account
// and global uncommitted account/block bounds.
func NewAccountPoolWithConfig(cfg AccountPoolConfig) *AccountPool {
	perAcct := cfg.MaxUncommittedPerAccount
	if perAcct <= 0 {
		perAcct = MaxUncommittedBlocksPerAccount
	}
	maxAccts := cfg.MaxUncommittedAccounts
	if maxAccts <= 0 {
		maxAccts = DefaultMaxUncommittedAccounts
	}
	maxTotal := cfg.MaxUncommittedBlocksTotal
	if maxTotal <= 0 {
		maxTotal = DefaultMaxUncommittedBlocksTotal
	}
	return &AccountPool{
		stable:                    cfg.Stable,
		maxUncommitted:            perAcct,
		maxUncommittedAccounts:    maxAccts,
		maxUncommittedBlocksTotal: maxTotal,
		managers:                  make(map[types.Address]*accountManager),
		evictOrder:                list.New(),
		oversizedReported:         newAddrLRU(OversizedReportedLRUCap),
	}
}

// RegisterListener registers l for uncommitted block insert/delete events.
func (ap *AccountPool) RegisterListener(l AccountEventListener) {
	if l == nil {
		return
	}
	ap.listenersMu.Lock()
	ap.listeners = append(ap.listeners, l)
	ap.listenersMu.Unlock()
}

// UnregisterListener removes l from the registered listeners list.
func (ap *AccountPool) UnregisterListener(l AccountEventListener) {
	if l == nil {
		return
	}
	ap.listenersMu.Lock()
	for i := len(ap.listeners) - 1; i >= 0; i-- {
		if ap.listeners[i] == l {
			ap.listeners = append(ap.listeners[:i], ap.listeners[i+1:]...)
		}
	}
	ap.listenersMu.Unlock()
}

func (ap *AccountPool) notifyEvents(addr types.Address, deleted, inserted []*nom.AccountBlock) {
	if len(deleted) == 0 && len(inserted) == 0 {
		return
	}
	ap.listenersMu.RLock()
	if len(ap.listeners) == 0 {
		ap.listenersMu.RUnlock()
		return
	}
	snapshot := make([]AccountEventListener, len(ap.listeners))
	copy(snapshot, ap.listeners)
	ap.listenersMu.RUnlock()

	for _, blk := range deleted {
		for _, l := range snapshot {
			l.DeleteAccountBlock(addr, blk.Copy())
		}
	}
	for _, blk := range inserted {
		for _, l := range snapshot {
			l.InsertAccountBlock(addr, blk.Copy())
		}
	}
}

// UncommittedAccountCount returns the number of addresses currently holding
// uncommitted blocks in ap.managers (strictly 0 when idle or after read misses).
func (ap *AccountPool) UncommittedAccountCount() int {
	ap.mu.RLock()
	defer ap.mu.RUnlock()
	return len(ap.managers)
}

// UncommittedBlockCount returns the total number of uncommitted blocks across
// all accounts currently tracked in ap.managers.
func (ap *AccountPool) UncommittedBlockCount() int {
	ap.mu.RLock()
	defer ap.mu.RUnlock()
	return ap.totalBlocks
}

func (ap *AccountPool) attachManagerLocked(addr types.Address) *accountManager {
	mgr := &accountManager{addr: addr}
	if !types.IsEmbeddedAddress(addr) {
		mgr.orderElem = ap.evictOrder.PushBack(addr)
	}
	ap.managers[addr] = mgr
	return mgr
}

func (ap *AccountPool) removeManagerLocked(addr types.Address, mgr *accountManager) {
	if mgr != nil {
		ap.totalBlocks -= len(mgr.entries)
		if mgr.orderElem != nil {
			ap.evictOrder.Remove(mgr.orderElem)
			mgr.orderElem = nil
		}
		clear(mgr.entries)
		mgr.entries = nil
	}
	delete(ap.managers, addr)
}

// evictForUserAdmissionLocked ensures admitting 1 block for non-embedded
// incomingAddr respects maxUncommittedAccounts and maxUncommittedBlocksTotal by
// evicting the oldest non-embedded manager(s) other than incomingAddr.
// Atomic on failure: if insufficient evictable capacity exists, mutates nothing
// and returns false.
func (ap *AccountPool) evictForUserAdmissionLocked(
	incomingAddr types.Address,
	needNewAccount bool,
	evictedBatches *[]accountDeletionBatch,
) bool {
	if (!needNewAccount || len(ap.managers) < ap.maxUncommittedAccounts) &&
		ap.totalBlocks+1 <= ap.maxUncommittedBlocksTotal {
		return true
	}

	var victims []types.Address
	simManagers := len(ap.managers)
	simBlocks := ap.totalBlocks
	for e := ap.evictOrder.Front(); e != nil && ((needNewAccount && simManagers >= ap.maxUncommittedAccounts) || simBlocks+1 > ap.maxUncommittedBlocksTotal); e = e.Next() {
		candAddr := e.Value.(types.Address)
		if candAddr == incomingAddr {
			continue
		}
		candMgr := ap.managers[candAddr]
		if candMgr == nil {
			continue
		}
		victims = append(victims, candAddr)
		simManagers--
		simBlocks -= len(candMgr.entries)
	}
	if (needNewAccount && simManagers >= ap.maxUncommittedAccounts) || simBlocks+1 > ap.maxUncommittedBlocksTotal {
		return false
	}

	for _, victimAddr := range victims {
		victimMgr := ap.managers[victimAddr]
		if victimMgr != nil && len(victimMgr.entries) > 0 {
			del := make([]*nom.AccountBlock, 0, len(victimMgr.entries))
			for i := len(victimMgr.entries) - 1; i >= 0; i-- {
				del = append(del, victimMgr.entries[i].block.Copy())
			}
			*evictedBatches = append(*evictedBatches, accountDeletionBatch{
				addr:    victimAddr,
				deleted: del,
			})
		}
		ap.removeManagerLocked(victimAddr, victimMgr)
	}
	return true
}

// HasUncommittedBlocks reports whether addr currently has any uncommitted
// blocks without mutating ap.managers.
func (ap *AccountPool) HasUncommittedBlocks(addr types.Address) bool {
	ap.mu.RLock()
	defer ap.mu.RUnlock()
	mgr, ok := ap.managers[addr]
	return ok && len(mgr.entries) > 0
}

// GetUncommittedAccountBlocksByAddress returns deep copies of all uncommitted
// blocks for addr in ascending height order without mutating ap.managers.
func (ap *AccountPool) GetUncommittedAccountBlocksByAddress(addr types.Address) []*nom.AccountBlock {
	ap.mu.RLock()
	defer ap.mu.RUnlock()
	mgr, ok := ap.managers[addr]
	if !ok || len(mgr.entries) == 0 {
		return nil
	}
	out := make([]*nom.AccountBlock, len(mgr.entries))
	for i, e := range mgr.entries {
		out[i] = e.block.Copy()
	}
	return out
}

// GetAllUncommittedAddresses returns all addresses currently holding
// uncommitted blocks, sorted deterministically in ascending byte order.
func (ap *AccountPool) GetAllUncommittedAddresses() []types.Address {
	ap.mu.RLock()
	defer ap.mu.RUnlock()
	if len(ap.managers) == 0 {
		return nil
	}
	out := make([]types.Address, 0, len(ap.managers))
	for addr, mgr := range ap.managers {
		if len(mgr.entries) > 0 {
			out = append(out, addr)
		}
	}
	slices.SortFunc(out, func(a, b types.Address) int {
		return a.Cmp(b)
	})
	return out
}

// GetPatch returns a deep copy of the stored AccountPool patch (including
// account SetFrontier keys) for (addr, hh), or (nil, false) if absent.
// Never mutates ap.managers on a miss.
func (ap *AccountPool) GetPatch(addr types.Address, hh types.HashHeight) (*storage.Patch, bool) {
	ap.mu.RLock()
	defer ap.mu.RUnlock()
	mgr, ok := ap.managers[addr]
	if !ok || len(mgr.entries) == 0 {
		return nil, false
	}
	for _, e := range mgr.entries {
		if e.block.Identifier() == hh {
			return e.storedPatch.Clone(), true
		}
	}
	return nil, false
}

// IsOversizedReported reports whether addr is tracked in the bounded
// oversizedReported LRU.
func (ap *AccountPool) IsOversizedReported(addr types.Address) bool {
	ap.mu.RLock()
	defer ap.mu.RUnlock()
	return ap.oversizedReported.contains(addr)
}

// OversizedReportedLen returns the current number of entries in the bounded
// oversizedReported LRU (always <= OversizedReportedLRUCap).
func (ap *AccountPool) OversizedReportedLen() int {
	ap.mu.RLock()
	defer ap.mu.RUnlock()
	return ap.oversizedReported.len()
}

func (ap *AccountPool) acquireRawStableView() *storage.FrontierView {
	if ap.stable == nil {
		return nil
	}
	return ap.stable.AcquireView()
}

func (ap *AccountPool) releaseFuncFor(view *storage.FrontierView) func() {
	if view == nil {
		return noopRelease
	}
	if c := ap.cachedRel.Load(); c != nil && c.view == view {
		return c.fn
	}
	fn := view.Release
	ap.cachedRel.Store(&cachedViewRelease{view: view, fn: fn})
	return fn
}

func (ap *AccountPool) acquireStableView() (*storage.FrontierView, func()) {
	view := ap.acquireRawStableView()
	if view == nil {
		return nil, noopRelease
	}
	return view, ap.releaseFuncFor(view)
}

var accountFrontierKeyPool = sync.Pool{
	New: func() any {
		var buf [1 + types.AddressSize + 1]byte
		buf[0] = PrefixMomentumAccountStore
		buf[1+types.AddressSize] = KeyFrontierIdentifier
		return &buf
	},
}

func readCommittedFrontier(addr types.Address, view *storage.FrontierView) (types.HashHeight, error) {
	if view == nil {
		return types.ZeroHashHeight, nil
	}
	keyBuf := accountFrontierKeyPool.Get().(*[1 + types.AddressSize + 1]byte)
	copy(keyBuf[1:1+types.AddressSize], addr[:])

	var hh types.HashHeight
	ok, err := view.ViewValue(keyBuf[:], func(raw []byte) error {
		var decErr error
		hh, decErr = nom.DecodeHashHeightProto(raw)
		if decErr != nil {
			return fmt.Errorf("%w: account frontier identifier: %v", ErrCorruptEncoding, decErr)
		}
		return nil
	})
	accountFrontierKeyPool.Put(keyBuf)
	if err != nil || !ok {
		return types.ZeroHashHeight, err
	}
	return hh, nil
}

// GetFrontierAccountStore returns a read-only AccountStore at addr's latest
// state (committed frontier + any uncommitted blocks) together with a release
// function the caller MUST call once finished.
//
// Zero-alloc read miss guarantee (spec/01 §4.2, spec/04 §3.2): when addr has no
// uncommitted blocks, this NEVER mutates ap.managers and NEVER allocates a
// FlatOverlay, returning a direct read-only view over the MVCC FrontierView.
func (ap *AccountPool) GetFrontierAccountStore(addr types.Address) (*AccountStore, func()) {
	pref := AccountStorePrefix(addr)

	ap.mu.RLock()
	view := ap.acquireRawStableView()
	mgr, ok := ap.managers[addr]
	if !ok || len(mgr.entries) == 0 {
		ap.mu.RUnlock()
		return NewAccountStoreReader(addr, view, nil, pref[:]), ap.releaseFuncFor(view)
	}
	entries := make([]uncommittedEntry, len(mgr.entries))
	copy(entries, mgr.entries)
	ap.mu.RUnlock()

	committedHH, err := readCommittedFrontier(addr, view)
	if err != nil {
		view.Release()
		return NewAccountStoreReader(addr, nil, nil, pref[:]), noopRelease
	}

	startIdx := 0
	for startIdx < len(entries) && entries[startIdx].block.Height <= committedHH.Height {
		startIdx++
	}
	if startIdx < len(entries) {
		prevH, prevHeight, _, linkErr := blockLinkInfo(entries[startIdx].block)
		if linkErr != nil || prevH != committedHH.Hash || prevHeight != committedHH.Height {
			startIdx = len(entries)
		}
	}
	if startIdx >= len(entries) {
		return NewAccountStoreReader(addr, view, nil, pref[:]), ap.releaseFuncFor(view)
	}

	ov := storage.NewFlatOverlay(view, nil, pref[:])
	for i := startIdx; i < len(entries); i++ {
		applyPatchToOverlay(ov, entries[i].storedPatch)
	}
	return NewAccountStoreReader(addr, &overlayKVReader{ov: ov}, nil, nil), ap.releaseFuncFor(view)
}

// GetAccountStore returns a read-only AccountStore positioned at exact state
// (addr, hh), or (nil, noop, nil) if hh is neither the committed frontier nor
// an uncommitted entry for addr.
//
// Never mutates ap.managers on a miss.
func (ap *AccountPool) GetAccountStore(addr types.Address, hh types.HashHeight) (*AccountStore, func(), error) {
	// Fast-reject malformed non-canonical identifiers with 0 store reads and 0 allocs.
	if (hh.Height == 0) != (hh.Hash == types.ZeroHash) {
		return nil, noopRelease, nil
	}

	ap.mu.RLock()
	view := ap.acquireRawStableView()
	mgr, ok := ap.managers[addr]
	if !ok || len(mgr.entries) == 0 {
		ap.mu.RUnlock()
		committedHH, err := readCommittedFrontier(addr, view)
		if err != nil {
			view.Release()
			return nil, noopRelease, err
		}
		if hh != committedHH {
			view.Release()
			return nil, noopRelease, nil
		}
		pref := AccountStorePrefix(addr)
		return NewAccountStoreReader(addr, view, nil, pref[:]), ap.releaseFuncFor(view), nil
	}
	entries := make([]uncommittedEntry, len(mgr.entries))
	copy(entries, mgr.entries)
	ap.mu.RUnlock()

	committedHH, err := readCommittedFrontier(addr, view)
	if err != nil {
		view.Release()
		return nil, noopRelease, err
	}

	// Exact match on committed frontier: direct read-only store!
	if hh == committedHH {
		pref := AccountStorePrefix(addr)
		return NewAccountStoreReader(addr, view, nil, pref[:]), ap.releaseFuncFor(view), nil
	}

	startIdx := 0
	for startIdx < len(entries) && entries[startIdx].block.Height <= committedHH.Height {
		startIdx++
	}
	if startIdx < len(entries) {
		prevH, prevHeight, _, linkErr := blockLinkInfo(entries[startIdx].block)
		if linkErr != nil || prevH != committedHH.Hash || prevHeight != committedHH.Height {
			startIdx = len(entries)
		}
	}

	// Search surviving linked uncommitted entries for exact (Hash, Height) match.
	matchIdx := -1
	for i := startIdx; i < len(entries); i++ {
		if entries[i].block.Identifier() == hh {
			matchIdx = i
			break
		}
	}
	if matchIdx < 0 {
		view.Release()
		return nil, noopRelease, nil
	}

	pref := AccountStorePrefix(addr)
	ov := storage.NewFlatOverlay(view, nil, pref[:])
	for i := startIdx; i <= matchIdx; i++ {
		applyPatchToOverlay(ov, entries[i].storedPatch)
	}
	return NewAccountStoreReader(addr, &overlayKVReader{ov: ov}, nil, nil), ap.releaseFuncFor(view), nil
}

// blockLinkInfo extracts the parent (prevHash, prevHeight) that block (or its
// first descendant block) must link to, along with the lowest height occupied
// by this transaction.
func blockLinkInfo(b *nom.AccountBlock) (prevHash types.Hash, prevHeight uint64, startHeight uint64, err error) {
	if b == nil {
		return types.ZeroHash, 0, 0, nom.ErrNilAccountBlock
	}
	if b.Height == 0 {
		return types.ZeroHash, 0, 0, ErrInvalidBlockHeight
	}
	if len(b.DescendantBlocks) == 0 {
		return b.PreviousHash, b.Height - 1, b.Height, nil
	}
	first := b.DescendantBlocks[0]
	if first == nil || first.Height == 0 {
		return types.ZeroHash, 0, 0, ErrInvalidBlockHeight
	}
	if first.Address != b.Address {
		return types.ZeroHash, 0, 0, ErrAccountAddressMismatch
	}
	// Verify internal contiguity and address ownership across descendants -> parent.
	curH := first.Height
	curHash := first.Hash
	for i := 1; i < len(b.DescendantBlocks); i++ {
		d := b.DescendantBlocks[i]
		if d == nil || d.Height != curH+1 || d.PreviousHash != curHash {
			return types.ZeroHash, 0, 0, ErrAccountBlockGap
		}
		if d.Address != b.Address {
			return types.ZeroHash, 0, 0, ErrAccountAddressMismatch
		}
		curH = d.Height
		curHash = d.Hash
	}
	if b.Height != curH+1 || b.PreviousHash != curHash {
		return types.ZeroHash, 0, 0, ErrAccountBlockGap
	}
	return first.PreviousHash, first.Height - 1, first.Height, nil
}

// buildStoredAccountPatch clones changes and appends the 3 SetFrontier Put
// mutations ([0x00], [0x01]||hash, [0x02]||be_u64(h)) for each DescendantBlock
// (in slice order) and then for block itself (spec/03 §4.1 bullet 3).
func buildStoredAccountPatch(block *nom.AccountBlock, changes *storage.Patch) (*storage.Patch, error) {
	p := storage.NewPatch()
	if changes != nil {
		p = changes.Clone()
	}

	appendSetFrontier := func(b *nom.AccountBlock) error {
		blkBytes, err := b.SerializeProto()
		if err != nil {
			return err
		}
		hhBytes := nom.SerializeHashHeightProto(b.Identifier())

		var hashKey [1 + types.HashSize]byte
		hashKey[0] = PrefixHeightByHash
		copy(hashKey[1:], b.Hash[:])

		var heightVal [8]byte
		binary.BigEndian.PutUint64(heightVal[:], b.Height)

		var heightKey [9]byte
		heightKey[0] = PrefixEntryByHeight
		copy(heightKey[1:9], heightVal[:])

		p.Put([]byte{KeyFrontierIdentifier}, hhBytes)
		p.Put(hashKey[:], heightVal[:])
		p.Put(heightKey[:], blkBytes)
		return nil
	}

	for _, d := range block.DescendantBlocks {
		if d == nil {
			return nil, nom.ErrNilAccountBlock
		}
		if err := appendSetFrontier(d); err != nil {
			return nil, err
		}
	}
	if err := appendSetFrontier(block); err != nil {
		return nil, err
	}
	return p, nil
}

// extractAccountStatePatch returns a Patch containing all non-SetFrontier state
// entries ([0x03] balances, [0x04] storage, [0x05] chainPlasma, [0x06] received,
// [0x07] sequencer cursor) from a stored AccountPool patch.
func extractAccountStatePatch(stored *storage.Patch) *storage.Patch {
	out := storage.NewPatch()
	if stored == nil {
		return out
	}
	for _, e := range stored.Entries() {
		if IsStoreFrontierKey(e.Key) {
			continue
		}
		if e.Deleted {
			out.Delete(e.Key)
		} else {
			out.Put(e.Key, e.Value)
		}
	}
	return out
}

// compareUncommittedPriority compares incoming vs existing according to
// spec/04 §3.2 and spec/10 §3 #9:
//   - Post-DP (isDP=true): pow.HigherPrice(incoming, existing, pF, pW, true).
//   - Pre-DP (isDP=false): cross-multiplied TotalPlasma/BasePlasma ratio.
//   - Exact priority tie: strictly SMALLER 32-byte Hash wins (bytes.Compare < 0).
//
// Returns nil if incoming strictly beats existing; otherwise returns
// pow.ErrBlockPriceWorse or ErrForkLostTieBreak.
func compareUncommittedPriority(incoming, existing *nom.AccountBlock, isDP bool, pF, pW uint64) error {
	var priceCmp int
	if isDP {
		c, _ := pow.HigherPrice(
			incoming.FusedPlasma, incoming.Difficulty, incoming.BasePlasma,
			existing.FusedPlasma, existing.Difficulty, existing.BasePlasma,
			pF, pW, true,
		)
		priceCmp = c
	} else {
		lhs, _ := common.FromUint64(incoming.TotalPlasma).Mul(common.FromUint64(existing.BasePlasma))
		rhs, _ := common.FromUint64(existing.TotalPlasma).Mul(common.FromUint64(incoming.BasePlasma))
		priceCmp = lhs.Cmp(rhs)
	}

	if priceCmp < 0 {
		return pow.ErrBlockPriceWorse
	}
	if priceCmp > 0 {
		return nil
	}
	// Exact priority tie: strictly smaller 32-byte Hash wins in AccountPool!
	if bytes.Compare(incoming.Hash[:], existing.Hash[:]) < 0 {
		return nil
	}
	return ErrForkLostTieBreak
}

// AddAccountBlockTransaction inserts tx into the account's uncommitted chain,
// enforcing MaxUncommittedBlocksPerAccount=500 (user fast-forward blocks only),
// embedded non-zero ChangesHash immutability, uncommitted fork replacement with
// strictly-smaller-hash tie-breaking, and SetFrontier patch persistence.
func (ap *AccountPool) AddAccountBlockTransaction(tx *AccountBlockTransaction, isDP bool, pF, pW uint64) error {
	if tx == nil || tx.Block == nil {
		return ErrNilAccountTransaction
	}
	incoming := tx.Block.Copy()
	prevHash, prevHeight, startHeight, err := blockLinkInfo(incoming)
	if err != nil {
		return err
	}
	storedPatch, err := buildStoredAccountPatch(incoming, tx.Changes)
	if err != nil {
		return err
	}

	addr := incoming.Address
	prevID := types.HashHeight{Hash: prevHash, Height: prevHeight}

	var evictedBatches []accountDeletionBatch
	var deleted []*nom.AccountBlock
	var inserted []*nom.AccountBlock

	ap.mu.Lock()
	view := ap.acquireRawStableView()
	committedHH, err := readCommittedFrontier(addr, view)
	if err != nil {
		if view != nil {
			view.Release()
		}
		ap.mu.Unlock()
		return err
	}

	if startHeight <= committedHH.Height {
		if view != nil {
			view.Release()
		}
		ap.mu.Unlock()
		return ErrAccountHeightAlreadyConfirmed
	}

	if view != nil && view.Height > 1 && !types.IsEmbeddedAddress(addr) {
		var sporkIdx *SporkIndex
		var cc *cache.ChainCache
		var rollbackSeq *atomic.Uint64
		if h := ap.momHelpers.Load(); h != nil {
			sporkIdx = h.sporkIdx
			cc = h.chainCache
			rollbackSeq = h.rollbackSeq
		}
		ms := NewMomentumStoreReader(view, nil, sporkIdx, nil)
		ms.SetChainCache(cc)
		ms.SetRollbackSeq(rollbackSeq)
		if vs, ok := ap.stable.(*storage.VersionedStore); ok && (sporkIdx != nil || cc != nil) {
			ms.SetCanonicalStore(vs)
		}
		req, reqErr := NewAcknowledgementRequirement(ms)
		if reqErr != nil {
			view.Release()
			ap.mu.Unlock()
			return reqErr
		}
		if req.Active() {
			if checkErr := req.Check(incoming); checkErr != nil {
				view.Release()
				ap.mu.Unlock()
				return checkErr
			}
		}
	}
	if view != nil {
		view.Release()
	}

	mgr := ap.managers[addr]
	// Prune any stale prefix or unlinked entries superseded by committedHH.
	if mgr != nil {
		ap.pruneConfirmedPrefixLocked(addr, mgr, committedHH, &deleted)
		if len(mgr.entries) == 0 {
			ap.removeManagerLocked(addr, mgr)
			mgr = nil
		}
	}

	curFrontier := committedHH
	if mgr != nil && len(mgr.entries) > 0 {
		curFrontier = mgr.entries[len(mgr.entries)-1].block.Identifier()
	}

	// Case 1: Fast-forward append at current frontier.
	if prevID == curFrontier {
		if !types.IsEmbeddedAddress(addr) {
			if isDP && pF >= pow.MinResourcePrice && pW >= pow.MinResourcePrice && incoming.BasePlasma > 0 {
				if !pow.ValidPrice(incoming.FusedPlasma, incoming.Difficulty, incoming.BasePlasma, pF, pW, true) {
					ap.mu.Unlock()
					ap.notifyEvents(addr, deleted, nil)
					return pow.ErrBlockPriceTooSmall
				}
			}
			if mgr != nil && len(mgr.entries) >= ap.maxUncommitted {
				ap.oversizedReported.add(addr)
				ap.mu.Unlock()
				ap.notifyEvents(addr, deleted, nil)
				return ErrUncommittedPoolFull
			}
			if !ap.evictForUserAdmissionLocked(addr, mgr == nil, &evictedBatches) {
				ap.mu.Unlock()
				ap.notifyEvents(addr, deleted, nil)
				return ErrUncommittedPoolFull
			}
		}
		if mgr == nil {
			mgr = ap.attachManagerLocked(addr)
		}
		mgr.entries = append(mgr.entries, uncommittedEntry{
			block:       incoming,
			storedPatch: storedPatch,
		})
		ap.totalBlocks++
		inserted = append(inserted, incoming.Copy())
		ap.mu.Unlock()
		ap.notifyDeletionBatches(evictedBatches)
		ap.notifyEvents(addr, deleted, inserted)
		return nil
	}

	// Case 2: Competing uncommitted fork replacing an existing uncommitted slot.
	if mgr == nil || len(mgr.entries) == 0 {
		ap.mu.Unlock()
		ap.notifyEvents(addr, deleted, nil)
		return ErrAccountBlockGap
	}

	replaceIdx := -1
	if prevID == committedHH {
		replaceIdx = 0
	} else {
		for i := 0; i < len(mgr.entries)-1; i++ {
			if mgr.entries[i].block.Identifier() == prevID {
				replaceIdx = i + 1
				break
			}
		}
	}
	if replaceIdx < 0 {
		ap.mu.Unlock()
		ap.notifyEvents(addr, deleted, nil)
		return ErrAccountBlockGap
	}

	existingEntry := &mgr.entries[replaceIdx]
	existing := existingEntry.block
	if existing.Hash == incoming.Hash && existing.Height == incoming.Height {
		// Same-hash embedded ContractReceive canonicalization: if an uncommitted
		// ContractReceive had non-zero unhashed BasePlasma/TotalPlasma fields while
		// incoming carries canonical zero plasma with identical ChangesHash, update
		// the entry in-place so poisoned plasma fields never stay stuck in pool.
		if types.IsEmbeddedAddress(addr) &&
			incoming.BlockType == nom.BlockTypeContractReceive &&
			existing.ChangesHash == incoming.ChangesHash &&
			(existing.BasePlasma != 0 || existing.TotalPlasma != 0) &&
			incoming.BasePlasma == 0 && incoming.TotalPlasma == 0 {
			existingEntry.block = incoming.Copy()
			if tx.Changes != nil {
				existingEntry.storedPatch = storedPatch
			} else if canonPatch, pErr := buildStoredAccountPatch(incoming, extractAccountStatePatch(existingEntry.storedPatch)); pErr == nil {
				existingEntry.storedPatch = canonPatch
			}
			ap.mu.Unlock()
			ap.notifyEvents(addr, deleted, nil)
			return nil
		}
		ap.mu.Unlock()
		ap.notifyEvents(addr, deleted, nil)
		return ErrBlockAlreadyInPool
	}
	if types.IsEmbeddedAddress(addr) && existing.ChangesHash != types.ZeroHash {
		ap.mu.Unlock()
		ap.notifyEvents(addr, deleted, nil)
		return ErrEmbeddedBlockImmutable
	}

	if err := compareUncommittedPriority(incoming, existing, isDP, pF, pW); err != nil {
		ap.mu.Unlock()
		ap.notifyEvents(addr, deleted, nil)
		return err
	}

	// Incoming wins: pop entries[replaceIdx:] (clearing truncated slots for GC) and install incoming.
	poppedCount := len(mgr.entries) - replaceIdx
	for i := len(mgr.entries) - 1; i >= replaceIdx; i-- {
		deleted = append(deleted, mgr.entries[i].block.Copy())
	}
	clear(mgr.entries[replaceIdx:])
	mgr.entries = append(mgr.entries[:replaceIdx], uncommittedEntry{
		block:       incoming,
		storedPatch: storedPatch,
	})
	ap.totalBlocks += 1 - poppedCount
	inserted = append(inserted, incoming.Copy())

	ap.mu.Unlock()
	ap.notifyEvents(addr, deleted, inserted)
	return nil
}

// ForceAddAccountBlockTransaction authoritatively adds or replaces tx in
// AccountPool (spec/04 §3.2, spec/09 §3.3):
//   - Exempt from MaxUncommittedBlocksPerAccount=500.
//   - Exempt from embedded immutability and price/hash tie-break checks.
//   - If an uncommitted block with the same (Hash, Height) exists with unequal
//     wire bytes (!EqualBytes) or a different patch, pops higher uncommitted
//     blocks, replaces the slot with tx, and replays all higher uncommitted
//     blocks that still link cleanly.
func (ap *AccountPool) ForceAddAccountBlockTransaction(tx *AccountBlockTransaction) error {
	if tx == nil || tx.Block == nil {
		return ErrNilAccountTransaction
	}
	incoming := tx.Block.Copy()
	prevHash, prevHeight, startHeight, err := blockLinkInfo(incoming)
	if err != nil {
		return err
	}
	storedPatch, err := buildStoredAccountPatch(incoming, tx.Changes)
	if err != nil {
		return err
	}

	addr := incoming.Address
	prevID := types.HashHeight{Hash: prevHash, Height: prevHeight}

	var deleted []*nom.AccountBlock
	var inserted []*nom.AccountBlock

	ap.mu.Lock()
	view := ap.acquireRawStableView()
	committedHH, err := readCommittedFrontier(addr, view)
	view.Release()
	if err != nil {
		ap.mu.Unlock()
		return err
	}

	if startHeight <= committedHH.Height {
		ap.mu.Unlock()
		return ErrAccountHeightAlreadyConfirmed
	}

	mgr := ap.managers[addr]
	if mgr != nil {
		ap.pruneConfirmedPrefixLocked(addr, mgr, committedHH, &deleted)
		if len(mgr.entries) == 0 {
			ap.removeManagerLocked(addr, mgr)
			mgr = nil
		}
	}

	curFrontier := committedHH
	if mgr != nil && len(mgr.entries) > 0 {
		curFrontier = mgr.entries[len(mgr.entries)-1].block.Identifier()
	}

	// Case 1: Fast-forward append (exempt from 500 cap!).
	if prevID == curFrontier {
		if mgr == nil {
			mgr = ap.attachManagerLocked(addr)
		}
		mgr.entries = append(mgr.entries, uncommittedEntry{
			block:       incoming,
			storedPatch: storedPatch,
		})
		ap.totalBlocks++
		ap.forceAddDirty.Store(true)
		inserted = append(inserted, incoming.Copy())
		ap.mu.Unlock()
		ap.notifyEvents(addr, deleted, inserted)
		return nil
	}

	if mgr == nil || len(mgr.entries) == 0 {
		ap.mu.Unlock()
		ap.notifyEvents(addr, deleted, nil)
		return ErrAccountBlockGap
	}

	replaceIdx := -1
	if prevID == committedHH {
		replaceIdx = 0
	} else {
		for i := 0; i < len(mgr.entries)-1; i++ {
			if mgr.entries[i].block.Identifier() == prevID {
				replaceIdx = i + 1
				break
			}
		}
	}
	if replaceIdx < 0 {
		ap.mu.Unlock()
		ap.notifyEvents(addr, deleted, nil)
		return ErrAccountBlockGap
	}

	existing := mgr.entries[replaceIdx]
	// Case 2: Same (Hash, Height) -> idempotent if EqualBytes && same patch;
	// otherwise pop higher uncommitted blocks, replace with incoming, and replay
	// all higher uncommitted blocks that still link cleanly.
	if existing.block.Hash == incoming.Hash && existing.block.Height == incoming.Height {
		if existing.block.EqualBytes(incoming) && bytes.Equal(existing.storedPatch.Dump(), storedPatch.Dump()) {
			ap.mu.Unlock()
			ap.notifyEvents(addr, deleted, nil)
			return nil
		}
		var tail []uncommittedEntry
		if replaceIdx+1 < len(mgr.entries) {
			tail = make([]uncommittedEntry, len(mgr.entries)-(replaceIdx+1))
			copy(tail, mgr.entries[replaceIdx+1:])
		}

		poppedCount := len(mgr.entries) - replaceIdx
		for i := len(mgr.entries) - 1; i >= replaceIdx; i-- {
			deleted = append(deleted, mgr.entries[i].block.Copy())
		}
		clear(mgr.entries[replaceIdx:])
		mgr.entries = append(mgr.entries[:replaceIdx], uncommittedEntry{
			block:       incoming,
			storedPatch: storedPatch,
		})
		ap.totalBlocks += 1 - poppedCount
		ap.forceAddDirty.Store(true)
		inserted = append(inserted, incoming.Copy())

		// Replay higher uncommitted blocks cleanly (same identifier preserves links).
		for _, te := range tail {
			tPrevHash, tPrevHeight, _, tErr := blockLinkInfo(te.block)
			if tErr != nil {
				break
			}
			curTop := mgr.entries[len(mgr.entries)-1].block.Identifier()
			if tPrevHash != curTop.Hash || tPrevHeight != curTop.Height {
				break
			}
			mgr.entries = append(mgr.entries, te)
			ap.totalBlocks++
			inserted = append(inserted, te.block.Copy())
		}

		ap.mu.Unlock()
		ap.notifyEvents(addr, deleted, inserted)
		return nil
	}

	// Case 3: Different hash at replaceIdx -> pop [replaceIdx:] and install incoming.
	poppedCount := len(mgr.entries) - replaceIdx
	for i := len(mgr.entries) - 1; i >= replaceIdx; i-- {
		deleted = append(deleted, mgr.entries[i].block.Copy())
	}
	clear(mgr.entries[replaceIdx:])
	mgr.entries = append(mgr.entries[:replaceIdx], uncommittedEntry{
		block:       incoming,
		storedPatch: storedPatch,
	})
	ap.totalBlocks += 1 - poppedCount
	ap.forceAddDirty.Store(true)
	inserted = append(inserted, incoming.Copy())

	ap.mu.Unlock()
	ap.notifyEvents(addr, deleted, inserted)
	return nil
}

// SnapshotUncommitted deep-copies uncommitted state for the listed addresses,
// or for the entire pool when len(addrs) == 0, so failed side-chain imports
// can restore uncommitted pool state bit-for-bit via RestoreUncommitted.
func (ap *AccountPool) SnapshotUncommitted(addrs ...types.Address) *AccountPoolSnapshot {
	ap.mu.RLock()
	defer ap.mu.RUnlock()

	if len(addrs) == 0 {
		snap := &AccountPoolSnapshot{
			full:     true,
			accounts: make(map[types.Address][]uncommittedEntry, len(ap.managers)),
		}
		for addr, mgr := range ap.managers {
			if len(mgr.entries) == 0 {
				continue
			}
			cp := make([]uncommittedEntry, len(mgr.entries))
			for i, e := range mgr.entries {
				cp[i] = e.clone()
			}
			snap.accounts[addr] = cp
		}
		return snap
	}

	snap := &AccountPoolSnapshot{
		full:     false,
		accounts: make(map[types.Address][]uncommittedEntry, len(addrs)),
	}
	for _, addr := range addrs {
		mgr, ok := ap.managers[addr]
		if !ok || len(mgr.entries) == 0 {
			snap.accounts[addr] = nil // explicitly record absence so restore removes transient additions
			continue
		}
		cp := make([]uncommittedEntry, len(mgr.entries))
		for i, e := range mgr.entries {
			cp[i] = e.clone()
		}
		snap.accounts[addr] = cp
	}
	return snap
}

// RestoreUncommitted restores uncommitted pool state bit-for-bit from snap.
func (ap *AccountPool) RestoreUncommitted(snap *AccountPoolSnapshot) {
	if snap == nil {
		return
	}

	ap.mu.Lock()
	defer ap.mu.Unlock()

	addrs := make([]types.Address, 0, len(snap.accounts))
	for addr := range snap.accounts {
		addrs = append(addrs, addr)
	}
	slices.SortFunc(addrs, func(a, b types.Address) int {
		return a.Cmp(b)
	})

	if snap.full {
		ap.managers = make(map[types.Address]*accountManager, len(snap.accounts))
		ap.evictOrder.Init()
		ap.totalBlocks = 0
		for _, addr := range addrs {
			entries := snap.accounts[addr]
			if len(entries) == 0 {
				continue
			}
			cp := make([]uncommittedEntry, len(entries))
			for i, e := range entries {
				cp[i] = e.clone()
			}
			mgr := ap.attachManagerLocked(addr)
			mgr.entries = cp
			ap.totalBlocks += len(cp)
		}
		if ap.totalBlocks > 0 {
			ap.forceAddDirty.Store(true)
		}
		return
	}

	for _, addr := range addrs {
		entries := snap.accounts[addr]
		if len(entries) == 0 {
			if existing, ok := ap.managers[addr]; ok {
				ap.removeManagerLocked(addr, existing)
			}
			continue
		}
		cp := make([]uncommittedEntry, len(entries))
		for i, e := range entries {
			cp[i] = e.clone()
		}
		if mgr, ok := ap.managers[addr]; ok {
			ap.totalBlocks += len(cp) - len(mgr.entries)
			mgr.entries = cp
		} else {
			mgr := ap.attachManagerLocked(addr)
			mgr.entries = cp
			ap.totalBlocks += len(cp)
		}
	}
	if ap.totalBlocks > 0 {
		ap.forceAddDirty.Store(true)
	}
}

// PruneStaleUncommitted evaluates req.FilterUncommittedChain across all
// uncommitted user accounts, evicting each account's first definitively
// rejected block and every higher-height descendant while deleting emptied
// account managers. Blocks whose check hits an indeterminate error (storage
// I/O, a closed snapshot, unreadable historical spork state) are kept, and the
// pool re-arms its prune so the next momentum commit re-evaluates them (see
// FilterUncommittedChain).
func (ap *AccountPool) PruneStaleUncommitted(req *AcknowledgementRequirement) int {
	batches, totalEvicted := ap.pruneStaleUncommittedDeferred(req)
	ap.notifyDeletionBatches(batches)
	return totalEvicted
}

// PruneStaleUncommittedDeferred evicts exactly like PruneStaleUncommitted but
// does not invoke listeners. It returns the number of evicted blocks and a
// notify func, never nil, that dispatches their DeleteAccountBlock events.
//
// Callers that must evict while holding L1 AcquireInsert(), so that req's
// pinned frontier is still the live one, use it to keep listeners out from
// under L1: they MUST call notify only after releasing L1 (spec/02 §6
// Unlock-Before-Callback Law). Lock order is L1 chainInsertMu -> L4 apMu, as
// in MomentumPool's per-commit prune.
func (ap *AccountPool) PruneStaleUncommittedDeferred(req *AcknowledgementRequirement) (evicted int, notify func()) {
	batches, evicted := ap.pruneStaleUncommittedDeferred(req)
	if len(batches) == 0 {
		return evicted, func() {}
	}
	return evicted, func() { ap.notifyDeletionBatches(batches) }
}

// pruneStaleUncommittedDeferred performs state eviction under ap.mu and returns
// pending deletion notifications WITHOUT invoking listeners so callers such as
// MomentumPool can fire callbacks strictly outside opMu and L1 AcquireInsert().
//
// When a block is kept only because its check hit an indeterminate error, this
// pass has not judged it. MomentumPool consumes its prune triggers before the
// pass runs, so forceAddDirty is set again here: the next momentum commit then
// prunes once more, and keeps doing so until every kept block gets a verdict.
// Without it a block that turned stale during a transient read failure would
// sit in the pool until an unrelated rollback or spork change.
func (ap *AccountPool) pruneStaleUncommittedDeferred(req *AcknowledgementRequirement) ([]accountDeletionBatch, int) {
	if req == nil || !req.Active() {
		return nil, 0
	}

	var batches []accountDeletionBatch
	totalEvicted := 0
	rearm := false

	ap.mu.Lock()
	if len(ap.managers) == 0 {
		ap.mu.Unlock()
		return nil, 0
	}
	for addr, mgr := range ap.managers {
		if len(mgr.entries) == 0 || types.IsEmbeddedAddress(addr) {
			continue
		}
		blocks := make([]*nom.AccountBlock, len(mgr.entries))
		for i, e := range mgr.entries {
			blocks[i] = e.block
		}
		kept, evicted, indeterminate := req.filterUncommittedChain(blocks)
		if indeterminate {
			rearm = true
		}
		if len(evicted) == 0 {
			continue
		}
		evCopy := make([]*nom.AccountBlock, len(evicted))
		for i, b := range evicted {
			evCopy[i] = b.Copy()
		}
		batches = append(batches, accountDeletionBatch{addr: addr, deleted: evCopy})
		totalEvicted += len(evicted)

		if len(kept) == 0 {
			ap.removeManagerLocked(addr, mgr)
		} else {
			ap.totalBlocks -= len(mgr.entries) - len(kept)
			clear(mgr.entries[len(kept):])
			mgr.entries = mgr.entries[:len(kept)]
		}
	}
	if rearm {
		ap.forceAddDirty.Store(true)
	}
	ap.mu.Unlock()
	return batches, totalEvicted
}

type accountDeletionBatch struct {
	addr    types.Address
	deleted []*nom.AccountBlock
}

// OnMomentumCommitted reconciles uncommitted accounts against the newly
// committed blocks in a momentum. Only touches accounts present in BOTH
// committed and ap.managers (O(1) no-op when ap.managers is empty during bulk
// sync; spec/01 §4.2), pruning confirmed heights, preserving fast-forward
// uncommitted blocks that still link cleanly, and deleting emptied managers.
func (ap *AccountPool) OnMomentumCommitted(committed []*nom.AccountBlock) {
	batches := ap.reconcileMomentumCommitted(committed)
	ap.notifyDeletionBatches(batches)
}

// reconcileMomentumCommitted performs state reconciliation under ap.mu and
// returns pending deletion notifications WITHOUT invoking listeners so callers
// such as MomentumPool can release their own locks before dispatching callbacks
// (spec/02 §6 Unlock-Before-Callback Law).
func (ap *AccountPool) reconcileMomentumCommitted(committed []*nom.AccountBlock) []accountDeletionBatch {
	if len(committed) == 0 {
		return nil
	}

	var batches []accountDeletionBatch

	ap.mu.Lock()
	if len(ap.managers) == 0 {
		ap.mu.Unlock()
		return nil
	}

	// Track highest committed (Hash, Height) ONLY for addresses present in ap.managers.
	highest := make(map[types.Address]types.HashHeight)
	for _, blk := range committed {
		if blk == nil {
			continue
		}
		if _, tracked := ap.managers[blk.Address]; !tracked {
			continue
		}
		cur := highest[blk.Address]
		if blk.Height >= cur.Height {
			highest[blk.Address] = blk.Identifier()
		}
	}

	for addr, confirmedHH := range highest {
		mgr := ap.managers[addr]
		if mgr == nil || len(mgr.entries) == 0 {
			ap.removeManagerLocked(addr, mgr)
			continue
		}
		var del []*nom.AccountBlock
		ap.pruneConfirmedPrefixLocked(addr, mgr, confirmedHH, &del)
		if len(mgr.entries) == 0 {
			ap.removeManagerLocked(addr, mgr)
		}
		if len(del) > 0 {
			batches = append(batches, accountDeletionBatch{addr: addr, deleted: del})
		}
	}
	ap.mu.Unlock()
	return batches
}

func (ap *AccountPool) notifyDeletionBatches(batches []accountDeletionBatch) {
	for _, batch := range batches {
		ap.notifyEvents(batch.addr, batch.deleted, nil)
	}
}

// pruneConfirmedPrefixLocked removes entries <= confirmedHH.Height and ALWAYS
// verifies that the first surviving uncommitted block still links cleanly to
// confirmedHH (catching competing-fork reorgs, height-0 rollbacks, and
// descendant-height overlaps), clearing evicted slice slots for GC and keeping
// ap.totalBlocks strictly synchronized.
func (ap *AccountPool) pruneConfirmedPrefixLocked(_ types.Address, mgr *accountManager, confirmedHH types.HashHeight, deleted *[]*nom.AccountBlock) {
	oldLen := len(mgr.entries)
	if oldLen == 0 {
		return
	}
	keepStart := 0
	for keepStart < len(mgr.entries) && mgr.entries[keepStart].block.Height <= confirmedHH.Height {
		*deleted = append(*deleted, mgr.entries[keepStart].block.Copy())
		keepStart++
	}
	remaining := mgr.entries[keepStart:]
	if len(remaining) == 0 {
		ap.totalBlocks -= oldLen
		clear(mgr.entries)
		mgr.entries = nil
		return
	}
	// Unconditionally verify the first surviving uncommitted block links to confirmedHH.
	prevHash, prevHeight, startHeight, err := blockLinkInfo(remaining[0].block)
	if err != nil || startHeight <= confirmedHH.Height || prevHash != confirmedHH.Hash || prevHeight != confirmedHH.Height {
		for _, e := range remaining {
			*deleted = append(*deleted, e.block.Copy())
		}
		ap.totalBlocks -= oldLen
		clear(mgr.entries)
		mgr.entries = nil
		return
	}
	if keepStart == 0 {
		return
	}
	ap.totalBlocks -= keepStart
	trimmed := make([]uncommittedEntry, len(remaining))
	copy(trimmed, remaining)
	clear(mgr.entries)
	mgr.entries = trimmed
}

func applyPatchToOverlay(ov *storage.FlatOverlay, p *storage.Patch) {
	if p == nil || p.Len() == 0 {
		return
	}
	for _, e := range p.Entries() {
		if e.Deleted {
			ov.Delete(e.Key)
		} else {
			ov.Put(e.Key, e.Value)
		}
	}
}
