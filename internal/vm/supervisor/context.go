// Package supervisor implements the Layer 6 Zenon VM execution engine,
// 32-variant spork-indexed contract registry, stateless panic-recovering
// Supervisor dispatcher, and MomentumVM global state transition executor
// (spec/05 §1.2, §4, OWNERSHIP.tsv line 18).
package supervisor

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
	"slices"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

const sporkInfoStoragePrefix byte = 0x01

// AccountVmContextConfig configures a per-transaction AccountVmContext.
type AccountVmContextConfig struct {
	Address          types.Address
	Overlay          *storage.FlatOverlay // optional; built over BaseAccountStore when nil
	BaseAccountStore *chain.AccountStore  // read-only backing account state when Overlay is nil
	MomentumStore    *chain.MomentumStore
	FrontierMomentum *nom.Momentum // optional; resolved from MomentumStore if nil
	Block            *nom.AccountBlock
	SporkHeight      uint64 // optional; defaults to Block.MomentumAcknowledged.Height or FrontierMomentum.Height
	Params           *common.ProtocolParams
	EpochStats       engine.EpochStatsProvider
	ChainCache       *cache.ChainCache
	StoreLoader      verifier.MomentumStoreLoader
}

// AccountVmContext implements abi_common.VmContext over a single-goroutine
// account-scoped *storage.FlatOverlay with Save/Reset/Done checkpoints and
// canonical AccountChanges / ChangesHash export (spec/05 §4, OWNERSHIP.tsv).
type AccountVmContext struct {
	address          types.Address
	overlay          *storage.FlatOverlay
	accountStore     *chain.AccountStore
	momentumStore    *chain.MomentumStore
	frontierMomentum *nom.Momentum
	block            *nom.AccountBlock
	sporkHeight      uint64
	params           *common.ProtocolParams
	epochStats       engine.EpochStatsProvider
	chainCache       *cache.ChainCache
	storeLoader      verifier.MomentumStoreLoader
}

var _ abi_common.VmContext = (*AccountVmContext)(nil)

// NewAccountVmContext constructs an AccountVmContext from cfg.
// If cfg.Overlay is nil, a fresh FlatOverlay is layered over cfg.BaseAccountStore
// (or cfg.MomentumStore.GetAccountStore(cfg.Address) if BaseAccountStore is nil).
func NewAccountVmContext(cfg AccountVmContextConfig) *AccountVmContext {
	params := abi_common.ResolveParams(cfg.Params)

	ov := cfg.Overlay
	if ov == nil {
		baseAS := cfg.BaseAccountStore
		if baseAS == nil && cfg.MomentumStore != nil {
			baseAS = cfg.MomentumStore.GetAccountStore(cfg.Address)
		}
		var baseReader storage.KVReader
		if baseAS != nil {
			baseReader = &accountStoreKVReader{as: baseAS}
		}
		ov = storage.NewFlatOverlay(baseReader, nil, nil)
	}

	sporkHeight := cfg.SporkHeight
	if sporkHeight == 0 && cfg.Block != nil && cfg.Block.MomentumAcknowledged.Height > 0 {
		sporkHeight = cfg.Block.MomentumAcknowledged.Height
	}

	frontier := cfg.FrontierMomentum
	if frontier == nil && cfg.MomentumStore != nil {
		if sporkHeight > 0 {
			if m, err := cfg.MomentumStore.ByHeight(sporkHeight); err == nil && m != nil {
				frontier = m
			}
		}
		if frontier == nil {
			if m, err := cfg.MomentumStore.Frontier(); err == nil {
				frontier = m
			}
		}
	}
	if sporkHeight == 0 && frontier != nil {
		sporkHeight = frontier.Height
	}

	return &AccountVmContext{
		address:          cfg.Address,
		overlay:          ov,
		accountStore:     chain.NewAccountStoreOverlay(cfg.Address, ov),
		momentumStore:    cfg.MomentumStore,
		frontierMomentum: frontier,
		block:            cfg.Block,
		sporkHeight:      sporkHeight,
		params:           params,
		epochStats:       cfg.EpochStats,
		chainCache:       cfg.ChainCache,
		storeLoader:      cfg.StoreLoader,
	}
}

// Address returns the account address executing inside this context.
func (c *AccountVmContext) Address() types.Address { return c.address }

// Overlay returns the underlying account-scoped FlatOverlay.
func (c *AccountVmContext) Overlay() *storage.FlatOverlay { return c.overlay }

// GetAccountStore returns the writable overlay-backed AccountStore.
func (c *AccountVmContext) GetAccountStore() *chain.AccountStore { return c.accountStore }

// GetMomentumStore returns the read-only MomentumStore snapshot.
func (c *AccountVmContext) GetMomentumStore() *chain.MomentumStore { return c.momentumStore }

// FrontierMomentum returns the momentum context for contract execution.
func (c *AccountVmContext) FrontierMomentum() *nom.Momentum { return c.frontierMomentum }

// GetBlock returns the AccountBlock currently being executed.
func (c *AccountVmContext) GetBlock() *nom.AccountBlock { return c.block }

// Params returns the immutable ProtocolParams.
func (c *AccountVmContext) Params() *common.ProtocolParams { return c.params }

// EpochStatsProvider returns the configured consensus EpochStatsProvider (may be nil).
func (c *AccountVmContext) EpochStatsProvider() engine.EpochStatsProvider { return c.epochStats }

// SporkHeight returns the momentum height used for spork queries in this context.
func (c *AccountVmContext) SporkHeight() uint64 { return c.sporkHeight }

// IsSporkActive reports whether spork id is active and enforced at c.sporkHeight
// (always false when sporkHeight <= 1; spec/05 §1.2).
func (c *AccountVmContext) IsSporkActive(id types.Hash) bool {
	if c.momentumStore == nil {
		return false
	}
	if c.sporkHeight == 0 {
		return c.momentumStore.IsSporkActive(id)
	}
	active, err := isSporkActiveAtHeight(c.momentumStore, c.sporkHeight, id)
	if err != nil {
		return false
	}
	return active
}

// SporkMask returns the canonical 5-bit embedded contract variant mask with
// downward closure at c.sporkHeight (always 0 when sporkHeight <= 1; spec/05 §1.2).
func (c *AccountVmContext) SporkMask() uint8 {
	if c.momentumStore == nil {
		return 0
	}
	if c.sporkHeight == 0 {
		return c.momentumStore.SporkMask()
	}
	mask, err := sporkMaskAtHeight(c.momentumStore, c.sporkHeight)
	if err != nil {
		return 0
	}
	return mask
}

// GetStorage reads embedded contract storage key [0x04] || key.
// Returns (nil, nil) when the key is absent.
func (c *AccountVmContext) GetStorage(key []byte) ([]byte, error) {
	raw, ok, err := c.accountStore.GetStorage(key)
	if err != nil || !ok {
		return nil, err
	}
	return raw, nil
}

// SetStorage writes embedded contract storage key [0x04] || key -> val.
func (c *AccountVmContext) SetStorage(key, val []byte) error {
	return c.accountStore.SetStorage(key, val)
}

// DeleteStorage deletes embedded contract storage key [0x04] || key.
func (c *AccountVmContext) DeleteStorage(key []byte) error {
	return c.accountStore.DeleteStorage(key)
}

// NewStorageIter iterates over all contract storage keys beginning with prefix,
// seamlessly merging staged overlay writes and tombstones over base storage.
func (c *AccountVmContext) NewStorageIter(prefix []byte) (storage.KVIterator, error) {
	return c.accountStore.NewStorageIter(prefix)
}

// Balance returns the account's current token balance for zts.
func (c *AccountVmContext) Balance(zts types.ZenonTokenStandard) (common.Uint256, error) {
	return c.accountStore.GetBalance(zts)
}

// AddBalance credits delta to the account's zts balance (writing exact 32B BE).
func (c *AccountVmContext) AddBalance(zts types.ZenonTokenStandard, delta common.Uint256) error {
	return c.accountStore.AddBalance(zts, delta)
}

// SubBalance debits delta from the account's zts balance (writing exact 32B BE,
// mapping chain.ErrInsufficientBalance to vmerr.ErrInsufficientBalance).
func (c *AccountVmContext) SubBalance(zts types.ZenonTokenStandard, delta common.Uint256) error {
	if err := c.accountStore.SubBalance(zts, delta); err != nil {
		if errors.Is(err, chain.ErrInsufficientBalance) {
			return vmerr.ErrInsufficientBalance
		}
		return err
	}
	return nil
}

// EmitContractSend constructs a descendant BlockTypeContractSend originating
// from this contract address.
func (c *AccountVmContext) EmitContractSend(
	to types.Address,
	zts types.ZenonTokenStandard,
	amount common.Uint256,
	data []byte,
) *nom.AccountBlock {
	return abi_common.NewContractSendBlock(c.address, to, zts, amount, data)
}

// Save pushes an O(1) FlatOverlay checkpoint for speculative contract execution.
func (c *AccountVmContext) Save() int {
	return c.overlay.Save()
}

// Reset pops the most recent Save() checkpoint and rewinds all writes staged
// since that checkpoint. When no Save() checkpoint is active, Reset() is a
// no-op so pre-Save() writes (such as SequencerPopFront) survive Reset().
func (c *AccountVmContext) Reset() {
	c.overlay.Reset()
}

// Done commits the most recent Save() checkpoint in O(1).
func (c *AccountVmContext) Done() {
	c.overlay.Done()
}

// Changes exports all staged account mutations sorted strictly ascending,
// EXCLUDING the account's own [0x00], [0x01]||hash, and [0x02]||be_u64(h)
// SetFrontier keys for AccountBlock.ChangesHash (spec/03 §4.1).
func (c *AccountVmContext) Changes() *storage.Patch {
	return chain.AccountChanges(c.overlay)
}

// ChangesHash computes AccountBlock.ChangesHash = PatchHash(c.Changes()).
func (c *AccountVmContext) ChangesHash() types.Hash {
	return chain.AccountChangesHash(c.overlay)
}

// FullChanges exports all staged mutations in the account overlay.
func (c *AccountVmContext) FullChanges() *storage.Patch {
	return c.overlay.Changes()
}

func isSporkActiveAtHeight(ms *chain.MomentumStore, height uint64, sporkID types.Hash) (bool, error) {
	if height <= 1 || ms == nil {
		return false, nil
	}
	var key [1 + types.HashSize]byte
	key[0] = sporkInfoStoragePrefix
	copy(key[1:], sporkID[:])

	raw, ok, err := ms.GetAccountStore(types.SporkContract).GetStorage(key[:])
	if err != nil || !ok {
		return false, err
	}
	rec, err := chain.DecodeSporkRecord(raw)
	if err != nil {
		return false, err
	}
	return rec.Activated && rec.EnforcementHeight > 0 && rec.EnforcementHeight <= height, nil
}

func sporkMaskAtHeight(ms *chain.MomentumStore, height uint64) (uint8, error) {
	if height <= 1 || ms == nil {
		return 0, nil
	}
	acc, err := isSporkActiveAtHeight(ms, height, types.AcceleratorSpork)
	if err != nil {
		return 0, err
	}
	bl, err := isSporkActiveAtHeight(ms, height, types.BridgeAndLiquiditySpork)
	if err != nil {
		return 0, err
	}
	htlc, err := isSporkActiveAtHeight(ms, height, types.HtlcSpork)
	if err != nil {
		return 0, err
	}
	dp, err := isSporkActiveAtHeight(ms, height, types.DynamicPlasmaSpork)
	if err != nil {
		return 0, err
	}
	ptlc, err := isSporkActiveAtHeight(ms, height, types.PtlcSpork)
	if err != nil {
		return 0, err
	}
	return common.SporkVariantKey(acc, bl, htlc, dp, ptlc), nil
}

// -----------------------------------------------------------------------------
// Read-Only KVReader Adapters Over *chain.AccountStore & *chain.MomentumStore
// -----------------------------------------------------------------------------

type nopCloser struct{}

func (nopCloser) Close() error { return nil }

var beOne = [8]byte{0, 0, 0, 0, 0, 0, 0, 1}

// accountStoreKVReader adapts any read-only *chain.AccountStore into a
// storage.KVReader over logical account keys [0x00]..[0x07] so FlatOverlay can
// stage per-transaction mutations cleanly over committed or uncommitted state.
type accountStoreKVReader struct {
	as *chain.AccountStore
}

func (r *accountStoreKVReader) Get(key []byte) ([]byte, io.Closer, error) {
	if r == nil || r.as == nil || len(key) == 0 {
		return nil, nopCloser{}, storage.ErrNotFound
	}
	switch key[0] {
	case chain.KeyFrontierIdentifier:
		if len(key) != 1 {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		hh, err := r.as.Identifier()
		if err != nil {
			return nil, nopCloser{}, err
		}
		if hh.Height == 0 {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		return nom.SerializeHashHeightProto(hh), nopCloser{}, nil

	case chain.PrefixHeightByHash:
		if len(key) != 1+types.HashSize {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		var h types.Hash
		copy(h[:], key[1:])
		blk, err := r.as.ByHash(h)
		if err != nil {
			return nil, nopCloser{}, err
		}
		if blk == nil {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		var val [8]byte
		binary.BigEndian.PutUint64(val[:], blk.Height)
		return val[:], nopCloser{}, nil

	case chain.PrefixEntryByHeight:
		if len(key) != 9 {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		height := binary.BigEndian.Uint64(key[1:9])
		blk, err := r.as.ByHeight(height)
		if err != nil {
			return nil, nopCloser{}, err
		}
		if blk == nil {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		raw, err := blk.SerializeProto()
		if err != nil {
			return nil, nopCloser{}, err
		}
		return raw, nopCloser{}, nil

	case chain.PrefixAccountBalance:
		if len(key) != 1+types.ZTSSize {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		var zts types.ZenonTokenStandard
		copy(zts[:], key[1:])
		bal, err := r.as.GetBalance(zts)
		if err != nil {
			return nil, nopCloser{}, err
		}
		if bal.IsZero() {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		b32 := bal.ToBytes32()
		return b32[:], nopCloser{}, nil

	case chain.PrefixAccountContractStorage:
		raw, ok, err := r.as.GetStorage(key[1:])
		if err != nil {
			return nil, nopCloser{}, err
		}
		if !ok {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		return raw, nopCloser{}, nil

	case chain.KeyAccountChainPlasma:
		if len(key) != 1 {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		cp, err := r.as.ChainPlasma()
		if err != nil {
			return nil, nopCloser{}, err
		}
		if cp.IsZero() {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		b32 := cp.ToBytes32()
		return b32[:], nopCloser{}, nil

	case chain.PrefixAccountReceivedBlock:
		if len(key) != 1+types.HashSize {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		var h types.Hash
		copy(h[:], key[1:])
		rec, err := r.as.IsReceived(h)
		if err != nil {
			return nil, nopCloser{}, err
		}
		if !rec {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		out := beOne
		return out[:], nopCloser{}, nil

	case chain.KeyAccountSequencerCursor:
		if len(key) != 1 {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		cur, err := r.as.SequencerCursor()
		if err != nil {
			return nil, nopCloser{}, err
		}
		if cur == 0 {
			return nil, nopCloser{}, storage.ErrNotFound
		}
		var val [8]byte
		binary.BigEndian.PutUint64(val[:], cur)
		return val[:], nopCloser{}, nil

	default:
		return nil, nopCloser{}, storage.ErrNotFound
	}
}

func (r *accountStoreKVReader) NewIter(lower, upper []byte) (storage.KVIterator, error) {
	if r == nil || r.as == nil {
		return emptyKVIterator{}, nil
	}
	if len(lower) >= 1 && lower[0] == chain.PrefixAccountContractStorage {
		inner, err := r.as.NewStorageIter(lower[1:])
		if err != nil {
			return nil, err
		}
		return &prefixAddIterator{
			inner:  inner,
			prefix: []byte{chain.PrefixAccountContractStorage},
			lower:  append([]byte(nil), lower...),
			upper:  append([]byte(nil), upper...),
		}, nil
	}
	if len(lower) >= 1 && lower[0] == chain.PrefixAccountBalance {
		balMap, err := r.as.GetBalanceMap()
		if err != nil {
			return nil, err
		}
		var entries []kvItem
		for zts, amt := range balMap {
			k := make([]byte, 1+types.ZTSSize)
			k[0] = chain.PrefixAccountBalance
			copy(k[1:], zts[:])
			if bytes.Compare(k, lower) < 0 {
				continue
			}
			if len(upper) > 0 && bytes.Compare(k, upper) >= 0 {
				continue
			}
			b32 := amt.ToBytes32()
			v := make([]byte, 32)
			copy(v, b32[:])
			entries = append(entries, kvItem{key: k, val: v})
		}
		slices.SortFunc(entries, func(a, b kvItem) int {
			return bytes.Compare(a.key, b.key)
		})
		return &sliceKVIterator{items: entries, idx: -1}, nil
	}
	return emptyKVIterator{}, nil
}

type kvItem struct {
	key []byte
	val []byte
}

type sliceKVIterator struct {
	items []kvItem
	idx   int
}

func (it *sliceKVIterator) First() bool {
	if len(it.items) == 0 {
		it.idx = -1
		return false
	}
	it.idx = 0
	return true
}

func (it *sliceKVIterator) Last() bool {
	if len(it.items) == 0 {
		it.idx = -1
		return false
	}
	it.idx = len(it.items) - 1
	return true
}

func (it *sliceKVIterator) Next() bool {
	if it.idx < 0 || it.idx+1 >= len(it.items) {
		it.idx = len(it.items)
		return false
	}
	it.idx++
	return true
}

func (it *sliceKVIterator) Prev() bool {
	if it.idx <= 0 || it.idx >= len(it.items) {
		it.idx = -1
		return false
	}
	it.idx--
	return true
}

func (it *sliceKVIterator) SeekGE(key []byte) bool {
	i, _ := slices.BinarySearchFunc(it.items, key, func(e kvItem, target []byte) int {
		return bytes.Compare(e.key, target)
	})
	it.idx = i
	return it.Valid()
}

func (it *sliceKVIterator) SeekLT(key []byte) bool {
	i, _ := slices.BinarySearchFunc(it.items, key, func(e kvItem, target []byte) int {
		return bytes.Compare(e.key, target)
	})
	it.idx = i - 1
	return it.Valid()
}

func (it *sliceKVIterator) Valid() bool { return it.idx >= 0 && it.idx < len(it.items) }
func (it *sliceKVIterator) Key() []byte {
	if !it.Valid() {
		return nil
	}
	return it.items[it.idx].key
}
func (it *sliceKVIterator) Value() []byte {
	if !it.Valid() {
		return nil
	}
	return it.items[it.idx].val
}
func (it *sliceKVIterator) Error() error { return nil }
func (it *sliceKVIterator) Close() error { return nil }

// prefixAddIterator wraps a stripped-prefix KVIterator, restoring prefix on Key()
// and enforcing [lower, upper) bounds with explicit valid state tracking so
// out-of-prefix SeekGE/SeekLT never leave Valid() stale.
type prefixAddIterator struct {
	inner  storage.KVIterator
	prefix []byte
	lower  []byte
	upper  []byte
	keyBuf []byte
	valid  bool
}

func (it *prefixAddIterator) currentFullKey() []byte {
	if !it.inner.Valid() {
		return nil
	}
	ik := it.inner.Key()
	it.keyBuf = append(it.keyBuf[:0], it.prefix...)
	it.keyBuf = append(it.keyBuf, ik...)
	return it.keyBuf
}

func (it *prefixAddIterator) inBounds() bool {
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

func (it *prefixAddIterator) First() bool {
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

func (it *prefixAddIterator) Last() bool {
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

func (it *prefixAddIterator) Next() bool {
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

func (it *prefixAddIterator) Prev() bool {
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

func (it *prefixAddIterator) SeekGE(key []byte) bool {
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

func (it *prefixAddIterator) SeekLT(key []byte) bool {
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

func (it *prefixAddIterator) Valid() bool { return it.valid }
func (it *prefixAddIterator) Key() []byte {
	if !it.valid {
		return nil
	}
	return it.keyBuf
}
func (it *prefixAddIterator) Value() []byte {
	if !it.valid {
		return nil
	}
	return it.inner.Value()
}
func (it *prefixAddIterator) Error() error { return it.inner.Error() }
func (it *prefixAddIterator) Close() error {
	it.valid = false
	return it.inner.Close()
}

type emptyKVIterator struct{}

func (emptyKVIterator) First() bool        { return false }
func (emptyKVIterator) Last() bool         { return false }
func (emptyKVIterator) Next() bool         { return false }
func (emptyKVIterator) Prev() bool         { return false }
func (emptyKVIterator) SeekGE([]byte) bool { return false }
func (emptyKVIterator) SeekLT([]byte) bool { return false }
func (emptyKVIterator) Valid() bool        { return false }
func (emptyKVIterator) Key() []byte        { return nil }
func (emptyKVIterator) Value() []byte      { return nil }
func (emptyKVIterator) Error() error       { return nil }
func (emptyKVIterator) Close() error       { return nil }
