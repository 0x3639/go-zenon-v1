package chain

import (
	"encoding/binary"
	"errors"
	"fmt"
	"slices"

	"github.com/0x3639/go-zenon-v1/internal/chain/cache"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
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
// check requires historical spork state at M < P on a backed MomentumStore whose
// SporkIndex, storeLoader, and ChainCache cannot determine M's state (fail closed,
// P2-01/P2-16).
var ErrHistoricalSporkStateUnavailable = errors.New("chain: historical spork state unavailable for acknowledgement check")

// MomentumStore provides typed read and staged-write access to global Zenon
// momentum state (momentums, account stores, mailboxes, confirmation heights,
// cached ZNN balances, account headers, sporks, and timestamp binary search).
type MomentumStore struct {
	reader      storage.KVReader
	hot         *storage.HotStateCache
	overlay     *storage.FlatOverlay
	sporkIdx    *SporkIndex
	timeIdx     *TimestampIndex
	delegIdx    *DelegationIndex
	chainCache  *cache.ChainCache
	storeLoader func(types.HashHeight) (*MomentumStore, func(), error)
	anchorTip   types.HashHeight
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
	return &MomentumStore{
		reader:   reader,
		hot:      hot,
		sporkIdx: sporkIdx,
		timeIdx:  timeIdx,
		delegIdx: delegIdx,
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

// WithReader returns a read-only MomentumStore over reader that inherits ms's
// metadata accelerators (SporkIndex, TimestampIndex, DelegationIndex,
// ChainCache, storeLoader, anchorTip) without inheriting ms's HotStateCache or
// FlatOverlay. Used when layering per-account block overrides over an immutable
// parent MomentumStore.
func (ms *MomentumStore) WithReader(reader storage.KVReader) *MomentumStore {
	if ms == nil {
		return NewMomentumStoreReader(reader, nil, nil, nil)
	}
	return &MomentumStore{
		reader:      reader,
		sporkIdx:    ms.sporkIdx,
		timeIdx:     ms.timeIdx,
		delegIdx:    ms.delegIdx,
		chainCache:  ms.chainCache,
		storeLoader: ms.storeLoader,
		anchorTip:   ms.anchorTip,
	}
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

// ByHeight returns the Momentum stored at [0x02] || be_u64(height),
// or (nil, nil) if absent or height == 0.
func (ms *MomentumStore) ByHeight(height uint64) (*nom.Momentum, error) {
	if height == 0 {
		return nil, nil
	}
	var key [9]byte
	key[0] = PrefixEntryByHeight
	binary.BigEndian.PutUint64(key[1:9], height)

	raw, ok, err := ms.get(key[:])
	if err != nil || !ok {
		return nil, err
	}
	m, err := nom.DeserializeMomentumProto(raw)
	if err != nil {
		return nil, fmt.Errorf("%w: momentum height %d: %v", ErrCorruptEncoding, height, err)
	}
	return m, nil
}

// ByHash looks up the momentum height at [0x01] || hash[32] and returns the
// corresponding Momentum, or (nil, nil) if absent.
func (ms *MomentumStore) ByHash(hash types.Hash) (*nom.Momentum, error) {
	var key [1 + types.HashSize]byte
	key[0] = PrefixHeightByHash
	copy(key[1:], hash[:])

	raw, ok, err := ms.get(key[:])
	if err != nil || !ok {
		return nil, err
	}
	if len(raw) != 8 {
		return nil, fmt.Errorf("%w: momentum height-by-hash len=%d", ErrCorruptEncoding, len(raw))
	}
	h := binary.BigEndian.Uint64(raw)
	if h == 0 {
		return nil, fmt.Errorf("%w: momentum height-by-hash stored zero height", ErrCorruptEncoding)
	}
	return ms.ByHeight(h)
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
				nextM, err := ms.ByHeight(h + 1)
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
			m1, err := ms.ByHeight(1)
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
	var best *nom.Momentum
	for lo <= hi {
		mid := lo + (hi-lo)/2
		m, err := ms.ByHeight(mid)
		if err != nil {
			return nil, err
		}
		if m == nil {
			return nil, fmt.Errorf("%w: missing momentum at height %d", ErrCorruptEncoding, mid)
		}
		if m.TimestampUnix < tUnix {
			best = m
			lo = mid + 1
		} else {
			hi = mid - 1
		}
	}
	return best, nil
}

// GetAccountStore returns an AccountStore scoped to [0x03] || addr[20].
// Read-only when ms is read-only; writable into ms's overlay when ms is writable.
func (ms *MomentumStore) GetAccountStore(addr types.Address) *AccountStore {
	pref := AccountStorePrefix(addr)
	if ms.overlay != nil {
		return NewAccountStorePrefixedOverlay(addr, ms.overlay, pref[:])
	}
	return NewAccountStoreReader(addr, ms.reader, ms.hot, pref[:])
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

// SporkMaskErr returns the canonical 5-bit embedded contract variant mask with
// downward closure at ms's frontier height (0 when frontier height <= 1),
// propagating any storage or decoding errors on historical reads.
//
// On a FrontierView-backed read-only store whose frontier matches SporkIndex,
// this executes with 0 store reads and 0 heap allocations.
func (ms *MomentumStore) SporkMaskErr() (uint8, error) {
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
	accel, err := ms.isSporkActiveFromStoreErr(hh.Height, types.AcceleratorSpork)
	if err != nil {
		return 0, err
	}
	bridgeLiq, err := ms.isSporkActiveFromStoreErr(hh.Height, types.BridgeAndLiquiditySpork)
	if err != nil {
		return 0, err
	}
	htlc, err := ms.isSporkActiveFromStoreErr(hh.Height, types.HtlcSpork)
	if err != nil {
		return 0, err
	}
	dp, err := ms.isSporkActiveFromStoreErr(hh.Height, types.DynamicPlasmaSpork)
	if err != nil {
		return 0, err
	}
	ptlc, err := ms.isSporkActiveFromStoreErr(hh.Height, types.PtlcSpork)
	if err != nil {
		return 0, err
	}
	return common.SporkVariantKey(accel, bridgeLiq, htlc, dp, ptlc), nil
}

// SporkMask returns the canonical 5-bit embedded contract variant mask with
// downward closure at ms's frontier height (0 when frontier height <= 1).
// Callers that must fail closed on historical storage I/O errors should use SporkMaskErr.
func (ms *MomentumStore) SporkMask() uint8 {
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

// areAllSporksActiveAtHistoricalHeight verifies whether every spork in ids was
// recorded, activated, and enforced as of targetHH's own state on the canonical
// chain ending at frontierHH.
//
// Resolution order (all O(1) per spork, zero linear rollback scans; P2-01/P2-16):
//  1. SporkIndex per-spork landing height / undo history (lock-free O(1) on tip
//     and non-frontier historical stores anchored via SetAnchorTip).
//  2. Attached storeLoader (e.g. Stage-4 coalesced sync staged heights).
//  3. Attached ChainCache (O(1) per-spork seek, never pruned).
//
// Fails closed with ErrHistoricalSporkStateUnavailable on any backed/read-only
// store when none of the above can determine targetHH's spork state. Returns
// (true, false, nil) ONLY for isolated single-snapshot synthetic overlays
// (overlay != nil with no reader, storeLoader, or chainCache).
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

	anchor := frontierHH
	if ms.anchorTip.Height >= frontierHH.Height && ms.anchorTip.Hash != types.ZeroHash {
		anchor = ms.anchorTip
	}

	// Path 1: O(1) pure-RAM check via SporkIndex landing heights / undo history.
	if ms.sporkIdx != nil && ms.overlay == nil {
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

	// Path 2: Attached historical/staged store loader (e.g. Stage-4 coalesced sync).
	if ms.storeLoader != nil {
		histMS, rel, ok, loadErr := ms.LoadStoreAt(targetHH)
		if loadErr != nil {
			if rel != nil {
				rel()
			}
			return false, true, loadErr
		}
		if ok && histMS != nil {
			defer rel()
			for _, id := range ids {
				active, activeErr := histMS.IsSporkActiveErr(id)
				if activeErr != nil {
					return false, true, activeErr
				}
				if !active {
					return false, true, nil
				}
			}
			return true, true, nil
		}
	}

	// Path 3: O(1) per-spork prefix seek via ChainCache when anchor matches
	// ChainCache's exact canonical tip (sporks are never pruned from ChainCache).
	if ms.chainCache != nil && ms.overlay == nil &&
		ms.chainCache.Height() == anchor.Height &&
		ms.chainCache.Hash() == anchor.Hash {
		for _, id := range ids {
			raw, found, cacheErr := ms.chainCache.GetSporkRaw(id, targetHH.Height)
			if cacheErr != nil {
				return false, true, cacheErr
			}
			if !found {
				return false, true, nil
			}
			rec, decErr := DecodeSporkRecord(raw)
			if decErr != nil {
				return false, true, decErr
			}
			if !IsSporkEnforcedAt(rec.Activated, rec.EnforcementHeight, targetHH.Height) {
				return false, true, nil
			}
		}
		return true, true, nil
	}

	// Isolated single-snapshot synthetic overlay with no backing store.
	if ms.overlay != nil && ms.reader == nil && ms.storeLoader == nil && ms.chainCache == nil {
		return true, false, nil
	}

	// Fail closed: historical spork state at targetHH cannot be proven.
	return false, true, ErrHistoricalSporkStateUnavailable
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
