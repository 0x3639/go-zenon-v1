// Package abi_common provides the shared Layer 6 embedded contract execution
// interfaces, epoch emission schedule, common ABI storage schema (prefixes
// 0x80..0x88), and reusable reward/QSR/update methods specified in spec/06 §1.
package abi_common

import (
	"errors"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

var defaultAlphanetParams = common.AlphanetParams()

// VmContext exposes the sandboxed per-transaction account state, read-only
// momentum context, spork state, protocol parameters, and ContractSend emitter
// used by all embedded contract ReceiveBlock implementations (spec/05 §4, spec/06).
type VmContext interface {
	GetAccountStore() *chain.AccountStore
	GetMomentumStore() *chain.MomentumStore
	FrontierMomentum() *nom.Momentum
	GetBlock() *nom.AccountBlock
	Params() *common.ProtocolParams
	EpochStatsProvider() engine.EpochStatsProvider
	IsSporkActive(id types.Hash) bool
	SporkMask() uint64

	// InclusionHeight returns the height of the Momentum including the executing
	// block (m.Height during MomentumVM / frontier.Height+1 during AutoReceiver),
	// or 0 when unspecified (in which case EffectiveInclusionHeight falls back to
	// FrontierMomentum().Height + 1).
	InclusionHeight() uint64

	// InclusionMomentumStore returns the live MomentumStore of the including
	// Momentum (observing Step-0 promotions and prior intra-Momentum commits),
	// falling back to GetMomentumStore() when unspecified.
	InclusionMomentumStore() *chain.MomentumStore

	// GetStorage reads the embedded contract's [0x04] || key storage value.
	// Returns (nil, nil) (or storage.ErrNotFound) when the key is absent.
	GetStorage(key []byte) ([]byte, error)
	SetStorage(key, val []byte) error
	DeleteStorage(key []byte) error
	NewStorageIter(prefix []byte) (storage.KVIterator, error)

	Balance(zts types.ZenonTokenStandard) (common.Uint256, error)
	AddBalance(zts types.ZenonTokenStandard, delta common.Uint256) error
	SubBalance(zts types.ZenonTokenStandard, delta common.Uint256) error

	// EmitContractSend constructs a descendant BlockTypeContractSend block
	// originating from the executing contract address.
	EmitContractSend(to types.Address, zts types.ZenonTokenStandard, amount common.Uint256, data []byte) *nom.AccountBlock
}

// NewContractSendBlock constructs a canonical BlockTypeContractSend descendant
// block from contract address from to address to with a defensive copy of data.
func NewContractSendBlock(
	from, to types.Address,
	zts types.ZenonTokenStandard,
	amount common.Uint256,
	data []byte,
) *nom.AccountBlock {
	var dataCopy []byte
	if len(data) > 0 {
		dataCopy = make([]byte, len(data))
		copy(dataCopy, data)
	} else {
		dataCopy = []byte{}
	}
	return &nom.AccountBlock{
		BlockType:     nom.BlockTypeContractSend,
		Address:       from,
		ToAddress:     to,
		Amount:        amount,
		TokenStandard: zts,
		Data:          dataCopy,
	}
}

// ResolveParams returns params if non-nil, otherwise the immutable AlphanetParams.
func ResolveParams(params *common.ProtocolParams) *common.ProtocolParams {
	if params != nil {
		return params
	}
	return defaultAlphanetParams
}

func resolveContextParams(ctx VmContext, fallback *common.ProtocolParams) *common.ProtocolParams {
	if ctx != nil {
		if p := ctx.Params(); p != nil {
			return p
		}
	}
	return ResolveParams(fallback)
}

// AcceleratorSporkID returns the configured AcceleratorSpork ID from ctx/fallback params.
func AcceleratorSporkID(ctx VmContext, fallback *common.ProtocolParams) types.Hash {
	return types.Hash(resolveContextParams(ctx, fallback).Config().AcceleratorSporkID)
}

// DynamicPlasmaSporkID returns the configured DynamicPlasmaSpork ID from ctx/fallback params.
func DynamicPlasmaSporkID(ctx VmContext, fallback *common.ProtocolParams) types.Hash {
	return types.Hash(resolveContextParams(ctx, fallback).Config().DynamicPlasmaSporkID)
}

// EmbeddedRefundSporkID returns the configured EmbeddedRefundSpork ID from ctx/fallback params.
func EmbeddedRefundSporkID(ctx VmContext, fallback *common.ProtocolParams) types.Hash {
	return types.Hash(resolveContextParams(ctx, fallback).Config().EmbeddedRefundSporkID)
}

// EpochRewardTermsSporkID returns the configured EpochRewardTermsSpork ID from ctx/fallback params.
func EpochRewardTermsSporkID(ctx VmContext, fallback *common.ProtocolParams) types.Hash {
	return types.Hash(resolveContextParams(ctx, fallback).Config().EpochRewardTermsSporkID)
}

// StateRootSporkID returns the configured StateRootSpork (#9) ID from ctx/fallback params.
func StateRootSporkID(ctx VmContext, fallback *common.ProtocolParams) types.Hash {
	return types.Hash(resolveContextParams(ctx, fallback).Config().StateRootSporkID)
}

// PQAccountsSporkID returns the configured PQAccountsSpork (#10) ID from ctx/fallback params.
func PQAccountsSporkID(ctx VmContext, fallback *common.ProtocolParams) types.Hash {
	return types.Hash(resolveContextParams(ctx, fallback).Config().PQAccountsSporkID)
}

// LegacyCryptoSunsetSporkID returns the configured LegacyCryptoSunsetSpork (#14) ID from ctx/fallback params.
func LegacyCryptoSunsetSporkID(ctx VmContext, fallback *common.ProtocolParams) types.Hash {
	return types.Hash(resolveContextParams(ctx, fallback).Config().LegacyCryptoSunsetSporkID)
}

// EffectiveInclusionHeight returns ctx.InclusionHeight() when > 0, otherwise
// falling back to FrontierMomentum().Height + 1 (or 0 when no frontier exists).
func EffectiveInclusionHeight(ctx VmContext) uint64 {
	if ctx == nil {
		return 0
	}
	if h := ctx.InclusionHeight(); h > 0 {
		return h
	}
	if fm := ctx.FrontierMomentum(); fm != nil && fm.Height > 0 {
		return fm.Height + 1
	}
	if ms := ctx.GetMomentumStore(); ms != nil {
		if hh, err := ms.Identifier(); err == nil && hh.Height > 0 {
			return hh.Height + 1
		}
	}
	return 0
}

// EffectiveInclusionMomentumStore returns ctx.InclusionMomentumStore() when
// non-nil, otherwise falling back to ctx.GetMomentumStore().
func EffectiveInclusionMomentumStore(ctx VmContext) *chain.MomentumStore {
	if ctx == nil {
		return nil
	}
	if ims := ctx.InclusionMomentumStore(); ims != nil {
		return ims
	}
	return ctx.GetMomentumStore()
}

type inclusionSporkMaskProvider interface {
	InclusionSporkMaskErr() (uint64, error)
}

func isSporkEnforcedInOverlayOrStore(ms *chain.MomentumStore, id types.Hash, height uint64) (bool, error) {
	if ms == nil || height <= 1 {
		return false, nil
	}
	if !ms.ReadOnly() {
		if hh, err := ms.Identifier(); err == nil && hh.Height == 0 {
			var key [1 + types.HashSize]byte
			key[0] = 0x01
			copy(key[1:], id[:])
			raw, ok, err := ms.GetAccountStore(types.SporkContract).GetStorage(key[:])
			if err != nil || !ok {
				return false, err
			}
			rec, err := chain.DecodeSporkRecord(raw)
			if err != nil {
				return false, err
			}
			return chain.IsSporkEnforcedAt(rec.Activated, rec.EnforcementHeight, height), nil
		}
	}
	return ms.IsSporkActiveAtHeight(id, height)
}

// InclusionSporkMaskErr resolves the canonical 64-bit spork mask (with downward
// closure) at EffectiveInclusionHeight(ctx) over EffectiveInclusionMomentumStore(ctx),
// handling uncommitted MomentumVM overlays and falling back cleanly to ctx.SporkMask()
// / ctx.IsSporkActive() in lightweight unit-test VmContext mocks (R4-03).
func InclusionSporkMaskErr(ctx VmContext, fallback *common.ProtocolParams) (uint64, error) {
	if ctx == nil {
		return 0, nil
	}
	incMS := EffectiveInclusionMomentumStore(ctx)
	if prov, ok := ctx.(inclusionSporkMaskProvider); ok && incMS != nil {
		return prov.InclusionSporkMaskErr()
	}
	p := resolveContextParams(ctx, fallback)
	if incMS != nil {
		incH := EffectiveInclusionHeight(ctx)
		if incH <= 1 {
			return 0, nil
		}
		if !incMS.ReadOnly() {
			if hh, err := incMS.Identifier(); err == nil && hh.Height == 0 {
				cfg := p.Config()
				type bitEntry struct {
					id  types.Hash
					bit uint64
				}
				entries := [...]bitEntry{
					{types.Hash(cfg.AcceleratorSporkID), common.SporkBitAccelerator},
					{types.Hash(cfg.BridgeAndLiquiditySporkID), common.SporkBitBridgeAndLiquidity},
					{types.Hash(cfg.HtlcSporkID), common.SporkBitHtlc},
					{types.Hash(cfg.DynamicPlasmaSporkID), common.SporkBitDynamicPlasma},
					{types.Hash(cfg.PtlcSporkID), common.SporkBitPtlc},
					{types.Hash(cfg.StateRootSporkID), common.SporkBitStateRoot},
					{types.Hash(cfg.PQAccountsSporkID), common.SporkBitPQAccounts},
					{types.Hash(cfg.MomentumMahiPQSporkID), common.SporkBitMomentumMahiPQ},
					{types.Hash(cfg.ProofFirstZenoSporkID), common.SporkBitProofFirstZeno},
					{types.Hash(cfg.BitcoinAndEdgeSporkID), common.SporkBitBitcoinAndEdge},
					{types.Hash(cfg.LegacyCryptoSunsetSporkID), common.SporkBitLegacyCryptoSunset},
				}
				var raw uint64
				for _, e := range entries {
					active, sErr := isSporkEnforcedInOverlayOrStore(incMS, e.id, incH)
					if sErr != nil {
						return 0, sErr
					}
					if active {
						raw |= e.bit
					}
				}
				return common.NormalizeSporkMask64(raw), nil
			}
		}
		return incMS.SporkMaskAtHeight(incH, p)
	}

	// Unit-test mock VmContext fallback (when MomentumStore is nil).
	cfg := p.Config()
	mask := ctx.SporkMask()
	if ctx.IsSporkActive(types.Hash(cfg.StateRootSporkID)) {
		mask |= common.SporkBitStateRoot
	}
	if ctx.IsSporkActive(types.Hash(cfg.PQAccountsSporkID)) {
		mask |= common.SporkBitPQAccounts
	}
	if ctx.IsSporkActive(types.Hash(cfg.LegacyCryptoSunsetSporkID)) {
		mask |= common.SporkBitLegacyCryptoSunset
	}
	return common.NormalizeSporkMask64(mask), nil
}

// IsSporkBitActiveAtInclusion reports whether sporkBit (in common.SporkBit*) is
// active and enforced at EffectiveInclusionHeight(ctx) (R4-03). Any underlying
// storage/decode error is wrapped in vmerr.InternalError so contract ReceiveBlock
// callers treat local state faults as internal errors rather than deterministic
// ContractReceive rollbacks.
func IsSporkBitActiveAtInclusion(ctx VmContext, fallback *common.ProtocolParams, sporkBit uint64) (bool, error) {
	mask, err := InclusionSporkMaskErr(ctx, fallback)
	if err != nil {
		return false, vmerr.InternalError(err)
	}
	return (mask & sporkBit) != 0, nil
}

// IsLegacyCryptoSunsetAtInclusion reports whether Spork #14 (LegacyCryptoSunsetSpork)
// is active and enforced at EffectiveInclusionHeight(ctx) (R4-03).
func IsLegacyCryptoSunsetAtInclusion(ctx VmContext, fallback *common.ProtocolParams) (bool, error) {
	return IsSporkBitActiveAtInclusion(ctx, fallback, common.SporkBitLegacyCryptoSunset)
}

// ResolveSporkAddress returns the genesis spork authority address from params,
// falling back to types.DefaultSporkAddress when params is nil or unbound.
func ResolveSporkAddress(params *common.ProtocolParams) types.Address {
	if params != nil {
		if addr := types.Address(params.SporkAddress()); !addr.IsZero() {
			return addr
		}
	}
	return types.DefaultSporkAddress
}

// ResolveCommunitySporkAddress returns the community spork authority address
// from params, falling back to vmerr.CommunitySporkAddress.
func ResolveCommunitySporkAddress(params *common.ProtocolParams) types.Address {
	if params != nil {
		if addr := types.Address(params.CommunitySporkAddress()); !addr.IsZero() {
			return addr
		}
	}
	return vmerr.CommunitySporkAddress
}

// CheckSporkAuthoritySend statically verifies that sender is either the genesis
// SporkAddress or CommunitySporkAddress (spec/06 §2.2, §7).
func CheckSporkAuthoritySend(params *common.ProtocolParams, sender types.Address) error {
	if sender == ResolveSporkAddress(params) || sender == ResolveCommunitySporkAddress(params) {
		return nil
	}
	return vmerr.ErrPermissionDenied
}

// CheckSporkAuthorityReceive verifies spork authority at receive time:
// genesis SporkAddress is always authorized; CommunitySporkAddress requires an
// active height window at frontier.Height (regardless of chain ID; spec/05 §1.3,
// spec/06 §2.2, §7).
func CheckSporkAuthorityReceive(params *common.ProtocolParams, frontier *nom.Momentum, sender types.Address) error {
	if sender == ResolveSporkAddress(params) {
		return nil
	}
	if sender != ResolveCommunitySporkAddress(params) {
		return vmerr.ErrPermissionDenied
	}
	if frontier == nil {
		return vmerr.ErrPermissionDenied
	}
	if !vmerr.IsCommunitySporkWindowActiveWithParams(params, frontier.Height) {
		return vmerr.ErrPermissionDenied
	}
	return nil
}

// EpochTickerFromContext resolves the active daily EpochTicker from ctx,
// checking EpochStatsProvider, ProtocolParams, and genesis momentum (height 1)
// in order.
func EpochTickerFromContext(ctx VmContext) (EpochTicker, error) {
	if ctx == nil {
		return EpochTicker{}, errors.New("abi_common: nil vm context")
	}
	if provider := ctx.EpochStatsProvider(); provider != nil {
		tk := provider.EpochTicker()
		dur := tk.EpochDuration
		if dur == 0 {
			dur = SecsInDay
		}
		return EpochTicker{
			GenesisTs:       int64(tk.GenesisTs),
			TickDurationSec: dur,
		}, nil
	}
	if params := ctx.Params(); params != nil && params.GenesisTimestampSec() > 0 {
		return NewEpochTickerFromParams(params), nil
	}
	if ms := ctx.GetMomentumStore(); ms != nil {
		gen, err := ms.ByHeight(1)
		if err != nil {
			return EpochTicker{}, err
		}
		if gen != nil {
			dur := SecsInDay
			if params := ctx.Params(); params != nil && params.Config().EpochDurationSec > 0 {
				dur = params.Config().EpochDurationSec
			}
			return EpochTicker{
				GenesisTs:       int64(gen.TimestampUnix),
				TickDurationSec: dur,
			}, nil
		}
	}
	return NewEpochTicker(0), nil
}

// getStorageRaw reads key from ctx and normalizes absent / storage.ErrNotFound
// / empty values into (nil, false, nil).
func getStorageRaw(ctx VmContext, key []byte) ([]byte, bool, error) {
	raw, err := ctx.GetStorage(key)
	if err != nil {
		if errors.Is(err, storage.ErrNotFound) {
			return nil, false, nil
		}
		return nil, false, err
	}
	if len(raw) == 0 {
		return nil, false, nil
	}
	return raw, true, nil
}
