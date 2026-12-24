// Package sentinel implements the SentinelContract embedded contract
// (z1qxemdeddedxsentynelxxxxxxxxxxxxxwy0r2r) per spec/06 §5.
package sentinel

import (
	"errors"
	"fmt"
	"math"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/codec/abi"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

// SentinelContract storage key prefix inside [0x04] (spec/06 §5).
const (
	PrefixSentinelInfo byte = 0x01 // [0x01] || owner[20] (21B, never deleted!)
)

// Canonical 4-byte FIPS-202 SHA3-256 method selectors for SentinelContract (spec/06 §5).
var (
	SelectorRegister      = [4]byte{0x4d, 0xd2, 0x35, 0x17} // Register()
	SelectorRevoke        = [4]byte{0x58, 0x36, 0x3e, 0x24} // Revoke()
	SelectorUpdate        = abi_common.SelectorUpdate       // 0x20093ea6
	SelectorDepositQsr    = abi_common.SelectorDepositQsr   // 0xd49577f4
	SelectorWithdrawQsr   = abi_common.SelectorWithdrawQsr  // 0xb3d658fd
	SelectorCollectReward = abi_common.SelectorCollectReward
)

const sentinelABISchemaJSON = `[
	{"type":"function","name":"Register","inputs":[]},
	{"type":"function","name":"Revoke","inputs":[]},
	{"type":"function","name":"Update","inputs":[]},
	{"type":"function","name":"DepositQsr","inputs":[]},
	{"type":"function","name":"WithdrawQsr","inputs":[]},
	{"type":"function","name":"CollectReward","inputs":[]},
	{"type":"variable","name":"sentinelInfo","inputs":[
		{"name":"owner","type":"address"},
		{"name":"registrationTimestamp","type":"int64"},
		{"name":"revokeTimestamp","type":"int64"},
		{"name":"znnAmount","type":"uint256"},
		{"name":"qsrAmount","type":"uint256"}
	]}
]`

var sentinelABIOnce = sync.OnceValue(func() abi.ABI {
	parsed, err := abi.ParseJSON([]byte(sentinelABISchemaJSON))
	if err != nil {
		panic(fmt.Sprintf("sentinel: invalid static ABI schema: %v", err))
	}
	return parsed
})

// ABI returns the immutable parsed ABI for SentinelContract.
func ABI() abi.ABI {
	return sentinelABIOnce()
}

// -----------------------------------------------------------------------------
// Storage Key Builders & CRUD Helpers (spec/06 §5)
// -----------------------------------------------------------------------------

// SentinelInfoKey builds [0x01] || owner[20] (21 bytes).
func SentinelInfoKey(owner types.Address) [1 + types.AddressSize]byte {
	var k [1 + types.AddressSize]byte
	k[0] = PrefixSentinelInfo
	copy(k[1:], owner[:])
	return k
}

// SentinelInfo represents [0x01] || owner ->
// sentinelInfo(address owner, int64 registrationTimestamp, int64 revokeTimestamp, uint256 znnAmount, uint256 qsrAmount).
type SentinelInfo struct {
	Owner                 types.Address
	RegistrationTimestamp int64
	RevokeTimestamp       int64
	ZnnAmount             common.Uint256
	QsrAmount             common.Uint256
}

func getRaw(ctx abi_common.VmContext, key []byte) ([]byte, bool, error) {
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

// GetSentinelInfo loads [0x01] || owner, returning vmerr.ErrDataNonExistent if absent.
func GetSentinelInfo(ctx abi_common.VmContext, owner types.Address) (*SentinelInfo, error) {
	k := SentinelInfoKey(owner)
	raw, ok, err := getRaw(ctx, k[:])
	if err != nil {
		return nil, err
	}
	if !ok {
		return nil, vmerr.ErrDataNonExistent
	}
	info := &SentinelInfo{}
	if err := ABI().UnpackVariable(info, "sentinelInfo", raw); err != nil {
		return nil, err
	}
	return info, nil
}

// SaveSentinelInfo encodes and writes [0x01] || info.Owner (never deleted).
func SaveSentinelInfo(ctx abi_common.VmContext, info *SentinelInfo) error {
	packed, err := ABI().PackVariable(
		"sentinelInfo",
		info.Owner,
		info.RegistrationTimestamp,
		info.RevokeTimestamp,
		info.ZnnAmount,
		info.QsrAmount,
	)
	if err != nil {
		return err
	}
	k := SentinelInfoKey(info.Owner)
	return ctx.SetStorage(k[:], packed)
}

// ListSentinels returns all [0x01] || owner records in ascending KV key order.
func ListSentinels(ctx abi_common.VmContext) ([]*SentinelInfo, error) {
	it, err := ctx.NewStorageIter([]byte{PrefixSentinelInfo})
	if err != nil {
		return nil, err
	}
	var out []*SentinelInfo
	for ok := it.First(); ok; ok = it.Next() {
		if len(it.Key()) != 1+types.AddressSize {
			continue
		}
		info := &SentinelInfo{}
		if decErr := ABI().UnpackVariable(info, "sentinelInfo", it.Value()); decErr != nil {
			_ = it.Close()
			return nil, decErr
		}
		out = append(out, info)
	}
	iterErr := it.Error()
	closeErr := it.Close()
	if iterErr != nil {
		return nil, iterErr
	}
	if closeErr != nil {
		return nil, closeErr
	}
	return out, nil
}

// SentinelCanRevoke reports whether nowUnix falls inside the revoke window:
// ((now - registrationTimestamp) % 2,592,000) >= 2,332,800 (spec/06 §5).
func SentinelCanRevoke(registrationTimestamp, nowUnix int64, params *common.ProtocolParams) bool {
	if nowUnix < registrationTimestamp {
		return false
	}
	cfg := abi_common.ResolveParams(params).Config()
	elapsed := nowUnix - registrationTimestamp
	return (elapsed % cfg.SentinelLockTimeSec) >= cfg.SentinelRevokeThresholdSec
}

// IsEligibleForEpoch reports whether sentinel info satisfies the STRICT '> 90%'
// uptime requirement over [epochStart, epochEnd) (spec/06 §5):
//
//	s = max(epochStart, info.RegistrationTimestamp)
//	t = min(epochEnd, info.RevokeTimestamp if != 0 else epochEnd)
//	eligible iff s < t && (epochEnd - epochStart) * 90 < (t - s) * 100
//
// On an 86,400s epoch: 77,760s is NOT eligible; >= 77,761s IS eligible.
func IsEligibleForEpoch(info *SentinelInfo, epochStart, epochEnd int64, minUptimePct uint64) bool {
	if info == nil || epochEnd <= epochStart {
		return false
	}
	s := epochStart
	if info.RegistrationTimestamp > s {
		s = info.RegistrationTimestamp
	}
	t := epochEnd
	if info.RevokeTimestamp != 0 && info.RevokeTimestamp < t {
		t = info.RevokeTimestamp
	}
	if s >= t {
		return false
	}
	epochDur := uint64(epochEnd - epochStart)
	activeDur := uint64(t - s)
	return epochDur*minUptimePct < activeDur*100
}

// -----------------------------------------------------------------------------
// SentinelContract & All 6 Methods (spec/06 §5)
// -----------------------------------------------------------------------------

// Contract is an immutable instance of SentinelContract exposing all 6 methods.
type Contract struct {
	methods map[[4]byte]abi_common.EmbeddedMethod
}

// NewContract constructs an immutable SentinelContract instance configured with params.
func NewContract(params *common.ProtocolParams) *Contract {
	p := abi_common.ResolveParams(params)
	list := []abi_common.EmbeddedMethod{
		&RegisterMethod{params: p},
		&RevokeMethod{params: p},
		&UpdateMethod{params: p},
		abi_common.DepositQsrMethod{},
		abi_common.WithdrawQsrMethod{},
		abi_common.CollectRewardMethod{},
	}
	methods := make(map[[4]byte]abi_common.EmbeddedMethod, len(list))
	for _, m := range list {
		methods[m.Selector()] = m
	}
	return &Contract{methods: methods}
}

func (*Contract) Address() types.Address {
	return types.SentinelContract
}

func (c *Contract) GetMethod(selector [4]byte) (abi_common.EmbeddedMethod, bool) {
	m, ok := c.methods[selector]
	return m, ok
}

// RegisterMethod implements Sentinel.Register() (0x4dd23517).
type RegisterMethod struct {
	params *common.ProtocolParams
}

func (*RegisterMethod) Name() string      { return "Register" }
func (*RegisterMethod) Selector() [4]byte { return SelectorRegister }
func (*RegisterMethod) ABI() *abi.Method {
	m := ABI().Methods["Register"]
	return &m
}

func (m *RegisterMethod) validateSend(block *nom.AccountBlock, params *common.ProtocolParams, repack bool) error {
	if block == nil {
		return vmerr.ErrInvalidArguments
	}
	if err := ABI().UnpackEmptyMethod("Register", block.Data); err != nil {
		return vmerr.ErrUnpackError
	}
	cfg := abi_common.ResolveParams(params).Config()
	if block.TokenStandard != types.ZnnTokenStandard || block.Amount != cfg.SentinelRegisterZnnAmount {
		return vmerr.ErrInvalidTokenOrAmount
	}
	if repack {
		b := SelectorRegister
		block.Data = b[:]
	}
	return nil
}

func (m *RegisterMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	return m.validateSend(block, m.params, true)
}

func (m *RegisterMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	params := m.params
	if ctx.Params() != nil {
		params = ctx.Params()
	}
	if err := m.validateSend(sendBlock, params, false); err != nil {
		return nil, err
	}
	frontier := ctx.FrontierMomentum()
	if frontier == nil {
		return nil, vmerr.ErrInvalidArguments
	}

	// Rejects if [0x01] || owner exists EVEN IF REVOKED (spec/06 §5).
	k := SentinelInfoKey(sendBlock.Address)
	if _, exists, err := getRaw(ctx, k[:]); err != nil {
		return nil, err
	} else if exists {
		return nil, vmerr.ErrAlreadyRegistered
	}

	cfg := abi_common.ResolveParams(params).Config()
	// Consumes 50,000 QSR from [0x82] deposit and keeps it in SentinelContract (NOT burned!).
	if err := abi_common.CheckAndConsumeQsr(ctx, sendBlock.Address, cfg.SentinelRegisterQsrAmount); err != nil {
		return nil, err
	}

	info := &SentinelInfo{
		Owner:                 sendBlock.Address,
		RegistrationTimestamp: int64(frontier.TimestampUnix),
		RevokeTimestamp:       0,
		ZnnAmount:             cfg.SentinelRegisterZnnAmount,
		QsrAmount:             cfg.SentinelRegisterQsrAmount,
	}
	if err := SaveSentinelInfo(ctx, info); err != nil {
		return nil, err
	}
	return nil, nil
}

// RevokeMethod implements Sentinel.Revoke() (0x58363e24).
type RevokeMethod struct {
	params *common.ProtocolParams
}

func (*RevokeMethod) Name() string      { return "Revoke" }
func (*RevokeMethod) Selector() [4]byte { return SelectorRevoke }
func (*RevokeMethod) ABI() *abi.Method {
	m := ABI().Methods["Revoke"]
	return &m
}

func (*RevokeMethod) validateSend(block *nom.AccountBlock, repack bool) error {
	if block == nil {
		return vmerr.ErrInvalidArguments
	}
	if err := ABI().UnpackEmptyMethod("Revoke", block.Data); err != nil {
		return vmerr.ErrUnpackError
	}
	if !block.Amount.IsZero() {
		return vmerr.ErrInvalidTokenOrAmount
	}
	if repack {
		b := SelectorRevoke
		block.Data = b[:]
	}
	return nil
}

func (m *RevokeMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	return m.validateSend(block, true)
}

func (m *RevokeMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	if err := m.validateSend(sendBlock, false); err != nil {
		return nil, err
	}
	frontier := ctx.FrontierMomentum()
	if frontier == nil {
		return nil, vmerr.ErrInvalidArguments
	}
	params := m.params
	if ctx.Params() != nil {
		params = ctx.Params()
	}

	info, err := GetSentinelInfo(ctx, sendBlock.Address)
	if err != nil {
		return nil, err
	}
	if info.RevokeTimestamp != 0 {
		return nil, vmerr.ErrAlreadyRevoked
	}
	now := int64(frontier.TimestampUnix)
	if !SentinelCanRevoke(info.RegistrationTimestamp, now, params) {
		return nil, vmerr.ErrRevokeNotDue
	}

	znnRefund := info.ZnnAmount
	qsrRefund := info.QsrAmount
	info.RevokeTimestamp = now
	info.ZnnAmount = common.ZeroUint256()
	info.QsrAmount = common.ZeroUint256()
	if err := SaveSentinelInfo(ctx, info); err != nil {
		return nil, err
	}

	znnBlk := ctx.EmitContractSend(sendBlock.Address, types.ZnnTokenStandard, znnRefund, nil)
	qsrBlk := ctx.EmitContractSend(sendBlock.Address, types.QsrTokenStandard, qsrRefund, nil)
	return []*nom.AccountBlock{znnBlk, qsrBlk}, nil
}

// UpdateMethod implements Sentinel.Update() (0x20093ea6).
type UpdateMethod struct {
	params *common.ProtocolParams
}

func (*UpdateMethod) Name() string      { return "Update" }
func (*UpdateMethod) Selector() [4]byte { return SelectorUpdate }
func (*UpdateMethod) ABI() *abi.Method {
	m := ABI().Methods["Update"]
	return &m
}

func (*UpdateMethod) validateSend(block *nom.AccountBlock, repack bool) error {
	if block == nil {
		return vmerr.ErrInvalidArguments
	}
	if err := ABI().UnpackEmptyMethod("Update", block.Data); err != nil {
		return vmerr.ErrUnpackError
	}
	if !block.Amount.IsZero() {
		return vmerr.ErrInvalidTokenOrAmount
	}
	if repack {
		block.Data = abi_common.PackUpdate()
	}
	return nil
}

func (m *UpdateMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	return m.validateSend(block, true)
}

func (m *UpdateMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	if err := m.validateSend(sendBlock, false); err != nil {
		return nil, err
	}
	if err := abi_common.CheckAndPerformUpdate(ctx, 0); err != nil {
		return nil, err
	}

	params := m.params
	if ctx.Params() != nil {
		params = ctx.Params()
	}
	resolved := abi_common.ResolveParams(params)
	cfg := resolved.Config()
	maxEpochs := math.MaxInt32
	if ctx.IsSporkActive(types.Hash(cfg.DynamicPlasmaSporkID)) {
		maxEpochs = cfg.MaxRewardEpochsPerCall
	}

	ticker, err := abi_common.EpochTickerFromContext(ctx)
	if err != nil {
		return nil, err
	}
	sentinels, err := ListSentinels(ctx)
	if err != nil {
		return nil, err
	}
	lastEpoch, err := abi_common.GetLastEpochUpdate(ctx)
	if err != nil {
		return nil, err
	}

	for count := 0; count < maxEpochs; count++ {
		if err := abi_common.CheckAndPerformUpdateEpochRecord(ctx, lastEpoch); err != nil {
			if errors.Is(err, vmerr.ErrEpochUpdateTooRecent) {
				break
			}
			return nil, err
		}
		epoch := uint64(lastEpoch.LastEpoch)
		epochStart, epochEnd := ticker.EpochBoundsInt64(epoch)

		eligible := make([]types.Address, 0, len(sentinels))
		for _, s := range sentinels {
			if IsEligibleForEpoch(s, epochStart, epochEnd, cfg.SentinelMinUptimePct) {
				eligible = append(eligible, s.Owner)
			}
		}
		if len(eligible) == 0 {
			continue
		}

		zTot, qTot := resolved.SentinelRewardForEpoch(epoch)
		c := common.FromUint64(uint64(len(eligible)))
		zEach, _, err := zTot.DivMod(c)
		if err != nil {
			return nil, err
		}
		qEach, _, err := qTot.DivMod(c)
		if err != nil {
			return nil, err
		}
		for _, owner := range eligible {
			if err := abi_common.AddReward(ctx, epoch, owner, zEach, qEach); err != nil {
				return nil, err
			}
		}
	}
	return nil, nil
}
