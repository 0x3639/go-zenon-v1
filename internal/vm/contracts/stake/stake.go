// Package stake implements the StakeContract embedded contract
// (z1qxemdeddedxstakexxxxxxxxxxxxxxxxjv8v62) per spec/06 §6.
package stake

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/codec/abi"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/election"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

// StakeContract storage key prefix inside [0x04] (spec/06 §6).
const (
	PrefixStakeInfo byte = 0x01 // [0x01] || stakeAddress[20] || id[32] (53B)
)

// Canonical 4-byte FIPS-202 SHA3-256 method selectors for StakeContract (spec/06 §6).
var (
	SelectorStake         = [4]byte{0xd8, 0x02, 0x84, 0x5a} // Stake(int64)
	SelectorCancel        = [4]byte{0x5a, 0x92, 0xfe, 0x32} // Cancel(hash)
	SelectorUpdate        = abi_common.SelectorUpdate       // 0x20093ea6
	SelectorCollectReward = abi_common.SelectorCollectReward
)

const stakeABISchemaJSON = `[
	{"type":"function","name":"Stake","inputs":[
		{"name":"durationInSec","type":"int64"}
	]},
	{"type":"function","name":"Cancel","inputs":[
		{"name":"id","type":"hash"}
	]},
	{"type":"function","name":"Update","inputs":[]},
	{"type":"function","name":"CollectReward","inputs":[]},
	{"type":"variable","name":"stakeInfo","inputs":[
		{"name":"amount","type":"uint256"},
		{"name":"weightedAmount","type":"uint256"},
		{"name":"startTime","type":"int64"},
		{"name":"revokeTime","type":"int64"},
		{"name":"expirationTime","type":"int64"}
	]}
]`

var stakeABIOnce = sync.OnceValue(func() abi.ABI {
	parsed, err := abi.ParseJSON([]byte(stakeABISchemaJSON))
	if err != nil {
		panic(fmt.Sprintf("stake: invalid static ABI schema: %v", err))
	}
	return parsed
})

// ABI returns the immutable parsed ABI for StakeContract.
func ABI() abi.ABI {
	return stakeABIOnce()
}

// -----------------------------------------------------------------------------
// Storage Key Builders & CRUD Helpers (spec/06 §6)
// -----------------------------------------------------------------------------

// StakeInfoKey builds [0x01] || stakeAddress[20] || id[32] (53 bytes).
func StakeInfoKey(stakeAddress types.Address, id types.Hash) [1 + types.AddressSize + types.HashSize]byte {
	var k [1 + types.AddressSize + types.HashSize]byte
	k[0] = PrefixStakeInfo
	copy(k[1:1+types.AddressSize], stakeAddress[:])
	copy(k[1+types.AddressSize:], id[:])
	return k
}

// StakeInfo represents [0x01] || stakeAddress || id ->
// stakeInfo(uint256 amount, uint256 weightedAmount, int64 startTime, int64 revokeTime, int64 expirationTime).
type StakeInfo struct {
	StakeAddress   types.Address
	Id             types.Hash
	Amount         common.Uint256
	WeightedAmount common.Uint256
	StartTime      int64
	RevokeTime     int64
	ExpirationTime int64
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

// GetStakeInfo loads [0x01] || stakeAddress || id, returning vmerr.ErrDataNonExistent if absent.
func GetStakeInfo(ctx abi_common.VmContext, stakeAddress types.Address, id types.Hash) (*StakeInfo, error) {
	k := StakeInfoKey(stakeAddress, id)
	raw, ok, err := getRaw(ctx, k[:])
	if err != nil {
		return nil, err
	}
	if !ok {
		return nil, vmerr.ErrDataNonExistent
	}
	info := &StakeInfo{StakeAddress: stakeAddress, Id: id}
	if err := ABI().UnpackVariable(info, "stakeInfo", raw); err != nil {
		return nil, err
	}
	return info, nil
}

// SaveStakeInfo encodes and writes [0x01] || info.StakeAddress || info.Id.
func SaveStakeInfo(ctx abi_common.VmContext, info *StakeInfo) error {
	packed, err := ABI().PackVariable(
		"stakeInfo",
		info.Amount,
		info.WeightedAmount,
		info.StartTime,
		info.RevokeTime,
		info.ExpirationTime,
	)
	if err != nil {
		return err
	}
	k := StakeInfoKey(info.StakeAddress, info.Id)
	return ctx.SetStorage(k[:], packed)
}

// DeleteStakeInfo deletes [0x01] || stakeAddress || id.
func DeleteStakeInfo(ctx abi_common.VmContext, stakeAddress types.Address, id types.Hash) error {
	k := StakeInfoKey(stakeAddress, id)
	return ctx.DeleteStorage(k[:])
}

// ListStakeEntries returns all [0x01] || stakeAddress || id records in ascending KV key order.
func ListStakeEntries(ctx abi_common.VmContext) ([]*StakeInfo, error) {
	return listStakeEntriesWithPrefix(ctx, []byte{PrefixStakeInfo})
}

// ListStakeEntriesByAddress returns all [0x01] || addr || id records for addr
// in ascending KV key order by iterating strictly over [0x01] || addr[20].
func ListStakeEntriesByAddress(ctx abi_common.VmContext, addr types.Address) ([]*StakeInfo, error) {
	prefix := append([]byte{PrefixStakeInfo}, addr[:]...)
	return listStakeEntriesWithPrefix(ctx, prefix)
}

func listStakeEntriesWithPrefix(ctx abi_common.VmContext, prefix []byte) ([]*StakeInfo, error) {
	it, err := ctx.NewStorageIter(prefix)
	if err != nil {
		return nil, err
	}
	const keyLen = 1 + types.AddressSize + types.HashSize
	var out []*StakeInfo
	for ok := it.First(); ok; ok = it.Next() {
		k := it.Key()
		if len(k) != keyLen {
			continue
		}
		var addr types.Address
		var id types.Hash
		copy(addr[:], k[1:1+types.AddressSize])
		copy(id[:], k[1+types.AddressSize:])
		info := &StakeInfo{StakeAddress: addr, Id: id}
		if decErr := ABI().UnpackVariable(info, "stakeInfo", it.Value()); decErr != nil {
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

// ComputeWeightedAmount computes ((9 + months) * amount) / 10 mod 2^256 using
// exact 512-bit intermediate arithmetic (TruncDiv + legacy math.U256 ABI pack;
// spec/06 §6).
func ComputeWeightedAmount(amount common.Uint256, months uint64) (common.Uint256, error) {
	return abi_common.WrapMulDivUint256(amount, common.FromUint64(9+months), common.FromUint64(10))
}

// -----------------------------------------------------------------------------
// StakeContract & All 4 Methods (spec/06 §6)
// -----------------------------------------------------------------------------

// Contract is an immutable instance of StakeContract exposing all 4 methods.
type Contract struct {
	methods map[[4]byte]abi_common.EmbeddedMethod
}

// NewContract constructs an immutable StakeContract instance configured with params.
func NewContract(params *common.ProtocolParams) *Contract {
	p := abi_common.ResolveParams(params)
	list := []abi_common.EmbeddedMethod{
		&StakeMethod{params: p},
		&CancelMethod{params: p},
		&UpdateMethod{params: p},
		abi_common.CollectRewardMethod{},
	}
	methods := make(map[[4]byte]abi_common.EmbeddedMethod, len(list))
	for _, m := range list {
		methods[m.Selector()] = m
	}
	return &Contract{methods: methods}
}

func (*Contract) Address() types.Address {
	return types.StakeContract
}

func (c *Contract) GetMethod(selector [4]byte) (abi_common.EmbeddedMethod, bool) {
	m, ok := c.methods[selector]
	return m, ok
}

// StakeMethod implements Stake.Stake(int64 durationInSec) (0xd802845a).
type StakeMethod struct {
	params *common.ProtocolParams
}

func (*StakeMethod) Name() string      { return "Stake" }
func (*StakeMethod) Selector() [4]byte { return SelectorStake }
func (*StakeMethod) ABI() *abi.Method {
	m := ABI().Methods["Stake"]
	return &m
}

func (m *StakeMethod) validateSend(block *nom.AccountBlock, params *common.ProtocolParams, repack bool) (int64, error) {
	if block == nil {
		return 0, vmerr.ErrInvalidArguments
	}
	var durationInSec int64
	if err := ABI().UnpackMethod(&durationInSec, "Stake", block.Data); err != nil {
		return 0, vmerr.ErrUnpackError
	}
	cfg := abi_common.ResolveParams(params).Config()
	if block.TokenStandard != types.ZnnTokenStandard || block.Amount.Cmp(cfg.StakeMinZnnAmount) < 0 {
		return 0, vmerr.ErrInvalidTokenOrAmount
	}
	if durationInSec < cfg.StakeTimeMinSec ||
		durationInSec > cfg.StakeTimeMaxSec ||
		durationInSec%cfg.StakeTimeUnitSec != 0 {
		return 0, vmerr.ErrInvalidStakingPeriod
	}
	if repack {
		packed, err := ABI().PackMethod("Stake", durationInSec)
		if err != nil {
			return 0, err
		}
		block.Data = packed
	}
	return durationInSec, nil
}

func (m *StakeMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	_, err := m.validateSend(block, m.params, true)
	return err
}

func (m *StakeMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	params := m.params
	if ctx.Params() != nil {
		params = ctx.Params()
	}
	durationInSec, err := m.validateSend(sendBlock, params, false)
	if err != nil {
		return nil, err
	}
	frontier := ctx.FrontierMomentum()
	if frontier == nil {
		return nil, vmerr.ErrInvalidArguments
	}

	cfg := abi_common.ResolveParams(params).Config()
	months := uint64(durationInSec / cfg.StakeTimeUnitSec)
	weighted, err := ComputeWeightedAmount(sendBlock.Amount, months)
	if err != nil {
		return nil, err
	}

	now := int64(frontier.TimestampUnix)
	info := &StakeInfo{
		StakeAddress:   sendBlock.Address,
		Id:             sendBlock.Hash,
		Amount:         sendBlock.Amount,
		WeightedAmount: weighted,
		StartTime:      now,
		RevokeTime:     0,
		ExpirationTime: now + durationInSec,
	}
	if err := SaveStakeInfo(ctx, info); err != nil {
		return nil, err
	}
	return nil, nil
}

// CancelMethod implements Stake.Cancel(hash id) (0x5a92fe32).
type CancelMethod struct {
	params *common.ProtocolParams
}

func (*CancelMethod) Name() string      { return "Cancel" }
func (*CancelMethod) Selector() [4]byte { return SelectorCancel }
func (*CancelMethod) ABI() *abi.Method {
	m := ABI().Methods["Cancel"]
	return &m
}

func (*CancelMethod) validateSend(block *nom.AccountBlock, repack bool) (types.Hash, error) {
	if block == nil {
		return types.ZeroHash, vmerr.ErrInvalidArguments
	}
	var id types.Hash
	if err := ABI().UnpackMethod(&id, "Cancel", block.Data); err != nil {
		return types.ZeroHash, vmerr.ErrUnpackError
	}
	if !block.Amount.IsZero() {
		return types.ZeroHash, vmerr.ErrInvalidTokenOrAmount
	}
	if repack {
		packed, err := ABI().PackMethod("Cancel", id)
		if err != nil {
			return types.ZeroHash, err
		}
		block.Data = packed
	}
	return id, nil
}

func (m *CancelMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	_, err := m.validateSend(block, true)
	return err
}

func (m *CancelMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	id, err := m.validateSend(sendBlock, false)
	if err != nil {
		return nil, err
	}
	frontier := ctx.FrontierMomentum()
	if frontier == nil {
		return nil, vmerr.ErrInvalidArguments
	}

	info, err := GetStakeInfo(ctx, sendBlock.Address, id)
	if err != nil {
		return nil, err
	}
	// Post-DynamicPlasmaSpork: already-revoked entry returns ErrStakeAlreadyRevoked.
	// Pre-DP: overwrites RevokeTime and emits a 0 ZNN ContractSend block (spec/06 §6).
	if ctx.IsSporkActive(abi_common.DynamicPlasmaSporkID(ctx, m.params)) && info.RevokeTime != 0 {
		return nil, vmerr.ErrStakeAlreadyRevoked
	}
	now := int64(frontier.TimestampUnix)
	if now < info.ExpirationTime {
		return nil, vmerr.ErrRevokeNotDue
	}

	refundAmt := info.Amount
	info.RevokeTime = now
	info.Amount = common.ZeroUint256()
	if err := SaveStakeInfo(ctx, info); err != nil {
		return nil, err
	}
	blk := ctx.EmitContractSend(sendBlock.Address, types.ZnnTokenStandard, refundAmt, nil)
	return []*nom.AccountBlock{blk}, nil
}

// UpdateMethod implements Stake.Update() (0x20093ea6).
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
	isDP := ctx.IsSporkActive(types.Hash(resolved.Config().DynamicPlasmaSporkID))
	maxEpochs := math.MaxInt32
	if isDP {
		maxEpochs = resolved.Config().MaxRewardEpochsPerCall
	}

	ticker, err := abi_common.EpochTickerFromContext(ctx)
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
		if err := settleStakeEpoch(ctx, epoch, ticker, resolved, isDP); err != nil {
			return nil, err
		}
	}
	return nil, nil
}

func settleStakeEpoch(ctx abi_common.VmContext, epoch uint64, ticker election.Ticker, params *common.ProtocolParams, isDP bool) error {
	entries, err := ListStakeEntries(ctx)
	if err != nil {
		return err
	}
	if len(entries) == 0 {
		return nil
	}

	epochStart, epochEnd := ticker.EpochBoundsInt64(epoch)
	weights := make([]*big.Int, len(entries))
	sumW := new(big.Int)

	for i, e := range entries {
		s := epochStart
		if e.StartTime > s {
			s = e.StartTime
		}
		t := epochEnd
		if e.RevokeTime != 0 && e.RevokeTime < t {
			t = e.RevokeTime
		}
		if t > s {
			dur := new(big.Int).SetUint64(uint64(t - s))
			w := new(big.Int).Mul(dur, e.WeightedAmount.ToBigInt())
			weights[i] = w
			sumW.Add(sumW, w)
		} else {
			weights[i] = new(big.Int)
		}
	}

	if sumW.Sign() == 0 {
		// Post-DP deletes expired revoked entries even when sum_w == 0; pre-DP is a no-op (spec/06 §6).
		if isDP {
			for _, e := range entries {
				if e.RevokeTime != 0 && e.RevokeTime < epochEnd {
					if err := DeleteStakeInfo(ctx, e.StakeAddress, e.Id); err != nil {
						return err
					}
				}
			}
		}
		return nil
	}

	qTotBig := abi_common.ResolveParams(params).StakeQsrRewardForEpoch(epoch).ToBigInt()
	for i, e := range entries {
		shareBig := new(big.Int).Mul(qTotBig, weights[i])
		shareBig.Quo(shareBig, sumW)
		share, err := common.FromBigInt(shareBig)
		if err != nil {
			return err
		}
		// CONSENSUS QUIRK (spec/06 §6): calls AddReward for EVERY entry (even when share == 0!).
		if err := abi_common.AddReward(ctx, epoch, e.StakeAddress, common.ZeroUint256(), share); err != nil {
			return err
		}
		if e.RevokeTime != 0 && e.RevokeTime < epochEnd {
			if err := DeleteStakeInfo(ctx, e.StakeAddress, e.Id); err != nil {
				return err
			}
		}
	}
	return nil
}
