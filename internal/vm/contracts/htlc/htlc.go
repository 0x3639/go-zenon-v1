// Package htlc implements the HtlcContract embedded contract
// (z1qxemdeddedxhtlcxxxxxxxxxxxxxxxxxygecvw) per spec/07 §3.
package htlc

import (
	"bytes"
	"crypto/sha256"
	"errors"
	"fmt"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/codec/abi"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

// HtlcContract storage key prefixes inside [0x04] (spec/07 §3).
const (
	PrefixHtlcInfo            byte = 0x01 // [0x01] || id[32] (33B)
	PrefixHtlcProxyUnlockInfo byte = 0x02 // [0x02] || addr[20] (21B, missing -> true, never deleted)
)

// Supported HTLC hash types and constants (spec/07 §3).
const (
	HashTypeSHA3          uint8 = 0
	HashTypeSHA256        uint8 = 1
	HashDigestSize              = 32
	MaxPreimageSizePostDP       = 255
)

// Canonical 4-byte FIPS-202 SHA3-256 method selectors for HtlcContract (spec/07 §3).
var (
	SelectorCreate           = [4]byte{0x5c, 0x7e, 0x71, 0x10} // Create(address,int64,uint8,uint8,bytes)
	SelectorReclaim          = [4]byte{0x7e, 0x00, 0x3c, 0x8d} // Reclaim(hash)
	SelectorUnlock           = [4]byte{0xd3, 0x37, 0x91, 0xd3} // Unlock(hash,bytes)
	SelectorDenyProxyUnlock  = [4]byte{0xe1, 0x7c, 0x39, 0xed} // DenyProxyUnlock()
	SelectorAllowProxyUnlock = [4]byte{0x57, 0x75, 0x8f, 0x10} // AllowProxyUnlock()
)

const htlcABISchemaJSON = `[
	{"type":"function","name":"Create","inputs":[
		{"name":"hashLocked","type":"address"},
		{"name":"expirationTime","type":"int64"},
		{"name":"hashType","type":"uint8"},
		{"name":"keyMaxSize","type":"uint8"},
		{"name":"hashLock","type":"bytes"}
	]},
	{"type":"function","name":"Reclaim","inputs":[
		{"name":"id","type":"hash"}
	]},
	{"type":"function","name":"Unlock","inputs":[
		{"name":"id","type":"hash"},
		{"name":"preimage","type":"bytes"}
	]},
	{"type":"function","name":"DenyProxyUnlock","inputs":[]},
	{"type":"function","name":"AllowProxyUnlock","inputs":[]},
	{"type":"variable","name":"htlcInfo","inputs":[
		{"name":"timeLocked","type":"address"},
		{"name":"hashLocked","type":"address"},
		{"name":"tokenStandard","type":"tokenStandard"},
		{"name":"amount","type":"uint256"},
		{"name":"expirationTime","type":"int64"},
		{"name":"hashType","type":"uint8"},
		{"name":"keyMaxSize","type":"uint8"},
		{"name":"hashLock","type":"bytes"}
	]},
	{"type":"variable","name":"htlcProxyUnlockInfo","inputs":[
		{"name":"allowed","type":"bool"}
	]}
]`

var htlcABIOnce = sync.OnceValue(func() abi.ABI {
	parsed, err := abi.ParseJSON([]byte(htlcABISchemaJSON))
	if err != nil {
		panic(fmt.Sprintf("htlc: invalid static ABI schema: %v", err))
	}
	return parsed
})

// ABI returns the immutable parsed ABI for HtlcContract.
func ABI() abi.ABI {
	return htlcABIOnce()
}

// -----------------------------------------------------------------------------
// Storage Keys, Records & CRUD Helpers (spec/07 §3)
// -----------------------------------------------------------------------------

// HtlcInfoKey builds [0x01] || id[32] (33 bytes).
func HtlcInfoKey(id types.Hash) [1 + types.HashSize]byte {
	var k [1 + types.HashSize]byte
	k[0] = PrefixHtlcInfo
	copy(k[1:], id[:])
	return k
}

// HtlcProxyUnlockKey builds [0x02] || addr[20] (21 bytes).
func HtlcProxyUnlockKey(addr types.Address) [1 + types.AddressSize]byte {
	var k [1 + types.AddressSize]byte
	k[0] = PrefixHtlcProxyUnlockInfo
	copy(k[1:], addr[:])
	return k
}

// HtlcInfo represents [0x01] || id -> htlcInfo(...).
type HtlcInfo struct {
	Id             types.Hash
	TimeLocked     types.Address
	HashLocked     types.Address
	TokenStandard  types.ZenonTokenStandard
	Amount         common.Uint256
	ExpirationTime int64
	HashType       uint8
	KeyMaxSize     uint8
	HashLock       []byte
}

// CreateParam holds decoded arguments for Htlc.Create.
type CreateParam struct {
	HashLocked     types.Address
	ExpirationTime int64
	HashType       uint8
	KeyMaxSize     uint8
	HashLock       []byte
}

// UnlockParam holds decoded arguments for Htlc.Unlock.
type UnlockParam struct {
	Id       types.Hash
	Preimage []byte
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

// GetHtlcInfo loads [0x01] || id, returning vmerr.ErrDataNonExistent if absent.
func GetHtlcInfo(ctx abi_common.VmContext, id types.Hash) (*HtlcInfo, error) {
	k := HtlcInfoKey(id)
	raw, ok, err := getRaw(ctx, k[:])
	if err != nil {
		return nil, err
	}
	if !ok {
		return nil, vmerr.ErrDataNonExistent
	}
	info := &HtlcInfo{Id: id}
	if err := ABI().UnpackVariable(info, "htlcInfo", raw); err != nil {
		return nil, err
	}
	return info, nil
}

// SaveHtlcInfo encodes and writes [0x01] || info.Id.
func SaveHtlcInfo(ctx abi_common.VmContext, info *HtlcInfo) error {
	packed, err := ABI().PackVariable(
		"htlcInfo",
		info.TimeLocked,
		info.HashLocked,
		info.TokenStandard,
		info.Amount,
		info.ExpirationTime,
		info.HashType,
		info.KeyMaxSize,
		info.HashLock,
	)
	if err != nil {
		return err
	}
	k := HtlcInfoKey(info.Id)
	return ctx.SetStorage(k[:], packed)
}

// DeleteHtlcInfo deletes [0x01] || id.
func DeleteHtlcInfo(ctx abi_common.VmContext, id types.Hash) error {
	k := HtlcInfoKey(id)
	return ctx.DeleteStorage(k[:])
}

// GetProxyUnlockStatus loads [0x02] || addr, defaulting to true when absent
// (3-state proxy unlock: absent -> true, explicit false, explicit true; spec/07 §3).
func GetProxyUnlockStatus(ctx abi_common.VmContext, addr types.Address) (bool, error) {
	k := HtlcProxyUnlockKey(addr)
	raw, ok, err := getRaw(ctx, k[:])
	if err != nil || !ok {
		return true, err
	}
	var allowed bool
	if err := ABI().UnpackVariable(&allowed, "htlcProxyUnlockInfo", raw); err != nil {
		return false, err
	}
	return allowed, nil
}

// SaveProxyUnlockStatus writes [0x02] || addr -> htlcProxyUnlockInfo(allowed)
// (never deleted; spec/07 §3).
func SaveProxyUnlockStatus(ctx abi_common.VmContext, addr types.Address, allowed bool) error {
	packed, err := ABI().PackVariable("htlcProxyUnlockInfo", allowed)
	if err != nil {
		return err
	}
	k := HtlcProxyUnlockKey(addr)
	return ctx.SetStorage(k[:], packed)
}

// ComputeHashDigest computes the 32-byte HTLC hash lock digest for hashType
// (0 = FIPS-202 SHA3-256, 1 = SHA-256).
func ComputeHashDigest(hashType uint8, preimage []byte) ([32]byte, error) {
	switch hashType {
	case HashTypeSHA3:
		return crypto.SHA3256(preimage), nil
	case HashTypeSHA256:
		return sha256.Sum256(preimage), nil
	default:
		return [32]byte{}, vmerr.ErrInvalidHashType
	}
}

// -----------------------------------------------------------------------------
// HtlcContract & All 5 Methods (spec/07 §3)
// -----------------------------------------------------------------------------

// Contract is an immutable spork-variant instance of HtlcContract exposing all 5 methods.
type Contract struct {
	methods map[[4]byte]abi_common.EmbeddedMethod
}

// NewContract constructs an immutable HtlcContract instance. When
// dynamicPlasmaActive is true, Unlock.ValidateSendBlock enforces the post-DP
// len(preimage) <= 255 send gate (spec/07 §3).
func NewContract(params *common.ProtocolParams, dynamicPlasmaActive bool) *Contract {
	_ = abi_common.ResolveParams(params)
	list := []abi_common.EmbeddedMethod{
		&CreateMethod{},
		&ReclaimMethod{},
		&UnlockMethod{dynamicPlasmaActive: dynamicPlasmaActive},
		&DenyProxyUnlockMethod{},
		&AllowProxyUnlockMethod{},
	}
	methods := make(map[[4]byte]abi_common.EmbeddedMethod, len(list))
	for _, m := range list {
		methods[m.Selector()] = m
	}
	return &Contract{methods: methods}
}

func (*Contract) Address() types.Address {
	return types.HtlcContract
}

func (c *Contract) GetMethod(selector [4]byte) (abi_common.EmbeddedMethod, bool) {
	m, ok := c.methods[selector]
	return m, ok
}

// CreateMethod implements Htlc.Create(address,int64,uint8,uint8,bytes) (0x5c7e7110).
type CreateMethod struct{}

func (*CreateMethod) Name() string      { return "Create" }
func (*CreateMethod) Selector() [4]byte { return SelectorCreate }
func (*CreateMethod) ABI() *abi.Method {
	m := ABI().Methods["Create"]
	return &m
}

func (*CreateMethod) validateSend(block *nom.AccountBlock, repack bool) (*CreateParam, error) {
	if block == nil {
		return nil, vmerr.ErrInvalidArguments
	}
	param := &CreateParam{}
	if err := ABI().UnpackMethod(param, "Create", block.Data); err != nil {
		return nil, vmerr.ErrUnpackError
	}
	if param.HashType != HashTypeSHA3 && param.HashType != HashTypeSHA256 {
		return nil, vmerr.ErrInvalidHashType
	}
	if len(param.HashLock) != HashDigestSize {
		return nil, vmerr.ErrInvalidHashDigest
	}
	if block.Amount.IsZero() {
		return nil, vmerr.ErrInvalidTokenOrAmount
	}
	if repack {
		packed, err := ABI().PackMethod(
			"Create",
			param.HashLocked,
			param.ExpirationTime,
			param.HashType,
			param.KeyMaxSize,
			param.HashLock,
		)
		if err != nil {
			return nil, err
		}
		block.Data = packed
	}
	return param, nil
}

func (m *CreateMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	_, err := m.validateSend(block, true)
	return err
}

func (m *CreateMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	param, err := m.validateSend(sendBlock, false)
	if err != nil {
		return nil, err
	}
	frontier := ctx.FrontierMomentum()
	if frontier == nil {
		return nil, vmerr.ErrInvalidArguments
	}
	now := int64(frontier.TimestampUnix)
	if now >= param.ExpirationTime {
		return nil, vmerr.ErrInvalidExpirationTime
	}

	info := &HtlcInfo{
		Id:             sendBlock.Hash,
		TimeLocked:     sendBlock.Address,
		HashLocked:     param.HashLocked,
		TokenStandard:  sendBlock.TokenStandard,
		Amount:         sendBlock.Amount,
		ExpirationTime: param.ExpirationTime,
		HashType:       param.HashType,
		KeyMaxSize:     param.KeyMaxSize,
		HashLock:       append([]byte(nil), param.HashLock...),
	}
	if err := SaveHtlcInfo(ctx, info); err != nil {
		return nil, err
	}
	return nil, nil
}

// ReclaimMethod implements Htlc.Reclaim(hash) (0x7e003c8d).
type ReclaimMethod struct{}

func (*ReclaimMethod) Name() string      { return "Reclaim" }
func (*ReclaimMethod) Selector() [4]byte { return SelectorReclaim }
func (*ReclaimMethod) ABI() *abi.Method {
	m := ABI().Methods["Reclaim"]
	return &m
}

func (*ReclaimMethod) validateSend(block *nom.AccountBlock, repack bool) (types.Hash, error) {
	if block == nil {
		return types.ZeroHash, vmerr.ErrInvalidArguments
	}
	var id types.Hash
	if err := ABI().UnpackMethod(&id, "Reclaim", block.Data); err != nil {
		return types.ZeroHash, vmerr.ErrUnpackError
	}
	if !block.Amount.IsZero() {
		return types.ZeroHash, vmerr.ErrInvalidTokenOrAmount
	}
	if repack {
		packed, err := ABI().PackMethod("Reclaim", id)
		if err != nil {
			return types.ZeroHash, err
		}
		block.Data = packed
	}
	return id, nil
}

func (m *ReclaimMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	_, err := m.validateSend(block, true)
	return err
}

func (m *ReclaimMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	id, err := m.validateSend(sendBlock, false)
	if err != nil {
		return nil, err
	}
	frontier := ctx.FrontierMomentum()
	if frontier == nil {
		return nil, vmerr.ErrInvalidArguments
	}
	info, err := GetHtlcInfo(ctx, id)
	if err != nil {
		return nil, err
	}
	if info.TimeLocked != sendBlock.Address {
		return nil, vmerr.ErrPermissionDenied
	}
	now := int64(frontier.TimestampUnix)
	if now < info.ExpirationTime {
		return nil, vmerr.ErrReclaimNotDue
	}
	if err := DeleteHtlcInfo(ctx, id); err != nil {
		return nil, err
	}
	blk := ctx.EmitContractSend(info.TimeLocked, info.TokenStandard, info.Amount, nil)
	return []*nom.AccountBlock{blk}, nil
}

// UnlockMethod implements Htlc.Unlock(hash,bytes) (0xd33791d3).
type UnlockMethod struct {
	dynamicPlasmaActive bool
}

func (*UnlockMethod) Name() string      { return "Unlock" }
func (*UnlockMethod) Selector() [4]byte { return SelectorUnlock }
func (*UnlockMethod) ABI() *abi.Method {
	m := ABI().Methods["Unlock"]
	return &m
}

func (m *UnlockMethod) validateSend(block *nom.AccountBlock, enforcePostDP, repack bool) (*UnlockParam, error) {
	if block == nil {
		return nil, vmerr.ErrInvalidArguments
	}
	param := &UnlockParam{}
	if err := ABI().UnpackMethod(param, "Unlock", block.Data); err != nil {
		return nil, vmerr.ErrUnpackError
	}
	if !block.Amount.IsZero() {
		return nil, vmerr.ErrInvalidTokenOrAmount
	}
	if enforcePostDP && len(param.Preimage) > MaxPreimageSizePostDP {
		return nil, vmerr.ErrInvalidPreimage
	}
	if repack {
		packed, err := ABI().PackMethod("Unlock", param.Id, param.Preimage)
		if err != nil {
			return nil, err
		}
		block.Data = packed
	}
	return param, nil
}

func (m *UnlockMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	_, err := m.validateSend(block, m.dynamicPlasmaActive, true)
	return err
}

// ReceiveBlock enforces the exact 6-step Htlc.Unlock receive order (spec/07 §3):
//  1. Load [0x01] || id (ErrDataNonExistent)
//  2. !allowProxy && sender != HashLocked (ErrPermissionDenied)
//  3. now < ExpirationTime (ErrExpired)
//  4. len(preimage) <= KeyMaxSize (ErrInvalidPreimage)
//  5. Hash(preimage) == HashLock (ErrInvalidPreimage)
//  6. Delete [0x01] || id and send Amount to HashLocked.
func (m *UnlockMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	param, err := m.validateSend(sendBlock, false, false)
	if err != nil {
		return nil, err
	}
	frontier := ctx.FrontierMomentum()
	if frontier == nil {
		return nil, vmerr.ErrInvalidArguments
	}

	// Step 1: load [0x01] || id.
	info, err := GetHtlcInfo(ctx, param.Id)
	if err != nil {
		return nil, err
	}

	// Step 2: check HashLocked's proxy unlock status.
	allowProxy, err := GetProxyUnlockStatus(ctx, info.HashLocked)
	if err != nil {
		return nil, err
	}
	if !allowProxy && sendBlock.Address != info.HashLocked {
		return nil, vmerr.ErrPermissionDenied
	}

	// Step 3: strict now < ExpirationTime window.
	now := int64(frontier.TimestampUnix)
	if now >= info.ExpirationTime {
		return nil, vmerr.ErrExpired
	}

	// Step 4: len(preimage) <= KeyMaxSize.
	if len(param.Preimage) > int(info.KeyMaxSize) {
		return nil, vmerr.ErrInvalidPreimage
	}

	// Step 5: Hash(preimage) == HashLock.
	digest, err := ComputeHashDigest(info.HashType, param.Preimage)
	if err != nil {
		return nil, err
	}
	if !bytes.Equal(digest[:], info.HashLock) {
		return nil, vmerr.ErrInvalidPreimage
	}

	// Step 6: delete [0x01] || id and pay HashLocked.
	if err := DeleteHtlcInfo(ctx, param.Id); err != nil {
		return nil, err
	}
	blk := ctx.EmitContractSend(info.HashLocked, info.TokenStandard, info.Amount, nil)
	return []*nom.AccountBlock{blk}, nil
}

// DenyProxyUnlockMethod implements Htlc.DenyProxyUnlock() (0xe17c39ed).
type DenyProxyUnlockMethod struct{}

func (*DenyProxyUnlockMethod) Name() string      { return "DenyProxyUnlock" }
func (*DenyProxyUnlockMethod) Selector() [4]byte { return SelectorDenyProxyUnlock }
func (*DenyProxyUnlockMethod) ABI() *abi.Method {
	m := ABI().Methods["DenyProxyUnlock"]
	return &m
}

func (*DenyProxyUnlockMethod) validateSend(block *nom.AccountBlock, repack bool) error {
	if block == nil {
		return vmerr.ErrInvalidArguments
	}
	if err := ABI().UnpackEmptyMethod("DenyProxyUnlock", block.Data); err != nil {
		return vmerr.ErrUnpackError
	}
	if !block.Amount.IsZero() {
		return vmerr.ErrInvalidTokenOrAmount
	}
	if repack {
		s := SelectorDenyProxyUnlock
		block.Data = s[:]
	}
	return nil
}

func (m *DenyProxyUnlockMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	return m.validateSend(block, true)
}

func (m *DenyProxyUnlockMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	if err := m.validateSend(sendBlock, false); err != nil {
		return nil, err
	}
	if err := SaveProxyUnlockStatus(ctx, sendBlock.Address, false); err != nil {
		return nil, err
	}
	return nil, nil
}

// AllowProxyUnlockMethod implements Htlc.AllowProxyUnlock() (0x57758f10).
type AllowProxyUnlockMethod struct{}

func (*AllowProxyUnlockMethod) Name() string      { return "AllowProxyUnlock" }
func (*AllowProxyUnlockMethod) Selector() [4]byte { return SelectorAllowProxyUnlock }
func (*AllowProxyUnlockMethod) ABI() *abi.Method {
	m := ABI().Methods["AllowProxyUnlock"]
	return &m
}

func (*AllowProxyUnlockMethod) validateSend(block *nom.AccountBlock, repack bool) error {
	if block == nil {
		return vmerr.ErrInvalidArguments
	}
	if err := ABI().UnpackEmptyMethod("AllowProxyUnlock", block.Data); err != nil {
		return vmerr.ErrUnpackError
	}
	if !block.Amount.IsZero() {
		return vmerr.ErrInvalidTokenOrAmount
	}
	if repack {
		s := SelectorAllowProxyUnlock
		block.Data = s[:]
	}
	return nil
}

func (m *AllowProxyUnlockMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	return m.validateSend(block, true)
}

func (m *AllowProxyUnlockMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	if err := m.validateSend(sendBlock, false); err != nil {
		return nil, err
	}
	if err := SaveProxyUnlockStatus(ctx, sendBlock.Address, true); err != nil {
		return nil, err
	}
	return nil, nil
}
