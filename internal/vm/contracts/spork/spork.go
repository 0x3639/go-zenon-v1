// Package spork implements the SporkContract embedded contract
// (z1qxemdeddedxsp0rkxxxxxxxxxxxxxxxx956u48) per spec/06 §7.
package spork

import (
	"errors"
	"fmt"
	"math/big"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/codec/abi"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/bridge"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

// SporkContract storage key prefix inside [0x04] (spec/06 §7).
const (
	PrefixSporkInfo byte = 0x01 // [0x01] || id[32] (33B)
)

// Canonical 4-byte FIPS-202 SHA3-256 method selectors for SporkContract (spec/06 §7).
var (
	SelectorCreateSpork   = [4]byte{0xb6, 0x02, 0xe3, 0x11} // CreateSpork(string,string)
	SelectorActivateSpork = [4]byte{0x25, 0xc5, 0x4e, 0x96} // ActivateSpork(hash)
)

const sporkABISchemaJSON = `[
	{"type":"function","name":"CreateSpork","inputs":[
		{"name":"name","type":"string"},
		{"name":"description","type":"string"}
	]},
	{"type":"function","name":"ActivateSpork","inputs":[
		{"name":"id","type":"hash"}
	]},
	{"type":"variable","name":"sporkInfo","inputs":[
		{"name":"id","type":"hash"},
		{"name":"name","type":"string"},
		{"name":"description","type":"string"},
		{"name":"activated","type":"bool"},
		{"name":"enforcementHeight","type":"uint64"}
	]}
]`

var sporkABIOnce = sync.OnceValue(func() abi.ABI {
	parsed, err := abi.ParseJSON([]byte(sporkABISchemaJSON))
	if err != nil {
		panic(fmt.Sprintf("spork: invalid static ABI schema: %v", err))
	}
	return parsed
})

// ABI returns the immutable parsed ABI for SporkContract.
func ABI() abi.ABI {
	return sporkABIOnce()
}

// -----------------------------------------------------------------------------
// Storage Key Builders & CRUD Helpers (spec/06 §7)
// -----------------------------------------------------------------------------

// SporkInfoKey builds [0x01] || id[32] (33 bytes).
func SporkInfoKey(id types.Hash) [1 + types.HashSize]byte {
	var k [1 + types.HashSize]byte
	k[0] = PrefixSporkInfo
	copy(k[1:], id[:])
	return k
}

// SporkInfo represents [0x01] || id ->
// sporkInfo(hash id, string name, string description, bool activated, uint64 enforcementHeight).
type SporkInfo struct {
	Id                types.Hash
	Name              string
	Description       string
	Activated         bool
	EnforcementHeight uint64
}

// CreateSporkParam holds the decoded arguments of Spork.CreateSpork.
type CreateSporkParam struct {
	Name        string
	Description string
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

// GetSporkInfo loads [0x01] || id, returning vmerr.ErrDataNonExistent when absent.
func GetSporkInfo(ctx abi_common.VmContext, id types.Hash) (*SporkInfo, error) {
	k := SporkInfoKey(id)
	raw, ok, err := getRaw(ctx, k[:])
	if err != nil {
		return nil, err
	}
	if !ok {
		return nil, vmerr.ErrDataNonExistent
	}
	info := &SporkInfo{}
	if err := ABI().UnpackVariable(info, "sporkInfo", raw); err != nil {
		return nil, err
	}
	return info, nil
}

// SaveSporkInfo encodes and writes [0x01] || info.Id.
func SaveSporkInfo(ctx abi_common.VmContext, info *SporkInfo) error {
	packed, err := ABI().PackVariable(
		"sporkInfo",
		info.Id,
		info.Name,
		info.Description,
		info.Activated,
		info.EnforcementHeight,
	)
	if err != nil {
		return err
	}
	k := SporkInfoKey(info.Id)
	return ctx.SetStorage(k[:], packed)
}

// -----------------------------------------------------------------------------
// SporkContract & Methods (spec/06 §7)
// -----------------------------------------------------------------------------

// Contract is an immutable instance of SporkContract exposing CreateSpork and
// ActivateSpork across all spork variants (spec/05 §1.2, spec/06 §7).
type Contract struct {
	methods map[[4]byte]abi_common.EmbeddedMethod
}

// NewContract constructs an immutable SporkContract instance configured with params.
func NewContract(params *common.ProtocolParams) *Contract {
	p := abi_common.ResolveParams(params)
	create := &CreateSporkMethod{params: p}
	activate := &ActivateSporkMethod{params: p}
	return &Contract{
		methods: map[[4]byte]abi_common.EmbeddedMethod{
			create.Selector():   create,
			activate.Selector(): activate,
		},
	}
}

func (*Contract) Address() types.Address {
	return types.SporkContract
}

func (c *Contract) GetMethod(selector [4]byte) (abi_common.EmbeddedMethod, bool) {
	m, ok := c.methods[selector]
	return m, ok
}

// CreateSporkMethod implements Spork.CreateSpork(string,string) (0xb602e311).
type CreateSporkMethod struct {
	params *common.ProtocolParams
}

func (*CreateSporkMethod) Name() string      { return "CreateSpork" }
func (*CreateSporkMethod) Selector() [4]byte { return SelectorCreateSpork }
func (*CreateSporkMethod) ABI() *abi.Method {
	m := ABI().Methods["CreateSpork"]
	return &m
}

// validateSend enforces the exact CreateSpork send check order (spec/06 §7):
//  1. sender in {*SporkAddress, CommunitySporkAddress} -> ErrPermissionDenied
//  2. Amount != 0 -> ErrInvalidTokenOrAmount (BEFORE unpack!)
//  3. ABI unpack -> ErrForbiddenParam (NOT ErrUnpackError!)
//  4. canonical repack
//  5. len(name) < 5 || len(name) > 40 || len(description) > 400 -> ErrForbiddenParam
func (m *CreateSporkMethod) validateSend(block *nom.AccountBlock, params *common.ProtocolParams, repack bool) (*CreateSporkParam, error) {
	if block == nil {
		return nil, vmerr.ErrInvalidArguments
	}
	if err := abi_common.CheckSporkAuthoritySend(params, block.Address); err != nil {
		return nil, err
	}
	if !block.Amount.IsZero() {
		return nil, vmerr.ErrInvalidTokenOrAmount
	}
	param := &CreateSporkParam{}
	if err := ABI().UnpackMethod(param, "CreateSpork", block.Data); err != nil {
		return nil, vmerr.ErrForbiddenParam
	}
	if repack {
		packed, err := ABI().PackMethod("CreateSpork", param.Name, param.Description)
		if err != nil {
			return nil, err
		}
		block.Data = packed
	}
	cfg := abi_common.ResolveParams(params).Config()
	if len(param.Name) < cfg.SporkNameMinLength ||
		len(param.Name) > cfg.SporkNameMaxLength ||
		len(param.Description) > cfg.SporkDescriptionMaxLength {
		return nil, vmerr.ErrForbiddenParam
	}
	return param, nil
}

func (m *CreateSporkMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	_, err := m.validateSend(block, m.params, true)
	return err
}

func (m *CreateSporkMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	params := m.params
	if ctx.Params() != nil {
		params = ctx.Params()
	}
	param, err := m.validateSend(sendBlock, params, false)
	if err != nil {
		return nil, err
	}
	if err := abi_common.CheckSporkAuthorityReceive(params, ctx.FrontierMomentum(), sendBlock.Address); err != nil {
		return nil, err
	}
	info := &SporkInfo{
		Id:                sendBlock.Hash,
		Name:              param.Name,
		Description:       param.Description,
		Activated:         false,
		EnforcementHeight: 0,
	}
	if err := SaveSporkInfo(ctx, info); err != nil {
		return nil, err
	}
	return nil, nil
}

// ActivateSporkMethod implements Spork.ActivateSpork(hash) (0x25c54e96).
type ActivateSporkMethod struct {
	params *common.ProtocolParams
}

func (*ActivateSporkMethod) Name() string      { return "ActivateSpork" }
func (*ActivateSporkMethod) Selector() [4]byte { return SelectorActivateSpork }
func (*ActivateSporkMethod) ABI() *abi.Method {
	m := ABI().Methods["ActivateSpork"]
	return &m
}

// validateSend enforces the exact ActivateSpork send check order (spec/06 §7):
//  1. sender in {*SporkAddress, CommunitySporkAddress} -> ErrPermissionDenied
//  2. ABI unpack -> ErrUnpackError (BEFORE amount check!)
//  3. Amount != 0 -> ErrInvalidTokenOrAmount
//  4. canonical repack
func (m *ActivateSporkMethod) validateSend(block *nom.AccountBlock, params *common.ProtocolParams, repack bool) (types.Hash, error) {
	if block == nil {
		return types.ZeroHash, vmerr.ErrInvalidArguments
	}
	if err := abi_common.CheckSporkAuthoritySend(params, block.Address); err != nil {
		return types.ZeroHash, err
	}
	var id types.Hash
	if err := ABI().UnpackMethod(&id, "ActivateSpork", block.Data); err != nil {
		return types.ZeroHash, vmerr.ErrUnpackError
	}
	if !block.Amount.IsZero() {
		return types.ZeroHash, vmerr.ErrInvalidTokenOrAmount
	}
	if repack {
		packed, err := ABI().PackMethod("ActivateSpork", id)
		if err != nil {
			return types.ZeroHash, err
		}
		block.Data = packed
	}
	return id, nil
}

func (m *ActivateSporkMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	_, err := m.validateSend(block, m.params, true)
	return err
}

func (m *ActivateSporkMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	params := m.params
	if ctx.Params() != nil {
		params = ctx.Params()
	}
	id, err := m.validateSend(sendBlock, params, false)
	if err != nil {
		return nil, err
	}
	frontier := ctx.FrontierMomentum()
	if err := abi_common.CheckSporkAuthorityReceive(params, frontier, sendBlock.Address); err != nil {
		return nil, err
	}
	if frontier == nil {
		return nil, vmerr.ErrInvalidArguments
	}
	info, err := GetSporkInfo(ctx, id)
	if err != nil {
		return nil, err
	}
	if info.Activated {
		return nil, vmerr.ErrAlreadyActivated
	}
	resolved := abi_common.ResolveParams(params)
	cfg := resolved.Config()
	delay := cfg.SporkEnforcementDelay
	baseHeight := frontier.Height

	rawID := [32]byte(id)
	if resolved.RequiresHardForkDelay(rawID) {
		if !resolved.IsSporkImplemented(rawID) {
			return nil, vmerr.ErrSporkReadinessNotMet
		}
		delay = cfg.HardForkEnforcementDelay
		if incH := abi_common.EffectiveInclusionHeight(ctx); incH > 0 && incH-1 > baseHeight {
			baseHeight = incH - 1
		}
		incMask, err := abi_common.InclusionSporkMaskErr(ctx, resolved)
		if err != nil {
			return nil, vmerr.InternalError(err)
		}
		if err := checkHardForkPrerequisites(rawID, cfg, incMask); err != nil {
			return nil, err
		}
		if reqVer, hasGate := resolved.RequiredProtocolVersionForSpork(rawID); hasGate {
			if reqVer > resolved.EffectiveMaxProtocolVersion() {
				return nil, vmerr.ErrSporkReadinessNotMet
			}
			if err := checkHardForkVersionReadiness(ctx, resolved, reqVer); err != nil {
				return nil, err
			}
		}
		if rawID == cfg.LegacyCryptoSunsetSporkID {
			if err := checkSunsetGovernancePQReadiness(ctx, resolved, incMask); err != nil {
				return nil, err
			}
		}
	}

	info.Activated = true
	info.EnforcementHeight = baseHeight + delay
	if err := SaveSporkInfo(ctx, info); err != nil {
		return nil, err
	}
	return nil, nil
}

func checkHardForkPrerequisites(rawID [32]byte, cfg common.ProtocolParamsConfig, incMask uint64) error {
	switch rawID {
	case cfg.PQAccountsSporkID:
		if (incMask & common.SporkBitStateRoot) == 0 {
			return vmerr.ErrSporkReadinessNotMet
		}
	case cfg.MomentumMahiPQSporkID, cfg.ProofFirstZenoSporkID:
		if (incMask & common.SporkBitPQAccounts) == 0 {
			return vmerr.ErrSporkReadinessNotMet
		}
	case cfg.BitcoinAndEdgeSporkID:
		if (incMask & common.SporkBitProofFirstZeno) == 0 {
			return vmerr.ErrSporkReadinessNotMet
		}
	case cfg.LegacyCryptoSunsetSporkID:
		if (incMask&common.SporkBitStateRoot) == 0 || (incMask&common.SporkBitPQAccounts) == 0 {
			return vmerr.ErrSporkReadinessNotMet
		}
	}
	return nil
}

func satisfiesStakeBpsThreshold(readyWeight, totalWeight *big.Int, reqBps uint64) bool {
	if totalWeight == nil || totalWeight.Sign() <= 0 || readyWeight == nil || readyWeight.Sign() <= 0 {
		return false
	}
	// Exact integer comparison: readyWeight * 10,000 >= totalWeight * reqBps (0 floats!).
	lhs := new(big.Int).Mul(readyWeight, new(big.Int).SetUint64(common.ReadinessStakeBpsDenominator))
	rhs := new(big.Int).Mul(totalWeight, new(big.Int).SetUint64(reqBps))
	return lhs.Cmp(rhs) >= 0
}

func resolveCurrentInclusionEpoch(ctx abi_common.VmContext, incMS *chain.MomentumStore) (uint64, error) {
	ticker, err := abi_common.EpochTickerFromContext(ctx)
	if err != nil {
		return 0, err
	}
	if incMS != nil {
		fm, fErr := incMS.FrontierHeader()
		if fErr != nil {
			return 0, vmerr.InternalError(fErr)
		}
		if fm != nil && fm.TimestampUnix > 0 {
			return ticker.ToTickUnix(int64(fm.TimestampUnix)), nil
		}
	}
	if fm := ctx.FrontierMomentum(); fm != nil && fm.TimestampUnix > 0 {
		return ticker.ToTickUnix(int64(fm.TimestampUnix)), nil
	}
	return 0, nil
}

func computeLivePillarWeights(
	ctx abi_common.VmContext,
	incMS *chain.MomentumStore,
	active []*pillar.PillarInfo,
) (map[string]common.Uint256, *big.Int, error) {
	weights := make(map[string]common.Uint256, len(active))
	provider := ctx.EpochStatsProvider()
	if provider != nil {
		wMap, err := provider.GetPillarWeights(incMS)
		if err != nil {
			return nil, nil, vmerr.InternalError(err)
		}
		for _, p := range active {
			if w, ok := wMap[p.Name]; ok {
				weights[p.Name] = w
			}
		}
	} else if incMS != nil {
		for _, p := range active {
			backers, err := incMS.ComputePillarBackers(p.Name)
			if err != nil {
				return nil, nil, vmerr.InternalError(err)
			}
			sum := common.ZeroUint256()
			for _, bw := range backers {
				sum, _ = sum.Add(bw)
			}
			weights[p.Name] = sum
		}
	}

	total := new(big.Int)
	for _, p := range active {
		if w := weights[p.Name]; !w.IsZero() {
			total.Add(total, w.ToBigInt())
		}
	}
	if total.Sign() == 0 {
		// Zero external delegation across all active Pillars (e.g. Genesis / fresh local
		// testnet): fall back to each active Pillar's locked ZNN collateral (Amount).
		for _, p := range active {
			weights[p.Name] = p.Amount
			if !p.Amount.IsZero() {
				total.Add(total, p.Amount.ToBigInt())
			}
		}
	}
	return weights, total, nil
}

func computeEpochPillarWeights(
	ctx abi_common.VmContext,
	incMS *chain.MomentumStore,
	active []*pillar.PillarInfo,
	epoch uint64,
	liveFallback map[string]common.Uint256,
) (map[string]common.Uint256, *big.Int, error) {
	weights := make(map[string]common.Uint256, len(active))
	provider := ctx.EpochStatsProvider()
	if provider != nil {
		st, err := provider.EpochStats(incMS, epoch)
		if err != nil {
			return nil, nil, vmerr.InternalError(err)
		}
		if st == nil {
			return nil, nil, vmerr.ErrSporkReadinessNotMet
		}
		for _, p := range active {
			if pst, ok := st.Pillars[p.Name]; ok && pst != nil {
				weights[p.Name] = pst.Weight
			}
		}
	} else {
		for _, p := range active {
			weights[p.Name] = liveFallback[p.Name]
		}
	}

	total := new(big.Int)
	for _, p := range active {
		if w := weights[p.Name]; !w.IsZero() {
			total.Add(total, w.ToBigInt())
		}
	}
	if total.Sign() == 0 {
		for _, p := range active {
			weights[p.Name] = p.Amount
			if !p.Amount.IsZero() {
				total.Add(total, p.Amount.ToBigInt())
			}
		}
	}
	return weights, total, nil
}

// checkHardForkVersionReadiness enforces D-2: >= HardForkReadinessStakeBps (8,500 = 85%)
// of active Pillar stake weight MUST have continuously advertised MaxVersion >= reqVer
// across the entire preceding HardForkReadinessEpochs (2) FULL completed epochs AND at
// the live inclusion frontier.
func checkHardForkVersionReadiness(
	ctx abi_common.VmContext,
	params *common.ProtocolParams,
	reqVer uint16,
) error {
	incMS := abi_common.EffectiveInclusionMomentumStore(ctx)
	if incMS == nil {
		return vmerr.ErrSporkReadinessNotMet
	}
	active, err := pillar.ListActivePillarsFromStore(incMS)
	if err != nil {
		return vmerr.InternalError(err)
	}
	if len(active) == 0 {
		return vmerr.ErrSporkReadinessNotMet
	}

	reqEpochs := params.HardForkReadinessEpochs()
	reqBps := params.HardForkReadinessStakeBps()
	curEpoch, err := resolveCurrentInclusionEpoch(ctx, incMS)
	if err != nil {
		return err
	}
	if reqEpochs > 0 && curEpoch <= reqEpochs {
		return vmerr.ErrSporkReadinessNotMet
	}

	readySet := make(map[string]bool, len(active))
	for _, p := range active {
		pv, ok, err := pillar.GetPillarProtocolVersionFromStore(incMS, p.Name)
		if err != nil {
			return vmerr.InternalError(err)
		}
		if ok && pv.IsReadyForVersion(reqVer, curEpoch, reqEpochs) {
			readySet[p.Name] = true
		}
	}

	liveWeights, liveTotal, err := computeLivePillarWeights(ctx, incMS, active)
	if err != nil {
		return err
	}
	if liveTotal.Sign() <= 0 {
		return vmerr.ErrSporkReadinessNotMet
	}
	liveReady := new(big.Int)
	for _, p := range active {
		if readySet[p.Name] {
			if w := liveWeights[p.Name]; !w.IsZero() {
				liveReady.Add(liveReady, w.ToBigInt())
			}
		}
	}
	if !satisfiesStakeBpsThreshold(liveReady, liveTotal, reqBps) {
		return vmerr.ErrSporkReadinessNotMet
	}

	for e := curEpoch - reqEpochs; e < curEpoch; e++ {
		epWeights, epTotal, err := computeEpochPillarWeights(ctx, incMS, active, e, liveWeights)
		if err != nil {
			return err
		}
		if epTotal.Sign() <= 0 {
			return vmerr.ErrSporkReadinessNotMet
		}
		epReady := new(big.Int)
		for _, p := range active {
			if readySet[p.Name] {
				if w := epWeights[p.Name]; !w.IsZero() {
					epReady.Add(epReady, w.ToBigInt())
				}
			}
		}
		if !satisfiesStakeBpsThreshold(epReady, epTotal, reqBps) {
			return vmerr.ErrSporkReadinessNotMet
		}
	}

	return nil
}

func hasActivePurePQAuth(ms *chain.MomentumStore, incHeight uint64, addr types.Address) (bool, error) {
	if ms == nil || addr == types.ZeroAddress {
		return false, nil
	}
	rec, hasRec, err := ms.EffectiveAuthRecordAt(addr, incHeight)
	if err != nil {
		return false, vmerr.InternalError(err)
	}
	if hasRec && rec.HasActiveKey() {
		return crypto.IsPurePQAlg(rec.ActiveAlgId), nil
	}
	if addr[0] == types.PQUserAddrByte {
		cachedWire, hasCached, err := ms.GetAccountStore(addr).GetCachedPublicKey()
		if err != nil {
			return false, vmerr.InternalError(err)
		}
		if hasCached && len(cachedWire) > 0 {
			return crypto.IsPurePQAlg(cachedWire[0]), nil
		}
	}
	return false, nil
}

func resolveBridgeAdminFromStore(ms *chain.MomentumStore, params *common.ProtocolParams) (types.Address, error) {
	k := bridge.BridgeInfoKey()
	raw, ok, err := ms.GetAccountStore(types.BridgeContract).GetStorage(k[:])
	if err != nil {
		return types.ZeroAddress, vmerr.InternalError(err)
	}
	if !ok || len(raw) == 0 {
		return bridge.DefaultBridgeInfo(params).Administrator, nil
	}
	bi := &bridge.BridgeInfo{}
	if err := bridge.ABI().UnpackVariable(bi, "bridgeInfo", raw); err != nil {
		return types.ZeroAddress, vmerr.InternalError(err)
	}
	return bi.Administrator, nil
}

// checkSunsetGovernancePQReadiness enforces ed25519-pokos-seed-rescue §4 #1:
// ActivateSpork(#14) reverts with ErrSporkReadinessNotMet unless SporkAddress,
// BridgeAdministrator (when BridgeAndLiquiditySpork is active and Administrator != 0),
// and >= HardForkReadinessStakeBps (85%) of active Pillar stake (both BlockProducingAddress
// and StakeAddress) already hold active pure-PQ ({0x01, 0x02, 0x03}) authorization at H_inc.
func checkSunsetGovernancePQReadiness(
	ctx abi_common.VmContext,
	params *common.ProtocolParams,
	incMask uint64,
) error {
	incMS := abi_common.EffectiveInclusionMomentumStore(ctx)
	if incMS == nil {
		return vmerr.ErrSporkReadinessNotMet
	}
	incH := abi_common.EffectiveInclusionHeight(ctx)

	sporkAddr := abi_common.ResolveSporkAddress(params)
	if ok, err := hasActivePurePQAuth(incMS, incH, sporkAddr); err != nil {
		return err
	} else if !ok {
		return vmerr.ErrSporkReadinessNotMet
	}

	if (incMask & common.SporkBitBridgeAndLiquidity) != 0 {
		bridgeAdmin, err := resolveBridgeAdminFromStore(incMS, params)
		if err != nil {
			return err
		}
		if bridgeAdmin != types.ZeroAddress {
			if ok, err := hasActivePurePQAuth(incMS, incH, bridgeAdmin); err != nil {
				return err
			} else if !ok {
				return vmerr.ErrSporkReadinessNotMet
			}
		}
	}

	active, err := pillar.ListActivePillarsFromStore(incMS)
	if err != nil {
		return vmerr.InternalError(err)
	}
	if len(active) == 0 {
		return vmerr.ErrSporkReadinessNotMet
	}
	liveWeights, liveTotal, err := computeLivePillarWeights(ctx, incMS, active)
	if err != nil {
		return err
	}
	if liveTotal.Sign() <= 0 {
		return vmerr.ErrSporkReadinessNotMet
	}
	pqReady := new(big.Int)
	for _, p := range active {
		prodOK, err := hasActivePurePQAuth(incMS, incH, p.BlockProducingAddress)
		if err != nil {
			return err
		}
		if !prodOK {
			continue
		}
		stakeOK, err := hasActivePurePQAuth(incMS, incH, p.StakeAddress)
		if err != nil {
			return err
		}
		if !stakeOK {
			continue
		}
		if w := liveWeights[p.Name]; !w.IsZero() {
			pqReady.Add(pqReady, w.ToBigInt())
		}
	}
	if !satisfiesStakeBpsThreshold(pqReady, liveTotal, params.HardForkReadinessStakeBps()) {
		return vmerr.ErrSporkReadinessNotMet
	}
	return nil
}
