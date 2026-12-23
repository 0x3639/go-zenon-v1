// Package accelerator implements the AcceleratorContract embedded contract
// (z1qxemdeddedxaccelerat0rxxxxxxxxxxp4tk22) per spec/07 §1.
package accelerator

import (
	"errors"
	"fmt"
	"math/bits"
	"regexp"
	"slices"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/codec/abi"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

// AcceleratorContract storage key prefixes inside [0x04] (spec/07 §1.1).
const (
	PrefixProject byte = 0x0c // [0x0c] || projectId[32] (33B)
	PrefixPhase   byte = 0x0d // [0x0d] || phaseId[32] (33B)
)

// Project and phase lifecycle status values (spec/07 §1.1).
const (
	StatusVoting    uint8 = 0
	StatusActive    uint8 = 1
	StatusPaid      uint8 = 2
	StatusClosed    uint8 = 3
	StatusCompleted uint8 = 4
)

// Pillar vote enum values (spec/07 §1.1). Values >= 3 -> vmerr.ErrForbiddenParam.
const (
	VoteYes     uint8 = 0
	VoteNo      uint8 = 1
	VoteAbstain uint8 = 2
	VoteMax     uint8 = 3
)

const (
	maxProjectNameLen        = 30
	maxProjectDescriptionLen = 240
)

// Canonical 4-byte FIPS-202 SHA3-256 method selectors for AcceleratorContract (spec/07 §1.1).
var (
	SelectorDonate            = abi_common.SelectorDonate       // 0xcb7f8b2a
	SelectorUpdate            = abi_common.SelectorUpdate       // 0x20093ea6
	SelectorCreateProject     = [4]byte{0x77, 0xc0, 0x44, 0xb6} // CreateProject(string,string,string,uint256,uint256)
	SelectorAddPhase          = [4]byte{0xc7, 0xe1, 0x3d, 0xdc} // AddPhase(hash,string,string,string,uint256,uint256)
	SelectorUpdatePhase       = [4]byte{0xc1, 0xd7, 0xd3, 0x23} // UpdatePhase(hash,string,string,string,uint256,uint256)
	SelectorVoteByName        = [4]byte{0x5c, 0x6c, 0x10, 0x64} // VoteByName(hash,string,uint8)
	SelectorVoteByProdAddress = [4]byte{0x90, 0xed, 0x00, 0x1c} // VoteByProdAddress(hash,uint8)
)

// Exact Accelerator URL validation regex from spec/07 §1.2.
var projectURLRegex = regexp.MustCompile(`^([Hh][Tt][Tt][Pp][Ss]?://)?[a-zA-Z0-9]{2,60}\.[a-zA-Z]{1,6}([-a-zA-Z0-9()@:%_+.~#?&/=]{0,100})$`)

const acceleratorABISchemaJSON = `[
	{"type":"function","name":"Donate","inputs":[]},
	{"type":"function","name":"Update","inputs":[]},
	{"type":"function","name":"CreateProject","inputs":[
		{"name":"name","type":"string"},
		{"name":"description","type":"string"},
		{"name":"url","type":"string"},
		{"name":"znnFundsNeeded","type":"uint256"},
		{"name":"qsrFundsNeeded","type":"uint256"}
	]},
	{"type":"function","name":"AddPhase","inputs":[
		{"name":"id","type":"hash"},
		{"name":"name","type":"string"},
		{"name":"description","type":"string"},
		{"name":"url","type":"string"},
		{"name":"znnFundsNeeded","type":"uint256"},
		{"name":"qsrFundsNeeded","type":"uint256"}
	]},
	{"type":"function","name":"UpdatePhase","inputs":[
		{"name":"id","type":"hash"},
		{"name":"name","type":"string"},
		{"name":"description","type":"string"},
		{"name":"url","type":"string"},
		{"name":"znnFundsNeeded","type":"uint256"},
		{"name":"qsrFundsNeeded","type":"uint256"}
	]},
	{"type":"function","name":"VoteByName","inputs":[
		{"name":"id","type":"hash"},
		{"name":"pillarName","type":"string"},
		{"name":"vote","type":"uint8"}
	]},
	{"type":"function","name":"VoteByProdAddress","inputs":[
		{"name":"id","type":"hash"},
		{"name":"vote","type":"uint8"}
	]},
	{"type":"variable","name":"project","inputs":[
		{"name":"id","type":"hash"},
		{"name":"owner","type":"address"},
		{"name":"name","type":"string"},
		{"name":"description","type":"string"},
		{"name":"url","type":"string"},
		{"name":"znnFundsNeeded","type":"uint256"},
		{"name":"qsrFundsNeeded","type":"uint256"},
		{"name":"creationTimestamp","type":"int64"},
		{"name":"lastUpdateTimestamp","type":"int64"},
		{"name":"status","type":"uint8"},
		{"name":"phaseIds","type":"hash[]"}
	]},
	{"type":"variable","name":"phase","inputs":[
		{"name":"id","type":"hash"},
		{"name":"projectId","type":"hash"},
		{"name":"name","type":"string"},
		{"name":"description","type":"string"},
		{"name":"url","type":"string"},
		{"name":"znnFundsNeeded","type":"uint256"},
		{"name":"qsrFundsNeeded","type":"uint256"},
		{"name":"creationTimestamp","type":"int64"},
		{"name":"acceptedTimestamp","type":"int64"},
		{"name":"status","type":"uint8"}
	]}
]`

var acceleratorABIOnce = sync.OnceValue(func() abi.ABI {
	parsed, err := abi.ParseJSON([]byte(acceleratorABISchemaJSON))
	if err != nil {
		panic(fmt.Sprintf("accelerator: invalid static ABI schema: %v", err))
	}
	return parsed
})

// ABI returns the immutable parsed ABI for AcceleratorContract.
func ABI() abi.ABI {
	return acceleratorABIOnce()
}

// -----------------------------------------------------------------------------
// Storage Keys, Records & CRUD Helpers (spec/07 §1.1)
// -----------------------------------------------------------------------------

// ProjectKey builds [0x0c] || projectId[32] (33 bytes).
func ProjectKey(id types.Hash) [1 + types.HashSize]byte {
	var k [1 + types.HashSize]byte
	k[0] = PrefixProject
	copy(k[1:], id[:])
	return k
}

// PhaseKey builds [0x0d] || phaseId[32] (33 bytes).
func PhaseKey(id types.Hash) [1 + types.HashSize]byte {
	var k [1 + types.HashSize]byte
	k[0] = PrefixPhase
	copy(k[1:], id[:])
	return k
}

// Project represents [0x0c] || projectId -> project(...).
type Project struct {
	Id                  types.Hash
	Owner               types.Address
	Name                string
	Description         string
	Url                 string
	ZnnFundsNeeded      common.Uint256
	QsrFundsNeeded      common.Uint256
	CreationTimestamp   int64
	LastUpdateTimestamp int64
	Status              uint8
	PhaseIds            []types.Hash
}

// Phase represents [0x0d] || phaseId -> phase(...).
type Phase struct {
	Id                types.Hash
	ProjectId         types.Hash
	Name              string
	Description       string
	Url               string
	ZnnFundsNeeded    common.Uint256
	QsrFundsNeeded    common.Uint256
	CreationTimestamp int64
	AcceptedTimestamp int64
	Status            uint8
}

// CreateProjectParam holds decoded arguments for Accelerator.CreateProject.
type CreateProjectParam struct {
	Name           string
	Description    string
	Url            string
	ZnnFundsNeeded common.Uint256
	QsrFundsNeeded common.Uint256
}

// PhaseParam holds decoded arguments for Accelerator.AddPhase and UpdatePhase.
type PhaseParam struct {
	Id             types.Hash
	Name           string
	Description    string
	Url            string
	ZnnFundsNeeded common.Uint256
	QsrFundsNeeded common.Uint256
}

// VoteByNameParam holds decoded arguments for Accelerator.VoteByName.
type VoteByNameParam struct {
	Id         types.Hash
	PillarName string
	Vote       uint8
}

// VoteByProdAddressParam holds decoded arguments for Accelerator.VoteByProdAddress.
type VoteByProdAddressParam struct {
	Id   types.Hash
	Vote uint8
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

// GetProject loads [0x0c] || id, returning vmerr.ErrDataNonExistent if absent.
func GetProject(ctx abi_common.VmContext, id types.Hash) (*Project, error) {
	k := ProjectKey(id)
	raw, ok, err := getRaw(ctx, k[:])
	if err != nil {
		return nil, err
	}
	if !ok {
		return nil, vmerr.ErrDataNonExistent
	}
	p := &Project{}
	if err := ABI().UnpackVariable(p, "project", raw); err != nil {
		return nil, err
	}
	return p, nil
}

// SaveProject encodes and writes [0x0c] || p.Id.
func SaveProject(ctx abi_common.VmContext, p *Project) error {
	phaseIds := p.PhaseIds
	if phaseIds == nil {
		phaseIds = []types.Hash{}
	}
	packed, err := ABI().PackVariable(
		"project",
		p.Id,
		p.Owner,
		p.Name,
		p.Description,
		p.Url,
		p.ZnnFundsNeeded,
		p.QsrFundsNeeded,
		p.CreationTimestamp,
		p.LastUpdateTimestamp,
		p.Status,
		phaseIds,
	)
	if err != nil {
		return err
	}
	k := ProjectKey(p.Id)
	return ctx.SetStorage(k[:], packed)
}

// ListProjects returns all [0x0c] || projectId records in ascending KV key order.
func ListProjects(ctx abi_common.VmContext) ([]*Project, error) {
	it, err := ctx.NewStorageIter([]byte{PrefixProject})
	if err != nil {
		return nil, err
	}
	var out []*Project
	for ok := it.First(); ok; ok = it.Next() {
		if len(it.Key()) != 1+types.HashSize {
			continue
		}
		p := &Project{}
		if decErr := ABI().UnpackVariable(p, "project", it.Value()); decErr != nil {
			_ = it.Close()
			return nil, decErr
		}
		out = append(out, p)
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

// GetPhase loads [0x0d] || id, returning vmerr.ErrDataNonExistent if absent.
func GetPhase(ctx abi_common.VmContext, id types.Hash) (*Phase, error) {
	k := PhaseKey(id)
	raw, ok, err := getRaw(ctx, k[:])
	if err != nil {
		return nil, err
	}
	if !ok {
		return nil, vmerr.ErrDataNonExistent
	}
	ph := &Phase{}
	if err := ABI().UnpackVariable(ph, "phase", raw); err != nil {
		return nil, err
	}
	return ph, nil
}

// SavePhase encodes and writes [0x0d] || ph.Id.
func SavePhase(ctx abi_common.VmContext, ph *Phase) error {
	packed, err := ABI().PackVariable(
		"phase",
		ph.Id,
		ph.ProjectId,
		ph.Name,
		ph.Description,
		ph.Url,
		ph.ZnnFundsNeeded,
		ph.QsrFundsNeeded,
		ph.CreationTimestamp,
		ph.AcceptedTimestamp,
		ph.Status,
	)
	if err != nil {
		return err
	}
	k := PhaseKey(ph.Id)
	return ctx.SetStorage(k[:], packed)
}

// DeletePhase deletes [0x0d] || id.
func DeletePhase(ctx abi_common.VmContext, id types.Hash) error {
	k := PhaseKey(id)
	return ctx.DeleteStorage(k[:])
}

// -----------------------------------------------------------------------------
// Static Metadata, Running Gate, Quorum & Pillar Lookup Helpers (spec/07 §1.2)
// -----------------------------------------------------------------------------

// IsAcceleratorRunning reports whether genesisTs + AcceleratorDurationSec >= frontierTs
// (spec/07 §1.2).
func IsAcceleratorRunning(ctx abi_common.VmContext, params *common.ProtocolParams) (bool, error) {
	frontier := ctx.FrontierMomentum()
	if frontier == nil {
		return false, vmerr.ErrInvalidArguments
	}
	ticker, err := abi_common.EpochTickerFromContext(ctx)
	if err != nil {
		return false, err
	}
	dur := abi_common.ResolveParams(params).Config().AcceleratorDurationSec
	if dur < 0 {
		absDur := uint64(-(dur + 1)) + 1
		if absDur > ticker.GenesisTs {
			return false, nil
		}
		return ticker.GenesisTs-absDur >= frontier.TimestampUnix, nil
	}
	end, carry := bits.Add64(ticker.GenesisTs, uint64(dur), 0)
	return carry != 0 || end >= frontier.TimestampUnix, nil
}

// CheckMetaDataStatic runs the exact ordered 4-step Accelerator metadata check
// (spec/07 §1.2):
//  1. 1 <= len(name) <= 30 -> vmerr.ErrInvalidName
//  2. 1 <= len(description) <= 240 -> vmerr.ErrInvalidDescription
//  3. len(url) > 0 && projectURLRegex match -> vmerr.ErrForbiddenParam
//  4. znnFundsNeeded <= 500_000_000_000 && qsrFundsNeeded <= 5_000_000_000_000 -> vmerr.ErrAcceleratorInvalidFunds
func CheckMetaDataStatic(
	name, description, url string,
	znnFundsNeeded, qsrFundsNeeded common.Uint256,
	params *common.ProtocolParams,
) error {
	if len(name) == 0 || len(name) > maxProjectNameLen {
		return vmerr.ErrInvalidName
	}
	if len(description) == 0 || len(description) > maxProjectDescriptionLen {
		return vmerr.ErrInvalidDescription
	}
	if len(url) == 0 || !projectURLRegex.MatchString(url) {
		return vmerr.ErrForbiddenParam
	}
	cfg := abi_common.ResolveParams(params).Config()
	if znnFundsNeeded.Cmp(cfg.AcceleratorProjectMaxZnnFunds) > 0 ||
		qsrFundsNeeded.Cmp(cfg.AcceleratorProjectMaxQsrFunds) > 0 {
		return vmerr.ErrAcceleratorInvalidFunds
	}
	return nil
}

var errNilMomentumStore = errors.New("accelerator: nil momentum store")

// activePillarSet holds the deterministic count and O(1) name-membership index
// derived from pillar.ListActivePillarsFromStore. names is used strictly for
// membership checks and is never iterated.
type activePillarSet struct {
	count uint64
	names map[string]struct{}
}

func newActivePillarSet(active []*pillar.PillarInfo) activePillarSet {
	names := make(map[string]struct{}, len(active))
	for _, info := range active {
		names[info.Name] = struct{}{}
	}
	return activePillarSet{
		count: uint64(len(active)),
		names: names,
	}
}

// listActivePillars returns all active pillars (RevokeTime == 0) from
// PillarContract's [0x01] || SHA3_256(name) storage in canonical ascending KV
// key order, matching go-zenon definition.GetPillarsList.
func listActivePillars(ctx abi_common.VmContext) ([]*pillar.PillarInfo, error) {
	ms := ctx.GetMomentumStore()
	if ms == nil {
		return nil, vmerr.InternalError(errNilMomentumStore)
	}
	active, err := pillar.ListActivePillarsFromStore(ms.GetAccountStore(types.PillarContract))
	if err != nil {
		return nil, vmerr.InternalError(err)
	}
	return active, nil
}

// findActivePillarByName loads [0x01] || SHA3_256(name) from PillarContract storage
// and verifies it exists, is active, and has StakeAddress == sender.
func findActivePillarByName(ctx abi_common.VmContext, name string, sender types.Address) (*pillar.PillarInfo, error) {
	ms := ctx.GetMomentumStore()
	if ms == nil {
		return nil, vmerr.InternalError(errNilMomentumStore)
	}
	info, err := pillar.GetPillarInfoFromStore(ms.GetAccountStore(types.PillarContract), name)
	if err != nil {
		if errors.Is(err, vmerr.ErrDataNonExistent) {
			return nil, vmerr.ErrForbiddenParam
		}
		return nil, vmerr.InternalError(err)
	}
	if !info.IsActive() || info.StakeAddress != sender {
		return nil, vmerr.ErrForbiddenParam
	}
	return info, nil
}

// findActivePillarByProdAddr returns the first active pillar in canonical
// ascending [0x01] || SHA3_256(name) KV key order whose current
// BlockProducingAddress matches sender (matching go-zenon GetPillarsList scan).
func findActivePillarByProdAddr(ctx abi_common.VmContext, sender types.Address) (*pillar.PillarInfo, error) {
	active, err := listActivePillars(ctx)
	if err != nil {
		return nil, err
	}
	for _, info := range active {
		if info.BlockProducingAddress == sender {
			return info, nil
		}
	}
	return nil, vmerr.ErrForbiddenParam
}

// checkAcceleratorVotes evaluates quorum for votable id (spec/07 §1.2):
//   - Pre-DP: counts all stored votes under [0x85] || id.
//   - Post-DP: counts ONLY votes whose Name is in activePillars.
//   - Passes iff Yes > No && Total * 100 > N * quorumPct (33).
func checkAcceleratorVotes(
	ctx abi_common.VmContext,
	id types.Hash,
	activePillars activePillarSet,
	isDP bool,
	quorumPct uint64,
) (bool, error) {
	pref := abi_common.PillarVotePrefix(id)
	it, err := ctx.NewStorageIter(pref[:])
	if err != nil {
		return false, err
	}
	var yes, no, total uint64
	for ok := it.First(); ok; ok = it.Next() {
		if len(it.Key()) != 1+types.HashSize+20 {
			continue
		}
		var pv abi_common.PillarVote
		if decErr := abi_common.CommonABI().UnpackVariable(&pv, "pillarVote", it.Value()); decErr != nil {
			_ = it.Close()
			return false, decErr
		}
		if isDP {
			if _, ok := activePillars.names[pv.Name]; !ok {
				continue
			}
		}
		switch pv.Vote {
		case VoteYes:
			yes++
			total++
		case VoteNo:
			no++
			total++
		case VoteAbstain:
			total++
		}
	}
	iterErr := it.Error()
	closeErr := it.Close()
	if iterErr != nil {
		return false, iterErr
	}
	if closeErr != nil {
		return false, closeErr
	}

	n := activePillars.count
	return yes > no && total*100 > n*quorumPct, nil
}

// remainingProjectFunds computes (ZnnRemaining, QsrRemaining) by subtracting all
// StatusPaid phases of proj from proj's total requested funds.
func remainingProjectFunds(ctx abi_common.VmContext, proj *Project) (remZnn, remQsr common.Uint256, err error) {
	paidZnn := common.ZeroUint256()
	paidQsr := common.ZeroUint256()
	for _, pid := range proj.PhaseIds {
		ph, err := GetPhase(ctx, pid)
		if err != nil {
			return common.ZeroUint256(), common.ZeroUint256(), err
		}
		if ph.Status != StatusPaid {
			continue
		}
		var ov1, ov2 bool
		paidZnn, ov1 = paidZnn.Add(ph.ZnnFundsNeeded)
		paidQsr, ov2 = paidQsr.Add(ph.QsrFundsNeeded)
		if ov1 || ov2 {
			return common.ZeroUint256(), common.ZeroUint256(), vmerr.ErrAcceleratorInvalidFunds
		}
	}
	remZnn, u1 := proj.ZnnFundsNeeded.Sub(paidZnn)
	remQsr, u2 := proj.QsrFundsNeeded.Sub(paidQsr)
	if u1 || u2 {
		return common.ZeroUint256(), common.ZeroUint256(), vmerr.ErrAcceleratorInvalidFunds
	}
	return remZnn, remQsr, nil
}

// checkPhaseFunds verifies ph fits within proj's remaining unpaid funds and
// returns the remaining (remZnn, remQsr) BEFORE paying ph.
func checkPhaseFunds(ctx abi_common.VmContext, proj *Project, ph *Phase) (remZnn, remQsr common.Uint256, err error) {
	remZnn, remQsr, err = remainingProjectFunds(ctx, proj)
	if err != nil {
		return common.ZeroUint256(), common.ZeroUint256(), err
	}
	if ph.ZnnFundsNeeded.Cmp(remZnn) > 0 || ph.QsrFundsNeeded.Cmp(remQsr) > 0 {
		return common.ZeroUint256(), common.ZeroUint256(), vmerr.ErrAcceleratorInvalidFunds
	}
	return remZnn, remQsr, nil
}

func deletePillarVotes(ctx abi_common.VmContext, id types.Hash) error {
	pref := abi_common.PillarVotePrefix(id)
	it, err := ctx.NewStorageIter(pref[:])
	if err != nil {
		return err
	}
	var keys [][]byte
	for ok := it.First(); ok; ok = it.Next() {
		k := it.Key()
		if len(k) != 1+types.HashSize+20 {
			continue
		}
		cp := make([]byte, len(k))
		copy(cp, k)
		keys = append(keys, cp)
	}
	iterErr := it.Error()
	closeErr := it.Close()
	if iterErr != nil {
		return iterErr
	}
	if closeErr != nil {
		return closeErr
	}
	for _, k := range keys {
		if err := ctx.DeleteStorage(k); err != nil {
			return err
		}
	}
	return nil
}

// checkPostDPProjectExpiry enforces the post-DynamicPlasmaSpork voting cutoff on
// expired projects (spec/07 §1.2): if id is a Project with
// CreationTimestamp + 1_209_600 < frontierTs -> vmerr.ErrDataNonExistent.
func checkPostDPProjectExpiry(ctx abi_common.VmContext, id types.Hash, params *common.ProtocolParams) error {
	if !ctx.IsSporkActive(abi_common.DynamicPlasmaSporkID(ctx, params)) {
		return nil
	}
	frontier := ctx.FrontierMomentum()
	if frontier == nil {
		return vmerr.ErrInvalidArguments
	}
	proj, err := GetProject(ctx, id)
	if err != nil {
		if errors.Is(err, vmerr.ErrDataNonExistent) {
			return nil // id is a Phase, not a Project
		}
		return err
	}
	period := abi_common.ResolveParams(params).Config().AcceleratorProjectVotingPeriodSec
	if proj.CreationTimestamp+period < int64(frontier.TimestampUnix) {
		return vmerr.ErrDataNonExistent
	}
	return nil
}

// -----------------------------------------------------------------------------
// AcceleratorContract & All 7 Methods (spec/05 §1.2, spec/07 §1)
// -----------------------------------------------------------------------------

// Contract is an immutable spork-variant instance of AcceleratorContract.
type Contract struct {
	methods map[[4]byte]abi_common.EmbeddedMethod
}

// NewContract constructs an immutable AcceleratorContract instance for a spork
// variant (spec/05 §1.2):
//   - acceleratorActive == false (Origin): exposes ONLY Donate().
//   - acceleratorActive == true (AcceleratorSpork): exposes all 7 methods.
func NewContract(params *common.ProtocolParams, acceleratorActive bool) *Contract {
	p := abi_common.ResolveParams(params)
	list := []abi_common.EmbeddedMethod{
		&DonateMethod{},
	}
	if acceleratorActive {
		list = append(list,
			&UpdateMethod{params: p},
			&CreateProjectMethod{params: p},
			&AddPhaseMethod{params: p},
			&UpdatePhaseMethod{params: p},
			&VoteByNameMethod{params: p},
			&VoteByProdAddressMethod{params: p},
		)
	}
	methods := make(map[[4]byte]abi_common.EmbeddedMethod, len(list))
	for _, m := range list {
		methods[m.Selector()] = m
	}
	return &Contract{methods: methods}
}

func (*Contract) Address() types.Address {
	return types.AcceleratorContract
}

func (c *Contract) GetMethod(selector [4]byte) (abi_common.EmbeddedMethod, bool) {
	m, ok := c.methods[selector]
	return m, ok
}

// -----------------------------------------------------------------------------
// 1. Donate (0xcb7f8b2a)
// -----------------------------------------------------------------------------

type DonateMethod struct{}

func (*DonateMethod) Name() string      { return "Donate" }
func (*DonateMethod) Selector() [4]byte { return SelectorDonate }
func (*DonateMethod) ABI() *abi.Method {
	m := ABI().Methods["Donate"]
	return &m
}

func (*DonateMethod) validateSend(block *nom.AccountBlock, repack bool) error {
	if block == nil {
		return vmerr.ErrInvalidArguments
	}
	if err := ABI().UnpackEmptyMethod("Donate", block.Data); err != nil {
		return vmerr.ErrUnpackError
	}
	if block.Amount.IsZero() {
		return vmerr.ErrInvalidTokenOrAmount
	}
	if repack {
		block.Data = abi_common.PackDonate()
	}
	return nil
}

func (m *DonateMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	return m.validateSend(block, true)
}

func (m *DonateMethod) ReceiveBlock(_ abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	if err := m.validateSend(sendBlock, false); err != nil {
		return nil, err
	}
	return nil, nil
}

// -----------------------------------------------------------------------------
// 2. CreateProject (0x77c044b6)
// -----------------------------------------------------------------------------

type CreateProjectMethod struct {
	params *common.ProtocolParams
}

func (*CreateProjectMethod) Name() string      { return "CreateProject" }
func (*CreateProjectMethod) Selector() [4]byte { return SelectorCreateProject }
func (*CreateProjectMethod) ABI() *abi.Method {
	m := ABI().Methods["CreateProject"]
	return &m
}

func (m *CreateProjectMethod) validateSend(block *nom.AccountBlock, params *common.ProtocolParams, repack bool) (*CreateProjectParam, error) {
	if block == nil {
		return nil, vmerr.ErrInvalidArguments
	}
	param := &CreateProjectParam{}
	if err := ABI().UnpackMethod(param, "CreateProject", block.Data); err != nil {
		return nil, vmerr.ErrUnpackError
	}
	if err := CheckMetaDataStatic(param.Name, param.Description, param.Url, param.ZnnFundsNeeded, param.QsrFundsNeeded, params); err != nil {
		return nil, err
	}
	fee := abi_common.ResolveParams(params).Config().AcceleratorProjectCreationFeeZnn
	if block.TokenStandard != types.ZnnTokenStandard || block.Amount != fee {
		return nil, vmerr.ErrInvalidTokenOrAmount
	}
	if repack {
		packed, err := ABI().PackMethod(
			"CreateProject",
			param.Name,
			param.Description,
			param.Url,
			param.ZnnFundsNeeded,
			param.QsrFundsNeeded,
		)
		if err != nil {
			return nil, err
		}
		block.Data = packed
	}
	return param, nil
}

func (m *CreateProjectMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	_, err := m.validateSend(block, m.params, true)
	return err
}

func (m *CreateProjectMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	params := m.params
	if ctx.Params() != nil {
		params = ctx.Params()
	}
	param, err := m.validateSend(sendBlock, params, false)
	if err != nil {
		return nil, err
	}
	running, err := IsAcceleratorRunning(ctx, params)
	if err != nil {
		return nil, err
	}
	if !running {
		return nil, vmerr.ErrAcceleratorEnded
	}
	frontier := ctx.FrontierMomentum()
	now := int64(frontier.TimestampUnix)

	proj := &Project{
		Id:                  sendBlock.Hash,
		Owner:               sendBlock.Address,
		Name:                param.Name,
		Description:         param.Description,
		Url:                 param.Url,
		ZnnFundsNeeded:      param.ZnnFundsNeeded,
		QsrFundsNeeded:      param.QsrFundsNeeded,
		CreationTimestamp:   now,
		LastUpdateTimestamp: now,
		Status:              StatusVoting,
		PhaseIds:            []types.Hash{},
	}
	if err := SaveProject(ctx, proj); err != nil {
		return nil, err
	}
	if err := abi_common.SaveVotableHash(ctx, proj.Id); err != nil {
		return nil, err
	}
	return nil, nil
}

// -----------------------------------------------------------------------------
// 3. AddPhase (0xc7e13ddc)
// -----------------------------------------------------------------------------

type AddPhaseMethod struct {
	params *common.ProtocolParams
}

func (*AddPhaseMethod) Name() string      { return "AddPhase" }
func (*AddPhaseMethod) Selector() [4]byte { return SelectorAddPhase }
func (*AddPhaseMethod) ABI() *abi.Method {
	m := ABI().Methods["AddPhase"]
	return &m
}

// validateSend intentionally performs NO token/amount check (spec/07 §1.2).
func (m *AddPhaseMethod) validateSend(block *nom.AccountBlock, params *common.ProtocolParams, repack bool) (*PhaseParam, error) {
	if block == nil {
		return nil, vmerr.ErrInvalidArguments
	}
	param := &PhaseParam{}
	if err := ABI().UnpackMethod(param, "AddPhase", block.Data); err != nil {
		return nil, vmerr.ErrUnpackError
	}
	if err := CheckMetaDataStatic(param.Name, param.Description, param.Url, param.ZnnFundsNeeded, param.QsrFundsNeeded, params); err != nil {
		return nil, err
	}
	if repack {
		packed, err := ABI().PackMethod(
			"AddPhase",
			param.Id,
			param.Name,
			param.Description,
			param.Url,
			param.ZnnFundsNeeded,
			param.QsrFundsNeeded,
		)
		if err != nil {
			return nil, err
		}
		block.Data = packed
	}
	return param, nil
}

func (m *AddPhaseMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	_, err := m.validateSend(block, m.params, true)
	return err
}

func (m *AddPhaseMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	params := m.params
	if ctx.Params() != nil {
		params = ctx.Params()
	}
	param, err := m.validateSend(sendBlock, params, false)
	if err != nil {
		return nil, err
	}
	running, err := IsAcceleratorRunning(ctx, params)
	if err != nil {
		return nil, err
	}
	if !running {
		return nil, vmerr.ErrAcceleratorEnded
	}

	proj, err := GetProject(ctx, param.Id)
	if err != nil {
		return nil, err
	}
	if proj.Owner != sendBlock.Address || proj.Status != StatusActive {
		return nil, vmerr.ErrPermissionDenied
	}
	if len(proj.PhaseIds) > 0 {
		lastPhase, err := GetPhase(ctx, proj.PhaseIds[len(proj.PhaseIds)-1])
		if err != nil {
			return nil, err
		}
		if lastPhase.Status != StatusPaid {
			return nil, vmerr.ErrPermissionDenied
		}
	}

	now := int64(ctx.FrontierMomentum().TimestampUnix)
	ph := &Phase{
		Id:                sendBlock.Hash,
		ProjectId:         proj.Id,
		Name:              param.Name,
		Description:       param.Description,
		Url:               param.Url,
		ZnnFundsNeeded:    param.ZnnFundsNeeded,
		QsrFundsNeeded:    param.QsrFundsNeeded,
		CreationTimestamp: now,
		AcceptedTimestamp: 0,
		Status:            StatusVoting,
	}
	if _, _, err := checkPhaseFunds(ctx, proj, ph); err != nil {
		return nil, err
	}

	proj.PhaseIds = append(proj.PhaseIds, ph.Id)
	proj.LastUpdateTimestamp = now
	if err := SavePhase(ctx, ph); err != nil {
		return nil, err
	}
	if err := SaveProject(ctx, proj); err != nil {
		return nil, err
	}
	if err := abi_common.SaveVotableHash(ctx, ph.Id); err != nil {
		return nil, err
	}
	return nil, nil
}

// -----------------------------------------------------------------------------
// 4. UpdatePhase (0xc1d7d323)
// -----------------------------------------------------------------------------

type UpdatePhaseMethod struct {
	params *common.ProtocolParams
}

func (*UpdatePhaseMethod) Name() string      { return "UpdatePhase" }
func (*UpdatePhaseMethod) Selector() [4]byte { return SelectorUpdatePhase }
func (*UpdatePhaseMethod) ABI() *abi.Method {
	m := ABI().Methods["UpdatePhase"]
	return &m
}

// validateSend intentionally performs NO token/amount check (spec/07 §1.2).
func (m *UpdatePhaseMethod) validateSend(block *nom.AccountBlock, params *common.ProtocolParams, repack bool) (*PhaseParam, error) {
	if block == nil {
		return nil, vmerr.ErrInvalidArguments
	}
	param := &PhaseParam{}
	if err := ABI().UnpackMethod(param, "UpdatePhase", block.Data); err != nil {
		return nil, vmerr.ErrUnpackError
	}
	if err := CheckMetaDataStatic(param.Name, param.Description, param.Url, param.ZnnFundsNeeded, param.QsrFundsNeeded, params); err != nil {
		return nil, err
	}
	if repack {
		packed, err := ABI().PackMethod(
			"UpdatePhase",
			param.Id,
			param.Name,
			param.Description,
			param.Url,
			param.ZnnFundsNeeded,
			param.QsrFundsNeeded,
		)
		if err != nil {
			return nil, err
		}
		block.Data = packed
	}
	return param, nil
}

func (m *UpdatePhaseMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	_, err := m.validateSend(block, m.params, true)
	return err
}

func (m *UpdatePhaseMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	params := m.params
	if ctx.Params() != nil {
		params = ctx.Params()
	}
	param, err := m.validateSend(sendBlock, params, false)
	if err != nil {
		return nil, err
	}
	running, err := IsAcceleratorRunning(ctx, params)
	if err != nil {
		return nil, err
	}
	if !running {
		return nil, vmerr.ErrAcceleratorEnded
	}

	proj, err := GetProject(ctx, param.Id)
	if err != nil {
		return nil, err
	}
	if proj.Owner != sendBlock.Address {
		return nil, vmerr.ErrPermissionDenied
	}
	if len(proj.PhaseIds) == 0 {
		return nil, vmerr.ErrDataNonExistent
	}

	lastIdx := len(proj.PhaseIds) - 1
	oldPhase, err := GetPhase(ctx, proj.PhaseIds[lastIdx])
	if err != nil {
		return nil, err
	}
	if oldPhase.Status != StatusVoting {
		return nil, vmerr.ErrPermissionDenied
	}

	now := int64(ctx.FrontierMomentum().TimestampUnix)
	newPhase := &Phase{
		Id:                sendBlock.Hash,
		ProjectId:         proj.Id,
		Name:              param.Name,
		Description:       param.Description,
		Url:               param.Url,
		ZnnFundsNeeded:    param.ZnnFundsNeeded,
		QsrFundsNeeded:    param.QsrFundsNeeded,
		CreationTimestamp: now,
		AcceptedTimestamp: 0,
		Status:            StatusVoting,
	}
	if _, _, err := checkPhaseFunds(ctx, proj, newPhase); err != nil {
		return nil, err
	}

	// Delete oldPhase's [0x85] votes, [0x86] votableHash, and [0x0d] record.
	if err := deletePillarVotes(ctx, oldPhase.Id); err != nil {
		return nil, err
	}
	if err := abi_common.DeleteVotableHash(ctx, oldPhase.Id); err != nil {
		return nil, err
	}
	if err := DeletePhase(ctx, oldPhase.Id); err != nil {
		return nil, err
	}

	// Replace PhaseIds[last] leaving proj.LastUpdateTimestamp UNCHANGED (spec/07 §1.2)!
	proj.PhaseIds[lastIdx] = newPhase.Id
	if err := SavePhase(ctx, newPhase); err != nil {
		return nil, err
	}
	if err := SaveProject(ctx, proj); err != nil {
		return nil, err
	}
	if err := abi_common.SaveVotableHash(ctx, newPhase.Id); err != nil {
		return nil, err
	}
	return nil, nil
}

// -----------------------------------------------------------------------------
// 5. VoteByName (0x5c6c1064)
// -----------------------------------------------------------------------------

type VoteByNameMethod struct {
	params *common.ProtocolParams
}

func (*VoteByNameMethod) Name() string      { return "VoteByName" }
func (*VoteByNameMethod) Selector() [4]byte { return SelectorVoteByName }
func (*VoteByNameMethod) ABI() *abi.Method {
	m := ABI().Methods["VoteByName"]
	return &m
}

func (*VoteByNameMethod) validateSend(block *nom.AccountBlock, repack bool) (*VoteByNameParam, error) {
	if block == nil {
		return nil, vmerr.ErrInvalidArguments
	}
	param := &VoteByNameParam{}
	if err := ABI().UnpackMethod(param, "VoteByName", block.Data); err != nil {
		return nil, vmerr.ErrUnpackError
	}
	if param.Vote >= VoteMax {
		return nil, vmerr.ErrForbiddenParam
	}
	if !block.Amount.IsZero() {
		return nil, vmerr.ErrInvalidTokenOrAmount
	}
	if repack {
		packed, err := ABI().PackMethod("VoteByName", param.Id, param.PillarName, param.Vote)
		if err != nil {
			return nil, err
		}
		block.Data = packed
	}
	return param, nil
}

func (m *VoteByNameMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	_, err := m.validateSend(block, true)
	return err
}

func (m *VoteByNameMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	param, err := m.validateSend(sendBlock, false)
	if err != nil {
		return nil, err
	}
	params := m.params
	if ctx.Params() != nil {
		params = ctx.Params()
	}
	if _, err := abi_common.GetVotableHash(ctx, param.Id); err != nil {
		return nil, err
	}
	if err := checkPostDPProjectExpiry(ctx, param.Id, params); err != nil {
		return nil, err
	}
	pInfo, err := findActivePillarByName(ctx, param.PillarName, sendBlock.Address)
	if err != nil {
		return nil, err
	}
	if err := abi_common.SavePillarVote(ctx, &abi_common.PillarVote{
		Id:   param.Id,
		Name: pInfo.Name,
		Vote: param.Vote,
	}); err != nil {
		return nil, err
	}
	return nil, nil
}

// -----------------------------------------------------------------------------
// 6. VoteByProdAddress (0x90ed001c)
// -----------------------------------------------------------------------------

type VoteByProdAddressMethod struct {
	params *common.ProtocolParams
}

func (*VoteByProdAddressMethod) Name() string      { return "VoteByProdAddress" }
func (*VoteByProdAddressMethod) Selector() [4]byte { return SelectorVoteByProdAddress }
func (*VoteByProdAddressMethod) ABI() *abi.Method {
	m := ABI().Methods["VoteByProdAddress"]
	return &m
}

func (*VoteByProdAddressMethod) validateSend(block *nom.AccountBlock, repack bool) (*VoteByProdAddressParam, error) {
	if block == nil {
		return nil, vmerr.ErrInvalidArguments
	}
	param := &VoteByProdAddressParam{}
	if err := ABI().UnpackMethod(param, "VoteByProdAddress", block.Data); err != nil {
		return nil, vmerr.ErrUnpackError
	}
	if param.Vote >= VoteMax {
		return nil, vmerr.ErrForbiddenParam
	}
	if !block.Amount.IsZero() {
		return nil, vmerr.ErrInvalidTokenOrAmount
	}
	if repack {
		packed, err := ABI().PackMethod("VoteByProdAddress", param.Id, param.Vote)
		if err != nil {
			return nil, err
		}
		block.Data = packed
	}
	return param, nil
}

func (m *VoteByProdAddressMethod) ValidateSendBlock(block *nom.AccountBlock) error {
	_, err := m.validateSend(block, true)
	return err
}

func (m *VoteByProdAddressMethod) ReceiveBlock(ctx abi_common.VmContext, sendBlock *nom.AccountBlock) ([]*nom.AccountBlock, error) {
	param, err := m.validateSend(sendBlock, false)
	if err != nil {
		return nil, err
	}
	params := m.params
	if ctx.Params() != nil {
		params = ctx.Params()
	}
	if _, err := abi_common.GetVotableHash(ctx, param.Id); err != nil {
		return nil, err
	}
	if err := checkPostDPProjectExpiry(ctx, param.Id, params); err != nil {
		return nil, err
	}
	pInfo, err := findActivePillarByProdAddr(ctx, sendBlock.Address)
	if err != nil {
		return nil, err
	}
	if err := abi_common.SavePillarVote(ctx, &abi_common.PillarVote{
		Id:   param.Id,
		Name: pInfo.Name,
		Vote: param.Vote,
	}); err != nil {
		return nil, err
	}
	return nil, nil
}

// -----------------------------------------------------------------------------
// 7. Update (0x20093ea6)
// -----------------------------------------------------------------------------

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
	params := m.params
	if ctx.Params() != nil {
		params = ctx.Params()
	}
	running, err := IsAcceleratorRunning(ctx, params)
	if err != nil {
		return nil, err
	}
	if !running {
		return nil, vmerr.ErrAcceleratorEnded
	}
	if err := abi_common.CheckAndPerformUpdate(ctx, 0); err != nil {
		return nil, err
	}

	frontier := ctx.FrontierMomentum()
	frontierTs := int64(frontier.TimestampUnix)
	cfg := abi_common.ResolveParams(params).Config()
	isDP := ctx.IsSporkActive(types.Hash(cfg.DynamicPlasmaSporkID))

	projects, err := ListProjects(ctx)
	if err != nil {
		return nil, err
	}
	activeList, err := listActivePillars(ctx)
	if err != nil {
		return nil, err
	}
	activePillars := newActivePillarSet(activeList)

	type sortableProject struct {
		proj         *Project
		currentPhase *Phase
		sortTs       int64
	}
	items := make([]sortableProject, 0, len(projects))
	for _, proj := range projects {
		var curPhase *Phase
		sortTs := frontierTs
		if len(proj.PhaseIds) > 0 {
			ph, err := GetPhase(ctx, proj.PhaseIds[len(proj.PhaseIds)-1])
			if err != nil {
				return nil, err
			}
			curPhase = ph
			sortTs = ph.CreationTimestamp
		}
		items = append(items, sortableProject{
			proj:         proj,
			currentPhase: curPhase,
			sortTs:       sortTs,
		})
	}

	// Stable-sort projects by currentPhase.CreationTimestamp ascending (frontierTs if phaseless; spec/07 §1.2).
	slices.SortStableFunc(items, func(a, b sortableProject) int {
		if a.sortTs < b.sortTs {
			return -1
		}
		if a.sortTs > b.sortTs {
			return 1
		}
		return 0
	})

	znnBal, err := ctx.Balance(types.ZnnTokenStandard)
	if err != nil {
		return nil, err
	}
	qsrBal, err := ctx.Balance(types.QsrTokenStandard)
	if err != nil {
		return nil, err
	}

	var blocks []*nom.AccountBlock
	maxBlocks := cfg.AcceleratorMaxBlocksPerUpdate

	for _, item := range items {
		proj := item.proj
		switch proj.Status {
		case StatusVoting:
			if proj.CreationTimestamp+cfg.AcceleratorProjectVotingPeriodSec >= frontierTs {
				passed, err := checkAcceleratorVotes(ctx, proj.Id, activePillars, isDP, cfg.AcceleratorQuorumPct)
				if err != nil {
					return nil, err
				}
				if passed {
					proj.Status = StatusActive
					proj.LastUpdateTimestamp = frontierTs
					if err := SaveProject(ctx, proj); err != nil {
						return nil, err
					}
				}
			} else {
				// Project voting period expired (< frontierTs).
				if isDP {
					// Post-DP: run final quorum tally before deciding Active (1) vs Closed (3).
					passed, err := checkAcceleratorVotes(ctx, proj.Id, activePillars, isDP, cfg.AcceleratorQuorumPct)
					if err != nil {
						return nil, err
					}
					if passed {
						proj.Status = StatusActive
						proj.LastUpdateTimestamp = frontierTs
					} else {
						proj.Status = StatusClosed
					}
				} else {
					// Pre-DP: unconditionally close expired voting project.
					proj.Status = StatusClosed
				}
				if err := SaveProject(ctx, proj); err != nil {
					return nil, err
				}
			}

		case StatusActive:
			curPhase := item.currentPhase
			if curPhase == nil || curPhase.Status != StatusVoting {
				continue
			}
			passed, err := checkAcceleratorVotes(ctx, curPhase.Id, activePillars, isDP, cfg.AcceleratorQuorumPct)
			if err != nil {
				return nil, err
			}
			if !passed {
				continue
			}
			if len(blocks) >= maxBlocks {
				continue
			}
			remZnn, remQsr, err := checkPhaseFunds(ctx, proj, curPhase)
			if err != nil {
				if errors.Is(err, vmerr.ErrAcceleratorInvalidFunds) {
					continue
				}
				return nil, err
			}
			if znnBal.Cmp(curPhase.ZnnFundsNeeded) < 0 || qsrBal.Cmp(curPhase.QsrFundsNeeded) < 0 {
				continue
			}

			// Emit 2 ContractSends (ZNN then QSR, even if 0!) with Data = phase.Id[32] (spec/07 §1.2).
			znnBal, _ = znnBal.Sub(curPhase.ZnnFundsNeeded)
			qsrBal, _ = qsrBal.Sub(curPhase.QsrFundsNeeded)
			blocks = append(blocks,
				ctx.EmitContractSend(proj.Owner, types.ZnnTokenStandard, curPhase.ZnnFundsNeeded, curPhase.Id[:]),
				ctx.EmitContractSend(proj.Owner, types.QsrTokenStandard, curPhase.QsrFundsNeeded, curPhase.Id[:]),
			)

			curPhase.Status = StatusPaid
			curPhase.AcceptedTimestamp = frontierTs
			if err := SavePhase(ctx, curPhase); err != nil {
				return nil, err
			}

			proj.LastUpdateTimestamp = frontierTs
			afterZnn, _ := remZnn.Sub(curPhase.ZnnFundsNeeded)
			afterQsr, _ := remQsr.Sub(curPhase.QsrFundsNeeded)
			if afterZnn.IsZero() && afterQsr.IsZero() {
				proj.Status = StatusCompleted
			}
			if err := SaveProject(ctx, proj); err != nil {
				return nil, err
			}
		}
	}

	return blocks, nil
}
