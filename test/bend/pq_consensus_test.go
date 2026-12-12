//go:build bendrules

package bend_test

import (
	"bytes"
	"crypto/sha256"
	"crypto/sha3"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"fmt"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/election"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/storage/smt"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/auth_registry"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/plasma"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/spork"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

const (
	pqConsensusTraceRelPath      = "test/bend/pq_consensus/trace.bend"
	pqConsensusDefaultRandomSeed = int64(20261212)
	maxPQConsensusBatchLines     = 350
	pqConsensusGenesisTs         = uint64(1_700_000_000)
)

// -----------------------------------------------------------------------------
// Pre-generated deterministic PQ key fixtures (0x00, 0x01, 0x02, 0x03, 0x81)
// -----------------------------------------------------------------------------

type pqBendFixtures struct {
	ed1        *crypto.PQKeyPair
	pqByAlgKey map[[2]uint64]*crypto.PQKeyPair
	keyIDByRaw map[string]uint64

	// Dedicated user accounts for sunset H_inc verification across 5 suites
	edUserAddr  types.Address
	edUserKP    *crypto.PQKeyPair
	pqUserAddrs map[uint8]types.Address
	pqUserKPs   map[uint8]*crypto.PQKeyPair

	pqAdminAddr types.Address
	pqAdminKP   *crypto.PQKeyPair
}

var (
	pqBendFixturesOnce sync.Once
	pqBendFixturesVal  *pqBendFixtures
	pqBendFixturesErr  error
)

func loadPQBendFixtures() (*pqBendFixtures, error) {
	pqBendFixturesOnce.Do(func() {
		pqBendFixturesVal, pqBendFixturesErr = buildPQBendFixtures()
	})
	return pqBendFixturesVal, pqBendFixturesErr
}

func buildPQBendFixtures() (*pqBendFixtures, error) {
	var edSeed [32]byte
	edSeed[0] = 0x11
	ed1, err := crypto.NewEd25519PQKeyPair(edSeed[:])
	if err != nil {
		return nil, err
	}

	var edUserSeed [32]byte
	edUserSeed[0] = 0x21
	edUserKP, err := crypto.NewEd25519PQKeyPair(edUserSeed[:])
	if err != nil {
		return nil, err
	}
	edUserAddr := types.PubKeyToAddress(edUserKP.PublicKeyWire()[1:])

	var adminSeed [32]byte
	adminSeed[0] = 0x31
	pqAdminKP, err := crypto.NewMLDSA44PQKeyPair(adminSeed[:])
	if err != nil {
		return nil, err
	}
	pqAdminAddr, err := types.DerivePQAddressFromWire(pqAdminKP.PublicKeyWire())
	if err != nil {
		return nil, err
	}

	fx := &pqBendFixtures{
		ed1:         ed1,
		pqByAlgKey:  make(map[[2]uint64]*crypto.PQKeyPair),
		keyIDByRaw:  make(map[string]uint64),
		edUserAddr:  edUserAddr,
		edUserKP:    edUserKP,
		pqUserAddrs: make(map[uint8]types.Address),
		pqUserKPs:   make(map[uint8]*crypto.PQKeyPair),
		pqAdminAddr: pqAdminAddr,
		pqAdminKP:   pqAdminKP,
	}

	fx.keyIDByRaw[string(ed1.PublicKeyWire())] = 1

	mkPQ := func(alg uint8, seedByte byte) (*crypto.PQKeyPair, error) {
		var s1, s2 [32]byte
		var s48 [48]byte
		for i := range s1 {
			s1[i] = seedByte + byte(i*3+1)
			s2[i] = seedByte ^ byte(0xa5+i*5)
		}
		for i := range s48 {
			s48[i] = seedByte + byte(i*7+3)
		}
		switch alg {
		case crypto.AlgMLDSA44:
			return crypto.NewMLDSA44PQKeyPair(s1[:])
		case crypto.AlgFNDSA512:
			return crypto.NewFNDSA512PQKeyPair(s1)
		case crypto.AlgSLHDSA128s:
			return crypto.NewSLHDSA128sPQKeyPair(s48[:])
		case crypto.AlgHybridEdMLDSA44:
			return crypto.NewHybridEdMLDSA44KeyPair(s1[:], s2[:])
		default:
			return nil, fmt.Errorf("unsupported PQ alg %d", alg)
		}
	}

	for idx, alg := range []uint8{crypto.AlgMLDSA44, crypto.AlgFNDSA512, crypto.AlgSLHDSA128s, crypto.AlgHybridEdMLDSA44} {
		ukp, kErr := mkPQ(alg, byte(0x40+idx*7))
		if kErr != nil {
			return nil, kErr
		}
		uaddr, aErr := types.DerivePQAddressFromWire(ukp.PublicKeyWire())
		if aErr != nil {
			return nil, aErr
		}
		fx.pqUserKPs[alg] = ukp
		fx.pqUserAddrs[alg] = uaddr
	}

	for _, alg := range []uint8{crypto.AlgMLDSA44, crypto.AlgFNDSA512, crypto.AlgHybridEdMLDSA44} {
		for kid := uint64(2); kid <= 6; kid++ {
			kp, kErr := mkPQ(alg, byte(0x70+int(alg)+int(kid)*11))
			if kErr != nil {
				return nil, kErr
			}
			fx.pqByAlgKey[[2]uint64{uint64(alg), kid}] = kp
			fx.keyIDByRaw[string(kp.PublicKeyWire())] = kid
		}
	}
	for kid := uint64(2); kid <= 3; kid++ {
		kp, kErr := mkPQ(crypto.AlgSLHDSA128s, byte(0xc0+int(kid)*13))
		if kErr != nil {
			return nil, kErr
		}
		fx.pqByAlgKey[[2]uint64{uint64(crypto.AlgSLHDSA128s), kid}] = kp
		fx.keyIDByRaw[string(kp.PublicKeyWire())] = kid
	}
	return fx, nil
}

// -----------------------------------------------------------------------------
// Minimal VmContext adapters for PillarContract, SporkContract & AuthRegistry
// -----------------------------------------------------------------------------

type pqContractVmCtx struct {
	contractAddr types.Address
	overlay      *storage.FlatOverlay
	as           *chain.AccountStore
	ms           *chain.MomentumStore
	frontier     *nom.Momentum
	params       *common.ProtocolParams
	sporks       map[types.Hash]bool
	sporkMask    uint64
	incH         uint64
	provider     engine.EpochStatsProvider
}

func newPQContractVmCtx(contractAddr types.Address, height, tsUnix uint64, params *common.ProtocolParams) *pqContractVmCtx {
	ov := storage.NewFlatOverlay(nil, nil, nil)
	return &pqContractVmCtx{
		contractAddr: contractAddr,
		overlay:      ov,
		as:           chain.NewAccountStoreOverlay(contractAddr, ov),
		frontier:     &nom.Momentum{ChainIdentifier: 1, Height: height, TimestampUnix: tsUnix},
		params:       params,
		sporks:       make(map[types.Hash]bool),
	}
}

func (c *pqContractVmCtx) GetAccountStore() *chain.AccountStore          { return c.as }
func (c *pqContractVmCtx) GetMomentumStore() *chain.MomentumStore        { return c.ms }
func (c *pqContractVmCtx) FrontierMomentum() *nom.Momentum               { return c.frontier }
func (c *pqContractVmCtx) GetBlock() *nom.AccountBlock                   { return nil }
func (c *pqContractVmCtx) Params() *common.ProtocolParams                { return c.params }
func (c *pqContractVmCtx) EpochStatsProvider() engine.EpochStatsProvider { return c.provider }
func (c *pqContractVmCtx) IsSporkActive(id types.Hash) bool              { return c.sporks[id] }
func (c *pqContractVmCtx) SporkMask() uint64                             { return c.sporkMask }
func (c *pqContractVmCtx) InclusionHeight() uint64                       { return c.incH }
func (c *pqContractVmCtx) InclusionMomentumStore() *chain.MomentumStore  { return c.ms }
func (c *pqContractVmCtx) GetStorage(key []byte) ([]byte, error) {
	v, ok, err := c.as.GetStorage(key)
	if err != nil || !ok {
		return nil, err
	}
	return v, nil
}
func (c *pqContractVmCtx) SetStorage(key, val []byte) error { return c.as.SetStorage(key, val) }
func (c *pqContractVmCtx) DeleteStorage(key []byte) error   { return c.as.DeleteStorage(key) }
func (c *pqContractVmCtx) NewStorageIter(prefix []byte) (storage.KVIterator, error) {
	return c.as.NewStorageIter(prefix)
}
func (c *pqContractVmCtx) Balance(zts types.ZenonTokenStandard) (common.Uint256, error) {
	return c.as.GetBalance(zts)
}
func (c *pqContractVmCtx) AddBalance(zts types.ZenonTokenStandard, delta common.Uint256) error {
	return c.as.AddBalance(zts, delta)
}
func (c *pqContractVmCtx) SubBalance(zts types.ZenonTokenStandard, delta common.Uint256) error {
	return c.as.SubBalance(zts, delta)
}
func (c *pqContractVmCtx) EmitContractSend(to types.Address, zts types.ZenonTokenStandard, amount common.Uint256, data []byte) *nom.AccountBlock {
	return abi_common.NewContractSendBlock(c.contractAddr, to, zts, amount, data)
}

type pqEpochStatsProvider struct {
	ticker  election.Ticker
	live    map[string]common.Uint256
	byEpoch map[uint64]*engine.EpochStats
}

func (p *pqEpochStatsProvider) EpochTicker() election.Ticker { return p.ticker }
func (p *pqEpochStatsProvider) GetPillarWeights(*chain.MomentumStore) (map[string]common.Uint256, error) {
	return p.live, nil
}
func (p *pqEpochStatsProvider) EpochStats(_ *chain.MomentumStore, epoch uint64) (*engine.EpochStats, error) {
	return p.byEpoch[epoch], nil
}
func (p *pqEpochStatsProvider) GetPillarDelegationsByEpoch(*chain.MomentumStore, uint64) (map[string]*engine.PillarDelegationDetail, error) {
	return nil, nil
}

func pqPutContractVar(patch *storage.Patch, contract types.Address, key, val []byte) {
	pref := chain.AccountStorePrefix(contract)
	nk := make([]byte, 0, len(pref)+1+len(key))
	nk = append(nk, pref[:]...)
	nk = append(nk, chain.PrefixAccountContractStorage)
	nk = append(nk, key...)
	patch.Put(nk, val)
}

func pqPutAccountBalance(patch *storage.Patch, addr types.Address, zts types.ZenonTokenStandard, amount common.Uint256) {
	ov := storage.NewFlatOverlay(nil, nil, nil)
	if err := chain.NewAccountStoreOverlay(addr, ov).AddBalance(zts, amount); err != nil {
		panic(err)
	}
	for _, entry := range ov.Changes().Entries() {
		patch.Put(entry.Key, entry.Value)
	}
}

// -----------------------------------------------------------------------------
// Cached Sunset Verifier Environment & Signed Block Cache
// -----------------------------------------------------------------------------

type pqSunsetPoolKey struct {
	enabled bool
	hSunset uint64
}

type pqSunsetPoolEnv struct {
	eng    *storage.MemEngine
	vs     *storage.VersionedStore
	mp     *chain.MomentumPool
	params *common.ProtocolParams
	moms   map[uint64]types.HashHeight
}

func (e *pqSunsetPoolEnv) close() {
	if e.mp != nil {
		_ = e.mp.Close()
	}
	if e.vs != nil {
		_ = e.vs.Close()
	}
	if e.eng != nil {
		_ = e.eng.Close()
	}
}

// -----------------------------------------------------------------------------
// Stateful Go Node Harness for all 12 test/bend/pq_consensus/trace.bend commands
// -----------------------------------------------------------------------------

type pqConsensusNodeState struct {
	fx *pqBendFixtures

	// Pillar D-0 state (real PillarContract over FlatOverlay with StateRootSpork active)
	pillarParams   *common.ProtocolParams
	pillarCtx      *pqContractVmCtx
	pillarContract *pillar.Contract

	// AuthRegistry H_inc + 1 state (real AuthRegistryContract over FlatOverlay)
	authTargetAddr types.Address
	authParams     *common.ProtocolParams
	authCtx        *pqContractVmCtx
	authContract   *auth_registry.Contract
	authSendHeight uint64

	// Cached sunset MomentumPools & signed blocks (keyed by (enabled, hSunset, maxMA))
	sunsetEnvs map[pqSunsetPoolKey]*pqSunsetPoolEnv
	signedBlks map[[5]uint64]*nom.AccountBlock
}

func newPQConsensusNodeState() *pqConsensusNodeState {
	st := &pqConsensusNodeState{
		sunsetEnvs: make(map[pqSunsetPoolKey]*pqSunsetPoolEnv),
		signedBlks: make(map[[5]uint64]*nom.AccountBlock),
	}
	st.resetAll()
	return st
}

func (st *pqConsensusNodeState) ensureFixtures() error {
	if st.fx != nil {
		return nil
	}
	fx, err := loadPQBendFixtures()
	if err != nil {
		return err
	}
	st.fx = fx
	st.authTargetAddr = types.PubKeyToAddress(fx.ed1.PublicKeyWire()[1:])
	return nil
}

func (st *pqConsensusNodeState) close() {
	for _, env := range st.sunsetEnvs {
		env.close()
	}
	st.sunsetEnvs = nil
}

func (st *pqConsensusNodeState) resetAll() {
	params := common.AlphanetParams()
	cfg := params.Config()

	// 1. Reset PillarContract context with Spork #9 (StateRootSpork) active for D-0 enforcement.
	pCtx := newPQContractVmCtx(types.PillarContract, 100, pqConsensusGenesisTs+86400, params)
	pCtx.sporks[types.Hash(cfg.StateRootSporkID)] = true
	pCtx.sporkMask = common.SporkBitStateRoot
	st.pillarParams = params
	st.pillarCtx = pCtx
	st.pillarContract = pillar.NewContractForEra(params, true)

	// 2. Reset AuthRegistryContract context with uninitialized pre-PQ state (alg=0, key=0, nonce=0).
	st.authTargetAddr = types.Address{0x00, 0x71}
	if st.fx != nil {
		st.authTargetAddr = types.PubKeyToAddress(st.fx.ed1.PublicKeyWire()[1:])
	}
	aCtx := newPQContractVmCtx(types.AuthRegistryContract, 10, pqConsensusGenesisTs, params)
	aCtx.sporks[types.Hash(cfg.StateRootSporkID)] = true
	aCtx.sporks[types.Hash(cfg.PQAccountsSporkID)] = true
	aCtx.sporkMask = common.SporkBitStateRoot | common.SporkBitPQAccounts
	st.authParams = params
	st.authCtx = aCtx
	st.authContract = auth_registry.NewContract(params)
	st.authSendHeight = 1
}

func pqDomainForTag(tag uint64) string {
	switch tag {
	case 0:
		return crypto.DomainAccountBlockV2
	case 1:
		return crypto.DomainMomentumV3
	case 2:
		return crypto.DomainAuthPopV3
	case 3:
		return crypto.DomainTLSExporterV1
	default:
		return fmt.Sprintf("zenon-bend-dom:%d", tag)
	}
}

func pqHashFromNat(v uint64) [32]byte {
	var b [8]byte
	binary.BigEndian.PutUint64(b[:], v)
	return sha3.Sum256(b[:])
}

func pqPillarName(nameID uint64) string {
	return fmt.Sprintf("BendPillar%02d", nameID)
}

func pqStakeAddr(stakeID uint64) types.Address {
	var a types.Address
	a[0] = 0x00
	a[1] = 0x55
	binary.BigEndian.PutUint64(a[12:], stakeID+1)
	return a
}

func pqProdAddr(nameID uint64) types.Address {
	var a types.Address
	a[0] = 0x00
	a[1] = 0x99
	binary.BigEndian.PutUint64(a[12:], nameID+1)
	return a
}

func (st *pqConsensusNodeState) verifyUniqueActiveStakes() (bool, error) {
	active, err := pillar.ListActivePillars(st.pillarCtx)
	if err != nil {
		return false, err
	}
	seen := make(map[types.Address]struct{}, len(active))
	for _, p := range active {
		if _, dup := seen[p.StakeAddress]; dup {
			return false, nil
		}
		seen[p.StakeAddress] = struct{}{}
	}
	return true, nil
}

func (st *pqConsensusNodeState) getSunsetEnv(enabled bool, hSunset, minHeight uint64) (*pqSunsetPoolEnv, error) {
	if minHeight < 8 {
		minHeight = 8
	}
	key := pqSunsetPoolKey{enabled: enabled, hSunset: hSunset}
	if env, ok := st.sunsetEnvs[key]; ok {
		// Extend height if needed.
		curMax := uint64(len(env.moms))
		for h := curMax + 1; h <= minHeight; h++ {
			prev := env.moms[h-1]
			m := &nom.Momentum{
				Version:         1,
				ChainIdentifier: 1,
				Height:          h,
				TimestampUnix:   pqConsensusGenesisTs + h*10,
				PreviousHash:    prev.Hash,
			}
			m.Hash = m.ComputeHash()
			if err := env.mp.AddMomentumTransaction(&chain.MomentumTransaction{
				Detailed: &nom.DetailedMomentum{Momentum: m},
				Changes:  storage.NewPatch(),
			}); err != nil {
				return nil, err
			}
			env.moms[h] = types.HashHeight{Hash: m.Hash, Height: h}
		}
		return env, nil
	}

	params, err := common.AlphanetParams().WithGenesis(int64(pqConsensusGenesisTs), st.fx.pqAdminAddr).With(func(c *common.ProtocolParamsConfig) {
		c.Phase1ASporksEnabled = true
		c.InitialBridgeAdministrator = [20]byte(st.fx.pqAdminAddr)
	})
	if err != nil {
		return nil, err
	}
	cfg := params.Config()

	eng := storage.NewMemEngine()
	vs, err := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	if err != nil {
		_ = eng.Close()
		return nil, err
	}
	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{NomStore: vs, Params: params})
	if err != nil {
		_ = vs.Close()
		_ = eng.Close()
		return nil, err
	}

	seed := storage.NewPatch()
	allAddrs := []types.Address{st.fx.edUserAddr}
	for _, alg := range []uint8{crypto.AlgMLDSA44, crypto.AlgFNDSA512, crypto.AlgSLHDSA128s, crypto.AlgHybridEdMLDSA44} {
		allAddrs = append(allAddrs, st.fx.pqUserAddrs[alg])
	}
	fusedQSR := common.FromUint64(50_000 * 100_000_000)
	znnBal := common.FromUint64(10_000 * 100_000_000)
	for _, a := range allAddrs {
		pqPutAccountBalance(seed, a, types.ZnnTokenStandard, znnBal)
		amtPacked, pErr := plasma.ABI().PackVariable("fusedAmount", fusedQSR)
		if pErr != nil {
			return nil, pErr
		}
		fkey := plasma.FusedAmountKey(a)
		pqPutContractVar(seed, types.PlasmaContract, fkey[:], amtPacked)
	}

	putSpork := func(id [32]byte, name string, act bool, eh uint64) error {
		raw, sErr := spork.ABI().PackVariable("sporkInfo", types.Hash(id), name, name, act, eh)
		if sErr != nil {
			return sErr
		}
		k := spork.SporkInfoKey(types.Hash(id))
		pqPutContractVar(seed, types.SporkContract, k[:], raw)
		return nil
	}
	for _, sp := range []struct {
		id   [32]byte
		name string
	}{
		{cfg.AcceleratorSporkID, "Accelerator"},
		{cfg.BridgeAndLiquiditySporkID, "Bridge"},
		{cfg.HtlcSporkID, "Htlc"},
		{cfg.DynamicPlasmaSporkID, "DynamicPlasma"},
		{cfg.PtlcSporkID, "Ptlc"},
		{cfg.EmbeddedRefundSporkID, "EmbeddedRefund"},
		{cfg.StateRootSporkID, "StateRoot"},
		{cfg.PQAccountsSporkID, "PQAccounts"},
	} {
		if err := putSpork(sp.id, sp.name, true, 2); err != nil {
			return nil, err
		}
	}
	if enabled {
		if err := putSpork(cfg.LegacyCryptoSunsetSporkID, "LegacyCryptoSunset", true, hSunset); err != nil {
			return nil, err
		}
	}

	env := &pqSunsetPoolEnv{
		eng:    eng,
		vs:     vs,
		mp:     mp,
		params: params,
		moms:   make(map[uint64]types.HashHeight, minHeight),
	}
	for h := uint64(1); h <= minHeight; h++ {
		var prev types.Hash
		p := storage.NewPatch()
		if h == 1 {
			p = seed
		} else {
			prev = env.moms[h-1].Hash
		}
		m := &nom.Momentum{
			Version:         1,
			ChainIdentifier: 1,
			Height:          h,
			TimestampUnix:   pqConsensusGenesisTs + h*10,
			PreviousHash:    prev,
		}
		m.Hash = m.ComputeHash()
		if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
			Detailed: &nom.DetailedMomentum{Momentum: m},
			Changes:  p,
		}); err != nil {
			env.close()
			return nil, err
		}
		env.moms[h] = types.HashHeight{Hash: m.Hash, Height: h}
	}
	st.sunsetEnvs[key] = env
	return env, nil
}

func (st *pqConsensusNodeState) buildSignedSunsetBlock(
	env *pqSunsetPoolEnv,
	enabled bool,
	hSunset, hInc, maH uint64,
	isHybUpgrade bool,
	alg uint8,
) (*nom.AccountBlock, error) {
	var enU, upgMode uint64
	if enabled {
		enU = 1
	}
	isSunsetAtInc := enabled && hInc >= hSunset
	if isHybUpgrade {
		if isSunsetAtInc {
			upgMode = 2
		} else {
			upgMode = 1
		}
	}
	cacheKey := [5]uint64{enU, hSunset, maH, upgMode, uint64(alg)}
	if cached, ok := st.signedBlks[cacheKey]; ok {
		return cached, nil
	}
	maHH, ok := env.moms[maH]
	if !ok {
		return nil, fmt.Errorf("missing MA height %d", maH)
	}
	var toAddr types.Address
	toAddr[19] = 0x77
	amt := common.FromUint64(100)

	var kp *crypto.PQKeyPair
	var senderAddr types.Address
	if alg == crypto.AlgEd25519 {
		senderAddr = st.fx.edUserAddr
		kp = st.fx.edUserKP
	} else {
		var found bool
		kp, found = st.fx.pqUserKPs[alg]
		if !found {
			return nil, fmt.Errorf("unsupported user alg %d", alg)
		}
		senderAddr = st.fx.pqUserAddrs[alg]
	}

	var data []byte
	if isHybUpgrade {
		toAddr = types.AuthRegistryContract
		amt = common.ZeroUint256()
		if alg == crypto.AlgHybridEdMLDSA44 {
			pureML, eErr := kp.ExtractPureMLDSA44KeyPair()
			if eErr != nil {
				return nil, eErr
			}
			popDig := auth_registry.AuthPopDigest(auth_registry.AuthPopInput{
				ChainIdentifier:       1,
				GenesisMomentumHash:   env.moms[1].Hash,
				OpByte:                auth_registry.AuthPopOpUpgradeHybrid,
				TargetAddress:         senderAddr,
				SenderAddress:         senderAddr,
				SenderHeight:          1,
				ExpectedRotationNonce: 0,
				PrevActivePubKeyHash:  types.ZeroHash,
				AlgId:                 crypto.AlgMLDSA44,
				NewPublicKeyRaw:       pureML.PublicKeyWire()[1:],
			})
			popSig, sErr := pureML.SignBoundDeterministic(crypto.DomainAuthPopV3, popDig[:])
			if sErr != nil {
				return nil, sErr
			}
			var pErr error
			data, pErr = auth_registry.ABI().PackMethod("UpgradeHybridToPureMLDSA44", uint64(0), popSig)
			if pErr != nil {
				return nil, pErr
			}
		} else {
			dummyPop := make([]byte, crypto.WireMLDSA44SigSize)
			dummyPop[0] = crypto.AlgMLDSA44
			data, _ = auth_registry.ABI().PackMethod("UpgradeHybridToPureMLDSA44", uint64(0), dummyPop)
		}
	}

	blk := &nom.AccountBlock{
		Version:              2,
		ChainIdentifier:      1,
		BlockType:            nom.BlockTypeUserSend,
		Height:               1,
		MomentumAcknowledged: maHH,
		Address:              senderAddr,
		ToAddress:            toAddr,
		Amount:               amt,
		TokenStandard:        types.ZnnTokenStandard,
		Data:                 data,
	}
	wantSig, _ := crypto.ExpectedWireSigSize(alg)
	blk.PublicKey = kp.PublicKeyWire()
	blk.Signature = make([]byte, wantSig)
	blk.Signature[0] = alg

	bp, err := pow.GetBasePlasmaForAccountBlock(blk, uint64(pow.SporkBitPQAccounts|pow.SporkBitStateRoot|pow.SporkBitDynamicPlasma))
	if err != nil {
		return nil, fmt.Errorf("GetBasePlasmaForAccountBlock: %w", err)
	}
	blk.FusedPlasma = bp
	blk.Hash = blk.ComputeHash()

	var sigWire []byte
	if isHybUpgrade && isSunsetAtInc && alg == crypto.AlgHybridEdMLDSA44 {
		sigWire, err = kp.SignHybridMLDSAHalfBound(crypto.DomainAccountBlockV2, blk.Hash[:])
	} else {
		sigWire, err = kp.SignBound(crypto.DomainAccountBlockV2, blk.Hash[:])
	}
	if err != nil {
		return nil, err
	}
	blk.Signature = sigWire
	st.signedBlks[cacheKey] = blk
	return blk, nil
}

func (st *pqConsensusNodeState) evalGateD2(isSunset, govPQ bool, a2, t2, a1, t1, al, tl uint64) (bool, string, error) {
	if a2 > t2 || a1 > t1 || al > tl {
		return false, "", fmt.Errorf("gate_d2 requires attested <= total (got %d/%d, %d/%d, %d/%d)", a2, t2, a1, t1, al, tl)
	}
	if t2 == 0 || t1 == 0 || tl == 0 {
		// Direct check on zero total weight: SporkContract fails closed with ErrSporkReadinessNotMet.
		// Verify by running ActivateSpork with 0-weight EpochStats!
	}

	sporkAdmin := types.Address{0x00, 0xa1}
	bridgeAdmin := types.Address{0x00, 0xb1}
	if govPQ {
		sporkAdmin = st.fx.pqAdminAddr
		bridgeAdmin = st.fx.pqAdminAddr
	}
	params, err := common.AlphanetParams().WithGenesis(int64(pqConsensusGenesisTs), sporkAdmin).With(func(c *common.ProtocolParamsConfig) {
		c.Phase1ASporksEnabled = true
		c.InitialBridgeAdministrator = [20]byte(bridgeAdmin)
	})
	if err != nil {
		return false, "", err
	}
	cfg := params.Config()

	eng := storage.NewMemEngine()
	defer eng.Close()
	vs, err := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	if err != nil {
		return false, "", err
	}
	defer vs.Close()
	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{NomStore: vs, Params: params})
	if err != nil {
		return false, "", err
	}
	defer mp.Close()

	seed := storage.NewPatch()
	for _, p := range []pillar.PillarInfo{
		{
			Name: "PillarReady", BlockProducingAddress: types.Address{0x00, 0x11},
			RewardWithdrawAddress: types.Address{0x00, 0x12}, StakeAddress: types.Address{0x00, 0x12},
			Amount: cfg.PillarRegisterZnnAmount, RegistrationTime: int64(pqConsensusGenesisTs), PillarType: pillar.PillarTypeNormal,
		},
		{
			Name: "PillarUnready", BlockProducingAddress: types.Address{0x00, 0x21},
			RewardWithdrawAddress: types.Address{0x00, 0x22}, StakeAddress: types.Address{0x00, 0x22},
			Amount: cfg.PillarRegisterZnnAmount, RegistrationTime: int64(pqConsensusGenesisTs), PillarType: pillar.PillarTypeNormal,
		},
	} {
		raw, pErr := pillar.ABI().PackVariable("pillarInfo", p.Name, p.BlockProducingAddress, p.RewardWithdrawAddress, p.StakeAddress, p.Amount, p.RegistrationTime, p.RevokeTime, p.GiveBlockRewardPercentage, p.GiveDelegateRewardPercentage, p.PillarType)
		if pErr != nil {
			return false, "", pErr
		}
		k := pillar.PillarInfoKey(p.Name)
		pqPutContractVar(seed, types.PillarContract, k[:], raw)
	}

	targetID := cfg.PQAccountsSporkID
	reqVer := uint16(2)
	if isSunset {
		targetID = cfg.LegacyCryptoSunsetSporkID
		if r, has := params.RequiredProtocolVersionForSpork(targetID); has {
			reqVer = r
		}
		// Seed Pillar BlockProducing + Stake addresses (and pqAdminAddr when govPQ) with pure-PQ AuthRecords.
		pqAddrs := []types.Address{{0x00, 0x11}, {0x00, 0x12}, {0x00, 0x21}, {0x00, 0x22}}
		if govPQ {
			pqAddrs = append(pqAddrs, st.fx.pqAdminAddr)
		}
		for _, addr := range pqAddrs {
			rec := chain.AuthRecord{
				ActiveAlgId:      crypto.AlgMLDSA44,
				ActivePublicKey:  st.fx.pqAdminKP.PublicKeyWire()[1:],
				ActivePubKeyHash: types.Hash(sha3.Sum256(st.fx.pqAdminKP.PublicKeyWire())),
				RotationNonce:    1,
			}
			enc, eErr := chain.EncodeAuthRecord(rec)
			if eErr != nil {
				return false, "", eErr
			}
			rk := chain.AuthRecordStorageKey(addr)
			pqPutContractVar(seed, types.AuthRegistryContract, rk[:], enc)
		}
	}

	// PillarReady attested reqVer at Epoch 1 (so at Epoch 4, both E-2=2 and E-1=3 are full completed attested epochs!).
	pvPacked, err := pillar.ABI().PackVariable("pillarProtocolVersion", reqVer, uint64(1), uint16(0), uint64(0))
	if err != nil {
		return false, "", err
	}
	kPV := pillar.PillarProtocolVersionKey("PillarReady")
	pqPutContractVar(seed, types.PillarContract, kPV[:], pvPacked)

	putSpork := func(id [32]byte, name string, act bool, eh uint64) error {
		raw, sErr := spork.ABI().PackVariable("sporkInfo", types.Hash(id), name, name, act, eh)
		if sErr != nil {
			return sErr
		}
		k := spork.SporkInfoKey(types.Hash(id))
		pqPutContractVar(seed, types.SporkContract, k[:], raw)
		return nil
	}
	if err := putSpork(cfg.BridgeAndLiquiditySporkID, "Bridge", true, 2); err != nil {
		return false, "", err
	}
	if err := putSpork(cfg.StateRootSporkID, "StateRoot", true, 2); err != nil {
		return false, "", err
	}
	if isSunset {
		if err := putSpork(cfg.PQAccountsSporkID, "PQAccounts", true, 2); err != nil {
			return false, "", err
		}
	}

	m1 := &nom.Momentum{Version: 1, ChainIdentifier: 1, Height: 1, TimestampUnix: pqConsensusGenesisTs}
	m1.Hash = m1.ComputeHash()
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m1},
		Changes:  seed,
	}); err != nil {
		return false, "", err
	}

	// Commit H=2 at Epoch 4 (E-2 = Epoch 2, E-1 = Epoch 3).
	tsEpoch4 := pqConsensusGenesisTs + 4*86400 + 100
	m2 := &nom.Momentum{Version: 1, ChainIdentifier: 1, Height: 2, TimestampUnix: tsEpoch4, PreviousHash: m1.Hash}
	m2.Hash = m2.ComputeHash()
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m2},
		Changes:  storage.NewPatch(),
	}); err != nil {
		return false, "", err
	}

	mkEpoch := func(ep, att, tot uint64) *engine.EpochStats {
		if tot == 0 {
			return nil
		}
		return &engine.EpochStats{
			Epoch:       ep,
			TotalWeight: common.FromUint64(tot),
			Pillars: map[string]*engine.PillarEpochStat{
				"PillarReady":   {Name: "PillarReady", Weight: common.FromUint64(att)},
				"PillarUnready": {Name: "PillarUnready", Weight: common.FromUint64(tot - att)},
			},
		}
	}
	var liveMap map[string]common.Uint256
	if tl > 0 {
		liveMap = map[string]common.Uint256{
			"PillarReady":   common.FromUint64(al),
			"PillarUnready": common.FromUint64(tl - al),
		}
	}
	// Note: when tl == 0, computeLivePillarWeights falls back to Pillar collateral unless one Pillar has weight;
	// keep tl == 0 consistent with zero EpochStats failing closed by leaving Epoch 2/3 nil when tl == 0.
	byEpoch := map[uint64]*engine.EpochStats{
		2: mkEpoch(2, a2, t2),
		3: mkEpoch(3, a1, t1),
	}
	if tl == 0 {
		delete(byEpoch, 3)
	}
	provider := &pqEpochStatsProvider{
		ticker:  election.NewTicker(pqConsensusGenesisTs),
		live:    liveMap,
		byEpoch: byEpoch,
	}

	ms, rel := mp.GetFrontierMomentumStore()
	defer rel()

	sCtx := newPQContractVmCtx(types.SporkContract, 2, tsEpoch4, params)
	sCtx.ms = ms
	sCtx.incH = 3
	sCtx.provider = provider
	_ = spork.SaveSporkInfo(sCtx, &spork.SporkInfo{
		Id:   types.Hash(targetID),
		Name: "TargetHardForkSpork",
	})

	contract := spork.NewContract(params)
	activateM, _ := contract.GetMethod(spork.SelectorActivateSpork)
	actData, err := spork.ABI().PackMethod("ActivateSpork", types.Hash(targetID))
	if err != nil {
		return false, "", err
	}
	_, actErr := activateM.ReceiveBlock(sCtx, &nom.AccountBlock{
		Address: sporkAdmin,
		Data:    actData,
	})
	if actErr == nil {
		return true, "", nil
	}
	if errors.Is(actErr, vmerr.ErrSporkReadinessNotMet) {
		return false, "", nil
	}
	return false, fmt.Sprintf("ActivateSpork unexpected error: %v", actErr), nil
}

func (st *pqConsensusNodeState) evalLine(line string) (traceLine string, checkErr string, unreadableErr string) {
	toks := strings.Fields(line)
	if len(toks) == 0 {
		return "", "", "empty command line"
	}
	cmd := toks[0]
	args := toks[1:]

	switch cmd {
	case "reset_all":
		st.resetAll()
		return "reset_all ok", "", ""

	case "bound":
		if len(args) != 7 {
			return "", "", fmt.Sprintf("bound bad args: %v", args)
		}
		alg1, err1 := strconv.ParseUint(args[0], 10, 8)
		alg2, err2 := strconv.ParseUint(args[1], 10, 8)
		dom1, err3 := strconv.ParseUint(args[2], 10, 64)
		dom2, err4 := strconv.ParseUint(args[3], 10, 64)
		pkh1, err5 := strconv.ParseUint(args[4], 10, 64)
		pkh2, err6 := strconv.ParseUint(args[5], 10, 64)
		msgU, err7 := strconv.ParseUint(args[6], 10, 64)
		if err1 != nil || err2 != nil || err3 != nil || err4 != nil || err5 != nil || err6 != nil || err7 != nil {
			return "", "", fmt.Sprintf("bound parse error: %v", args)
		}
		msg32 := pqHashFromNat(msgU)
		d1, cErr1 := crypto.ComputeBoundSigningDigestFromHash(pqDomainForTag(dom1), uint8(alg1), pqHashFromNat(pkh1), msg32[:])
		d2, cErr2 := crypto.ComputeBoundSigningDigestFromHash(pqDomainForTag(dom2), uint8(alg2), pqHashFromNat(pkh2), msg32[:])
		if cErr1 != nil || cErr2 != nil {
			return "", "", fmt.Sprintf("ComputeBoundSigningDigestFromHash err=(%v, %v)", cErr1, cErr2)
		}
		return "bound eq=" + bendBool(d1 == d2), "", ""

	case "wplasma":
		if len(args) != 6 {
			return "", "", fmt.Sprintf("wplasma bad args: %v", args)
		}
		isV2, err1 := parsePlasmaBool(args[0])
		isEmb, err2 := parsePlasmaBool(args[1])
		algU, err3 := strconv.ParseUint(args[2], 10, 8)
		hasPK, err4 := parsePlasmaBool(args[3])
		hasEq, err5 := parsePlasmaBool(args[4])
		starkB, err6 := strconv.ParseUint(args[5], 10, 64)
		if err1 != nil || err2 != nil || err3 != nil || err4 != nil || err5 != nil || err6 != nil {
			return "", "", fmt.Sprintf("wplasma parse error: %v", args)
		}
		alg := uint8(algU)
		if !crypto.IsSupportedUserAuthAlg(alg) || starkB > crypto.MaxSingleProofWitnessBytes {
			return "", "", fmt.Sprintf("wplasma out-of-domain args: %v", args)
		}

		ver := uint64(1)
		if isV2 {
			ver = 2
		}
		addr := types.Address{0x00, 0x33}
		if isEmb {
			addr = types.PillarContract
		}
		blk := &nom.AccountBlock{
			Version:   ver,
			BlockType: nom.BlockTypeUserReceive,
			Address:   addr,
		}
		if isV2 && !isEmb {
			if hasPK {
				wantPK, _ := crypto.ExpectedWirePubKeySize(alg)
				blk.PublicKey = make([]byte, wantPK)
				blk.PublicKey[0] = alg
			}
			wantSig, _ := crypto.ExpectedWireSigSize(alg)
			blk.Signature = make([]byte, wantSig)
			blk.Signature[0] = alg
			if hasEq {
				blk.Difficulty = 1
				blk.EquiXSolution = make([]byte, crypto.EquiXSolutionSize)
			}
			if starkB > 0 {
				blk.BlockType = nom.BlockTypeUserSend
				blk.ToAddress = types.AuthRegistryContract
				// Valid AuthRegistry.RecordExposedEd25519Key or dummy user send when checking WitnessPlasma;
				// use SettlementContract/AuthRegistryContract per ValidateAccountBlockWitnessCaps.
				blk.ProofWitness = make([]byte, starkB)
				blk.ProofWitness[0] = crypto.AlgProofWHIRSha3V1
			}
		}

		wp, err := pow.WitnessPlasma(blk)
		if err != nil {
			return "", "", fmt.Sprintf("WitnessPlasma failed: %v", err)
		}
		var chk string
		if starkB == 0 {
			bp, bpErr := pow.GetBasePlasmaForAccountBlock(blk, uint64(pow.SporkBitPQAccounts|pow.SporkBitStateRoot))
			if bpErr != nil {
				chk = fmt.Sprintf("GetBasePlasmaForAccountBlock failed: %v", bpErr)
			} else if isEmb && bp != 0 {
				chk = fmt.Sprintf("embedded GetBasePlasmaForAccountBlock = %d, want 0", bp)
			} else if !isEmb && bp != pow.AccountBlockBasePlasma+wp {
				chk = fmt.Sprintf("GetBasePlasmaForAccountBlock = %d, want %d + %d", bp, pow.AccountBlockBasePlasma, wp)
			}
		}
		return fmt.Sprintf("wplasma %d", wp), chk, ""

	case "sporkmask":
		if len(args) != 7 {
			return "", "", fmt.Sprintf("sporkmask bad args: %v", args)
		}
		p0, err1 := strconv.ParseUint(args[0], 10, 64)
		sr, err2 := parsePlasmaBool(args[1])
		pqa, err3 := parsePlasmaBool(args[2])
		mahi, err4 := parsePlasmaBool(args[3])
		zeno, err5 := parsePlasmaBool(args[4])
		btc, err6 := parsePlasmaBool(args[5])
		sunset, err7 := parsePlasmaBool(args[6])
		if err1 != nil || err2 != nil || err3 != nil || err4 != nil || err5 != nil || err6 != nil || err7 != nil {
			return "", "", fmt.Sprintf("sporkmask parse error: %v", args)
		}
		// Require p0 to be an already-closed Phase-0 5-bit mask so p0_bits maps 1:1.
		if p0 > 0x1f || common.NormalizeSporkMask64(p0) != p0 {
			return "", "", fmt.Sprintf("sporkmask requires closed 5-bit p0, got %#x", p0)
		}
		raw := p0
		if sr {
			raw |= common.SporkBitStateRoot
		}
		if pqa {
			raw |= common.SporkBitPQAccounts
		}
		if mahi {
			raw |= common.SporkBitMomentumMahiPQ
		}
		if zeno {
			raw |= common.SporkBitProofFirstZeno
		}
		if btc {
			raw |= common.SporkBitBitcoinAndEdge
		}
		if sunset {
			raw |= common.SporkBitLegacyCryptoSunset
		}
		norm := common.NormalizeSporkMask64(raw)
		var chk string
		if common.NormalizeSporkMask64(norm) != norm {
			chk = fmt.Sprintf("NormalizeSporkMask64 not idempotent on %#x -> %#x", raw, norm)
		}
		powNorm := pow.NormalizeSporkMask(raw)
		if (powNorm&common.SporkBitStateRoot) != (norm&common.SporkBitStateRoot) ||
			(powNorm&common.SporkBitPQAccounts) != (norm&common.SporkBitPQAccounts) ||
			(powNorm&common.SporkBitLegacyCryptoSunset) != (norm&common.SporkBitLegacyCryptoSunset) {
			chk = fmt.Sprintf("pow.NormalizeSporkMask(%#x)=%#x disagreed with NormalizeSporkMask64=%#x", raw, powNorm, norm)
		}
		out := fmt.Sprintf("sporkmask p0=%d sr=%s pqa=%s mahi=%s zeno=%s btc=%s sunset=%s",
			norm&0x1f,
			bendBool((norm&common.SporkBitStateRoot) != 0),
			bendBool((norm&common.SporkBitPQAccounts) != 0),
			bendBool((norm&common.SporkBitMomentumMahiPQ) != 0),
			bendBool((norm&common.SporkBitProofFirstZeno) != 0),
			bendBool((norm&common.SporkBitBitcoinAndEdge) != 0),
			bendBool((norm&common.SporkBitLegacyCryptoSunset) != 0),
		)
		return out, chk, ""

	case "sunset":
		if len(args) != 5 && len(args) != 6 {
			return "", "", fmt.Sprintf("sunset bad args: %v", args)
		}
		enabled, err1 := parsePlasmaBool(args[0])
		hSunset, err2 := strconv.ParseUint(args[1], 10, 64)
		hInc, err3 := strconv.ParseUint(args[2], 10, 64)
		maH, err4 := strconv.ParseUint(args[3], 10, 64)
		isHybUpgrade := false
		var errUpg error
		algArg := args[4]
		if len(args) == 6 {
			isHybUpgrade, errUpg = parsePlasmaBool(args[4])
			algArg = args[5]
		}
		algU, err5 := strconv.ParseUint(algArg, 10, 8)
		if err1 != nil || err2 != nil || err3 != nil || err4 != nil || errUpg != nil || err5 != nil {
			return "", "", fmt.Sprintf("sunset parse error: %v", args)
		}
		if hSunset < 2 || hInc < 2 || maH < 2 || maH > 32 {
			return "", "", fmt.Sprintf("sunset requires heights >= 2 and maH <= 32, got %v", args)
		}
		alg := uint8(algU)
		if !crypto.IsSupportedUserAuthAlg(alg) {
			return "sunset ok=False", "", ""
		}
		if err := st.ensureFixtures(); err != nil {
			return "sunset ok=False", fmt.Sprintf("crypto fixture self-test failed: %v", err), ""
		}
		env, err := st.getSunsetEnv(enabled, hSunset, maH)
		if err != nil {
			return "", "", fmt.Sprintf("getSunsetEnv: %v", err)
		}
		blk, err := st.buildSignedSunsetBlock(env, enabled, hSunset, hInc, maH, isHybUpgrade, alg)
		if err != nil {
			return "", "", fmt.Sprintf("buildSignedSunsetBlock: %v", err)
		}
		maHH := env.moms[maH]
		msAtMA, rel, err := env.mp.GetMomentumStoreAt(maHH)
		if err != nil || msAtMA == nil {
			return "", "", fmt.Sprintf("GetMomentumStoreAt(%d): %v", maH, err)
		}
		defer rel()

		vctx := verifier.NewStoreContext(msAtMA, env.mp, nil, env.params).WithInclusionHeight(hInc)
		vErr := verifier.VerifyAccountBlock(vctx, blk, false)
		if vErr == nil {
			vErr = verifier.VerifyAccountBlockTransaction(vctx, &chain.AccountBlockTransaction{Block: blk}, false, false)
		}
		ok := vErr == nil
		var chk string
		if !ok && !errors.Is(vErr, vmerr.ErrABLegacyCryptoDisabled) {
			chk = fmt.Sprintf("VerifyAccountBlock rejected with unexpected error %v (want nil or ErrABLegacyCryptoDisabled)", vErr)
		}
		return "sunset ok=" + bendBool(ok), chk, ""

	case "pillar_reg":
		if len(args) != 2 {
			return "", "", fmt.Sprintf("pillar_reg bad args: %v", args)
		}
		nameID, err1 := strconv.ParseUint(args[0], 10, 64)
		stakeID, err2 := strconv.ParseUint(args[1], 10, 64)
		if err1 != nil || err2 != nil || nameID > 99 {
			return "", "", fmt.Sprintf("pillar_reg parse error: %v", args)
		}
		stake := pqStakeAddr(stakeID)
		prod := pqProdAddr(nameID)
		name := pqPillarName(nameID)

		if err := abi_common.SaveQsrDeposit(st.pillarCtx, stake, common.FromUint64(5_000_000_00000000)); err != nil {
			return "", "", fmt.Sprintf("SaveQsrDeposit: %v", err)
		}
		st.pillarCtx.frontier.TimestampUnix += 60
		regM, _ := st.pillarContract.GetMethod(pillar.SelectorRegister)
		regData, err := pillar.ABI().PackMethod("Register", name, prod, stake, uint8(0), uint8(50))
		if err != nil {
			return "", "", fmt.Sprintf("PackMethod(Register): %v", err)
		}
		st.pillarCtx.overlay.Save()
		_, regErr := regM.ReceiveBlock(st.pillarCtx, &nom.AccountBlock{
			Address:       stake,
			ToAddress:     types.PillarContract,
			TokenStandard: types.ZnnTokenStandard,
			Amount:        st.pillarParams.Config().PillarRegisterZnnAmount,
			Data:          regData,
		})
		ok := regErr == nil
		if ok {
			st.pillarCtx.overlay.Done()
		} else {
			st.pillarCtx.overlay.Reset()
		}
		uniq, uErr := st.verifyUniqueActiveStakes()
		if uErr != nil {
			return "", "", fmt.Sprintf("verifyUniqueActiveStakes: %v", uErr)
		}
		var chk string
		if !ok && !errors.Is(regErr, vmerr.ErrNotUnique) {
			chk = fmt.Sprintf("Pillar.Register failed with unexpected error %v (want ErrNotUnique)", regErr)
		}
		return fmt.Sprintf("pillar_reg ok=%s uniq=%s", bendBool(ok), bendBool(uniq)), chk, ""

	case "pillar_rev":
		if len(args) != 1 {
			return "", "", fmt.Sprintf("pillar_rev bad args: %v", args)
		}
		nameID, err := strconv.ParseUint(args[0], 10, 64)
		if err != nil || nameID > 99 {
			return "", "", fmt.Sprintf("pillar_rev parse error: %v", args)
		}
		name := pqPillarName(nameID)
		if info, gErr := pillar.GetPillarInfo(st.pillarCtx, name); gErr == nil && info != nil && info.IsActive() {
			revTs := uint64(info.RegistrationTime + st.pillarParams.Config().PillarRevokeThresholdSec + 10)
			if revTs <= st.pillarCtx.frontier.TimestampUnix {
				diff := int64(st.pillarCtx.frontier.TimestampUnix) - info.RegistrationTime
				cycles := diff/st.pillarParams.Config().PillarEpochLockTimeSec + 1
				revTs = uint64(info.RegistrationTime + cycles*st.pillarParams.Config().PillarEpochLockTimeSec + st.pillarParams.Config().PillarRevokeThresholdSec + 10)
			}
			st.pillarCtx.frontier.TimestampUnix = revTs
			revM, _ := st.pillarContract.GetMethod(pillar.SelectorRevoke)
			revData, pErr := pillar.ABI().PackMethod("Revoke", name)
			if pErr != nil {
				return "", "", fmt.Sprintf("PackMethod(Revoke): %v", pErr)
			}
			st.pillarCtx.overlay.Save()
			if _, rErr := revM.ReceiveBlock(st.pillarCtx, &nom.AccountBlock{
				Address:   info.StakeAddress,
				ToAddress: types.PillarContract,
				Data:      revData,
			}); rErr != nil {
				st.pillarCtx.overlay.Reset()
				return "", "", fmt.Sprintf("Pillar.Revoke(%s) unexpected error: %v", name, rErr)
			}
			st.pillarCtx.overlay.Done()
		}
		uniq, uErr := st.verifyUniqueActiveStakes()
		if uErr != nil {
			return "", "", fmt.Sprintf("verifyUniqueActiveStakes: %v", uErr)
		}
		return "pillar_rev uniq=" + bendBool(uniq), "", ""

	case "gate_d2":
		if len(args) != 8 {
			return "", "", fmt.Sprintf("gate_d2 bad args: %v", args)
		}
		isSunset, err1 := parsePlasmaBool(args[0])
		govPQ, err2 := parsePlasmaBool(args[1])
		a2, err3 := strconv.ParseUint(args[2], 10, 64)
		t2, err4 := strconv.ParseUint(args[3], 10, 64)
		a1, err5 := strconv.ParseUint(args[4], 10, 64)
		t1, err6 := strconv.ParseUint(args[5], 10, 64)
		al, err7 := strconv.ParseUint(args[6], 10, 64)
		tl, err8 := strconv.ParseUint(args[7], 10, 64)
		if err1 != nil || err2 != nil || err3 != nil || err4 != nil || err5 != nil || err6 != nil || err7 != nil || err8 != nil {
			return "", "", fmt.Sprintf("gate_d2 parse error: %v", args)
		}
		if err := st.ensureFixtures(); err != nil {
			return "gate_d2 ok=False", fmt.Sprintf("crypto fixture self-test failed: %v", err), ""
		}
		ok, chk, err := st.evalGateD2(isSunset, govPQ, a2, t2, a1, t1, al, tl)
		if err != nil {
			return "", "", err.Error()
		}
		return "gate_d2 ok=" + bendBool(ok), chk, ""

	case "smtv1_dom":
		if len(args) != 2 {
			return "", "", fmt.Sprintf("smtv1_dom bad args: %v", args)
		}
		xU, err1 := strconv.ParseUint(args[0], 10, 64)
		yU, err2 := strconv.ParseUint(args[1], 10, 64)
		if err1 != nil || err2 != nil {
			return "", "", fmt.Sprintf("smtv1_dom parse error: %v", args)
		}
		hx := types.Hash(pqHashFromNat(xU))
		hy := types.Hash(pqHashFromNat(yU))
		leafH := smt.LeafHash(hx, hy[:])
		intH := smt.InternalHash(hx, hy)
		return "smtv1_dom eq=" + bendBool(leafH == intH), "", ""

	case "smtv1_key":
		if len(args) != 4 {
			return "", "", fmt.Sprintf("smtv1_key bad args: %v", args)
		}
		isSidecar, err1 := parsePlasmaBool(args[0])
		topP, err2 := strconv.ParseUint(args[1], 10, 8)
		hasSub, err3 := parsePlasmaBool(args[2])
		subB, err4 := strconv.ParseUint(args[3], 10, 8)
		if err1 != nil || err2 != nil || err3 != nil || err4 != nil {
			return "", "", fmt.Sprintf("smtv1_key parse error: %v", args)
		}
		if isSidecar {
			// Verify staging a real [0x11] witness sidecar into VersionedStore produces
			// zero committed mutations in smt.Tree!
			eng := storage.NewMemEngine()
			defer eng.Close()
			vs, err := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
			if err != nil {
				return "", "", err.Error()
			}
			defer vs.Close()
			var relKey [32]byte
			relKey[0] = byte(topP)
			relKey[1] = byte(subB)
			p := storage.NewPatch()
			if err := vs.AddWithSidecars(1, types.Hash{0x01}, p, []storage.SidecarEntry{{RelKey: relKey[:], Value: []byte{0x01, 0x02}}}); err != nil {
				return "", "", fmt.Sprintf("AddWithSidecars: %v", err)
			}
			fv := vs.AcquireView()
			defer fv.Release()
			gotSC, scCloser, err := fv.GetSidecar(relKey[:])
			if scCloser != nil {
				defer scCloser.Close()
			}
			var chk string
			if err != nil || !bytes.Equal(gotSC, []byte{0x01, 0x02}) {
				chk = fmt.Sprintf("GetSidecar failed: got=%x err=%v", gotSC, err)
			}
			if _, okLog, _ := fv.GetBytes(relKey[:]); okLog {
				chk = "[0x11] sidecar leaked into logical VersionedStore namespace"
			}
			return "smtv1_key comm=False", chk, ""
		}

		var logicalKey []byte
		if hasSub {
			logicalKey = make([]byte, 1+types.AddressSize+2)
			logicalKey[0] = byte(topP)
			logicalKey[1+types.AddressSize] = byte(subB)
			logicalKey[1+types.AddressSize+1] = 0xaa
		} else {
			logicalKey = []byte{byte(topP), 0xbb}
		}
		comm := smt.IsSMTV1CommittedKey(logicalKey)
		return "smtv1_key comm=" + bendBool(comm), "", ""

	case "auth_rot":
		if len(args) != 3 {
			return "", "", fmt.Sprintf("auth_rot bad args: %v", args)
		}
		hInc, err1 := strconv.ParseUint(args[0], 10, 64)
		algU, err2 := strconv.ParseUint(args[1], 10, 8)
		keyID, err3 := strconv.ParseUint(args[2], 10, 64)
		if err1 != nil || err2 != nil || err3 != nil || hInc < 2 {
			return "", "", fmt.Sprintf("auth_rot parse error: %v", args)
		}
		if err := st.ensureFixtures(); err != nil {
			return "auth_rot nonce=0 peff=0", fmt.Sprintf("crypto fixture self-test failed: %v", err), ""
		}
		kp, ok := st.fx.pqByAlgKey[[2]uint64{algU, keyID}]
		if !ok {
			return "", "", fmt.Sprintf("auth_rot unknown pregenerated key (alg=%d, keyID=%d)", algU, keyID)
		}

		recKey := chain.AuthRecordStorageKey(st.authTargetAddr)
		rawBefore, err := st.authCtx.GetStorage(recKey[:])
		if err != nil {
			return "", "", fmt.Sprintf("load AuthRecord before RotateKey: %v", err)
		}
		var curRec chain.AuthRecord
		if len(rawBefore) > 0 {
			curRec, err = chain.DecodeAuthRecord(rawBefore)
			if err != nil {
				return "", "", fmt.Sprintf("DecodeAuthRecord: %v", err)
			}
		}
		effRec := curRec.EffectiveAt(hInc)
		if effRec.PendingEffectiveHeight != 0 {
			return "", "", fmt.Sprintf("auth_rot requires h_inc >= %d (got %d)", effRec.PendingEffectiveHeight, hInc)
		}

		st.authCtx.incH = hInc
		st.authCtx.frontier.Height = hInc - 1
		st.authSendHeight++
		newPubRaw := kp.PublicKeyWire()[1:]
		popIn := auth_registry.AuthPopInput{
			ChainIdentifier:       1,
			GenesisMomentumHash:   auth_registry.ResolveGenesisHash(nil, st.authParams),
			OpByte:                auth_registry.AuthPopOpRotateKey,
			TargetAddress:         st.authTargetAddr,
			SenderAddress:         st.authTargetAddr,
			SenderHeight:          st.authSendHeight,
			ExpectedRotationNonce: effRec.RotationNonce,
			PrevActivePubKeyHash:  effRec.ActivePubKeyHash,
			AlgId:                 uint8(algU),
			NewPublicKeyRaw:       newPubRaw,
		}
		digest := auth_registry.AuthPopDigest(popIn)
		popSig, err := kp.SignBound(crypto.DomainAuthPopV3, digest[:])
		if err != nil {
			return "", "", fmt.Sprintf("SignBound(PoP): %v", err)
		}

		rotData, err := auth_registry.ABI().PackMethod("RotateKey", uint8(algU), effRec.RotationNonce, newPubRaw, popSig)
		if err != nil {
			return "", "", fmt.Sprintf("PackMethod(RotateKey): %v", err)
		}
		rotM, _ := st.authContract.GetMethod(auth_registry.SelectorRotateKey)
		if _, err := rotM.ReceiveBlock(st.authCtx, &nom.AccountBlock{
			Version:         2,
			ChainIdentifier: 1,
			BlockType:       nom.BlockTypeUserSend,
			Address:         st.authTargetAddr,
			ToAddress:       types.AuthRegistryContract,
			Height:          st.authSendHeight,
			Data:            rotData,
		}); err != nil {
			return "", "", fmt.Sprintf("AuthRegistry.RotateKey(hInc=%d): %v", hInc, err)
		}

		rawAfter, err := st.authCtx.GetStorage(recKey[:])
		if err != nil || len(rawAfter) == 0 {
			return "", "", fmt.Sprintf("load AuthRecord after RotateKey: %v", err)
		}
		afterRec, err := chain.DecodeAuthRecord(rawAfter)
		if err != nil {
			return "", "", fmt.Sprintf("DecodeAuthRecord(after): %v", err)
		}
		return fmt.Sprintf("auth_rot nonce=%d peff=%d", afterRec.RotationNonce, afterRec.PendingEffectiveHeight), "", ""

	case "auth_q":
		if len(args) != 1 {
			return "", "", fmt.Sprintf("auth_q bad args: %v", args)
		}
		hQuery, err := strconv.ParseUint(args[0], 10, 64)
		if err != nil {
			return "", "", fmt.Sprintf("auth_q parse error: %v", args)
		}
		recKey := chain.AuthRecordStorageKey(st.authTargetAddr)
		raw, err := st.authCtx.GetStorage(recKey[:])
		if err != nil {
			return "", "", fmt.Sprintf("auth_q load AuthRecord: %v", err)
		}
		if len(raw) == 0 {
			return "auth_q alg=0 key=0 peff=0 nonce=0", "", ""
		}
		if err := st.ensureFixtures(); err != nil {
			return "auth_q alg=0 key=0 peff=0 nonce=0", fmt.Sprintf("crypto fixture self-test failed: %v", err), ""
		}
		rec, err := chain.DecodeAuthRecord(raw)
		if err != nil {
			return "", "", fmt.Sprintf("auth_q DecodeAuthRecord: %v", err)
		}
		eff := rec.EffectiveAt(hQuery)
		if !eff.HasActiveKey() {
			return fmt.Sprintf("auth_q alg=0 key=0 peff=%d nonce=%d", eff.PendingEffectiveHeight, eff.RotationNonce), "", ""
		}
		wire := eff.ActivePubKeyWire()
		kid, ok := st.fx.keyIDByRaw[string(wire)]
		if !ok {
			return "", "", fmt.Sprintf("auth_q unknown active key wire len=%d alg=%d", len(wire), eff.ActiveAlgId)
		}
		var chk string
		if types.Hash(sha3.Sum256(wire)) != eff.ActivePubKeyHash {
			chk = "EffectiveAt ActivePubKeyHash mismatch against SHA3-256(ActivePubKeyWire)"
		}
		return fmt.Sprintf("auth_q alg=%d key=%d peff=%d nonce=%d",
			eff.ActiveAlgId, kid, eff.PendingEffectiveHeight, eff.RotationNonce), chk, ""

	default:
		return "", "", fmt.Sprintf("unknown pq_consensus command %q", cmd)
	}
}

// -----------------------------------------------------------------------------
// Batched pq_consensus/trace.bend Runner
// -----------------------------------------------------------------------------

type pqConsensusScenario struct {
	name  string
	lines []string
}

func runPQConsensusTraceChunk(runner *bendRunner, cmdLines []string) ([]string, error) {
	tmpDir, err := os.MkdirTemp("", "go-zenon-bend-pq-*")
	if err != nil {
		return nil, fmt.Errorf("mkdirtemp: %w", err)
	}
	defer os.RemoveAll(tmpDir)
	if err := os.Chmod(tmpDir, 0o755); err != nil {
		return nil, fmt.Errorf("chmod temp dir: %w", err)
	}

	cmdPath := filepath.Join(tmpDir, "cmds.txt")
	payload := strings.Join(cmdLines, "\n") + "\n"
	if err := os.WriteFile(cmdPath, []byte(payload), 0o644); err != nil {
		return nil, fmt.Errorf("write commands file: %w", err)
	}

	var cmd *exec.Cmd
	if runner.mode == "native" {
		cmd = exec.Command(runner.bendBin, pqConsensusTraceRelPath, "file", cmdPath)
		cmd.Dir = runner.repoRoot
		cmd.Env = append(os.Environ(), "BEND_NO_TELEMETRY=1")
	} else {
		cmd = exec.Command(
			"docker", "run", "--rm", "--network", "none",
			"-v", runner.repoRoot+":/work:ro",
			"-v", tmpDir+":/bendio:ro",
			runner.image,
			pqConsensusTraceRelPath, "file", "/bendio/cmds.txt",
		)
	}

	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		return nil, fmt.Errorf("bend pq_consensus trace failed (%v): stderr=%q", err, strings.TrimSpace(stderr.String()))
	}

	rawLines := strings.Split(stdout.String(), "\n")
	lines := make([]string, 0, len(cmdLines))
	for _, ln := range rawLines {
		cleaned := strings.TrimSpace(strings.TrimRight(ln, "\r"))
		if cleaned != "" {
			lines = append(lines, cleaned)
		}
	}
	if len(lines) != len(cmdLines) {
		return nil, fmt.Errorf("pq_consensus trace line count mismatch: got %d, want %d (stderr=%q)",
			len(lines), len(cmdLines), strings.TrimSpace(stderr.String()))
	}
	return lines, nil
}

func runPQConsensusScenarios(t *testing.T, runner *bendRunner, scenarios []pqConsensusScenario) (totalSteps int, different int) {
	t.Helper()

	state := newPQConsensusNodeState()
	defer state.close()

	idx := 0
	for idx < len(scenarios) {
		var chunkScenarios []pqConsensusScenario
		var chunkLines []string
		for idx < len(scenarios) {
			sc := scenarios[idx]
			needed := 1 + len(sc.lines)
			if len(chunkScenarios) > 0 && len(chunkLines)+needed > maxPQConsensusBatchLines {
				break
			}
			chunkScenarios = append(chunkScenarios, sc)
			chunkLines = append(chunkLines, "reset_all")
			chunkLines = append(chunkLines, sc.lines...)
			idx++
		}

		modelLines, err := runPQConsensusTraceChunk(runner, chunkLines)
		if err != nil {
			emitUnreadable(t, chunkScenarios[0].name, err.Error())
			different += len(chunkScenarios)
			totalSteps += len(chunkLines)
			continue
		}

		cursor := 0
		for _, sc := range chunkScenarios {
			scDiff := false

			resetModel := modelLines[cursor]
			cursor++
			resetNode, resetChk, resetUnr := state.evalLine("reset_all")
			if resetUnr != "" {
				emitUnreadable(t, sc.name, resetUnr)
				scDiff = true
			} else if resetNode != resetModel {
				emitDiff(t, sc.name, resetNode, resetModel)
				scDiff = true
			}
			if resetChk != "" {
				emitCheck(t, sc.name, 0, resetChk)
				scDiff = true
			}

			for stepIdx, line := range sc.lines {
				modelLine := modelLines[cursor]
				cursor++
				totalSteps++

				nodeLine, checkErr, unreadableErr := state.evalLine(line)
				if unreadableErr != "" {
					emitUnreadable(t, sc.name, unreadableErr)
					scDiff = true
					continue
				}
				if nodeLine != modelLine {
					emitDiff(t, sc.name, nodeLine, modelLine)
					scDiff = true
				}
				if checkErr != "" {
					emitCheck(t, sc.name, stepIdx+1, checkErr)
					scDiff = true
				}
			}
			if scDiff {
				different++
			}
		}
	}
	return totalSteps, different
}

// -----------------------------------------------------------------------------
// Written + Randomized Scenarios
// -----------------------------------------------------------------------------

func writtenPQConsensusScenarios() []pqConsensusScenario {
	return []pqConsensusScenario{
		{
			name: "bound_digest_anti_stripping_and_splicing",
			lines: []string{
				"bound 129 129 0 0 42 42 99",
				"bound 129 0 0 0 42 42 99",
				"bound 129 1 0 0 42 42 99",
				"bound 129 129 0 0 42 43 99",
				"bound 1 1 0 1 42 42 99",
				"bound 2 3 2 2 10 10 55",
			},
		},
		{
			name: "witness_plasma_all_suites_and_stark",
			lines: []string{
				"wplasma 0 0 0 1 0 0",
				"wplasma 1 1 1 1 0 0",
				"wplasma 1 0 0 0 0 0",
				"wplasma 1 0 0 1 0 0",
				"wplasma 1 0 1 0 0 0",
				"wplasma 1 0 1 1 0 0",
				"wplasma 1 0 1 1 1 0",
				"wplasma 1 0 2 1 0 0",
				"wplasma 1 0 3 1 0 0",
				"wplasma 1 0 129 1 0 0",
				"wplasma 1 0 1 1 0 4096",
			},
		},
		{
			name: "spork_mask_64_downward_closure",
			lines: []string{
				"sporkmask 0 0 0 0 0 0 0",
				"sporkmask 31 0 0 0 0 0 0",
				"sporkmask 31 0 1 0 0 0 0",
				"sporkmask 31 0 0 1 0 0 0",
				"sporkmask 31 0 0 0 1 0 0",
				"sporkmask 31 0 0 0 0 1 0",
				"sporkmask 31 0 0 0 0 0 1",
				"sporkmask 7 1 1 0 0 0 1",
			},
		},
		{
			name: "h_inc_sunset_rejects_classical_and_hybrid",
			lines: []string{
				"sunset 0 5 6 2 0",
				"sunset 0 5 6 2 129",
				"sunset 1 5 4 2 0",
				"sunset 1 5 4 2 129",
				"sunset 1 5 5 2 0",
				"sunset 1 5 5 2 129",
				"sunset 1 5 5 2 1",
				"sunset 1 5 5 2 2",
				"sunset 1 5 5 2 3",
				"sunset 1 5 8 4 0",
				"sunset 1 5 8 4 129",
				"sunset 1 5 8 4 1 129", // post-sunset UpgradeHybridToPureMLDSA44 exemption admitted!
				"sunset 1 5 8 4 1 0",   // post-sunset 0x00 Ed25519 still rejected even targeting AuthRegistry!
				"sunset 1 5 8 4 1",
			},
		},
		{
			name: "pillar_d0_unique_active_stake_and_revoke",
			lines: []string{
				"pillar_reg 1 10",
				"pillar_reg 2 10",
				"pillar_reg 1 20",
				"pillar_reg 2 20",
				"pillar_rev 1",
				"pillar_reg 3 10",
				"pillar_reg 4 10",
			},
		},
		{
			name: "spork_d2_85pct_two_epoch_and_sunset_gov",
			lines: []string{
				"gate_d2 0 0 8500 10000 8500 10000 8500 10000",
				"gate_d2 0 0 8499 10000 9000 10000 9000 10000",
				"gate_d2 0 0 9000 10000 8499 10000 9000 10000",
				"gate_d2 0 0 9000 10000 9000 10000 8499 10000",
				"gate_d2 0 0 84 100 90 100 90 100",
				"gate_d2 1 0 9000 10000 9000 10000 9000 10000",
				"gate_d2 1 1 9000 10000 9000 10000 9000 10000",
				"gate_d2 0 1 0 0 9000 10000 9000 10000",
			},
		},
		{
			name: "smtv1_domain_separation_and_excluded_keys",
			lines: []string{
				"smtv1_dom 0 1",
				"smtv1_dom 10 20",
				"smtv1_dom 999 999",
				"smtv1_key 1 0 0 0",
				"smtv1_key 1 3 1 4",
				"smtv1_key 0 0 0 0",
				"smtv1_key 0 1 0 0",
				"smtv1_key 0 2 0 0",
				"smtv1_key 0 3 1 0",
				"smtv1_key 0 3 1 1",
				"smtv1_key 0 3 1 2",
				"smtv1_key 0 3 1 4",
				"smtv1_key 0 3 1 6",
				"smtv1_key 0 4 0 0",
				"smtv1_key 0 5 0 0",
				"smtv1_key 0 8 0 0",
				"smtv1_key 0 9 0 0",
			},
		},
		{
			name: "auth_registry_h_inc_plus_1_promotion",
			lines: []string{
				"auth_q 10",
				"auth_rot 50 1 2",
				"auth_q 50",
				"auth_q 51",
				"auth_rot 55 2 3",
				"auth_q 55",
				"auth_q 56",
				"auth_rot 60 129 4",
				"auth_q 60",
				"auth_q 61",
			},
		},
	}
}

func randomPQConsensusScenarios(count int, seed int64) []pqConsensusScenario {
	if count <= 0 {
		return nil
	}
	rng := rand.New(rand.NewSource(seed))
	algs := []uint8{0, 1, 2, 3, 129}
	rotAlgs := []uint8{1, 2, 129}
	closedP0 := []uint64{0, 1, 3, 7, 8, 9, 11, 15, 16, 17, 19, 23, 24, 25, 27, 31}

	out := make([]pqConsensusScenario, 0, count)
	for i := 0; i < count; i++ {
		var lines []string
		a1 := algs[rng.Intn(len(algs))]
		a2 := algs[rng.Intn(len(algs))]
		lines = append(lines, fmt.Sprintf("bound %d %d %d %d %d %d %d",
			a1, a2, rng.Intn(4), rng.Intn(4), rng.Intn(5), rng.Intn(5), 1+rng.Intn(50)))

		wpAlg := algs[rng.Intn(len(algs))]
		starkB := uint64(0)
		if rng.Intn(3) == 0 {
			starkB = uint64(128 + rng.Intn(4096))
		}
		lines = append(lines, fmt.Sprintf("wplasma %d %d %d %d %d %d",
			rng.Intn(2), rng.Intn(2), wpAlg, rng.Intn(2), rng.Intn(2), starkB))

		p0 := closedP0[rng.Intn(len(closedP0))]
		lines = append(lines, fmt.Sprintf("sporkmask %d %d %d %d %d %d %d",
			p0, rng.Intn(2), rng.Intn(2), rng.Intn(2), rng.Intn(2), rng.Intn(2), rng.Intn(2)))

		hSun := uint64(4 + rng.Intn(4))
		hInc := uint64(3 + rng.Intn(6))
		maH := uint64(2 + rng.Intn(3))
		lines = append(lines, fmt.Sprintf("sunset %d %d %d %d %d",
			rng.Intn(2), hSun, hInc, maH, algs[rng.Intn(len(algs))]))

		n1 := 1 + rng.Intn(4)
		n2 := 1 + rng.Intn(4)
		s1 := 1 + rng.Intn(3)
		s2 := 1 + rng.Intn(3)
		lines = append(lines,
			fmt.Sprintf("pillar_reg %d %d", n1, s1),
			fmt.Sprintf("pillar_reg %d %d", n2, s2),
			fmt.Sprintf("pillar_rev %d", n1),
			fmt.Sprintf("pillar_reg %d %d", n2+5, s1),
		)

		att2 := 80 + rng.Intn(16)
		att1 := 80 + rng.Intn(16)
		attL := 80 + rng.Intn(16)
		lines = append(lines, fmt.Sprintf("gate_d2 %d %d %d 100 %d 100 %d 100",
			rng.Intn(2), rng.Intn(2), att2, att1, attL))

		lines = append(lines,
			fmt.Sprintf("smtv1_dom %d %d", 1+rng.Intn(100), 1+rng.Intn(100)),
			fmt.Sprintf("smtv1_key %d %d %d %d", rng.Intn(2), rng.Intn(10), rng.Intn(2), rng.Intn(8)),
		)

		hRot1 := uint64(10 + rng.Intn(10))
		ra1 := rotAlgs[rng.Intn(len(rotAlgs))]
		rk1 := uint64(2 + rng.Intn(4))
		hRot2 := hRot1 + 1 + uint64(rng.Intn(5))
		ra2 := rotAlgs[rng.Intn(len(rotAlgs))]
		rk2 := uint64(2 + rng.Intn(4))
		lines = append(lines,
			fmt.Sprintf("auth_rot %d %d %d", hRot1, ra1, rk1),
			fmt.Sprintf("auth_q %d", hRot1),
			fmt.Sprintf("auth_q %d", hRot1+1),
			fmt.Sprintf("auth_rot %d %d %d", hRot2, ra2, rk2),
			fmt.Sprintf("auth_q %d", hRot2),
			fmt.Sprintf("auth_q %d", hRot2+1),
		)

		out = append(out, pqConsensusScenario{
			name:  fmt.Sprintf("random_%03d", i),
			lines: lines,
		})
	}
	return out
}

// TestBendPQConsensus runs Step 4 (written + BEND_RANDOM differential scenarios)
// and Step 5 (with BEND_RANDOM=0 under go test -overlay fault injection) comparing
// real production PQ cryptography, WitnessPlasma, SporkMask64, H_inc sunset verifier,
// Pillar D-0, Spork D-2 85% gate, smt-v1 D-1, and AuthRegistry H_inc+1 against
// test/bend/pq_consensus/trace.bend.
func TestBendPQConsensus(t *testing.T) {
	runner, err := newBendRunner()
	if err != nil {
		emitUnreadable(t, "setup", err.Error())
		return
	}

	randomCount, err := parseEnvInt("BEND_RANDOM", defaultRandomCount)
	if err != nil || randomCount < 0 {
		emitUnreadable(t, "setup", fmt.Sprintf("invalid BEND_RANDOM: %v", err))
		return
	}
	seed, err := parseEnvInt64("BEND_SEED", pqConsensusDefaultRandomSeed)
	if err != nil {
		emitUnreadable(t, "setup", fmt.Sprintf("invalid BEND_SEED: %v", err))
		return
	}

	scenarios := writtenPQConsensusScenarios()
	scenarios = append(scenarios, randomPQConsensusScenarios(randomCount, seed)...)

	steps, diff := runPQConsensusScenarios(t, runner, scenarios)
	t.Logf("pq_consensus differential: scenarios=%d steps=%d different=%d (mode=%s random=%d seed=%d)",
		len(scenarios), steps, diff, runner.mode, randomCount, seed)
}

// -----------------------------------------------------------------------------
// Step 6: Sharded Exhaustive Sequence Enumeration (TestBendPQConsensusExhaustive)
// -----------------------------------------------------------------------------

type pqExState struct {
	step   uint64
	nextID uint64
	authH  uint64
}

type pqExAction struct {
	name  string
	build func(st pqExState) ([]string, pqExState)
}

func pqConsensusAlphabet() []pqExAction {
	return []pqExAction{
		{
			name: "bound_chk",
			build: func(st pqExState) ([]string, pqExState) {
				st.step++
				a2 := uint64(0)
				if st.step%2 == 0 {
					a2 = 129
				}
				return []string{
					fmt.Sprintf("bound 129 %d 0 %d 42 %d 99", a2, st.step%2, 42+(st.step%2)),
				}, st
			},
		},
		{
			name: "wplasma_chk",
			build: func(st pqExState) ([]string, pqExState) {
				st.step++
				algs := []uint64{0, 1, 2, 3, 129}
				alg := algs[st.step%uint64(len(algs))]
				return []string{
					fmt.Sprintf("wplasma 1 0 %d %d %d %d", alg, st.step%2, (st.step+1)%2, (st.step%2)*512),
				}, st
			},
		},
		{
			name: "sporkmask_chk",
			build: func(st pqExState) ([]string, pqExState) {
				st.step++
				return []string{
					fmt.Sprintf("sporkmask 31 %d %d 0 %d %d %d",
						st.step%2, (st.step/2)%2, st.step%2, (st.step+1)%2, st.step%2),
				}, st
			},
		},
		{
			name: "sunset_chk",
			build: func(st pqExState) ([]string, pqExState) {
				st.step++
				algs := []uint64{0, 1, 2, 129}
				alg := algs[st.step%uint64(len(algs))]
				hInc := 4 + (st.step % 3) // 4, 5, 6 around hSunset=5
				return []string{
					fmt.Sprintf("sunset 1 5 %d 2 %d", hInc, alg),
				}, st
			},
		},
		{
			name: "pillar_reg_same",
			build: func(st pqExState) ([]string, pqExState) {
				st.step++
				st.nextID++
				return []string{
					fmt.Sprintf("pillar_reg %d 1", st.nextID),
				}, st
			},
		},
		{
			name: "pillar_rev_and_reg",
			build: func(st pqExState) ([]string, pqExState) {
				st.step++
				revID := st.nextID
				if revID == 0 {
					revID = 1
				}
				st.nextID++
				return []string{
					fmt.Sprintf("pillar_rev %d", revID),
					fmt.Sprintf("pillar_reg %d 1", st.nextID),
				}, st
			},
		},
		{
			name: "gate_d2_chk",
			build: func(st pqExState) ([]string, pqExState) {
				st.step++
				att := 84 + (st.step % 3) // 84, 85, 86
				return []string{
					fmt.Sprintf("gate_d2 %d %d %d 100 90 100 90 100", st.step%2, (st.step+1)%2, att),
				}, st
			},
		},
		{
			name: "smtv1_chk",
			build: func(st pqExState) ([]string, pqExState) {
				st.step++
				return []string{
					fmt.Sprintf("smtv1_dom %d %d", st.step, st.step+1),
					fmt.Sprintf("smtv1_key %d 3 1 %d", st.step%2, st.step%5),
				}, st
			},
		},
		{
			name: "auth_rot_promote",
			build: func(st pqExState) ([]string, pqExState) {
				st.step++
				if st.authH < 10 {
					st.authH = 10
				} else {
					st.authH += 2
				}
				algs := []uint64{1, 2, 129}
				alg := algs[st.step%uint64(len(algs))]
				kid := 2 + (st.step % 4)
				return []string{
					fmt.Sprintf("auth_rot %d %d %d", st.authH, alg, kid),
					fmt.Sprintf("auth_q %d", st.authH),
					fmt.Sprintf("auth_q %d", st.authH+1),
				}, st
			},
		},
	}
}

func buildPQConsensusExhaustiveShard(alphabet []pqExAction, depth, totalShards, shard int) ([]pqConsensusScenario, string) {
	var scenarios []pqConsensusScenario
	hasher := sha256.New()
	seqIdx := 0

	var dfs func(targetLen int, path []int)
	dfs = func(targetLen int, path []int) {
		if len(path) == targetLen {
			idx := seqIdx
			seqIdx++
			if idx%totalShards != shard {
				return
			}
			names := make([]string, len(path))
			var lines []string
			st := pqExState{}
			for i, actIdx := range path {
				act := alphabet[actIdx]
				names[i] = act.name
				var stepLines []string
				stepLines, st = act.build(st)
				lines = append(lines, stepLines...)
			}
			seqName := strings.Join(names, "/")
			hasher.Write([]byte(seqName))
			hasher.Write([]byte{'\n'})
			scenarios = append(scenarios, pqConsensusScenario{
				name:  seqName,
				lines: lines,
			})
			return
		}
		for i := range alphabet {
			dfs(targetLen, append(path, i))
		}
	}

	for length := 1; length <= depth; length++ {
		dfs(length, make([]int, 0, length))
	}
	return scenarios, hex.EncodeToString(hasher.Sum(nil))
}

// TestBendPQConsensusExhaustive runs Step 6 sharded exhaustive sequence comparison
// up to BEND_DEPTH across BEND_SHARDS shards, emitting the exact summary line
// validated by test/bend/summary.py.
func TestBendPQConsensusExhaustive(t *testing.T) {
	depth, err := parseEnvInt("BEND_DEPTH", 0)
	if err != nil || depth < 0 {
		emitUnreadable(t, "exhaustive-setup", fmt.Sprintf("invalid BEND_DEPTH: %v", err))
		return
	}
	if depth == 0 {
		return
	}

	totalShards, err := parseEnvInt("BEND_SHARDS", 1)
	if err != nil || totalShards <= 0 {
		emitUnreadable(t, "exhaustive-setup", fmt.Sprintf("invalid BEND_SHARDS: %v", err))
		return
	}
	shard, err := parseEnvInt("BEND_SHARD", 0)
	if err != nil || shard < 0 || shard >= totalShards {
		emitUnreadable(t, "exhaustive-setup", fmt.Sprintf("invalid BEND_SHARD=%d for BEND_SHARDS=%d", shard, totalShards))
		return
	}

	runner, err := newBendRunner()
	if err != nil {
		emitUnreadable(t, "exhaustive-setup", err.Error())
		return
	}

	alphabet := pqConsensusAlphabet()
	scenarios, namesDigest := buildPQConsensusExhaustiveShard(alphabet, depth, totalShards, shard)
	steps, diff := runPQConsensusScenarios(t, runner, scenarios)

	fmt.Printf("exhaustive: test=%s shard=%d/%d depth=%d steps=%d compared=%d names=%s different=%d\n",
		t.Name(), shard, totalShards, depth, steps, len(scenarios), namesDigest, diff)
}
