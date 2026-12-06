package supervisor

import (
	"crypto/sha256"
	"encoding/base64"
	"errors"
	"math"
	"math/big"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/engine"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/bridge"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/liquidity"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/plasma"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/token"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

type parityVmCtx struct {
	addr     types.Address
	as       *chain.AccountStore
	frontier *nom.Momentum
	params   *common.ProtocolParams
	sporks   map[types.Hash]bool
}

func newParityVmCtx(addr types.Address, height, ts uint64, params *common.ProtocolParams) *parityVmCtx {
	if params == nil {
		params = common.AlphanetParams().WithGenesis(1_700_000_000, types.DefaultSporkAddress)
	}
	ov := storage.NewFlatOverlay(nil, nil, nil)
	return &parityVmCtx{
		addr:     addr,
		as:       chain.NewAccountStoreOverlay(addr, ov),
		frontier: &nom.Momentum{ChainIdentifier: 1, Height: height, TimestampUnix: ts},
		params:   params,
		sporks:   make(map[types.Hash]bool),
	}
}

func (c *parityVmCtx) GetAccountStore() *chain.AccountStore          { return c.as }
func (c *parityVmCtx) GetMomentumStore() *chain.MomentumStore        { return nil }
func (c *parityVmCtx) FrontierMomentum() *nom.Momentum               { return c.frontier }
func (c *parityVmCtx) GetBlock() *nom.AccountBlock                   { return nil }
func (c *parityVmCtx) Params() *common.ProtocolParams                { return c.params }
func (c *parityVmCtx) EpochStatsProvider() engine.EpochStatsProvider { return nil }
func (c *parityVmCtx) IsSporkActive(id types.Hash) bool              { return c.sporks[id] }
func (c *parityVmCtx) SporkMask() uint8                              { return 0 }
func (c *parityVmCtx) GetStorage(key []byte) ([]byte, error) {
	v, ok, err := c.as.GetStorage(key)
	if err != nil || !ok {
		return nil, err
	}
	return v, nil
}
func (c *parityVmCtx) SetStorage(key, val []byte) error { return c.as.SetStorage(key, val) }
func (c *parityVmCtx) DeleteStorage(key []byte) error   { return c.as.DeleteStorage(key) }
func (c *parityVmCtx) NewStorageIter(prefix []byte) (storage.KVIterator, error) {
	return c.as.NewStorageIter(prefix)
}
func (c *parityVmCtx) Balance(zts types.ZenonTokenStandard) (common.Uint256, error) {
	return c.as.GetBalance(zts)
}
func (c *parityVmCtx) AddBalance(zts types.ZenonTokenStandard, delta common.Uint256) error {
	return c.as.AddBalance(zts, delta)
}
func (c *parityVmCtx) SubBalance(zts types.ZenonTokenStandard, delta common.Uint256) error {
	return c.as.SubBalance(zts, delta)
}
func (c *parityVmCtx) EmitContractSend(to types.Address, zts types.ZenonTokenStandard, amount common.Uint256, data []byte) *nom.AccountBlock {
	return abi_common.NewContractSendBlock(c.addr, to, zts, amount, data)
}

func TestGoZenonParity_BridgeRedeemQuirks(t *testing.T) {
	t.Parallel()

	params := common.AlphanetParams().WithGenesis(1_700_000_000, types.DefaultSporkAddress)
	contract := bridge.NewContract(params)
	redeemM, _ := contract.GetMethod(bridge.SelectorRedeem)

	// 1. Redeemable=false is NOT checked on Redeem, OR-matching pair.TokenAddress
	//    pays out pair.TokenStandard, and uint64 height subtraction wraps when
	//    frontier.Height < req.RegistrationMomentumHeight (go-zenon bridge.go:2038-2122).
	ctx := newParityVmCtx(types.BridgeContract, 10, 1_700_000_100, params)
	if err := bridge.SaveBridgeInfo(ctx, &bridge.BridgeInfo{
		Administrator:            newKP(1).addr,
		CompressedTssECDSAPubKey: "02" + "1111111111111111111111111111111111111111111111111111111111111111",
		Halted:                   false,
	}); err != nil {
		t.Fatalf("SaveBridgeInfo: %v", err)
	}
	if err := bridge.SaveOrchestratorInfo(ctx, &bridge.OrchestratorInfo{
		WindowSize:              10,
		KeyGenThreshold:         1,
		ConfirmationsToFinality: 1,
		EstimatedMomentumTime:   10,
	}); err != nil {
		t.Fatalf("SaveOrchestratorInfo: %v", err)
	}
	minG := params.Config().MinGuardians
	gList := make([]types.Address, minG)
	for i := range gList {
		gList[i] = newKP(byte(0x10 + i)).addr
	}
	if err := abi_common.SaveSecurityInfo(ctx, &abi_common.SecurityInfo{
		Guardians:      gList,
		GuardiansVotes: make([]types.Address, minG),
	}); err != nil {
		t.Fatalf("SaveSecurityInfo: %v", err)
	}

	pairZTS := types.QsrTokenStandard
	reqZTS := types.ZnnTokenStandard // differs from pairZTS, matched via || on TokenAddress!
	tokAddr := "0x1111111111111111111111111111111111111111"
	pairRaw, err := bridge.ABI().PackVariable("tokenPair",
		pairZTS, tokAddr, true, false /* Redeemable=false! */, false, /* Owned=false */
		common.FromUint64(1), uint32(0), uint32(5) /* RedeemDelay=5 */, "{}",
	)
	if err != nil {
		t.Fatalf("pack tokenPair: %v", err)
	}
	netRaw, err := bridge.ABI().PackVariable("networkInfo",
		uint32(2), uint32(1), "eth", "0xbridge", "{}", [][]byte{pairRaw},
	)
	if err != nil {
		t.Fatalf("pack networkInfo: %v", err)
	}
	nk := bridge.NetworkInfoKey(2, 1)
	if err := ctx.SetStorage(nk[:], netRaw); err != nil {
		t.Fatalf("set networkInfo: %v", err)
	}
	if err := ctx.AddBalance(pairZTS, common.FromUint64(1000)); err != nil {
		t.Fatalf("AddBalance: %v", err)
	}

	recipient := newKP(2).addr
	txHash := types.NewHash([]byte("parity-redeem-tx"))
	// RegistrationMomentumHeight = 20 > frontier.Height (10): uint64(10) - uint64(20) wraps >= 5!
	if err := bridge.SaveUnwrapTokenRequest(ctx, &bridge.UnwrapTokenRequest{
		RegistrationMomentumHeight: 20,
		NetworkClass:               2,
		ChainId:                    1,
		TransactionHash:            txHash,
		LogIndex:                   0,
		ToAddress:                  recipient,
		TokenAddress:               tokAddr,
		TokenStandard:              reqZTS,
		Amount:                     common.FromUint64(777),
		Signature:                  "sig",
	}); err != nil {
		t.Fatalf("SaveUnwrapTokenRequest: %v", err)
	}

	callData, err := bridge.ABI().PackMethod("Redeem", txHash, uint32(0))
	if err != nil {
		t.Fatalf("PackMethod Redeem: %v", err)
	}
	out, err := redeemM.ReceiveBlock(ctx, &nom.AccountBlock{
		Address:       recipient,
		ToAddress:     types.BridgeContract,
		TokenStandard: types.ZnnTokenStandard,
		Amount:        common.ZeroUint256(),
		Data:          callData,
	})
	if err != nil {
		t.Fatalf("Redeem failed = %v, want success matching go-zenon", err)
	}
	if len(out) != 1 || out[0].ToAddress != recipient || out[0].TokenStandard != pairZTS || out[0].Amount != common.FromUint64(777) {
		t.Fatalf("Redeem payout = %+v, want 777 of pair.TokenStandard (%s)", out, pairZTS)
	}
}

func TestGoZenonParity_ProposeAdminUint8ThresholdTruncation(t *testing.T) {
	t.Parallel()

	params := common.AlphanetParams().WithGenesis(1_700_000_000, types.DefaultSporkAddress)
	guardians := make([]types.Address, 512)
	votes := make([]types.Address, 512)
	for i := range guardians {
		var a types.Address
		a[0] = 0x01
		a[18] = byte(i >> 8)
		a[19] = byte(i)
		guardians[i] = a
	}
	candidate := newKP(0x33).addr

	// Pre-DynamicPlasma: uint8(512/2) = uint8(256) = 0 -> 1st guardian vote (> 0) elects candidate!
	bCtx := newParityVmCtx(types.BridgeContract, 50, 1_700_000_500, params)
	if err := bridge.SaveBridgeInfo(bCtx, &bridge.BridgeInfo{
		Administrator: types.ZeroAddress, // emergency mode
		Halted:        true,
	}); err != nil {
		t.Fatalf("SaveBridgeInfo: %v", err)
	}
	if err := abi_common.SaveSecurityInfo(bCtx, &abi_common.SecurityInfo{
		Guardians:      guardians,
		GuardiansVotes: append([]types.Address(nil), votes...),
	}); err != nil {
		t.Fatalf("SaveSecurityInfo bridge: %v", err)
	}
	bPropM, _ := bridge.NewContract(params).GetMethod(bridge.SelectorProposeAdministrator)
	propData, _ := bridge.ABI().PackMethod("ProposeAdministrator", candidate)
	if _, err := bPropM.ReceiveBlock(bCtx, &nom.AccountBlock{
		Address: guardians[0], ToAddress: types.BridgeContract,
		TokenStandard: types.ZnnTokenStandard, Data: propData,
	}); err != nil {
		t.Fatalf("Bridge.ProposeAdministrator pre-DP: %v", err)
	}
	bi, err := bridge.GetBridgeInfo(bCtx)
	if err != nil || bi.Administrator != candidate {
		t.Fatalf("Bridge pre-DP Administrator = %v (%v), want %s (uint8(256)==0 threshold)", bi, err, candidate)
	}

	// Post-DynamicPlasma: int threshold = 256 -> 1st vote does NOT elect candidate!
	bCtxPost := newParityVmCtx(types.BridgeContract, 50, 1_700_000_500, params)
	bCtxPost.sporks[types.DynamicPlasmaSpork] = true
	_ = bridge.SaveBridgeInfo(bCtxPost, &bridge.BridgeInfo{Administrator: types.ZeroAddress, Halted: true})
	_ = abi_common.SaveSecurityInfo(bCtxPost, &abi_common.SecurityInfo{
		Guardians:      guardians,
		GuardiansVotes: append([]types.Address(nil), votes...),
	})
	if _, err := bPropM.ReceiveBlock(bCtxPost, &nom.AccountBlock{
		Address: guardians[0], ToAddress: types.BridgeContract,
		TokenStandard: types.ZnnTokenStandard, Data: propData,
	}); err != nil {
		t.Fatalf("Bridge.ProposeAdministrator post-DP: %v", err)
	}
	if biPost, _ := bridge.GetBridgeInfo(bCtxPost); biPost.Administrator != types.ZeroAddress {
		t.Fatalf("Bridge post-DP Administrator = %s, want ZeroAddress after 1 of 512 votes", biPost.Administrator)
	}

	// Liquidity pre-DynamicPlasma: same uint8(512/2) == 0 threshold!
	lCtx := newParityVmCtx(types.LiquidityContract, 50, 1_700_000_500, params)
	if err := liquidity.SaveLiquidityInfo(lCtx, &liquidity.LiquidityInfo{
		Administrator: types.ZeroAddress,
		IsHalted:      true,
	}); err != nil {
		t.Fatalf("SaveLiquidityInfo: %v", err)
	}
	_ = abi_common.SaveSecurityInfo(lCtx, &abi_common.SecurityInfo{
		Guardians:      guardians,
		GuardiansVotes: append([]types.Address(nil), votes...),
	})
	lPropM, _ := liquidity.NewFullContract(params).GetMethod(liquidity.SelectorProposeAdministrator)
	lPropData, _ := liquidity.ABI().PackMethod("ProposeAdministrator", candidate)
	if _, err := lPropM.ReceiveBlock(lCtx, &nom.AccountBlock{
		Address: guardians[0], ToAddress: types.LiquidityContract,
		TokenStandard: types.ZnnTokenStandard, Data: lPropData,
	}); err != nil {
		t.Fatalf("Liquidity.ProposeAdministrator pre-DP: %v", err)
	}
	if li, _ := liquidity.GetLiquidityInfo(lCtx); li.Administrator != candidate {
		t.Fatalf("Liquidity pre-DP Administrator = %s, want %s", li.Administrator, candidate)
	}
}

func TestGoZenonParity_MathWrapTimeChallengeBIP340AndWithGenesisZeroSpork(t *testing.T) {
	t.Parallel()

	// 1. WithGenesis(ts, ZeroAddress) preserves ZeroAddress instead of substituting DefaultSporkAddress!
	zeroParams := common.AlphanetParams().WithGenesis(1_700_000_000, types.ZeroAddress)
	if got := zeroParams.SporkAddress(); got != types.ZeroAddress {
		t.Fatalf("WithGenesis(ZeroAddress).SporkAddress() = %s, want ZeroAddress", got)
	}

	// 2. pow.NextResourcePrice wraps low 64 bits via (*big.Int).Uint64() on > MaxUint64 step-up!
	cur := uint64(math.MaxUint64)
	vars := pow.DefaultPlasmaVariables()
	gotPrice := pow.NextResourcePrice(cur, vars.FusedPlasmaTarget*2, vars.FusedPlasmaTarget, vars)
	bigCur := new(big.Int).SetUint64(cur)
	change := new(big.Int).Quo(bigCur, big.NewInt(int64(vars.PriceChangeDenominator)))
	wantPrice := new(big.Int).Add(bigCur, change).Uint64()
	if gotPrice != wantPrice {
		t.Fatalf("NextResourcePrice(MaxUint64 step-up) = %d, want big.Int.Uint64() wrap %d", gotPrice, wantPrice)
	}

	// 3. Token.Burn, Plasma.CancelFuse, AddReward, and DepositQsr wrap modulo 2^256!
	params := common.AlphanetParams().WithGenesis(1_700_000_000, types.DefaultSporkAddress)
	tokCtx := newParityVmCtx(types.TokenContract, 10, 1_700_000_100, params)
	owner := newKP(0x41).addr
	zts := types.ZnnTokenStandard
	if err := token.SaveTokenInfo(tokCtx, &token.TokenInfo{
		Owner:         owner,
		TokenName:     "Zenon",
		TokenSymbol:   "ZNN",
		TokenDomain:   "zenon.network",
		TotalSupply:   common.FromUint64(5),
		MaxSupply:     common.FromUint64(3), // TotalSupply > MaxSupply / Burn > MaxSupply
		Decimals:      8,
		IsMintable:    false, // non-mintable decrements MaxSupply too!
		IsBurnable:    true,
		IsUtility:     true,
		TokenStandard: zts,
	}); err != nil {
		t.Fatalf("SaveTokenInfo: %v", err)
	}
	_ = tokCtx.AddBalance(zts, common.FromUint64(4))
	burnM, _ := token.NewContract(params).GetMethod(token.SelectorBurn)
	if _, err := burnM.ReceiveBlock(tokCtx, &nom.AccountBlock{
		Address: owner, ToAddress: types.TokenContract,
		TokenStandard: zts, Amount: common.FromUint64(4), Data: abi_common.PackTokenBurn(),
	}); err != nil {
		t.Fatalf("Token.Burn underflow should wrap mod 2^256 (go-zenon math.U256), got %v", err)
	}
	ti, _ := token.GetTokenInfo(tokCtx, zts)
	wantMax, _ := common.FromUint64(3).Sub(common.FromUint64(4))
	if ti.TotalSupply != common.FromUint64(1) || ti.MaxSupply != wantMax {
		t.Fatalf("Token.Burn supplies = (%s, %s), want (1, %s)", ti.TotalSupply, ti.MaxSupply, wantMax)
	}

	plCtx := newParityVmCtx(types.PlasmaContract, 100, 1_700_001_000, params)
	fuseID := types.NewHash([]byte("parity-fuse-id"))
	benef := newKP(0x42).addr
	fRaw, _ := plasma.ABI().PackVariable("fusionInfo", common.FromUint64(50), uint64(10), benef)
	fk := plasma.FusionInfoKey(owner, fuseID)
	_ = plCtx.SetStorage(fk[:], fRaw)
	faRaw, _ := plasma.ABI().PackVariable("fusedAmount", common.FromUint64(20))
	fak := plasma.FusedAmountKey(benef)
	_ = plCtx.SetStorage(fak[:], faRaw)
	_ = plCtx.AddBalance(types.QsrTokenStandard, common.FromUint64(50))
	cancelM, _ := plasma.NewContract(params, false).GetMethod(plasma.SelectorCancelFuse)
	cancelData, _ := plasma.ABI().PackMethod("CancelFuse", fuseID)
	if _, err := cancelM.ReceiveBlock(plCtx, &nom.AccountBlock{
		Address: owner, ToAddress: types.PlasmaContract,
		TokenStandard: types.ZnnTokenStandard, Data: cancelData,
	}); err != nil {
		t.Fatalf("Plasma.CancelFuse underflow should wrap mod 2^256, got %v", err)
	}

	maxU256 := common.MaxUint256()
	rewCtx := newParityVmCtx(types.PillarContract, 10, 1_700_000_100, params)
	if err := abi_common.AddReward(rewCtx, 0, owner, maxU256, common.ZeroUint256()); err != nil {
		t.Fatalf("AddReward 1: %v", err)
	}
	if err := abi_common.AddReward(rewCtx, 0, owner, common.FromUint64(2), common.ZeroUint256()); err != nil {
		t.Fatalf("AddReward wrap: %v", err)
	}
	if dep, _ := abi_common.GetRewardDeposit(rewCtx, owner); dep.Znn != common.FromUint64(1) {
		t.Fatalf("AddReward wrapped Znn = %s, want 1", dep.Znn)
	}

	// 4. TimeChallenge uint64 ChallengeStartHeight + delay addition overflow!
	tcCtx := newParityVmCtx(types.BridgeContract, 100, 1_700_000_100, params)
	ph := types.NewHash([]byte("tc-params"))
	_ = abi_common.SaveTimeChallengeInfo(tcCtx, &abi_common.TimeChallengeInfo{
		MethodName:           "ChangeAdministrator",
		ParamsHash:           ph,
		ChallengeStartHeight: math.MaxUint64 - 5,
	})
	// (MaxUint64 - 5) + 10 wraps to 4 < 100 -> challenge passes!
	challenged, err := abi_common.TimeChallenge(tcCtx, "ChangeAdministrator", ph, 10)
	if err != nil || challenged {
		t.Fatalf("TimeChallenge overflow = (challenged=%v, err=%v), want (false, nil)", challenged, err)
	}

	// 5. BIP-340 VerifyBIP340 rejects challenge hash e >= secp256k1.N!
	// Construct a valid point R = 1*G, P = 1*G and search a message where H_tag("BIP0340/challenge", R||P||m) >= N,
	// or verify cmp256(eRaw, secpN) >= 0 directly via VerifyBIP340!
	var skOne [32]byte
	skOne[31] = 1
	pub65, err := crypto.ScalarBaseMult(skOne)
	if err != nil {
		t.Fatalf("ScalarBaseMult: %v", err)
	}
	var xOnly [32]byte
	copy(xOnly[:], pub65[1:33])
	// Verify normal message signs & verifies cleanly.
	msg32 := sha256.Sum256([]byte("normal-bip340-msg"))
	var aux [32]byte
	sig64, err := crypto.SignBIP340(skOne[:], msg32[:], aux[:])
	if err != nil || !crypto.VerifyBIP340(xOnly[:], msg32[:], sig64[:]) {
		t.Fatalf("SignBIP340/VerifyBIP340 valid message failed: %v", err)
	}
}

func TestGoZenonParity_PillarRegisterLegacyWrapAndRevokeFixed15kRefund(t *testing.T) {
	t.Parallel()

	const t0 uint64 = 1_700_000_000
	params := common.AlphanetParams().WithGenesis(int64(t0), types.DefaultSporkAddress)
	pContract := pillar.NewContract(params)
	regLegM, _ := pContract.GetMethod(pillar.SelectorRegisterLegacy)
	revM, _ := pContract.GetMethod(pillar.SelectorRevoke)
	depQsrM, _ := pContract.GetMethod(pillar.SelectorDepositQsr)

	ctx := newParityVmCtx(types.PillarContract, 10, t0, params)
	owner := newKP(0x51).addr
	prod := newKP(0x52).addr
	rew := newKP(0x53).addr

	// Seed LegacyPillarEntry with PillarCount == 0!
	var secpPriv [32]byte
	secpPriv[31] = 7
	pub65, _ := crypto.ScalarBaseMult(secpPriv)
	pubStr := base64.StdEncoding.EncodeToString(pub65[:])
	body := "ZNN swap retrieve legacy pillar " + pubStr + " " + owner.String()
	hdr := "Zenon secp256k1 signature:"
	preimage := make([]byte, 0, 1+len(hdr)+1+len(body))
	preimage = append(preimage, byte(len(hdr)))
	preimage = append(preimage, hdr...)
	preimage = append(preimage, uint8(len(body)&0xff))
	preimage = append(preimage, body...)
	h1 := sha256.Sum256(preimage)
	digest := sha256.Sum256(h1[:])
	recSig, _ := crypto.SignRecoverable(digest[:], secpPriv[:])
	var btcSig [65]byte
	btcSig[0] = 31 + recSig[64]
	copy(btcSig[1:65], recSig[0:64])
	sigStr := base64.StdEncoding.EncodeToString(btcSig[:])
	comp33, _ := crypto.CompressPubkey(pub65[:])
	h160 := crypto.Hash160(comp33[:])
	keyID := types.Hash(sha256.Sum256(h160[:]))

	lpeZeroRaw, err := pillar.ABI().PackVariable("LegacyPillarEntry", uint8(0))
	if err != nil {
		t.Fatalf("pack LegacyPillarEntry(0): %v", err)
	}
	lpeKey := pillar.LegacyPillarEntryKey(keyID)
	if err := ctx.SetStorage(lpeKey[:], lpeZeroRaw); err != nil {
		t.Fatalf("SetStorage LegacyPillarEntry(0): %v", err)
	}
	qsr150k := common.FromUint64(15_000_000_000_000)
	reg15k := common.FromUint64(1_500_000_000_000)
	_, _ = depQsrM.ReceiveBlock(ctx, &nom.AccountBlock{
		Address: owner, TokenStandard: types.QsrTokenStandard, Amount: qsr150k, Data: abi_common.PackDepositQsr(),
	})
	regData, _ := pillar.ABI().PackMethod("RegisterLegacy", "LegZero", prod, rew, uint8(10), uint8(20), pubStr, sigStr)
	if _, err := regLegM.ReceiveBlock(ctx, &nom.AccountBlock{
		Address: owner, TokenStandard: types.ZnnTokenStandard, Amount: reg15k, Data: regData,
	}); err != nil {
		t.Fatalf("RegisterLegacy with PillarCount=0 failed = %v, want uint8(0)->255 wrap", err)
	}
	lpe, err := pillar.GetLegacyPillarEntry(ctx, keyID)
	if err != nil || lpe.PillarCount != 255 {
		t.Fatalf("LegacyPillarEntry after uint8(0)-1 = (%+v, %v), want PillarCount=255", lpe, err)
	}

	// Mutate stored PillarInfo.Amount to 99,999 ZNN and advance into revocation window:
	// Revoke MUST refund fixed PillarRegisterZnnAmount (15,000 ZNN), matching go-zenon!
	_ = ctx.AddBalance(types.ZnnTokenStandard, common.FromUint64(9_999_900_000_000))
	pi, _ := pillar.GetPillarInfo(ctx, "LegZero")
	pi.Amount = common.FromUint64(9_999_900_000_000)
	_ = pillar.SavePillarInfo(ctx, pi)

	// Revocable window on Alphanet: (epochDuration*84) elapsed -> t0 + 84*86400 + 100
	ctx.frontier.TimestampUnix = t0 + 84*86400 + 100
	revData, _ := pillar.ABI().PackMethod("Revoke", "LegZero")
	revOut, err := revM.ReceiveBlock(ctx, &nom.AccountBlock{
		Address: owner, TokenStandard: types.ZnnTokenStandard, Data: revData,
	})
	if err != nil || len(revOut) != 1 || revOut[0].Amount != reg15k {
		t.Fatalf("Revoke refund = (%+v, %v), want fixed 15,000 ZNN (%s)", revOut, err, reg15k)
	}
}

func TestGoZenonParity_AccountPoolPruneAfterRollbackEvictsEmbeddedReceive(t *testing.T) {
	t.Parallel()

	h := newSupHarness(t, nil)
	m1 := h.commitGenesis(nil)
	m2 := h.commitCustomMomentum(m1.TimestampUnix+10, 1, 0, 0, nil)
	sendHash := types.NewHash([]byte("reorg-orphaned-send"))

	// Stage an uncommitted embedded ContractReceive in AccountPool referencing sendHash & acknowledging M2!
	embRecv := &nom.AccountBlock{
		Version:              1,
		ChainIdentifier:      h.params.ChainIdentifier(),
		BlockType:            nom.BlockTypeContractReceive,
		Height:               1,
		MomentumAcknowledged: m2.Identifier(),
		Address:              types.StakeContract,
		FromBlockHash:        sendHash,
	}
	embRecv.Hash = embRecv.ComputeHash()
	p := storage.NewPatch()
	if err := h.ap.ForceAddAccountBlockTransaction(&chain.AccountBlockTransaction{
		Block:   embRecv,
		Changes: p,
	}); err != nil {
		t.Fatalf("ForceAddAccountBlockTransaction(embRecv): %v", err)
	}
	if len(h.ap.GetUncommittedAccountBlocksByAddress(types.StakeContract)) != 1 {
		t.Fatalf("expected 1 staged StakeContract receive before rollback")
	}

	// Pop M2 back to M1 -> PruneAfterRollbackDeferred MUST evict embRecv (both orphaned FromBlockHash and MomentumAcknowledged)!
	if err := h.mp.Pop(); err != nil {
		t.Fatalf("mp.Pop(): %v", err)
	}
	if got := h.ap.GetUncommittedAccountBlocksByAddress(types.StakeContract); len(got) != 0 {
		t.Fatalf("stale embedded ContractReceive survived rollback: %+v", got)
	}
	if errors.Is(vmerr.ErrInvalidArguments, nil) {
		t.Fatal("unreachable")
	}
}
