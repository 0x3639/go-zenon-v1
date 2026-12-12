package pillar_test

import (
	"crypto/mlkem"
	"crypto/sha256"
	"encoding/base64"
	"errors"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/consensus/election"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/abi_common"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/pillar"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/spork"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

func pq06MLKEM768PubKey(t *testing.T, seedByte byte) []byte {
	t.Helper()
	var seed [mlkem.SeedSize]byte
	for i := range seed {
		seed[i] = seedByte + byte(i)
	}
	dk, err := mlkem.NewDecapsulationKey768(seed[:])
	if err != nil {
		t.Fatalf("NewDecapsulationKey768: %v", err)
	}
	return dk.EncapsulationKey().Bytes()
}

func pq06LegacySecpSig(t *testing.T, privByte byte, sender types.Address) (pubB64, sigB64 string, keyIdHash types.Hash) {
	t.Helper()
	var priv [32]byte
	priv[31] = privByte
	var probe [32]byte
	probe[0] = 0x55
	probeSig, err := crypto.SignRecoverable(probe[:], priv[:])
	if err != nil {
		t.Fatalf("SignRecoverable(probe): %v", err)
	}
	pub65, err := crypto.RecoverPubkey(probe[:], probeSig[:])
	if err != nil {
		t.Fatalf("RecoverPubkey(probe): %v", err)
	}
	pubB64 = base64.StdEncoding.EncodeToString(pub65[:])
	body := "ZNN swap retrieve legacy pillar " + pubB64 + " " + sender.String()
	hdr := "Zenon secp256k1 signature:"
	pre := make([]byte, 0, 2+len(hdr)+len(body))
	pre = append(pre, byte(len(hdr)))
	pre = append(pre, hdr...)
	pre = append(pre, uint8(len(body)&0xff))
	pre = append(pre, body...)
	h1 := sha256.Sum256(pre)
	digest := sha256.Sum256(h1[:])
	recSig, err := crypto.SignRecoverable(digest[:], priv[:])
	if err != nil {
		t.Fatalf("SignRecoverable: %v", err)
	}
	var wire [65]byte
	wire[0] = 31 + recSig[64]
	copy(wire[1:], recSig[:64])
	sigB64 = base64.StdEncoding.EncodeToString(wire[:])
	comp33, err := crypto.CompressPubkey(pub65[:])
	if err != nil {
		t.Fatalf("CompressPubkey: %v", err)
	}
	h160 := crypto.Hash160(comp33[:])
	keyIdHash = types.Hash(sha256.Sum256(h160[:]))
	return pubB64, sigB64, keyIdHash
}

func TestPQ06_PillarNewSelectorsAndEraGating(t *testing.T) {
	t.Parallel()

	params := common.AlphanetParams()
	pre := pillar.NewContractForEra(params, false)
	post := pillar.NewContractForEra(params, true)

	cases := []struct {
		name string
		sig  string
		sel  [4]byte
	}{
		{"SetMaxProtocolVersion", "SetMaxProtocolVersion(uint16)", pillar.SelectorSetMaxProtocolVersion},
		{"SetConsensusKeys", "SetConsensusKeys(uint8,bytes,bytes,bytes,bytes,bytes,bytes)", pillar.SelectorSetConsensusKeys},
		{"TransferStakeAddress", "TransferStakeAddress(string,address)", pillar.SelectorTransferStakeAddress},
	}
	a := pillar.ABI()
	for _, tc := range cases {
		m, ok := a.Methods[tc.name]
		if !ok || m.Sig() != tc.sig {
			t.Fatalf("ABI method %s sig = %q, want %q", tc.name, m.Sig(), tc.sig)
		}
		sum := crypto.SHA3256([]byte(tc.sig))
		var got [4]byte
		copy(got[:], sum[:4])
		if got != tc.sel || m.Id() != tc.sel {
			t.Fatalf("method %s selector = %x, want %x", tc.name, got, tc.sel)
		}
		if _, exists := pre.GetMethod(tc.sel); exists {
			t.Fatalf("pre-Spork-#9 PillarContract unexpectedly exposes %s", tc.name)
		}
		if _, exists := post.GetMethod(tc.sel); !exists {
			t.Fatalf("post-Spork-#9 PillarContract missing %s", tc.name)
		}
	}
}

func TestPQ06_OneStakeAddressOneActivePillarAndTransferStakeAddress(t *testing.T) {
	t.Parallel()

	params := common.AlphanetParams()
	cfg := params.Config()
	ctx := newPillarTestCtx(100, 1_700_000_000, params)
	contract := pillar.NewContractForEra(params, true)

	regM, _ := contract.GetMethod(pillar.SelectorRegister)
	regLegM, _ := contract.GetMethod(pillar.SelectorRegisterLegacy)
	revokeM, _ := contract.GetMethod(pillar.SelectorRevoke)
	transferM, _ := contract.GetMethod(pillar.SelectorTransferStakeAddress)

	whale := types.Address{0x00, 0x11}
	prod1 := types.Address{0x00, 0x21}
	prod2 := types.Address{0x00, 0x22}
	prod3 := types.Address{0x00, 0x23}
	rew := types.Address{0x00, 0x31}
	vault0 := types.Address{0x00, 0x41}
	vaultPQ := types.Address{types.PQUserAddrByte, 0x51}

	_ = abi_common.SaveQsrDeposit(ctx, whale, common.FromUint64(1_000_000_00000000))
	_ = abi_common.SaveQsrDeposit(ctx, vault0, common.FromUint64(1_000_000_00000000))

	// 1. Pre-Spork #9: same StakeAddress CAN register 2 active Pillars (Genesis/2021 parity, no [0x07] written!).
	reg1Data, _ := pillar.ABI().PackMethod("Register", "WhaleOne", prod1, rew, uint8(0), uint8(50))
	if _, err := regM.ReceiveBlock(ctx, &nom.AccountBlock{
		Address: whale, ToAddress: types.PillarContract,
		TokenStandard: types.ZnnTokenStandard, Amount: cfg.PillarRegisterZnnAmount, Data: reg1Data,
	}); err != nil {
		t.Fatalf("pre-Spork-#9 Register #1: %v", err)
	}
	reg2Data, _ := pillar.ABI().PackMethod("Register", "WhaleTwo", prod2, rew, uint8(0), uint8(50))
	if _, err := regM.ReceiveBlock(ctx, &nom.AccountBlock{
		Address: whale, ToAddress: types.PillarContract,
		TokenStandard: types.ZnnTokenStandard, Amount: cfg.PillarRegisterZnnAmount, Data: reg2Data,
	}); err != nil {
		t.Fatalf("pre-Spork-#9 Register #2: %v", err)
	}
	if _, ok, _ := pillar.GetStakePillarName(ctx, whale); ok {
		t.Fatal("pre-Spork-#9 Register must NOT write [0x07] stakePillarName (preserves Phase-0 ChangesHash)")
	}

	// 2. Activate Spork #9 (StateRootSpork): 3rd Register AND RegisterLegacy by whale fail with ErrNotUnique
	// even though whale's pre-Spork-#9 Pillars had no [0x07] index entry!
	ctx.sporks[types.Hash(cfg.StateRootSporkID)] = true

	reg3Data, _ := pillar.ABI().PackMethod("Register", "WhaleThree", prod3, rew, uint8(0), uint8(50))
	if _, err := regM.ReceiveBlock(ctx, &nom.AccountBlock{
		Address: whale, ToAddress: types.PillarContract,
		TokenStandard: types.ZnnTokenStandard, Amount: cfg.PillarRegisterZnnAmount, Data: reg3Data,
	}); !errors.Is(err, vmerr.ErrNotUnique) {
		t.Fatalf("post-Spork-#9 duplicate StakeAddress Register = %v, want ErrNotUnique", err)
	}

	pubB64, sigB64, keyIdHash := pq06LegacySecpSig(t, 0x07, whale)
	_ = pillar.SaveLegacyPillarEntry(ctx, keyIdHash, 2)
	legData, _ := pillar.ABI().PackMethod("RegisterLegacy", "WhaleLeg", prod3, rew, uint8(0), uint8(50), pubB64, sigB64)
	if _, err := regLegM.ReceiveBlock(ctx, &nom.AccountBlock{
		Address: whale, ToAddress: types.PillarContract,
		TokenStandard: types.ZnnTokenStandard, Amount: cfg.PillarRegisterZnnAmount, Data: legData,
	}); !errors.Is(err, vmerr.ErrNotUnique) {
		t.Fatalf("post-Spork-#9 duplicate StakeAddress RegisterLegacy = %v, want ErrNotUnique", err)
	}

	// Cross-Pillar collision: prod1 (active BlockProducingAddress of WhaleOne) cannot register its own Pillar!
	_ = abi_common.SaveQsrDeposit(ctx, prod1, common.FromUint64(500_000_00000000))
	if _, err := regM.ReceiveBlock(ctx, &nom.AccountBlock{
		Address: prod1, ToAddress: types.PillarContract,
		TokenStandard: types.ZnnTokenStandard, Amount: cfg.PillarRegisterZnnAmount, Data: reg3Data,
	}); !errors.Is(err, vmerr.ErrNotUnique) {
		t.Fatalf("post-Spork-#9 active ProducerAddress registering Pillar = %v, want ErrNotUnique", err)
	}

	// 3. TransferStakeAddress:
	// - Non-owner rejected with ErrPermissionDenied.
	txToVault0, _ := pillar.ABI().PackMethod("TransferStakeAddress", "WhaleTwo", vault0)
	if _, err := transferM.ReceiveBlock(ctx, &nom.AccountBlock{
		Address: vault0, ToAddress: types.PillarContract, Data: txToVault0,
	}); !errors.Is(err, vmerr.ErrPermissionDenied) {
		t.Fatalf("non-owner TransferStakeAddress = %v, want ErrPermissionDenied", err)
	}
	// - 0x02 target BEFORE Spork #10 rejected with ErrABUnsupportedAddressClass.
	txToPQ, _ := pillar.ABI().PackMethod("TransferStakeAddress", "WhaleTwo", vaultPQ)
	if _, err := transferM.ReceiveBlock(ctx, &nom.AccountBlock{
		Address: whale, ToAddress: types.PillarContract, Data: txToPQ,
	}); !errors.Is(err, vmerr.ErrABUnsupportedAddressClass) {
		t.Fatalf("pre-Spork-#10 0x02 TransferStakeAddress = %v, want ErrABUnsupportedAddressClass", err)
	}
	// - Once Spork #10 activates, whale de-duplicates WhaleTwo onto 0x02 vaultPQ with ZERO QSR burn!
	ctx.sporks[types.Hash(cfg.PQAccountsSporkID)] = true
	if _, err := transferM.ReceiveBlock(ctx, &nom.AccountBlock{
		Address: whale, ToAddress: types.PillarContract, Data: txToPQ,
	}); err != nil {
		t.Fatalf("TransferStakeAddress(WhaleTwo -> vaultPQ): %v", err)
	}
	infoTwo, _ := pillar.GetPillarInfo(ctx, "WhaleTwo")
	if infoTwo.StakeAddress != vaultPQ {
		t.Fatalf("WhaleTwo.StakeAddress = %s, want %s", infoTwo.StakeAddress, vaultPQ)
	}
	if got, ok, _ := pillar.GetStakePillarName(ctx, vaultPQ); !ok || got != "WhaleTwo" {
		t.Fatalf("[0x07] vaultPQ = (%q, %v), want WhaleTwo", got, ok)
	}
	// Because whale still owns pre-Spork-#9 WhaleOne, [0x07] whale now indexes WhaleOne!
	if got, ok, _ := pillar.GetStakePillarName(ctx, whale); !ok || got != "WhaleOne" {
		t.Fatalf("[0x07] whale after splitting 1 of 2 legacy Pillars = (%q, %v), want WhaleOne", got, ok)
	}
	// Transferring WhaleOne onto vaultPQ (which now already owns WhaleTwo) fails with ErrNotUnique!
	txOneToPQ, _ := pillar.ABI().PackMethod("TransferStakeAddress", "WhaleOne", vaultPQ)
	if _, err := transferM.ReceiveBlock(ctx, &nom.AccountBlock{
		Address: whale, ToAddress: types.PillarContract, Data: txOneToPQ,
	}); !errors.Is(err, vmerr.ErrNotUnique) {
		t.Fatalf("TransferStakeAddress onto already-owning 0x02 address = %v, want ErrNotUnique", err)
	}

	// 4. Advance into revoke window of WhaleOne, revoke WhaleOne, verify [0x07] whale is deleted
	// and whale can subsequently register a single new Pillar!
	ctx.frontier.TimestampUnix = 1_700_000_000 + uint64(cfg.PillarRevokeThresholdSec) + 10
	revData, _ := pillar.ABI().PackMethod("Revoke", "WhaleOne")
	if _, err := revokeM.ReceiveBlock(ctx, &nom.AccountBlock{
		Address: whale, ToAddress: types.PillarContract, Data: revData,
	}); err != nil {
		t.Fatalf("Revoke(WhaleOne): %v", err)
	}
	if _, ok, _ := pillar.GetStakePillarName(ctx, whale); ok {
		t.Fatal("[0x07] whale should be deleted once whale owns 0 active Pillars")
	}
	if _, err := regM.ReceiveBlock(ctx, &nom.AccountBlock{
		Address: whale, ToAddress: types.PillarContract,
		TokenStandard: types.ZnnTokenStandard, Amount: cfg.PillarRegisterZnnAmount, Data: reg3Data,
	}); err != nil {
		t.Fatalf("re-Register after Revoke should succeed: %v", err)
	}
	if got, ok, _ := pillar.GetStakePillarName(ctx, whale); !ok || got != "WhaleThree" {
		t.Fatalf("[0x07] whale after re-Register = (%q, %v), want WhaleThree", got, ok)
	}

	// 5. Spork #14 (LegacyCryptoSunsetSpork): RegisterLegacy is disabled at H_inc (ErrABLegacyCryptoDisabled).
	ctx.sporks[types.Hash(cfg.LegacyCryptoSunsetSporkID)] = true
	pubB64V0, sigB64V0, keyIdV0 := pq06LegacySecpSig(t, 0x09, vault0)
	_ = pillar.SaveLegacyPillarEntry(ctx, keyIdV0, 1)
	legDataV0, _ := pillar.ABI().PackMethod("RegisterLegacy", "PostSunsetLeg", types.Address{0x00, 0x99}, rew, uint8(0), uint8(50), pubB64V0, sigB64V0)
	if _, err := regLegM.ReceiveBlock(ctx, &nom.AccountBlock{
		Address: vault0, ToAddress: types.PillarContract,
		TokenStandard: types.ZnnTokenStandard, Amount: cfg.PillarRegisterZnnAmount, Data: legDataV0,
	}); !errors.Is(err, vmerr.ErrABLegacyCryptoDisabled) {
		t.Fatalf("post-sunset RegisterLegacy = %v, want ErrABLegacyCryptoDisabled", err)
	}
}

type pq06StoreBackedPillarCtx struct {
	*pillarTestCtx
	ms   *chain.MomentumStore
	incH uint64
}

func (c *pq06StoreBackedPillarCtx) GetMomentumStore() *chain.MomentumStore       { return c.ms }
func (c *pq06StoreBackedPillarCtx) InclusionMomentumStore() *chain.MomentumStore { return c.ms }
func (c *pq06StoreBackedPillarCtx) InclusionHeight() uint64                      { return c.incH }

func TestPQ06_SetMaxProtocolVersion_SetConsensusKeys_AndPostSunsetTransferGuard(t *testing.T) {
	t.Parallel()

	const genesisTs = 1_700_000_000
	params := common.AlphanetParams().WithGenesis(genesisTs, [20]byte{0x00, 0xaa})
	cfg := params.Config()
	ctx := newPillarTestCtx(200, genesisTs+2*86400+100, params) // Epoch 2
	ctx.provider = &mockEpochStats{
		ticker: election.NewTicker(uint64(genesisTs)),
	}
	ctx.sporks[types.Hash(cfg.StateRootSporkID)] = true

	contract := pillar.NewContractForEra(params, true)
	regM, _ := contract.GetMethod(pillar.SelectorRegister)
	updPillarM, _ := contract.GetMethod(pillar.SelectorUpdatePillar)
	setVerM, _ := contract.GetMethod(pillar.SelectorSetMaxProtocolVersion)
	setKeysM, _ := contract.GetMethod(pillar.SelectorSetConsensusKeys)
	transferM, _ := contract.GetMethod(pillar.SelectorTransferStakeAddress)

	stakeAddr := types.Address{0x00, 0x10}
	prodAddr := types.Address{0x00, 0x20}
	newProdAddr := types.Address{0x00, 0x21}
	rewAddr := types.Address{0x00, 0x30}
	_ = abi_common.SaveQsrDeposit(ctx, stakeAddr, common.FromUint64(500_000_00000000))

	regData, _ := pillar.ABI().PackMethod("Register", "SentinelPrime", prodAddr, rewAddr, uint8(10), uint8(50))
	if _, err := regM.ReceiveBlock(ctx, &nom.AccountBlock{
		Address: stakeAddr, ToAddress: types.PillarContract,
		TokenStandard: types.ZnnTokenStandard, Amount: cfg.PillarRegisterZnnAmount, Data: regData,
	}); err != nil {
		t.Fatalf("Register: %v", err)
	}

	// 1. SetMaxProtocolVersion:
	// - maxVersion == 0 rejected in ValidateSendBlock (ErrForbiddenParam).
	badZeroVer, _ := pillar.ABI().PackMethod("SetMaxProtocolVersion", uint16(0))
	if err := setVerM.ValidateSendBlock(&nom.AccountBlock{Address: prodAddr, Data: badZeroVer}); !errors.Is(err, vmerr.ErrForbiddenParam) {
		t.Fatalf("SetMaxProtocolVersion(0) = %v, want ErrForbiddenParam", err)
	}
	// - StakeAddress (not BlockProducingAddress) rejected with ErrPermissionDenied!
	ver2Data, _ := pillar.ABI().PackMethod("SetMaxProtocolVersion", uint16(2))
	if _, err := setVerM.ReceiveBlock(ctx, &nom.AccountBlock{Address: stakeAddr, Data: ver2Data}); !errors.Is(err, vmerr.ErrPermissionDenied) {
		t.Fatalf("StakeAddress calling SetMaxProtocolVersion = %v, want ErrPermissionDenied", err)
	}
	// - BlockProducingAddress sets v2 at Epoch 2.
	if _, err := setVerM.ReceiveBlock(ctx, &nom.AccountBlock{Address: prodAddr, Data: ver2Data}); err != nil {
		t.Fatalf("SetMaxProtocolVersion(2) at epoch 2: %v", err)
	}
	pv, ok, _ := pillar.GetPillarProtocolVersion(ctx, "SentinelPrime")
	if !ok || pv.MaxVersion != 2 || pv.UpdatedEpoch != 2 {
		t.Fatalf("pv after epoch-2 v2 = (%+v, %v)", pv, ok)
	}
	if pv.IsReadyForVersion(2, 3, 2) || pv.IsReadyForVersion(2, 4, 2) {
		t.Fatal("v2 signaled partway through epoch 2 must NOT be ready at epoch 3 or epoch 4 (requires 2 FULL completed epochs [3, 4]!)")
	}
	if !pv.IsReadyForVersion(2, 5, 2) {
		t.Fatal("v2 signaled at epoch 2 MUST be ready at epoch 5 (2 full completed epochs [3, 4])")
	}

	// - Advance to Epoch 5 and upgrade monotonically to v3: v2 readiness MUST remain true at Epoch 5,
	//   while v3 readiness requires Epoch 8 (2 full completed epochs [6, 7])!
	ctx.frontier.TimestampUnix = genesisTs + 5*86400 + 100
	ver3Data, _ := pillar.ABI().PackMethod("SetMaxProtocolVersion", uint16(3))
	if _, err := setVerM.ReceiveBlock(ctx, &nom.AccountBlock{Address: prodAddr, Data: ver3Data}); err != nil {
		t.Fatalf("SetMaxProtocolVersion(3) at epoch 5: %v", err)
	}
	pv, _, _ = pillar.GetPillarProtocolVersion(ctx, "SentinelPrime")
	if !pv.IsReadyForVersion(2, 5, 2) {
		t.Fatal("monotonic upgrade v2->v3 at epoch 5 must NOT reset prior v2 readiness!")
	}
	if pv.IsReadyForVersion(3, 6, 2) || pv.IsReadyForVersion(3, 7, 2) || !pv.IsReadyForVersion(3, 8, 2) {
		t.Fatalf("v3 readiness at epochs 6/7/8 unexpected for pv=%+v", pv)
	}
	// - Downgrade v3 -> v2 MUST clear PrevVersion/PrevUpdatedEpoch!
	if _, err := setVerM.ReceiveBlock(ctx, &nom.AccountBlock{Address: prodAddr, Data: ver2Data}); err != nil {
		t.Fatalf("SetMaxProtocolVersion(2 downgrade): %v", err)
	}
	pvDown, _, _ := pillar.GetPillarProtocolVersion(ctx, "SentinelPrime")
	if pvDown.PrevVersion != 0 || pvDown.PrevUpdatedEpoch != 0 || pvDown.IsReadyForVersion(2, 6, 2) {
		t.Fatalf("downgrade must clear PrevVersion readiness, got %+v", pvDown)
	}

	// 2. SetConsensusKeys with FN-DSA-512 (0x02) consensus key + ML-KEM-768 + ML-DSA-44 transport + 32B XMSS roots.
	fnSeed := crypto.DeriveFNDSA512KeygenSeed([32]byte{0: 0x42})
	fnKP, err := crypto.NewFNDSA512PQKeyPair(fnSeed)
	if err != nil {
		t.Fatalf("NewFNDSA512PQKeyPair: %v", err)
	}
	mlKP, err := crypto.NewMLDSA44PQKeyPair(make([]byte, 32))
	if err != nil {
		t.Fatalf("NewMLDSA44PQKeyPair: %v", err)
	}
	kemPub := pq06MLKEM768PubKey(t, 0x33)
	dagRoot := bytesRepeat32(0xa1)
	qcRoot := bytesRepeat32(0xb2)

	consensusRaw := fnKP.PublicKeyWire()[1:]
	transportRaw := mlKP.PublicKeyWire()[1:]
	popDigest := pillar.BuildConsensusKeysPopDigest(1, prodAddr, crypto.AlgFNDSA512, consensusRaw, dagRoot[:], qcRoot[:], kemPub, transportRaw)
	popSig, err := fnKP.SignBoundDeterministic(pillar.DomainPillarConsensusKeysV1, popDigest[:])
	if err != nil {
		t.Fatalf("SignBoundDeterministic: %v", err)
	}

	keysData, err := pillar.ABI().PackMethod(
		"SetConsensusKeys",
		crypto.AlgFNDSA512,
		consensusRaw,
		dagRoot[:],
		qcRoot[:],
		kemPub,
		transportRaw,
		popSig,
	)
	if err != nil {
		t.Fatalf("PackMethod(SetConsensusKeys): %v", err)
	}
	if err := setKeysM.ValidateSendBlock(&nom.AccountBlock{ChainIdentifier: 1, Address: prodAddr, Data: keysData}); err != nil {
		t.Fatalf("SetConsensusKeys ValidateSendBlock: %v", err)
	}
	// Wrong sender fails PoP verification (senderAddr is bound into PoP digest!).
	if err := setKeysM.ValidateSendBlock(&nom.AccountBlock{ChainIdentifier: 1, Address: stakeAddr, Data: keysData}); !errors.Is(err, vmerr.ErrInvalidSignature) {
		t.Fatalf("SetConsensusKeys wrong sender = %v, want ErrInvalidSignature", err)
	}
	// Non-pure-PQ consensusAlgId (0x00 Ed25519 or 0x81 Hybrid), malformed ML-KEM-768 key, and malformed transport ML-DSA-44 key all rejected!
	for _, badAlg := range []uint8{crypto.AlgEd25519, crypto.AlgHybridEdMLDSA44} {
		badAlgData, _ := pillar.ABI().PackMethod("SetConsensusKeys", badAlg, consensusRaw, dagRoot[:], qcRoot[:], kemPub, transportRaw, popSig)
		if err := setKeysM.ValidateSendBlock(&nom.AccountBlock{ChainIdentifier: 1, Address: prodAddr, Data: badAlgData}); !errors.Is(err, vmerr.ErrForbiddenParam) {
			t.Fatalf("SetConsensusKeys(alg=0x%02x) = %v, want ErrForbiddenParam", badAlg, err)
		}
	}
	badKemData, _ := pillar.ABI().PackMethod("SetConsensusKeys", crypto.AlgFNDSA512, consensusRaw, dagRoot[:], qcRoot[:], make([]byte, 32), transportRaw, popSig)
	if err := setKeysM.ValidateSendBlock(&nom.AccountBlock{ChainIdentifier: 1, Address: prodAddr, Data: badKemData}); !errors.Is(err, vmerr.ErrForbiddenParam) {
		t.Fatalf("SetConsensusKeys(bad ML-KEM-768) = %v, want ErrForbiddenParam", err)
	}
	badTransData, _ := pillar.ABI().PackMethod("SetConsensusKeys", crypto.AlgFNDSA512, consensusRaw, dagRoot[:], qcRoot[:], kemPub, make([]byte, 32), popSig)
	if err := setKeysM.ValidateSendBlock(&nom.AccountBlock{ChainIdentifier: 1, Address: prodAddr, Data: badTransData}); !errors.Is(err, vmerr.ErrForbiddenParam) {
		t.Fatalf("SetConsensusKeys(bad transport ML-DSA-44) = %v, want ErrForbiddenParam", err)
	}
	if _, err := setKeysM.ReceiveBlock(ctx, &nom.AccountBlock{ChainIdentifier: 1, Address: prodAddr, Data: keysData}); err != nil {
		t.Fatalf("SetConsensusKeys ReceiveBlock: %v", err)
	}
	ck, hasCK, err := pillar.GetPillarConsensusKeys(ctx, "SentinelPrime")
	if err != nil || !hasCK || ck.ConsensusAlgId != crypto.AlgFNDSA512 {
		t.Fatalf("GetPillarConsensusKeys = (%+v, %v, %v)", ck, hasCK, err)
	}

	// Cross-Pillar collision on UpdatePillar: setting BlockProducingAddress to another active Pillar's StakeAddress fails with ErrNotUnique!
	otherStake := types.Address{0x00, 0x61}
	otherProd := types.Address{0x00, 0x62}
	_ = abi_common.SaveQsrDeposit(ctx, otherStake, common.FromUint64(500_000_00000000))
	regOtherData, _ := pillar.ABI().PackMethod("Register", "OtherActive", otherProd, rewAddr, uint8(0), uint8(50))
	if _, err := regM.ReceiveBlock(ctx, &nom.AccountBlock{
		Address: otherStake, ToAddress: types.PillarContract,
		TokenStandard: types.ZnnTokenStandard, Amount: cfg.PillarRegisterZnnAmount, Data: regOtherData,
	}); err != nil {
		t.Fatalf("Register(OtherActive): %v", err)
	}
	collideUpd, _ := pillar.ABI().PackMethod("UpdatePillar", "SentinelPrime", otherStake, rewAddr, uint8(10), uint8(50))
	if _, err := updPillarM.ReceiveBlock(ctx, &nom.AccountBlock{Address: stakeAddr, Data: collideUpd}); !errors.Is(err, vmerr.ErrNotUnique) {
		t.Fatalf("UpdatePillar(BlockProducingAddress == other Pillar StakeAddress) = %v, want ErrNotUnique", err)
	}

	// Revoke MUST delete [0x08] and [0x09] too!
	if _, err := setVerM.ReceiveBlock(ctx, &nom.AccountBlock{Address: otherProd, Data: ver3Data}); err != nil {
		t.Fatalf("SetMaxProtocolVersion(OtherActive): %v", err)
	}
	otherPop := pillar.BuildConsensusKeysPopDigest(1, otherProd, crypto.AlgFNDSA512, consensusRaw, dagRoot[:], qcRoot[:], kemPub, transportRaw)
	otherSig, _ := fnKP.SignBoundDeterministic(pillar.DomainPillarConsensusKeysV1, otherPop[:])
	otherKeysData, _ := pillar.ABI().PackMethod("SetConsensusKeys", crypto.AlgFNDSA512, consensusRaw, dagRoot[:], qcRoot[:], kemPub, transportRaw, otherSig)
	if _, err := setKeysM.ReceiveBlock(ctx, &nom.AccountBlock{ChainIdentifier: 1, Address: otherProd, Data: otherKeysData}); err != nil {
		t.Fatalf("SetConsensusKeys(OtherActive): %v", err)
	}
	revokeM, _ := contract.GetMethod(pillar.SelectorRevoke)
	ctx.frontier.TimestampUnix = (genesisTs + 5*86400 + 100) + uint64(cfg.PillarRevokeThresholdSec) + 10
	revOtherData, _ := pillar.ABI().PackMethod("Revoke", "OtherActive")
	if _, err := revokeM.ReceiveBlock(ctx, &nom.AccountBlock{Address: otherStake, Data: revOtherData}); err != nil {
		t.Fatalf("Revoke(OtherActive): %v", err)
	}
	if _, hasVer, _ := pillar.GetPillarProtocolVersion(ctx, "OtherActive"); hasVer {
		t.Fatal("Revoke must delete [0x08] PillarProtocolVersion")
	}
	if _, hasKeys, _ := pillar.GetPillarConsensusKeys(ctx, "OtherActive"); hasKeys {
		t.Fatal("Revoke must delete [0x09] PillarConsensusKeys")
	}

	// 3. UpdatePillar rotating BlockProducingAddress MUST reset [0x08] and [0x09], AND old prodAddr is locked out!
	updData, _ := pillar.ABI().PackMethod("UpdatePillar", "SentinelPrime", newProdAddr, rewAddr, uint8(10), uint8(50))
	if _, err := updPillarM.ReceiveBlock(ctx, &nom.AccountBlock{Address: stakeAddr, Data: updData}); err != nil {
		t.Fatalf("UpdatePillar: %v", err)
	}
	if _, hasVer, _ := pillar.GetPillarProtocolVersion(ctx, "SentinelPrime"); hasVer {
		t.Fatal("rotating BlockProducingAddress must reset [0x08] PillarProtocolVersion")
	}
	if _, hasKeys, _ := pillar.GetPillarConsensusKeys(ctx, "SentinelPrime"); hasKeys {
		t.Fatal("rotating BlockProducingAddress must reset [0x09] PillarConsensusKeys")
	}
	if _, err := setVerM.ReceiveBlock(ctx, &nom.AccountBlock{Address: prodAddr, Data: ver3Data}); !errors.Is(err, vmerr.ErrPermissionDenied) {
		t.Fatalf("stale rotated-out ProducerAddress SetMaxProtocolVersion = %v, want ErrPermissionDenied", err)
	}

	// 4. Post-sunset TransferStakeAddress guard: unrotated 0x00 and 0x81 hybrid targets rejected,
	// while rotated pure-PQ 0x00 and pure-PQ 0x02 targets succeed!
	eng := storage.NewMemEngine()
	defer eng.Close()
	vs, err := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatal(err)
	}
	defer vs.Close()

	patch := storage.NewPatch()
	for _, id := range []struct {
		id   [32]byte
		name string
	}{
		{cfg.StateRootSporkID, "StateRootSpork"},
		{cfg.PQAccountsSporkID, "PQAccountsSpork"},
		{cfg.LegacyCryptoSunsetSporkID, "LegacyCryptoSunsetSpork"},
	} {
		raw, _ := spork.ABI().PackVariable("sporkInfo", types.Hash(id.id), id.name, id.name, true, uint64(2))
		var sk [1 + types.HashSize]byte
		sk[0] = 0x01
		copy(sk[1:], id.id[:])
		nk := make([]byte, 0, 22+len(sk))
		pref := chain.AccountStorePrefix(types.SporkContract)
		nk = append(nk, pref[:]...)
		nk = append(nk, chain.PrefixAccountContractStorage)
		nk = append(nk, sk[:]...)
		patch.Put(nk, raw)
	}

	unrotated00 := types.Address{0x00, 0x71}
	rotatedPure00 := types.Address{0x00, 0x72}
	hybrid00 := types.Address{0x00, 0x73}
	purePQ02, _ := types.DerivePQAddressFromWire(mlKP.PublicKeyWire())

	encPure, _ := chain.EncodeAuthRecord(chain.AuthRecord{
		ActiveAlgId:      crypto.AlgMLDSA44,
		ActivePublicKey:  mlKP.PublicKeyWire()[1:],
		ActivePubKeyHash: crypto.SHA3256(mlKP.PublicKeyWire()),
		RotationNonce:    1,
	})
	hybKP, _ := crypto.NewHybridEdMLDSA44KeyPair(bytesRepeatSlice(32, 0x11), bytesRepeatSlice(32, 0x22))
	encHyb, _ := chain.EncodeAuthRecord(chain.AuthRecord{
		ActiveAlgId:      crypto.AlgHybridEdMLDSA44,
		ActivePublicKey:  hybKP.PublicKeyWire()[1:],
		ActivePubKeyHash: crypto.SHA3256(hybKP.PublicKeyWire()),
		RotationNonce:    1,
	})
	kPure := chain.NomAuthRecordLogicalKey(rotatedPure00)
	kHyb := chain.NomAuthRecordLogicalKey(hybrid00)
	patch.Put(kPure[:], encPure)
	patch.Put(kHyb[:], encHyb)

	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{NomStore: vs, Params: params})
	if err != nil {
		t.Fatal(err)
	}
	defer mp.Close()
	m1 := &nom.Momentum{Version: 1, ChainIdentifier: 1, Height: 1, TimestampUnix: genesisTs}
	m1.Hash = m1.ComputeHash()
	if _, err := mp.AddMomentumTransactionDeferred(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m1},
		Changes:  patch,
	}); err != nil {
		t.Fatal(err)
	}
	ms, rel := mp.GetFrontierMomentumStore()
	defer rel()

	sbCtx := &pq06StoreBackedPillarCtx{pillarTestCtx: ctx, ms: ms, incH: 5}
	for _, badTarget := range []types.Address{unrotated00, hybrid00} {
		d, _ := pillar.ABI().PackMethod("TransferStakeAddress", "SentinelPrime", badTarget)
		if _, err := transferM.ReceiveBlock(sbCtx, &nom.AccountBlock{Address: stakeAddr, Data: d}); !errors.Is(err, vmerr.ErrABLegacyCryptoDisabled) {
			t.Fatalf("post-sunset TransferStakeAddress(%s) = %v, want ErrABLegacyCryptoDisabled", badTarget, err)
		}
	}
	dPure00, _ := pillar.ABI().PackMethod("TransferStakeAddress", "SentinelPrime", rotatedPure00)
	if _, err := transferM.ReceiveBlock(sbCtx, &nom.AccountBlock{Address: stakeAddr, Data: dPure00}); err != nil {
		t.Fatalf("post-sunset TransferStakeAddress(rotatedPure00): %v", err)
	}
	dPure02, _ := pillar.ABI().PackMethod("TransferStakeAddress", "SentinelPrime", purePQ02)
	if _, err := transferM.ReceiveBlock(sbCtx, &nom.AccountBlock{Address: rotatedPure00, Data: dPure02}); err != nil {
		t.Fatalf("post-sunset TransferStakeAddress(purePQ02): %v", err)
	}
}

func bytesRepeat32(b byte) [32]byte {
	var out [32]byte
	for i := range out {
		out[i] = b
	}
	return out
}

func bytesRepeatSlice(n int, b byte) []byte {
	out := make([]byte, n)
	for i := range out {
		out[i] = b
	}
	return out
}
