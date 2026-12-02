package verifier

import (
	"errors"
	"slices"
	"strings"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

func sortBlocksForContent(blocks []*nom.AccountBlock) []*nom.AccountBlock {
	out := make([]*nom.AccountBlock, len(blocks))
	copy(out, blocks)
	slices.SortFunc(out, func(a, b *nom.AccountBlock) int {
		return a.Header().Cmp(b.Header())
	})
	return out
}

// TestP4_03_PostDPMaxContentLimit verifies P4-03: post-DynamicPlasmaSpork
// momentum Content length cap is MaxBasePlasmaInMomentum/AccountBlockBasePlasma
// + MaxBasePlasmaInMomentum/EmbeddedSimplePlasma (280 at default 4,200,000,
// allowing 200 user blocks + 80 contract blocks in a single momentum, while
// rejecting 281 with ErrMContentTooBig).
func TestP4_03_PostDPMaxContentLimit(t *testing.T) {
	t.Parallel()
	h := newHarness(t, nil)

	// Activate DynamicPlasmaSpork with EnforcementHeight=0 (active at h >= 2).
	// Use default PlasmaVariables (MaxBasePlasmaInMomentum = 4,200,000 -> 200 user + 80 contract = 280).
	h.commitNextMomentum(1_700_000_010, 1, 0, 0, nil, func(ms *chain.MomentumStore) {
		writeSpork(t, ms, types.DynamicPlasmaSpork, "DynamicPlasma", true, 0)
	})
	// Height 3: first v2 momentum with prices 1000/1000.
	m3 := h.commitNextMomentum(1_700_000_020, 2, pow.MinResourcePrice, pow.MinResourcePrice, nil, nil)

	alice := makeKeypair(0xa1)
	bob := makeKeypair(0xa2)

	var blocks []*nom.AccountBlock
	// 200 contiguous user blocks (200 * 21,000 = 4,200,000 base plasma, exact cap).
	prevU := types.ZeroHash
	for i := uint64(1); i <= 200; i++ {
		ub := makeUserSend(alice, bob.addr, i, prevU, m3.Identifier(), 1, types.ZnnTokenStandard, nil)
		ub.FusedPlasma = pow.AccountBlockBasePlasma
		signAccountBlock(ub, alice)
		prevU = ub.Hash
		blocks = append(blocks, ub)
	}
	// 80 contiguous contract blocks (80 == 4,200,000 / 52,500, exact cap).
	prevC := types.ZeroHash
	for i := uint64(1); i <= 80; i++ {
		cb := &nom.AccountBlock{
			Version:              1,
			ChainIdentifier:      1,
			BlockType:            nom.BlockTypeContractReceive,
			Height:               i,
			PreviousHash:         prevC,
			MomentumAcknowledged: m3.Identifier(),
			Address:              types.PlasmaContract,
			FromBlockHash:        types.Hash{0x11, byte(i)},
		}
		cb.Hash = cb.ComputeHash()
		prevC = cb.Hash
		blocks = append(blocks, cb)
	}

	ordered280 := sortBlocksForContent(blocks)
	vars := pow.DefaultPlasmaVariables()
	usedFused := uint64(200) * pow.AccountBlockBasePlasma
	wantNextF := pow.NextResourcePrice(pow.MinResourcePrice, usedFused, vars.FusedPlasmaTarget, vars)
	wantNextW := pow.NextResourcePrice(pow.MinResourcePrice, 0, vars.PowPlasmaTarget, vars)

	m280 := &nom.Momentum{
		Version:         2,
		ChainIdentifier: 1,
		PreviousHash:    m3.Hash,
		Height:          4,
		TimestampUnix:   1_700_000_030,
		Content:         nom.NewMomentumContent(ordered280),
		ChangesHash:     storage.NewPatch().PatchHash(),
		NextFusionPrice: wantNextF,
		NextWorkPrice:   wantNextW,
	}
	signMomentum(m280, h.producer)

	if err := VerifyMomentum(h.ctx(), &nom.DetailedMomentum{Momentum: m280, AccountBlocks: ordered280}, 1_700_000_035); err != nil {
		t.Fatalf("post-DP momentum with 280 blocks (200 user + 80 contract) must pass, got: %v", err)
	}

	// 281st block MUST fail with ErrMContentTooBig before body iteration.
	extra := &nom.AccountBlock{
		Version:              1,
		ChainIdentifier:      1,
		BlockType:            nom.BlockTypeContractReceive,
		Height:               81,
		PreviousHash:         prevC,
		MomentumAcknowledged: m3.Identifier(),
		Address:              types.PlasmaContract,
		FromBlockHash:        types.Hash{0x11, 81},
	}
	extra.Hash = extra.ComputeHash()
	ordered281 := sortBlocksForContent(append(blocks, extra))
	m281 := m280.Copy()
	m281.Content = nom.NewMomentumContent(ordered281)
	if err := VerifyMomentum(h.ctx(), &nom.DetailedMomentum{Momentum: m281, AccountBlocks: ordered281}, 1_700_000_035); !errors.Is(err, vmerr.ErrMContentTooBig) {
		t.Fatalf("post-DP momentum with 281 blocks: got %v, want ErrMContentTooBig", err)
	}
}

// TestP4_04_DetailedContentPositionalMatchAndNonVerdictErrors verifies P4-04:
// VerifyDetailedContentMatch and VerifyMomentum enforce strict positional
// equality AccountBlocks[i].Header() == Content[i], returning plain non-verdict
// errors (IsValidationError == false, never ErrMHashInvalid / ErrMChangesHashInvalid)
// on permuted order, length mismatch, nil block, or header mismatch.
func TestP4_04_DetailedContentPositionalMatchAndNonVerdictErrors(t *testing.T) {
	t.Parallel()
	h := newHarness(t, nil)
	m1, err := h.mp.Frontier()
	if err != nil {
		t.Fatalf("Frontier: %v", err)
	}

	alice := makeKeypair(0xb1)
	bob := makeKeypair(0xb2)
	b1 := makeUserSend(alice, bob.addr, 1, types.ZeroHash, m1.Identifier(), 10, types.ZnnTokenStandard, nil)
	signAccountBlock(b1, alice)
	b2 := makeUserSend(bob, alice.addr, 1, types.ZeroHash, m1.Identifier(), 20, types.ZnnTokenStandard, nil)
	signAccountBlock(b2, bob)

	sorted := sortBlocksForContent([]*nom.AccountBlock{b1, b2})
	permuted := []*nom.AccountBlock{sorted[1], sorted[0]}

	m := &nom.Momentum{
		Version:         1,
		ChainIdentifier: 1,
		PreviousHash:    m1.Hash,
		Height:          2,
		TimestampUnix:   1_700_000_010,
		Content:         nom.NewMomentumContent(sorted),
		ChangesHash:     storage.NewPatch().PatchHash(),
	}
	signMomentum(m, h.producer)

	// Sanity: sorted order passes.
	if err := VerifyMomentum(h.ctx(), &nom.DetailedMomentum{Momentum: m, AccountBlocks: sorted}, 1_700_000_015); err != nil {
		t.Fatalf("sorted detailed momentum failed: %v", err)
	}

	cases := []struct {
		name   string
		blocks []*nom.AccountBlock
	}{
		{"permuted_order", permuted},
		{"length_mismatch_short", []*nom.AccountBlock{sorted[0]}},
		{"length_mismatch_long", []*nom.AccountBlock{sorted[0], sorted[1], sorted[1]}},
		{"nil_block", []*nom.AccountBlock{sorted[0], nil}},
		{"wrong_header", func() []*nom.AccountBlock {
			wrong := sorted[1].Copy()
			wrong.Amount = common.FromUint64(999)
			signAccountBlock(wrong, bob)
			return []*nom.AccountBlock{sorted[0], wrong}
		}()},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			dm := &nom.DetailedMomentum{Momentum: m, AccountBlocks: tc.blocks}
			err := VerifyMomentum(h.ctx(), dm, 1_700_000_015)
			if err == nil {
				t.Fatalf("expected error for %s, got nil", tc.name)
			}
			if vmerr.IsValidationError(err) {
				t.Fatalf("%s returned validation verdict %v; want plain non-verdict error", tc.name, err)
			}
			if errors.Is(err, vmerr.ErrMHashInvalid) || errors.Is(err, vmerr.ErrMChangesHashInvalid) {
				t.Fatalf("%s must never wrap ErrMHashInvalid/ErrMChangesHashInvalid, got %v", tc.name, err)
			}
			if directErr := VerifyDetailedContentMatch(dm); directErr == nil || vmerr.IsValidationError(directErr) {
				t.Fatalf("VerifyDetailedContentMatch(%s) = %v; want non-nil non-verdict error", tc.name, directErr)
			}
		})
	}
}

// TestP4_05_SporkEnforcementHeightZeroActivation verifies P4-05 / P2-02:
// a spork with Activated=true and EnforcementHeight=0 is inactive at height 1
// and active at height >= 2 (matching chain.IsSporkEnforcedAt).
func TestP4_05_SporkEnforcementHeightZeroActivation(t *testing.T) {
	t.Parallel()
	h := newHarness(t, nil)

	// Commit height 2 activating DynamicPlasmaSpork & EmbeddedRefundSpork with EnforcementHeight=0,
	// plus an inactive spork with Activated=false, EnforcementHeight=0.
	inactiveID := types.Hash{0xde, 0xad}
	m2 := h.commitNextMomentum(1_700_000_010, 1, 0, 0, nil, func(ms *chain.MomentumStore) {
		writeSpork(t, ms, types.DynamicPlasmaSpork, "DynamicPlasma", true, 0)
		writeSpork(t, ms, types.EmbeddedRefundSpork, "EmbeddedRefund", true, 0)
		writeSpork(t, ms, inactiveID, "Inactive", false, 0)
	})

	ms, rel := h.mp.GetFrontierMomentumStore()
	defer rel()

	for _, sporkID := range []types.Hash{types.DynamicPlasmaSpork, types.EmbeddedRefundSpork} {
		active1, err := isSporkActiveAtHeight(ms, 1, sporkID)
		if err != nil || active1 {
			t.Fatalf("spork %s at height 1 (enf=0): got (%v, %v), want (false, nil)", sporkID, active1, err)
		}
		active2, err := isSporkActiveAtHeight(ms, 2, sporkID)
		if err != nil || !active2 {
			t.Fatalf("spork %s at height 2 (enf=0): got (%v, %v), want (true, nil)", sporkID, active2, err)
		}
	}
	activeInactive, err := isSporkActiveAtHeight(ms, 2, inactiveID)
	if err != nil || activeInactive {
		t.Fatalf("inactive spork (enf=0) at height 2: got (%v, %v), want (false, nil)", activeInactive, err)
	}

	// Recovery height for EmbeddedRefundSpork with Activated=true, EnforcementHeight=0 is 2!
	recH, found, err := EmbeddedRefundRecoveryHeightWithParams(ms, 1, h.params)
	if err != nil || !found || recH != 2 {
		t.Fatalf("EmbeddedRefundRecoveryHeightWithParams(enf=0, sendH=1) = (%d, %v, %v), want (2, true, nil)", recH, found, err)
	}

	// VerifyMomentum at height 3 (prev=m2 at height 2, where DP with enf=0 is active) MUST require v2!
	m3v1 := &nom.Momentum{
		Version:         1,
		ChainIdentifier: 1,
		PreviousHash:    m2.Hash,
		Height:          3,
		TimestampUnix:   1_700_000_020,
		ChangesHash:     storage.NewPatch().PatchHash(),
	}
	if err := VerifyMomentum(h.ctx(), &nom.DetailedMomentum{Momentum: m3v1}, 1_700_000_025); !errors.Is(err, vmerr.ErrMVersionInvalid) {
		t.Fatalf("height 3 with DP enf=0 and Version=1: got %v, want ErrMVersionInvalid", err)
	}
}

// TestP4_07_CanonicalErrorMessagesAndWrapping verifies P4-07 exact error wording
// and sentinel wrapping across AccountBlock and Momentum verifiers.
func TestP4_07_CanonicalErrorMessagesAndWrapping(t *testing.T) {
	t.Parallel()
	h := newHarness(t, nil)
	m1, err := h.mp.Frontier()
	if err != nil {
		t.Fatalf("Frontier: %v", err)
	}

	alice := makeKeypair(0xc1)
	bob := makeKeypair(0xc2)

	// 1. AccountBlock chain-id mismatch formatting: "%w - expected %d but received %d" (historical swap: ErrMChainIdentifierMismatch).
	badChainBlk := makeUserSend(alice, bob.addr, 1, types.ZeroHash, m1.Identifier(), 10, types.ZnnTokenStandard, nil)
	badChainBlk.ChainIdentifier = 99
	signAccountBlock(badChainBlk, alice)
	if err := VerifyAccountBlock(h.ctx(), badChainBlk, false); !errors.Is(err, vmerr.ErrMChainIdentifierMismatch) || !strings.Contains(err.Error(), "- expected 1 but received 99") {
		t.Fatalf("AccountBlock chain-id mismatch: got %v, want ErrMChainIdentifierMismatch with '- expected 1 but received 99'", err)
	}

	// 2. Momentum chain-id mismatch formatting: "%w - expected %d but received %d".
	badChainMom := &nom.Momentum{
		Version:         1,
		ChainIdentifier: 99,
		PreviousHash:    m1.Hash,
		Height:          2,
		TimestampUnix:   1_700_000_010,
		ChangesHash:     storage.NewPatch().PatchHash(),
	}
	if err := VerifyMomentum(h.ctx(), &nom.DetailedMomentum{Momentum: badChainMom}, 1_700_000_015); !errors.Is(err, vmerr.ErrABChainIdentifierMismatch) || !strings.Contains(err.Error(), "- expected 1 but received 99") {
		t.Fatalf("Momentum chain-id mismatch: got %v, want ErrABChainIdentifierMismatch with '- expected 1 but received 99'", err)
	}

	// 3. ContractReceive referencing an unconfirmed FromBlockHash -> ErrABMAInvalidForAutoGenerated.
	unconfirmedSend := makeUserSend(alice, types.PlasmaContract, 1, types.ZeroHash, m1.Identifier(), 10, types.QsrTokenStandard, nil)
	signAccountBlock(unconfirmedSend, alice)
	if err := h.ap.AddAccountBlockTransaction(&chain.AccountBlockTransaction{
		Block:   unconfirmedSend,
		Changes: storage.NewPatch(),
	}, false, 0, 0); err != nil {
		t.Fatalf("AddAccountBlockTransaction unconfirmed: %v", err)
	}
	crUnconf := &nom.AccountBlock{
		Version:              1,
		ChainIdentifier:      1,
		BlockType:            nom.BlockTypeContractReceive,
		Height:               1,
		MomentumAcknowledged: m1.Identifier(),
		Address:              types.PlasmaContract,
		FromBlockHash:        unconfirmedSend.Hash,
	}
	crUnconf.Hash = crUnconf.ComputeHash()
	if err := VerifyAccountBlock(h.ctx(), crUnconf, false); !errors.Is(err, vmerr.ErrABMAInvalidForAutoGenerated) {
		t.Fatalf("ContractReceive unconfirmed FromBlockHash: got %v, want ErrABMAInvalidForAutoGenerated", err)
	}

	// 4. Descendant non-zero ChangesHash -> DescendantVerifyError("account-block changes-hash must be zero").
	confirmedSend := makeUserSend(bob, types.PlasmaContract, 1, types.ZeroHash, m1.Identifier(), 10, types.QsrTokenStandard, nil)
	signAccountBlock(confirmedSend, bob)
	m2 := h.commitNextMomentum(1_700_000_010, 1, 0, 0, []*nom.AccountBlock{confirmedSend}, func(ms *chain.MomentumStore) {
		writeSpork(t, ms, types.DynamicPlasmaSpork, "DynamicPlasma", true, 0)
	})

	badDesc := &nom.AccountBlock{
		Version:              1,
		ChainIdentifier:      1,
		BlockType:            nom.BlockTypeContractSend,
		Height:               1,
		MomentumAcknowledged: m2.Identifier(),
		Address:              types.PlasmaContract,
		ToAddress:            bob.addr,
		TokenStandard:        types.QsrTokenStandard,
		Amount:               common.FromUint64(10),
		ChangesHash:          types.Hash{0x42}, // non-zero!
	}
	badDesc.Hash = badDesc.ComputeHash()
	parentCR := &nom.AccountBlock{
		Version:              1,
		ChainIdentifier:      1,
		BlockType:            nom.BlockTypeContractReceive,
		Height:               2,
		PreviousHash:         badDesc.Hash,
		MomentumAcknowledged: m2.Identifier(),
		Address:              types.PlasmaContract,
		FromBlockHash:        confirmedSend.Hash,
		DescendantBlocks:     []*nom.AccountBlock{badDesc},
	}
	parentCR.Hash = parentCR.ComputeHash()
	if err := VerifyAccountBlockTransaction(h.ctx(), &chain.AccountBlockTransaction{Block: parentCR}, true, false); !errors.Is(err, vmerr.ErrABDescendantVerify) || !strings.Contains(err.Error(), "account-block changes-hash must be zero") {
		t.Fatalf("descendant non-zero ChangesHash: got %v, want DescendantVerifyError with 'account-block changes-hash must be zero'", err)
	}

	// 5. Post-DP fusion/work price mismatch formatting: "have %d, want %d: %w".
	m3 := h.commitNextMomentum(1_700_000_020, 2, 2_000, 1_500, nil, nil)
	vars := pow.DefaultPlasmaVariables()
	wantF := pow.NextResourcePrice(2_000, 0, vars.FusedPlasmaTarget, vars)
	wantW := pow.NextResourcePrice(1_500, 0, vars.PowPlasmaTarget, vars)

	mBadF := &nom.Momentum{
		Version:         2,
		ChainIdentifier: 1,
		PreviousHash:    m3.Hash,
		Height:          4,
		TimestampUnix:   1_700_000_030,
		ChangesHash:     storage.NewPatch().PatchHash(),
		NextFusionPrice: wantF + 7,
		NextWorkPrice:   wantW,
	}
	if err := VerifyMomentum(h.ctx(), &nom.DetailedMomentum{Momentum: mBadF}, 1_700_000_035); !errors.Is(err, vmerr.ErrMFusionPriceMismatch) || !strings.Contains(err.Error(), "have ") || !strings.Contains(err.Error(), "want ") {
		t.Fatalf("post-DP fusion price mismatch: got %v, want 'have X, want Y: ErrMFusionPriceMismatch'", err)
	}
	mBadW := mBadF.Copy()
	mBadW.NextFusionPrice = wantF
	mBadW.NextWorkPrice = wantW + 9
	if err := VerifyMomentum(h.ctx(), &nom.DetailedMomentum{Momentum: mBadW}, 1_700_000_035); !errors.Is(err, vmerr.ErrMWorkPriceMismatch) || !strings.Contains(err.Error(), "have ") || !strings.Contains(err.Error(), "want ") {
		t.Fatalf("post-DP work price mismatch: got %v, want 'have X, want Y: ErrMWorkPriceMismatch'", err)
	}

	// 6. Non-canonical acknowledgement in post-DP VerifyMomentum wraps BOTH
	// ErrMStaleAcknowledgement and ErrABMAMissing.
	bogusMA := types.HashHeight{Hash: types.Hash{0xfe, 0xed}, Height: 3}
	blkNonCanon := makeUserSend(alice, bob.addr, 1, types.ZeroHash, bogusMA, 10, types.ZnnTokenStandard, nil)
	blkNonCanon.FusedPlasma = 42_000
	signAccountBlock(blkNonCanon, alice)
	mNonCanon := &nom.Momentum{
		Version:         2,
		ChainIdentifier: 1,
		PreviousHash:    m3.Hash,
		Height:          4,
		TimestampUnix:   1_700_000_030,
		Content:         nom.NewMomentumContent([]*nom.AccountBlock{blkNonCanon}),
		ChangesHash:     storage.NewPatch().PatchHash(),
		NextFusionPrice: wantF,
		NextWorkPrice:   wantW,
	}
	errNonCanon := VerifyMomentum(h.ctx(), &nom.DetailedMomentum{Momentum: mNonCanon, AccountBlocks: []*nom.AccountBlock{blkNonCanon}}, 1_700_000_035)
	if !errors.Is(errNonCanon, vmerr.ErrMStaleAcknowledgement) || !errors.Is(errNonCanon, vmerr.ErrABMAMissing) {
		t.Fatalf("non-canonical ack in VerifyMomentum: got %v, want wrapped ErrMStaleAcknowledgement + ErrABMAMissing", errNonCanon)
	}
}

// TestP4_09_CustomProtocolParamsSporkIDsInVerifier verifies P4-09:
// verifier spork lookups route through ProtocolParams.Config() spork IDs
// instead of mutable package-level types.*Spork globals.
func TestP4_09_CustomProtocolParamsSporkIDsInVerifier(t *testing.T) {
	t.Parallel()
	customDP := types.Hash{0xaa, 0x01}
	customRefund := types.Hash{0xaa, 0x02}
	customAccel := types.Hash{0xaa, 0x03}
	customEpoch := types.Hash{0xaa, 0x04}

	cfg := common.AlphanetParams().Config()
	cfg.DynamicPlasmaSporkID = customDP
	cfg.EmbeddedRefundSporkID = customRefund
	cfg.AcceleratorSporkID = customAccel
	cfg.EpochRewardTermsSporkID = customEpoch
	cfg.ImplementedSporks[0].ID = customAccel
	cfg.ImplementedSporks[5].ID = customDP
	cfg.ImplementedSporks[6].ID = customRefund
	cfg.ImplementedSporks[7].ID = customEpoch
	params, err := common.NewProtocolParams(cfg)
	if err != nil {
		t.Fatalf("NewProtocolParams: %v", err)
	}

	h := newHarness(t, params)

	// Height 2: default Alphanet spork IDs are NOT active (and not even needed);
	// commit height 2 with customDP inactive to verify Version=1 passes.
	m2 := h.commitNextMomentum(1_700_000_010, 1, 0, 0, nil, func(ms *chain.MomentumStore) {
		writeSpork(t, ms, customDP, "CustomDP", false, 0)
	})
	m3v1 := &nom.Momentum{
		Version:         1,
		ChainIdentifier: 1,
		PreviousHash:    m2.Hash,
		Height:          3,
		TimestampUnix:   1_700_000_020,
		ChangesHash:     storage.NewPatch().PatchHash(),
	}
	if err := VerifyMomentum(h.ctx(), &nom.DetailedMomentum{Momentum: m3v1}, 1_700_000_025); err != nil {
		t.Fatalf("custom params before customDP activation should accept Version=1, got: %v", err)
	}

	// Also prove directly on a MomentumStore overlay that activating ONLY the default
	// global types.DynamicPlasmaSpork does NOT trigger DP under custom params!
	ov := storage.NewFlatOverlay(nil, nil, nil)
	msDefaultOnly := chain.NewMomentumStoreOverlay(ov, nil, nil)
	if err := msDefaultOnly.SetFrontier(m2); err != nil {
		t.Fatalf("SetFrontier: %v", err)
	}
	writeSpork(t, msDefaultOnly, types.DynamicPlasmaSpork, "DefaultDP", true, 0)
	if err := VerifyMomentum(NewStoreContext(msDefaultOnly, nil, nil, params), &nom.DetailedMomentum{Momentum: m3v1}, 1_700_000_025); err != nil {
		t.Fatalf("custom params must ignore default DynamicPlasmaSpork global, got: %v", err)
	}

	// Now activate customDP and customRefund at height 3 with EnforcementHeight=3 (active at h >= 3).
	m3 := h.commitNextMomentum(1_700_000_020, 1, 0, 0, nil, func(ms *chain.MomentumStore) {
		writeSpork(t, ms, customDP, "CustomDP", true, 3)
		writeSpork(t, ms, customRefund, "CustomRefund", true, 3)
	})

	ms, rel := h.mp.GetFrontierMomentumStore()
	defer rel()

	recH, found, err := EmbeddedRefundRecoveryHeightWithParams(ms, 1, params)
	if err != nil || !found || recH != 3 {
		t.Fatalf("EmbeddedRefundRecoveryHeightWithParams(customRefund, enf=3) = (%d, %v, %v), want (3, true, nil)", recH, found, err)
	}

	// Height 4 with Version=1 MUST now fail ErrMVersionInvalid because customDP is active at h=3!
	m4v1 := &nom.Momentum{
		Version:         1,
		ChainIdentifier: 1,
		PreviousHash:    m3.Hash,
		Height:          4,
		TimestampUnix:   1_700_000_030,
		ChangesHash:     storage.NewPatch().PatchHash(),
	}
	if err := VerifyMomentum(h.ctx(), &nom.DetailedMomentum{Momentum: m4v1}, 1_700_000_035); !errors.Is(err, vmerr.ErrMVersionInvalid) {
		t.Fatalf("height 4 with customDP active and Version=1: got %v, want ErrMVersionInvalid", err)
	}
}
