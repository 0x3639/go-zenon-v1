package supervisor

import (
	"bytes"
	"crypto/ed25519"
	"errors"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/plasma"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/ptlc"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

func TestContractRegistryHighSporkBitsAndOnDemandCache(t *testing.T) {
	t.Parallel()

	params := common.AlphanetParams()
	pqMockMethod := &mockMethod{name: "PQRotateMock", selector: [4]byte{0xeb, 0x35, 0xf1, 0x42}}
	srMockMethod := &mockMethod{name: "SetMaxProtocolVersionMock", selector: [4]byte{0xc8, 0x07, 0xdc, 0x32}}

	b := NewFullRegistryBuilder(params)
	b.RegisterMethod(types.PillarContract, uint64(pow.SporkBitStateRoot), srMockMethod)
	b.RegisterMethod(types.AuthRegistryContract, uint64(pow.SporkBitPQAccounts), pqMockMethod)
	reg := b.Build()

	// Phase 0 mask (0x1f): Pillar lacks SetMaxProtocolVersionMock, AuthRegistry does not exist.
	phase0Mask := uint64(0x1f)
	if _, err := reg.GetMethod(phase0Mask, types.PillarContract, srMockMethod.selector[:]); !errors.Is(err, vmerr.ErrContractMethodNotFound) {
		t.Fatalf("Phase 0 mask: expected SetMaxProtocolVersionMock absent, got %v", err)
	}
	if _, err := reg.GetContract(phase0Mask, types.AuthRegistryContract); !errors.Is(err, vmerr.ErrContractDoesntExist) {
		t.Fatalf("Phase 0 mask: expected AuthRegistryContract absent, got %v", err)
	}
	if _, err := reg.GetMethod(phase0Mask, types.PtlcContract, ptlc.SelectorCreate[:]); err != nil {
		t.Fatalf("Phase 0 mask: Ptlc.Create missing: %v", err)
	}

	// Non-VM runtime spork bits (5..7: Libp2p, EmbeddedRefund, EpochRewardTerms) normalize to 0x1f fast path!
	if pow.NormalizeSporkMask(0xff) != 0x1f {
		t.Fatalf("NormalizeSporkMask(0xff) = 0x%x, want 0x1f", pow.NormalizeSporkMask(0xff))
	}

	// Spork #9 StateRoot active (Bit 8): unlocks Pillar method, still hides AuthRegistry (#10).
	srMask := phase0Mask | uint64(pow.SporkBitStateRoot)
	if m, err := reg.GetMethod(srMask, types.PillarContract, srMockMethod.selector[:]); err != nil || m != srMockMethod {
		t.Fatalf("StateRoot mask: Pillar method = (%v, %v), want srMockMethod", m, err)
	}
	if _, err := reg.GetContract(srMask, types.AuthRegistryContract); !errors.Is(err, vmerr.ErrContractDoesntExist) {
		t.Fatalf("StateRoot mask: AuthRegistryContract should remain absent before Spork #10, got %v", err)
	}

	// Spork #14 Sunset active ALONE implies PQAccounts (Bit 9) AND StateRoot (Bit 8) via downward closure!
	sunsetRaw := uint64(pow.SporkBitLegacyCryptoSunset | pow.SporkBitDynamicPlasma)
	if m, err := reg.GetMethod(sunsetRaw, types.AuthRegistryContract, pqMockMethod.selector[:]); err != nil || m != pqMockMethod {
		t.Fatalf("Sunset mask downward closure: AuthRegistry method = (%v, %v), want pqMockMethod", m, err)
	}
	if m, err := reg.GetMethod(sunsetRaw, types.PillarContract, srMockMethod.selector[:]); err != nil || m != srMockMethod {
		t.Fatalf("Sunset mask downward closure: Pillar StateRoot method = (%v, %v), want srMockMethod", m, err)
	}
	if _, err := reg.GetMethod(sunsetRaw, types.PlasmaContract, plasma.SelectorSetVariables[:]); err != nil {
		t.Fatalf("Sunset+DP mask: Plasma.SetVariables missing: %v", err)
	}
}

func TestAccountStoreKVReaderServesCachedPKAndLegacyEd25519PK(t *testing.T) {
	t.Parallel()

	var seed [32]byte
	seed[0] = 0x55
	mlPub, _, err := crypto.MLDSA44KeyPairFromSeed(seed[:])
	if err != nil {
		t.Fatalf("MLDSA44KeyPairFromSeed: %v", err)
	}
	wire01 := append([]byte{crypto.AlgMLDSA44}, mlPub...)
	edPriv := ed25519.NewKeyFromSeed(seed[:])
	edRaw := edPriv.Public().(ed25519.PublicKey)

	addr, err := types.DerivePQAddressFromWire(wire01)
	if err != nil {
		t.Fatalf("DerivePQAddressFromWire: %v", err)
	}

	uncommittedOv := storage.NewFlatOverlay(nil, nil, nil)
	uncommittedAS := chain.NewAccountStoreOverlay(addr, uncommittedOv)

	// Directly exercise &accountStoreKVReader{as: ...}.Get on [0x09] and [0x0a] (F-03, L-8):
	adapter := &accountStoreKVReader{as: uncommittedAS}

	// Absent keys return storage.ErrNotFound.
	if _, _, err := adapter.Get([]byte{chain.KeyAccountCachedPublicKey}); !errors.Is(err, storage.ErrNotFound) {
		t.Fatalf("absent [0x09] err = %v, want storage.ErrNotFound", err)
	}
	if _, _, err := adapter.Get([]byte{chain.KeyAccountLegacyEd25519PK}); !errors.Is(err, storage.ErrNotFound) {
		t.Fatalf("absent [0x0a] err = %v, want storage.ErrNotFound", err)
	}

	if err := uncommittedAS.SetCachedPublicKey(wire01); err != nil {
		t.Fatalf("SetCachedPublicKey: %v", err)
	}
	if err := uncommittedAS.SetLegacyEd25519PK(edRaw); err != nil {
		t.Fatalf("SetLegacyEd25519PK: %v", err)
	}

	// Exact 1-byte keys succeed; malformed 2-byte keys return storage.ErrNotFound.
	raw09, c09, err := adapter.Get([]byte{chain.KeyAccountCachedPublicKey})
	if err != nil || !bytes.Equal(raw09, wire01) {
		t.Fatalf("adapter.Get([0x09]) = (%v), mismatch", err)
	}
	_ = c09.Close()
	if _, _, err := adapter.Get([]byte{chain.KeyAccountCachedPublicKey, 0x00}); !errors.Is(err, storage.ErrNotFound) {
		t.Fatalf("adapter.Get([0x09,0x00]) = %v, want ErrNotFound", err)
	}

	raw0a, c0a, err := adapter.Get([]byte{chain.KeyAccountLegacyEd25519PK})
	if err != nil || !bytes.Equal(raw0a, edRaw) {
		t.Fatalf("adapter.Get([0x0a]) = (%v), mismatch", err)
	}
	_ = c0a.Close()
	if _, _, err := adapter.Get([]byte{chain.KeyAccountLegacyEd25519PK, 0x00}); !errors.Is(err, storage.ErrNotFound) {
		t.Fatalf("adapter.Get([0x0a,0x00]) = %v, want ErrNotFound", err)
	}

	// Also verify overlay layered directly over adapter reads [0x09] and [0x0a] cleanly.
	childOv := storage.NewFlatOverlay(adapter, nil, nil)
	childAS := chain.NewAccountStoreOverlay(addr, childOv)
	gotPub, ok, err := childAS.GetCachedPublicKey()
	if err != nil || !ok || !bytes.Equal(gotPub, wire01) {
		t.Fatalf("childAS.GetCachedPublicKey over accountStoreKVReader = (ok=%v, err=%v)", ok, err)
	}
	gotEd, ok, err := childAS.GetLegacyEd25519PK()
	if err != nil || !ok || !bytes.Equal(gotEd[:], edRaw) {
		t.Fatalf("childAS.GetLegacyEd25519PK over accountStoreKVReader = (ok=%v, err=%v)", ok, err)
	}
}

func TestSupervisorStampsVerifiedFrontierHeightAndVMPtlcRevealParity(t *testing.T) {
	t.Parallel()

	h := newSupHarness(t, nil)
	alice := newKP(0x81)
	bob := newKP(0x82)
	ptlcTarget := newKP(0x83)

	_ = h.commitGenesis(func(ms *chain.MomentumStore) {
		seedBalance(t, ms, alice.addr, types.ZnnTokenStandard, common.FromUint64(10_000_000_000))
		key := plasma.FusedAmountKey(alice.addr)
		b32 := common.FromUint64(10_000_000_000).ToBytes32()
		if err := ms.GetAccountStore(types.PlasmaContract).SetStorage(key[:], b32[:]); err != nil {
			t.Fatalf("seed fused: %v", err)
		}
		seedSpork(t, ms, types.PtlcSpork, "PtlcSpork", true, 2)
	})
	m2 := h.commitCustomMomentum(1_700_000_010, 1, 0, 0, nil)
	// Advance frontier to H=3 while sendCreate below acknowledges m2 (H=2 != H_frontier=3)
	// so VerifiedFrontierHeight MUST stamp 3 (the verification frontier), NOT 2 (H_ack, R2-02)!
	m3Empty := h.commitCustomMomentum(1_700_000_015, 1, 0, 0, nil)

	sup := NewSupervisor(SupervisorConfig{
		Registry:   NewFullRegistry(h.params),
		Params:     h.params,
		ChainCache: h.chainCache,
	})
	mvm := NewMomentumVM(sup)

	createData, err := ptlc.ABI().PackMethod(
		"Create",
		int64(1_700_005_000),
		uint8(ptlc.PointTypeEd25519),
		[]byte(ptlcTarget.pub),
		bob.addr,
	)
	if err != nil {
		t.Fatalf("PackMethod Ptlc.Create: %v", err)
	}
	sendCreate := &nom.AccountBlock{
		Version:              1,
		ChainIdentifier:      h.params.ChainIdentifier(),
		BlockType:            nom.BlockTypeUserSend,
		Height:               1,
		MomentumAcknowledged: m2.Identifier(), // H_ack = 2 while frontier = 3!
		Address:              alice.addr,
		ToAddress:            types.PtlcContract,
		Amount:               common.FromUint64(100_000_000),
		TokenStandard:        types.ZnnTokenStandard,
		Data:                 createData,
		FusedPlasma:          pow.EmbeddedSimplePlasma,
	}

	// Build internal (SkipVerify) first to populate BasePlasma/TotalPlasma/ChangesHash,
	// then sign and run external ApplyBlock to pin VerifiedFrontierHeight == m3Empty.Height (3 != 2, R2-02)!
	vctx := verifier.NewPoolContext(h.mp, h.ap, h.params).WithMomentumStoreLoader(h.mp.GetMomentumStoreAt)
	buildOpts := DefaultApplyOptions()
	buildOpts.External = false
	buildOpts.SkipVerify = true
	builtTx, err := sup.ApplyBlock(vctx, sendCreate, buildOpts)
	if err != nil {
		t.Fatalf("sup.ApplyBlock(internal build): %v", err)
	}
	if builtTx.VerifiedFrontierHeight != m3Empty.Height {
		t.Fatalf("builtTx.VerifiedFrontierHeight = %d, want %d (H_ack=%d)", builtTx.VerifiedFrontierHeight, m3Empty.Height, m2.Height)
	}
	signAB(builtTx.Block, alice)

	extOpts := DefaultApplyOptions()
	extOpts.StoreLoader = h.mp.GetMomentumStoreAt
	txSend, err := sup.ApplyBlock(vctx, builtTx.Block, extOpts)
	if err != nil {
		t.Fatalf("sup.ApplyBlock(external Ptlc.Create): %v", err)
	}
	if txSend.VerifiedFrontierHeight != m3Empty.Height {
		t.Fatalf("txSend.VerifiedFrontierHeight = %d, want %d (H_ack=%d)", txSend.VerifiedFrontierHeight, m3Empty.Height, m2.Height)
	}

	// R3-03: When opts.MomentumStore is explicitly pinned at an older height (m2, H=2 < pool H=3),
	// VerifiedFrontierHeight MUST be capped to opts.MomentumStore's height (2)!
	msAt2, relAt2, err := h.mp.GetMomentumStoreAt(m2.Identifier())
	if err != nil {
		t.Fatalf("GetMomentumStoreAt(m2): %v", err)
	}
	pinnedOpts := DefaultApplyOptions()
	pinnedOpts.MomentumStore = msAt2
	pinnedOpts.StoreLoader = h.mp.GetMomentumStoreAt
	txPinned, err := sup.ApplyBlock(vctx, builtTx.Block, pinnedOpts)
	relAt2()
	if err != nil {
		t.Fatalf("sup.ApplyBlock(opts.MomentumStore=m2): %v", err)
	}
	if txPinned.VerifiedFrontierHeight != m2.Height {
		t.Fatalf("txPinned.VerifiedFrontierHeight with opts.MomentumStore@2 = %d, want %d", txPinned.VerifiedFrontierHeight, m2.Height)
	}

	// Commit Momentum 4 containing Alice's UserSend via real MomentumVM!
	commitMom := func(prev *nom.Momentum, ts uint64, blocks []*nom.AccountBlock) *nom.Momentum {
		t.Helper()
		ms, rel := h.mp.GetFrontierMomentumStore()
		defer rel()
		ordered := sortAccountBlocks(blocks)
		cand := &nom.Momentum{
			Version:         1,
			ChainIdentifier: h.params.ChainIdentifier(),
			PreviousHash:    prev.Hash,
			Height:          prev.Height + 1,
			TimestampUnix:   ts,
			Content:         nom.NewMomentumContent(ordered),
		}
		mtx, mErr := mvm.ApplyMomentum(ms, &nom.DetailedMomentum{
			Momentum:      cand,
			AccountBlocks: ordered,
		}, ApplyMomentumOptions{
			NowUnix:          ts + 5,
			BuildChangesHash: true,
			StoreLoader:      h.mp.GetMomentumStoreAt,
		})
		if mErr != nil {
			t.Fatalf("ApplyMomentum(h=%d): %v", cand.Height, mErr)
		}
		signMom(mtx.Detailed.Momentum, h.producer)
		if err := h.mp.AddMomentumTransaction(mtx); err != nil {
			t.Fatalf("AddMomentumTransaction(h=%d): %v", cand.Height, err)
		}
		return mtx.Detailed.Momentum
	}

	m4 := commitMom(m3Empty, 1_700_000_020, []*nom.AccountBlock{txSend.Block})

	// Generate real VM PtlcContract ContractReceive (with Data == be_u64(1)) and commit at H=5!
	vctxRecv := verifier.NewPoolContext(h.mp, h.ap, h.params).WithMomentumStoreLoader(h.mp.GetMomentumStoreAt)
	genTx, methodErr, err := sup.GenerateContractReceive(vctxRecv, types.PtlcContract, txSend.Block.Hash, m4.Identifier(), nil)
	if err != nil || methodErr != nil {
		t.Fatalf("GenerateContractReceive(Ptlc.Create): methodErr=%v err=%v", methodErr, err)
	}
	_ = commitMom(m4, 1_700_000_030, []*nom.AccountBlock{genTx.Block})

	var wantPK [crypto.Ed25519PubKeySize]byte
	copy(wantPK[:], ptlcTarget.pub)
	if gotPK, ok := h.mp.ExternalRevealIndex().Lookup(ptlcTarget.addr); !ok || gotPK != wantPK {
		t.Fatalf("live ExternalRevealIndex missed VM-executed Ptlc.Create reveal: ok=%v", ok)
	}

	v4 := h.nomStore.AcquireView()
	defer v4.Release()
	rebuilt := chain.NewExternalEd25519RevealIndex()
	if err := rebuilt.RebuildFromStore(v4); err != nil {
		t.Fatalf("RebuildFromStore: %v", err)
	}
	if rebuilt.Identifier() != h.mp.ExternalRevealIndex().Identifier() {
		t.Fatalf("Identifier mismatch: rebuilt=%+v live=%+v", rebuilt.Identifier(), h.mp.ExternalRevealIndex().Identifier())
	}
	gotLive := h.mp.ExternalRevealIndex().Entries()
	gotRebuilt := rebuilt.Entries()
	if len(gotRebuilt) != len(gotLive) {
		t.Fatalf("rebuilt len=%d != live len=%d", len(gotRebuilt), len(gotLive))
	}
	for i := range gotLive {
		if gotRebuilt[i] != gotLive[i] {
			t.Fatalf("entry[%d] mismatch: rebuilt=%+v live=%+v", i, gotRebuilt[i], gotLive[i])
		}
	}
}
