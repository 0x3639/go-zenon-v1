package protocol

import (
	"context"
	"errors"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/supervisor"
)

func TestMinUserBlockBasePlasmaIsStrictLowerBound(t *testing.T) {
	var userA, userB types.Address
	userA[0], userA[19] = types.UserAddrByte, 0x11
	userB[0], userB[19] = types.UserAddrByte, 0x22

	// Valid embedded Fuse(address) call (4-byte selector + 32-byte padded address).
	fuseData := make([]byte, 36)
	fuseData[0], fuseData[1], fuseData[2], fuseData[3] = 0x5a, 0xc9, 0x42, 0xe8

	cases := []struct {
		name string
		blk  *nom.AccountBlock
	}{
		{
			name: "user_receive",
			blk: &nom.AccountBlock{
				BlockType: nom.BlockTypeUserReceive,
				Address:   userA,
			},
		},
		{
			name: "user_send_empty_data",
			blk: &nom.AccountBlock{
				BlockType: nom.BlockTypeUserSend,
				Address:   userA,
				ToAddress: userB,
			},
		},
		{
			name: "user_send_100b_data",
			blk: &nom.AccountBlock{
				BlockType: nom.BlockTypeUserSend,
				Address:   userA,
				ToAddress: userB,
				Data:      make([]byte, 100),
			},
		},
		{
			name: "user_send_to_embedded_fuse",
			blk: &nom.AccountBlock{
				BlockType: nom.BlockTypeUserSend,
				Address:   userA,
				ToAddress: types.PlasmaContract,
				Data:      fuseData,
			},
		},
	}

	fullMask := uint8(pow.SporkBitAccelerator | pow.SporkBitBridgeAndLiquidity | pow.SporkBitHtlc | pow.SporkBitDynamicPlasma | pow.SporkBitPtlc)
	for _, tc := range cases {
		lower := minUserBlockBasePlasma(tc.blk)
		canonical, err := pow.GetBasePlasmaForAccountBlock(tc.blk, fullMask)
		if err != nil {
			t.Fatalf("%s: GetBasePlasmaForAccountBlock: %v", tc.name, err)
		}
		if lower > canonical {
			t.Fatalf("%s: minUserBlockBasePlasma=%d > canonical=%d", tc.name, lower, canonical)
		}
	}
}

func TestCheapGossipPreCheckRejectsUnderpricedBeforeApplyBlock(t *testing.T) {
	eng := storage.NewMemEngine()
	defer eng.Close()
	vs, err := storage.NewVersionedStore(eng, storage.DefaultVersionedOptions())
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	defer vs.Close()

	params := common.AlphanetParams()
	ap := chain.NewAccountPool(vs)
	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{
		NomStore:    vs,
		AccountPool: ap,
		Params:      params,
	})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer mp.Close()

	// Commit genesis M1 with DynamicPlasmaSpork active at height 0, and M2 (V2, pF=1100).
	p1 := storage.NewPatch()
	rawDP, _ := chain.SporkRecord{ID: types.DynamicPlasmaSpork, Name: "dp", Activated: true, EnforcementHeight: 0}.EncodeABI()
	kDP := chain.NomSporkKey(types.DynamicPlasmaSpork)
	p1.Put(kDP[:], rawDP)
	m1 := &nom.Momentum{Version: 1, ChainIdentifier: params.ChainIdentifier(), Height: 1, TimestampUnix: 1_700_000_000}
	m1.Hash = m1.ComputeHash()
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m1},
		Changes:  p1,
	}); err != nil {
		t.Fatalf("commit M1: %v", err)
	}
	m2 := &nom.Momentum{
		Version:         2,
		ChainIdentifier: params.ChainIdentifier(),
		PreviousHash:    m1.Hash,
		Height:          2,
		TimestampUnix:   1_700_000_010,
		NextFusionPrice: 1100,
		NextWorkPrice:   1000,
	}
	m2.Hash = m2.ComputeHash()
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m2},
		Changes:  storage.NewPatch(),
	}); err != nil {
		t.Fatalf("commit M2: %v", err)
	}

	reg := supervisor.NewFullRegistry(params)
	sup := supervisor.NewSupervisor(supervisor.SupervisorConfig{
		Registry: reg,
		Params:   params,
	})
	mvm := supervisor.NewMomentumVM(sup)
	pm, err := NewProtocolManager(ManagerConfig{
		MomentumPool:                           mp,
		NomStore:                               vs,
		AccountPool:                            ap,
		Supervisor:                             sup,
		MomentumVM:                             mvm,
		Params:                                 params,
		InsecureSkipSealVerificationForTesting: true,
	})
	if err != nil {
		t.Fatalf("NewProtocolManager: %v", err)
	}

	var alice, bob types.Address
	alice[0], alice[19] = types.UserAddrByte, 0x31
	bob[0], bob[19] = types.UserAddrByte, 0x32

	// Gossip block with BOGUS/EMPTY signature and underpriced FusedPlasma=1000 (< 21,000)
	// on an account with NO uncommitted entries: cheap pre-check MUST reject with
	// pow.ErrBlockPriceTooSmall BEFORE ApplyBlock runs signature verification!
	underpricedBogus := &nom.AccountBlock{
		Version:              1,
		ChainIdentifier:      params.ChainIdentifier(),
		BlockType:            nom.BlockTypeUserSend,
		Height:               1,
		MomentumAcknowledged: m2.Identifier(),
		Address:              alice,
		ToAddress:            bob,
		FusedPlasma:          1000,
		// Deliberately empty PublicKey & Signature: ApplyBlock would fail with ErrInvalidSignature!
	}
	underpricedBogus.Hash = underpricedBogus.ComputeHash()

	err = pm.admitAccountBlock(context.Background(), underpricedBogus, chain.AdmissionWaitPolicy{NoWait: true}, true)
	if !errors.Is(err, pow.ErrBlockPriceTooSmall) {
		t.Fatalf("cheap gossip pre-check err = %v, want pow.ErrBlockPriceTooSmall before ApplyBlock", err)
	}

	// Non-gossip (RPC) path does NOT use the gossip pre-check and reaches ApplyBlock (non-price error).
	errRPC := pm.admitAccountBlock(context.Background(), underpricedBogus, chain.AdmissionWaitPolicy{NoWait: true}, false)
	if errors.Is(errRPC, pow.ErrBlockPriceTooSmall) {
		t.Fatalf("RPC path unexpectedly hit gossip-only pre-check: %v", errRPC)
	}

	// When alice ALREADY holds an uncommitted entry, gossip bypasses the cheap pre-check
	// so Case-2 competing fork comparison still reaches ApplyBlock / AccountPool!
	existing := &nom.AccountBlock{
		Version:              1,
		ChainIdentifier:      params.ChainIdentifier(),
		BlockType:            nom.BlockTypeUserSend,
		Height:               1,
		MomentumAcknowledged: m2.Identifier(),
		Address:              alice,
		ToAddress:            bob,
		FusedPlasma:          23_100,
		BasePlasma:           21_000,
		TotalPlasma:          23_100,
	}
	existing.Hash = existing.ComputeHash()
	if err := ap.AddAccountBlockTransaction(&chain.AccountBlockTransaction{Block: existing}, true, 1100, 1000); err != nil {
		t.Fatalf("seed existing block: %v", err)
	}
	errCase2 := pm.admitAccountBlock(context.Background(), underpricedBogus, chain.AdmissionWaitPolicy{NoWait: true}, true)
	if errors.Is(errCase2, pow.ErrBlockPriceTooSmall) {
		t.Fatalf("gossip with existing uncommitted entry hit cheap pre-check instead of reaching ApplyBlock: %v", errCase2)
	}
}
