package protocol_test

import (
	"bytes"
	"errors"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/protocol"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

func makeWireV2Block(t *testing.T, sigSeed byte) *nom.AccountBlock {
	t.Helper()
	pk := make([]byte, crypto.WireMLDSA44PubSize)
	pk[0] = crypto.AlgMLDSA44
	for i := 1; i < len(pk); i++ {
		pk[i] = byte((i*17 + 9) & 0xff)
	}
	sig := make([]byte, crypto.WireMLDSA44SigSize)
	sig[0] = crypto.AlgMLDSA44
	for i := 1; i < len(sig); i++ {
		sig[i] = sigSeed ^ byte(i&0xff)
	}
	proof := make([]byte, 1024)
	proof[0] = crypto.AlgProofWHIRSha3V1
	for i := 1; i < len(proof); i++ {
		proof[i] = sigSeed + byte(i)
	}
	equix := bytes.Repeat([]byte{0x42}, crypto.EquiXSolutionSize)
	addr, err := types.DerivePQAddressFromWire(pk)
	if err != nil {
		t.Fatalf("DerivePQAddressFromWire: %v", err)
	}
	blk := &nom.AccountBlock{
		Version:              2,
		ChainIdentifier:      1,
		BlockType:            nom.BlockTypeUserSend,
		Height:               1,
		MomentumAcknowledged: types.HashHeight{Hash: types.Hash{0x01}, Height: 1},
		Address:              addr,
		ToAddress:            types.AuthRegistryContract,
		Amount:               common.FromUint64(500),
		TokenStandard:        types.ZnnTokenStandard,
		Data:                 []byte{0xeb, 0x35, 0xf1, 0x42},
		FusedPlasma:          52_500,
		Difficulty:           1 << 16,
		Nonce:                nom.Nonce{Data: [8]byte{9, 8, 7, 6, 5, 4, 3, 2}},
		BasePlasma:           73_500,
		TotalPlasma:          126_000,
		ChangesHash:          types.Hash{0x55},
		PublicKey:            pk,
		Signature:            sig,
		ProofWitness:         proof,
		EquiXSolution:        equix,
	}
	blk.Hash = blk.ComputeHash()
	return blk
}

func TestTxGossipDedupKeyWitnessSeparationAndPenaltyBudget(t *testing.T) {
	t.Parallel()

	good := makeWireV2Block(t, 0x11)
	corrupted := good.Copy()
	corrupted.Signature[10] ^= 0xff // same header Hash, corrupted uncommitted witness

	if good.Hash != corrupted.Hash {
		t.Fatal("witness corruption unexpectedly altered AccountBlock.Hash")
	}
	goodKey := protocol.TxGossipDedupKey(good)
	badKey := protocol.TxGossipDedupKey(corrupted)
	if goodKey == good.Hash {
		t.Fatal("Version=2 TxGossipDedupKey must not equal raw blk.Hash")
	}
	if goodKey == badKey {
		t.Fatal("TxGossipDedupKey collided between authentic and corrupted witnesses (C03 regression)")
	}

	// Version=1 TxGossipDedupKey MUST equal raw blk.Hash (100% Phase-0 compatibility).
	v1 := good.Copy()
	v1.Version = 1
	v1.ProofWitness = nil
	v1.EquiXSolution = nil
	v1.Hash = v1.ComputeHash()
	if got := protocol.TxGossipDedupKey(v1); got != v1.Hash {
		t.Fatalf("Version=1 TxGossipDedupKey = %s, want blk.Hash %s", got, v1.Hash)
	}

	// Recording badKey in KnownTxs must NEVER suppress goodKey.
	q := protocol.NewBroadcastQueue(0, 0)
	q.MarkKnownTx(badKey)
	if !q.KnownTxs().Has(badKey) {
		t.Fatal("KnownTxs missing badKey")
	}
	if q.KnownTxs().Has(goodKey) {
		t.Fatal("KnownTxs suppressed authentic v2 witness after seeing corrupted witness")
	}

	// Verify InvalidWitnessPenalty = 512 drives RequestBudget across bounded debt floor.
	rb := protocol.NewRequestBudget(protocol.BudgetConfig{
		LookupRatePerSec: 8192,
		LookupBurst:      1024,
		LookupMaxDebt:    1024,
		MaxPaceWait:      -1,
	})
	// 1024 burst + 1024 maxDebt = 2048 tokens = 4 x 512 charges allowed; 5th exceeds!
	for i := 0; i < 4; i++ {
		if err := rb.ChargeInvalidWitness(); err != nil {
			t.Fatalf("ChargeInvalidWitness #%d failed prematurely: %v", i+1, err)
		}
	}
	if err := rb.ChargeInvalidWitness(); !errors.Is(err, protocol.ErrRequestBudgetExceeded) {
		t.Fatalf("5th ChargeInvalidWitness err = %v, want ErrRequestBudgetExceeded", err)
	}
}

func TestBlocksMsgServesFullRehydratedV2BlocksAndMomentumV3(t *testing.T) {
	t.Parallel()

	eng := storage.NewMemEngine()
	opts := storage.DefaultVersionedOptions()
	opts.KnownNewKey = storage.IsNomKnownNewKey
	vs, err := storage.NewVersionedStore(eng, opts)
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	defer func() { _ = vs.Close() }()

	mp, err := chain.NewMomentumPool(chain.MomentumPoolConfig{NomStore: vs})
	if err != nil {
		t.Fatalf("NewMomentumPool: %v", err)
	}
	defer func() { _ = mp.Close() }()

	m1 := &nom.Momentum{
		Version:         1,
		ChainIdentifier: 1,
		Height:          1,
		TimestampUnix:   1_700_000_000,
		ChangesHash:     storage.NewPatch().PatchHash(),
	}
	m1.Hash = m1.ComputeHash()
	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{Momentum: m1},
		Changes:  storage.NewPatch(),
	}); err != nil {
		t.Fatalf("AddMomentumTransaction(1): %v", err)
	}

	blk := makeWireV2Block(t, 0x77)
	blk.MomentumAcknowledged = m1.Identifier()
	blk.Hash = blk.ComputeHash()

	ms1, rel1 := mp.GetFrontierMomentumStore()
	ov := storage.NewFlatOverlay(ms1.KVReader(), nil, nil)
	wMS := chain.NewMomentumStoreOverlay(ov, nil, nil)
	acctOv := storage.NewFlatOverlay(wMS.GetAccountStore(blk.Address).KVReader(), nil, nil)
	as := chain.NewAccountStoreOverlay(blk.Address, acctOv)
	if err := as.SetFrontier(blk); err != nil {
		rel1()
		t.Fatalf("SetFrontier: %v", err)
	}
	if err := wMS.ApplyAccountBlockCommit(blk, acctOv.Changes(), 2); err != nil {
		rel1()
		t.Fatalf("ApplyAccountBlockCommit: %v", err)
	}
	rel1()

	changes := wMS.MomentumChanges()
	m2 := &nom.Momentum{
		Version:         3,
		ChainIdentifier: 1,
		PreviousHash:    m1.Hash,
		Height:          2,
		TimestampUnix:   1_700_000_010,
		Content:         nom.NewMomentumContent([]*nom.AccountBlock{blk}),
		ChangesHash:     changes.PatchHash(),
		NextFusionPrice: 0,
		NextWorkPrice:   0,
		StateRoot:       types.Hash{0xca, 0xfe, 0xba, 0xbe},
	}
	m2.Hash = m2.ComputeHash()

	if err := mp.AddMomentumTransaction(&chain.MomentumTransaction{
		Detailed: &nom.DetailedMomentum{
			Momentum:      m2,
			AccountBlocks: []*nom.AccountBlock{blk},
		},
		Changes: changes,
	}); err != nil {
		t.Fatalf("AddMomentumTransaction(2): %v", err)
	}

	// BuildBlocksResponse -> DecodeBlocksMsg MUST serve the full Momentum v3
	// StateRoot AND the rehydrated v2 AccountBlock witnesses!
	ms2, rel2 := mp.GetFrontierMomentumStore()
	payload, count, _, misses, err := protocol.BuildBlocksResponse(ms2, []types.Hash{m2.Hash})
	rel2()
	if err != nil {
		t.Fatalf("BuildBlocksResponse: %v", err)
	}
	if count != 1 || misses != 0 {
		t.Fatalf("BuildBlocksResponse count=%d misses=%d, want (1, 0)", count, misses)
	}

	decoded, err := protocol.DecodeBlocksMsg(payload)
	if err != nil {
		t.Fatalf("DecodeBlocksMsg: %v", err)
	}
	if len(decoded) != 1 || decoded[0].Momentum.StateRoot != m2.StateRoot {
		t.Fatalf("decoded Momentum v3 StateRoot mismatch")
	}
	if len(decoded[0].AccountBlocks) != 1 || !blk.EqualBytes(decoded[0].AccountBlocks[0]) {
		t.Fatal("BlocksMsg failed to serve full rehydrated AccountBlock v2 witness")
	}

	// If a MomentumStore lacks [0x11] sidecars (simulated witness-pruned store),
	// LoadMomentumAccountBlocks MUST fail closed with ErrMissingWitnessSidecar
	// rather than serving stripped empty-witness blocks over P2P!
	view := vs.AcquireView()
	strippedOnlyMS := chain.NewMomentumStoreReader(&noSidecarKVReader{KVReader: view}, nil, nil, nil)
	_, loadErr := protocol.LoadMomentumAccountBlocks(strippedOnlyMS, m2)
	view.Release()
	if !errors.Is(loadErr, nom.ErrMissingWitnessSidecar) {
		t.Fatalf("LoadMomentumAccountBlocks without [0x11] err = %v, want ErrMissingWitnessSidecar", loadErr)
	}
}

type noSidecarKVReader struct {
	storage.KVReader
}
