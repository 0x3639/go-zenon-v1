package pipeline

import (
	"bytes"
	"errors"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/contracts/auth_registry"
	"github.com/0x3639/go-zenon-v1/internal/vm/verifier"
)

func TestPQ05_Stage2StarkPreverifyGates(t *testing.T) {
	t.Parallel()

	params := common.AlphanetParams()
	var prodSeed, senderSeed [32]byte
	prodSeed[0] = 0x11
	senderSeed[0] = 0x22
	prodKP, err := crypto.NewMLDSA44PQKeyPair(prodSeed[:])
	if err != nil {
		t.Fatal(err)
	}
	senderKP, err := crypto.NewMLDSA44PQKeyPair(senderSeed[:])
	if err != nil {
		t.Fatal(err)
	}
	senderAddr, err := types.DerivePQAddressFromWire(senderKP.PublicKeyWire())
	if err != nil {
		t.Fatal(err)
	}

	blk := &nom.AccountBlock{
		Version:         2,
		ChainIdentifier: params.ChainIdentifier(),
		BlockType:       nom.BlockTypeUserSend,
		Height:          1,
		Address:         senderAddr,
		ToAddress:       types.AuthRegistryContract,
		Data:            auth_registry.SelectorRescueWithPoKoS[:],
		ProofWitness:    []byte{crypto.AlgProofWHIRSha3V1, 0x01, 0x02},
		PublicKey:       senderKP.PublicKeyWire(),
	}
	blk.Hash = blk.ComputeHash()
	blkSig, err := senderKP.SignBoundDeterministic(crypto.DomainAccountBlockV2, blk.Hash[:])
	if err != nil {
		t.Fatal(err)
	}
	blk.Signature = blkSig

	m := &nom.Momentum{
		Version:         3,
		ChainIdentifier: params.ChainIdentifier(),
		Height:          10,
		TimestampUnix:   1_700_000_100,
		Content:         nom.MomentumContent{blk.Header()},
		PublicKey:       prodKP.PublicKeyWire(),
	}
	m.Hash = m.ComputeHash()
	mSig, err := prodKP.SignBoundDeterministic(crypto.DomainMomentumV3, m.Hash[:])
	if err != nil {
		t.Fatal(err)
	}
	m.Signature = mSig

	dm := &nom.DetailedMomentum{
		Momentum:      m,
		AccountBlocks: []*nom.AccountBlock{blk},
	}
	pm := verifier.PreverifyMomentumWithCache(m, nil)

	// 1. Valid signed momentum within 512 KiB witness budget -> gate allows Stage-2 STARK preverify.
	if !shouldAllowStage2StarkPreverify(dm, nil, pm, params) {
		t.Fatal("expected shouldAllowStage2StarkPreverify=true on valid signed momentum within budget")
	}

	// 2. Structural mismatch -> gate blocks Stage-2 STARK preverify.
	if shouldAllowStage2StarkPreverify(dm, errors.New("mismatch"), pm, params) {
		t.Fatal("expected shouldAllowStage2StarkPreverify=false when structErr != nil")
	}

	// 3. Invalid momentum signature -> gate blocks Stage-2 STARK preverify.
	badMom := m.Copy()
	badMom.Signature = append([]byte(nil), m.Signature...)
	badMom.Signature[10] ^= 0xff
	badPM := verifier.PreverifyMomentumWithCache(badMom, nil)
	if shouldAllowStage2StarkPreverify(&nom.DetailedMomentum{Momentum: badMom, AccountBlocks: dm.AccountBlocks}, nil, badPM, params) {
		t.Fatal("expected shouldAllowStage2StarkPreverify=false when momentum signature is invalid")
	}

	// 4. Over-budget total ProofWitness (> 524,288 B) -> gate blocks Stage-2 STARK preverify.
	var overBlocks []*nom.AccountBlock
	for i := 0; i < 5; i++ {
		cp := blk.Copy()
		cp.ProofWitness = bytes.Repeat([]byte{crypto.AlgProofWHIRSha3V1}, 110_000)
		overBlocks = append(overBlocks, cp)
	}
	if shouldAllowStage2StarkPreverify(&nom.DetailedMomentum{Momentum: m, AccountBlocks: overBlocks}, nil, pm, params) {
		t.Fatal("expected shouldAllowStage2StarkPreverify=false when total ProofWitness exceeds budget")
	}
}
