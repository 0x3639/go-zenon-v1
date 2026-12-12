package supervisor

import (
	"bytes"
	"errors"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

func TestH1PreContractReceiveRulesRejectsVersion2SpoofedStandaloneContractSend(t *testing.T) {
	t.Parallel()

	descV1 := &nom.AccountBlock{
		Version:         1,
		ChainIdentifier: 1,
		BlockType:       nom.BlockTypeContractSend,
		Height:          1,
		Address:         types.PlasmaContract,
		TokenStandard:   types.ZnnTokenStandard,
	}
	descV1.Hash = descV1.ComputeHash()

	parentCR := &nom.AccountBlock{
		Version:          1,
		ChainIdentifier:  1,
		BlockType:        nom.BlockTypeContractReceive,
		Height:           2,
		PreviousHash:     descV1.Hash,
		Address:          types.PlasmaContract,
		TokenStandard:    types.ZnnTokenStandard,
		DescendantBlocks: []*nom.AccountBlock{descV1},
	}
	parentCR.Hash = parentCR.ComputeHash()

	// Valid pre-14,567,887 v1 standalone ContractSend passes when contractReceiveRules == false.
	if err := verifyDetailedAccountBlockCommitments([]*nom.AccountBlock{descV1.Copy(), parentCR}, false); err != nil {
		t.Fatalf("valid v1 standalone ContractSend rejected: %v", err)
	}

	// H-1 exploit attempt: peer sets Version=2 on standalone ContractSend copy
	// while keeping canonical Hash and attaching arbitrary PublicKey/ProofWitness.
	spoofed := descV1.Copy()
	spoofed.Version = 2
	spoofed.PublicKey = bytes.Repeat([]byte{0x01}, crypto.WireMLDSA44PubSize)
	spoofed.ProofWitness = append([]byte{crypto.AlgProofWHIRSha3V1}, bytes.Repeat([]byte{0xaa}, 1024)...)

	err := verifyDetailedAccountBlockCommitments([]*nom.AccountBlock{spoofed, parentCR}, false)
	if !errors.Is(err, vmerr.ErrABHashInvalid) {
		t.Fatalf("H-1 spoofed Version=2 standalone ContractSend err = %v, want ErrABHashInvalid", err)
	}

	// Even with empty witness (so caps pass), Version=2 with v1 Hash MUST fail ErrABHashInvalid!
	spoofedEmpty := descV1.Copy()
	spoofedEmpty.Version = 2
	if err := verifyDetailedAccountBlockCommitments([]*nom.AccountBlock{spoofedEmpty, parentCR}, false); !errors.Is(err, vmerr.ErrABHashInvalid) {
		t.Fatalf("H-1 empty-witness Version=2 standalone ContractSend err = %v, want ErrABHashInvalid", err)
	}

	// Sanity check: Alphanet ContractReceiveRulesActiveWithParams is false at height 2 (pre-14,567,887).
	if vmerr.ContractReceiveRulesActiveWithParams(common.AlphanetParams(), 2) {
		t.Fatal("unexpected ContractReceiveRulesActiveWithParams(2) == true on Alphanet")
	}
}
