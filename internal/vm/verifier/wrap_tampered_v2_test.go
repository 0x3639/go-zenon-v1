package verifier

import (
	"errors"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/vm/vmerr"
)

func TestWrapIfBodyTamperedV2PQWitnessBounds(t *testing.T) {
	t.Parallel()

	userAddr := types.Address{types.PQUserAddrByte, 0x11, 0x22, 0x33}
	mldsaPK := make([]byte, crypto.WireMLDSA44PubSize)
	mldsaPK[0] = crypto.AlgMLDSA44
	mldsaSig := make([]byte, crypto.WireMLDSA44SigSize)
	mldsaSig[0] = crypto.AlgMLDSA44

	slhPK := make([]byte, crypto.WireSLHDSA128sPubSize)
	slhPK[0] = crypto.AlgSLHDSA128s
	slhSig := make([]byte, crypto.WireSLHDSA128sSigSize)
	slhSig[0] = crypto.AlgSLHDSA128s

	proof := make([]byte, 4096)
	proof[0] = crypto.AlgProofWHIRSha3V1

	validV2 := &nom.AccountBlock{
		Version:         2,
		ChainIdentifier: 1,
		BlockType:       nom.BlockTypeUserSend,
		Height:          1,
		Address:         userAddr,
		ToAddress:       types.AuthRegistryContract,
		PublicKey:       mldsaPK,
		Signature:       mldsaSig,
		ProofWitness:    proof,
		Difficulty:      1 << 16,
		EquiXSolution:   make([]byte, crypto.EquiXSolutionSize),
	}
	validV2.Hash = validV2.ComputeHash()

	validSLH := &nom.AccountBlock{
		Version:         2,
		ChainIdentifier: 1,
		BlockType:       nom.BlockTypeUserReceive,
		Height:          2,
		PreviousHash:    validV2.Hash,
		Address:         userAddr,
		PublicKey:       slhPK,
		Signature:       slhSig,
	}
	validSLH.Hash = validSLH.ComputeHash()

	sentinel := vmerr.ErrMStaleAcknowledgement

	// Authentic v2 PQ blocks within exact wire bounds must NOT be misclassified
	// as UncommittedBodyError (Landmine #1).
	if got := wrapIfBodyTampered([]*nom.AccountBlock{validV2, validSLH}, sentinel); vmerr.IsBodyDeliveryError(got) {
		t.Fatalf("valid v2 PQ blocks wrapped as UncommittedBodyError: %v", got)
	}

	// Oversized v2 signature or mismatched ProofWitness destination MUST wrap
	// as UncommittedBodyError so peers cannot poison a canonical Momentum hash.
	badSig := validV2.Copy()
	badSig.Signature = append(badSig.Signature, 0xff)
	if got := wrapIfBodyTampered([]*nom.AccountBlock{badSig}, sentinel); !vmerr.IsBodyDeliveryError(got) || !errors.Is(got, sentinel) {
		t.Fatalf("tampered v2 signature: got %v, want UncommittedBodyError wrapping %v", got, sentinel)
	}

	// Deep descendant witness tampering must also be caught iteratively.
	embParent := &nom.AccountBlock{
		Version:         2,
		ChainIdentifier: 1,
		BlockType:       nom.BlockTypeContractReceive,
		Height:          2,
		Address:         types.AuthRegistryContract,
	}
	embChild := &nom.AccountBlock{
		Version:         2,
		ChainIdentifier: 1,
		BlockType:       nom.BlockTypeContractSend,
		Height:          1,
		Address:         types.AuthRegistryContract,
	}
	embChild.Hash = embChild.ComputeHash()
	embParent.DescendantBlocks = []*nom.AccountBlock{embChild}
	embParent.Hash = embParent.ComputeHash()

	if got := wrapIfBodyTampered([]*nom.AccountBlock{embParent}, sentinel); vmerr.IsBodyDeliveryError(got) {
		t.Fatalf("valid embedded v2 ContractReceive+ContractSend wrapped as body tampered: %v", got)
	}

	tamperedParent := embParent.Copy()
	tamperedParent.DescendantBlocks[0].Signature = []byte{crypto.AlgEd25519}
	if got := wrapIfBodyTampered([]*nom.AccountBlock{tamperedParent}, sentinel); !vmerr.IsBodyDeliveryError(got) {
		t.Fatalf("tampered descendant witness not wrapped as UncommittedBodyError: %v", got)
	}
}
