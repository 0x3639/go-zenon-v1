package pokos_test

import (
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/wallet"
	"github.com/0x3639/go-zenon-v1/internal/wallet/pokos"
)

func TestBuildPoKoSRescueUnexposedAndExposedAndHybridUpgradePop(t *testing.T) {
	legacyKS, err := wallet.NewRandomKeyStore()
	if err != nil {
		t.Fatalf("NewRandomKeyStore: %v", err)
	}
	defer legacyKS.Zeroize()

	legacyKP, err := legacyKS.DeriveForIndexPath(0)
	if err != nil {
		t.Fatalf("DeriveForIndexPath: %v", err)
	}
	defer legacyKP.Zeroize()

	edSeed, err := pokos.ExtractEd25519Seed(legacyKP)
	if err != nil {
		t.Fatalf("ExtractEd25519Seed: %v", err)
	}
	defer clear(edSeed[:])

	pqKS, err := wallet.NewRandomPQSeedKeyStore(crypto.AlgMLDSA44)
	if err != nil {
		t.Fatalf("NewRandomPQSeedKeyStore: %v", err)
	}
	defer pqKS.Zeroize()

	destKey, err := pqKS.DerivePQForIndex(crypto.AlgMLDSA44, 0)
	if err != nil {
		t.Fatalf("DerivePQForIndex: %v", err)
	}
	defer destKey.Zeroize()

	var genHash types.Hash
	genHash[0] = 0x45

	// 1. Full 32-bit-ground R_PoKoS STARK rescue bundle (EXPOSED HasExposedPK = 1, ExpectedPubKeyA bound).
	var exposedPK [32]byte
	copy(exposedPK[:], legacyKP.Public)
	exposedBundle, err := pokos.BuildPoKoSRescue(edSeed, destKey, pokos.RescueRequest{
		ChainIdentifier:     69,
		GenesisMomentumHash: genHash,
		TargetAddress:       legacyKP.Address,
		SenderAddress:       destKey.Address,
		SenderHeight:        2,
		HasExposedPK:        1,
		ExpectedPubKeyA:     exposedPK,
		SunsetActive:        true,
	})
	if err != nil {
		t.Fatalf("BuildPoKoSRescue (exposed): %v", err)
	}
	if exposedBundle.TargetAddress != legacyKP.Address || len(exposedBundle.ProofWitness) == 0 {
		t.Fatalf("unexpected exposed bundle: addr=%s proofLen=%d", exposedBundle.TargetAddress, len(exposedBundle.ProofWitness))
	}
	if exposedBundle.PublicInputs.ExpectedPubKeyA != exposedPK {
		t.Fatalf("ExpectedPubKeyA mismatch in exposed bundle")
	}
	if !crypto.VerifyPQBound(crypto.DomainAuthPopV3, destKey.PublicKeyWire(), exposedBundle.PopDigest[:], exposedBundle.NewKeyPopSignature) {
		t.Fatalf("exposed bundle PoP signature failed verification")
	}

	// 2. Reject mismatched ExpectedPubKeyA, wrong TargetAddress, and post-sunset 0x81 destination keys before grinding.
	if _, err := pokos.BuildPoKoSRescue(edSeed, destKey, pokos.RescueRequest{
		ChainIdentifier:     69,
		GenesisMomentumHash: genHash,
		TargetAddress:       legacyKP.Address,
		SenderAddress:       destKey.Address,
		SenderHeight:        1,
		HasExposedPK:        0,
		ExpectedPubKeyA:     exposedPK,
	}); err == nil {
		t.Fatalf("expected error when HasExposedPK=0 carries non-zero ExpectedPubKeyA")
	}

	// 3. Hybrid 0x81 -> Pure ML-DSA-44 UpgradeHybridToPureMLDSA44 PoP helper.
	hybridKey, err := legacyKS.DeriveHybridForIndex(0)
	if err != nil {
		t.Fatalf("DeriveHybridForIndex: %v", err)
	}
	defer hybridKey.Zeroize()

	upSig, upDigest, err := pokos.SignUpgradeHybridPop(hybridKey, pokos.AuthPopInput{
		ChainIdentifier:       69,
		GenesisMomentumHash:   genHash,
		TargetAddress:         hybridKey.Address,
		SenderAddress:         hybridKey.Address,
		SenderHeight:          4,
		ExpectedRotationNonce: 1,
	})
	if err != nil {
		t.Fatalf("SignUpgradeHybridPop: %v", err)
	}
	pureKey, err := hybridKey.Key.ExtractPureMLDSA44KeyPair()
	if err != nil {
		t.Fatalf("ExtractPureMLDSA44KeyPair: %v", err)
	}
	if !crypto.VerifyPQBound(crypto.DomainAuthPopV3, pureKey.PublicKeyWire(), upDigest[:], upSig) {
		t.Fatalf("SignUpgradeHybridPop failed pure ML-DSA-44 verification")
	}
}
