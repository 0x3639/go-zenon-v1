// Package pokos implements client-side Proof-of-Possession (zenon-auth-pop:v3)
// signing and zero-knowledge R_PoKoS (WHIR-SHA3-v1 / KoalaBear^8) seed-rescue
// bundle construction for Embedded Contract #14 (AuthRegistryContract).
package pokos

import (
	"crypto/ed25519"
	"crypto/sha3"
	"encoding/binary"
	"errors"
	"fmt"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/crypto/zkverify"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/wallet"
)

// AuthRegistry proof-of-possession operation tags (ZNN-IMP-PQ-V1 §4.5.2).
const (
	OpRotateKey     uint8 = 0x01
	OpRescuePoKoS   uint8 = 0x02
	OpPrecommitKey  uint8 = 0x03
	OpUpgradeHybrid uint8 = 0x04

	// AuthPopPreimageLen is the exact 179-byte length of zenon-auth-pop:v3.
	AuthPopPreimageLen = 179
)

var (
	ErrInvalidEd25519KeyPair = errors.New("pokos: invalid classical Ed25519 keypair")
	ErrTargetAddressMismatch = errors.New("pokos: Ed25519 seed does not derive target 0x00 address")
	ErrExposedPubKeyMismatch = errors.New("pokos: expected exposed Ed25519 public key does not match seed")
	ErrInvalidDestinationKey = errors.New("pokos: destination PQ key must be in {0x01, 0x02, 0x03, 0x81}")
	ErrHybridForbiddenSunset = errors.New("pokos: hybrid 0x81 destination key is forbidden after LegacyCryptoSunsetSpork")
	ErrSelfVerifyFailed      = errors.New("pokos: generated WHIR-SHA3-v1 R_PoKoS proof failed local self-verification")
)

// AuthPopInput specifies the exact fields committed by the 179-byte zenon-auth-pop:v3 preimage.
type AuthPopInput struct {
	ChainIdentifier       uint64
	GenesisMomentumHash   types.Hash
	OpByte                uint8
	TargetAddress         types.Address
	SenderAddress         types.Address
	SenderHeight          uint64
	ExpectedRotationNonce uint64
	PrevActivePubKeyHash  types.Hash
	AlgID                 uint8
	NewPublicKeyRaw       []byte
}

// BuildAuthPopPreimage constructs the canonical 179-byte zenon-auth-pop:v3 preimage.
func BuildAuthPopPreimage(in AuthPopInput) [AuthPopPreimageLen]byte {
	var out [AuthPopPreimageLen]byte
	copy(out[0:17], crypto.DomainAuthPopV3)
	binary.BigEndian.PutUint64(out[17:25], in.ChainIdentifier)
	copy(out[25:57], in.GenesisMomentumHash[:])
	out[57] = in.OpByte
	copy(out[58:78], in.TargetAddress[:])
	copy(out[78:98], in.SenderAddress[:])
	binary.BigEndian.PutUint64(out[98:106], in.SenderHeight)
	binary.BigEndian.PutUint64(out[106:114], in.ExpectedRotationNonce)
	copy(out[114:146], in.PrevActivePubKeyHash[:])
	out[146] = in.AlgID
	newKeyHash := sha3.Sum256(in.NewPublicKeyRaw)
	copy(out[147:179], newKeyHash[:])
	return out
}

// AuthPopDigest computes SHA3-256(BuildAuthPopPreimage(in)).
func AuthPopDigest(in AuthPopInput) [32]byte {
	pre := BuildAuthPopPreimage(in)
	return sha3.Sum256(pre[:])
}

// SignAuthPop signs AuthPopDigest(in) with newKey under BoundSigningDigest(DomainAuthPopV3),
// returning (newPubRawWithoutAlgPrefix, popSigWire, popDigest, error).
func SignAuthPop(newKey *wallet.PQKeyPair, in AuthPopInput) ([]byte, []byte, [32]byte, error) {
	var zero [32]byte
	if newKey == nil || !newKey.Valid() {
		return nil, nil, zero, ErrInvalidDestinationKey
	}
	alg := newKey.AlgID()
	if alg == crypto.AlgEd25519 || !crypto.IsSupportedUserAuthAlg(alg) {
		return nil, nil, zero, ErrInvalidDestinationKey
	}
	pubWire := newKey.PublicKeyWire()
	if len(pubWire) < 2 || pubWire[0] != alg {
		return nil, nil, zero, ErrInvalidDestinationKey
	}
	newPubRaw := make([]byte, len(pubWire)-1)
	copy(newPubRaw, pubWire[1:])

	in.AlgID = alg
	in.NewPublicKeyRaw = newPubRaw
	digest := AuthPopDigest(in)
	sigWire, err := newKey.SignBound(crypto.DomainAuthPopV3, digest[:])
	if err != nil {
		return nil, nil, zero, err
	}
	return newPubRaw, sigWire, digest, nil
}

// SignUpgradeHybridPop constructs the pure ML-DSA-44 (0x01) proof-of-possession
// signature for AuthRegistry.UpgradeHybridToPureMLDSA44 (OpUpgradeHybrid = 0x04)
// from an existing 0x81 AlgHybridEdMLDSA44 PQKeyPair.
func SignUpgradeHybridPop(hybridKey *wallet.PQKeyPair, in AuthPopInput) ([]byte, [32]byte, error) {
	var zero [32]byte
	if hybridKey == nil || !hybridKey.Valid() || hybridKey.AlgID() != crypto.AlgHybridEdMLDSA44 {
		return nil, zero, ErrInvalidDestinationKey
	}
	pureMLDSA, err := hybridKey.Key.ExtractPureMLDSA44KeyPair()
	if err != nil {
		return nil, zero, err
	}
	wrapped, err := wallet.NewPQKeyPair(pureMLDSA)
	if err != nil {
		return nil, zero, err
	}
	in.OpByte = OpUpgradeHybrid
	_, sigWire, digest, err := SignAuthPop(wrapped, in)
	if err != nil {
		return nil, zero, err
	}
	return sigWire, digest, nil
}

// ExtractEd25519Seed extracts a defensive 32-byte RFC 8032 Ed25519 seed copy from kp.
// Callers MUST clear the returned [32]byte once proving completes.
func ExtractEd25519Seed(kp *wallet.KeyPair) ([32]byte, error) {
	var seed [32]byte
	if kp == nil || len(kp.Private) != ed25519.PrivateKeySize {
		return seed, ErrInvalidEd25519KeyPair
	}
	copy(seed[:], kp.Private.Seed())
	return seed, nil
}

// RescueRequest specifies the public chain & account parameters for R_PoKoS rescue.
type RescueRequest struct {
	ChainIdentifier     uint64
	GenesisMomentumHash types.Hash
	TargetAddress       types.Address // optional; derived from edSeed32 when ZeroAddress
	SenderAddress       types.Address // PQ relayer / sender account submitting RescueWithPoKoS
	SenderHeight        uint64        // next AccountBlock height (>= 1) of SenderAddress
	HasExposedPK        uint8         // 0x00 (UNEXPOSED) or 0x01 (EXPOSED), per embedded.auth.getExposureStatus
	ExpectedPubKeyA     [32]byte      // [32]byte{0} when HasExposedPK == 0; exact 32B Ed25519 PK when 1
	SunsetActive        bool          // true when LegacyCryptoSunsetSpork is active (forbids 0x81)
}

// RescueBundle holds the ABI arguments and AccountBlock v2 ProofWitness produced
// by BuildPoKoSRescue for AuthRegistry.RescueWithPoKoS(targetAddress, algId, newPublicKey, newKeyPopSignature).
type RescueBundle struct {
	TargetAddress      types.Address
	AlgID              uint8
	NewPublicKeyRaw    []byte
	NewKeyPopSignature []byte
	PopDigest          [32]byte
	PublicInputs       zkverify.PoKoSPublicInputs
	ProofWitness       []byte
}

// BuildPoKoSRescue generates a complete, locally verified R_PoKoS zero-knowledge
// STARK rescue bundle binding edSeed32 -> TargetAddress (and ExpectedPubKeyA when
// exposed) to newKey's 179-byte zenon-auth-pop:v3 Proof-of-Possession without
// revealing edSeed32 or an Ed25519 signature on chain.
func BuildPoKoSRescue(edSeed32 [32]byte, newKey *wallet.PQKeyPair, req RescueRequest) (*RescueBundle, error) {
	if newKey == nil || !newKey.Valid() {
		return nil, ErrInvalidDestinationKey
	}
	alg := newKey.AlgID()
	if alg == crypto.AlgEd25519 || !crypto.IsSupportedUserAuthAlg(alg) {
		return nil, ErrInvalidDestinationKey
	}
	if req.SunsetActive && alg == crypto.AlgHybridEdMLDSA44 {
		return nil, ErrHybridForbiddenSunset
	}

	edPriv := ed25519.NewKeyFromSeed(edSeed32[:])
	defer clear(edPriv)
	var edPub [32]byte
	copy(edPub[:], edPriv[32:])

	derivedAddr := types.PubKeyToAddress(edPub[:])
	targetAddr := req.TargetAddress
	if targetAddr == types.ZeroAddress {
		targetAddr = derivedAddr
	} else if targetAddr != derivedAddr {
		return nil, fmt.Errorf("%w: seed derives %s, want %s", ErrTargetAddressMismatch, derivedAddr, targetAddr)
	}
	if targetAddr[0] != types.UserAddrByte {
		return nil, ErrTargetAddressMismatch
	}

	var expectedPK [32]byte
	switch req.HasExposedPK {
	case 0x00:
		if req.ExpectedPubKeyA != ([32]byte{}) {
			return nil, ErrExposedPubKeyMismatch
		}
	case 0x01:
		if req.ExpectedPubKeyA != ([32]byte{}) && req.ExpectedPubKeyA != edPub {
			return nil, ErrExposedPubKeyMismatch
		}
		expectedPK = edPub
	default:
		return nil, fmt.Errorf("pokos: invalid HasExposedPK %d (want 0 or 1)", req.HasExposedPK)
	}

	newPubRaw, popSigWire, popDigest, err := SignAuthPop(newKey, AuthPopInput{
		ChainIdentifier:       req.ChainIdentifier,
		GenesisMomentumHash:   req.GenesisMomentumHash,
		OpByte:                OpRescuePoKoS,
		TargetAddress:         targetAddr,
		SenderAddress:         req.SenderAddress,
		SenderHeight:          req.SenderHeight,
		ExpectedRotationNonce: 0,
		PrevActivePubKeyHash:  types.ZeroHash,
	})
	if err != nil {
		return nil, err
	}

	pi := zkverify.PoKoSPublicInputs{
		GenesisHash:     req.GenesisMomentumHash,
		ChainIdentifier: req.ChainIdentifier,
		TargetAddress:   targetAddr,
		HasExposedPK:    req.HasExposedPK,
		ExpectedPubKeyA: expectedPK,
		PopDigest:       popDigest,
	}
	piDigest, err := zkverify.ComputePoKoSPublicInputsDigest(pi)
	if err != nil {
		return nil, err
	}

	proofBytes, err := zkverify.ProvePoKoSV1(edSeed32, pi)
	if err != nil {
		return nil, fmt.Errorf("pokos: proving R_PoKoS STARK: %w", err)
	}

	arena := new([zkverify.VerifierArenaBytes]byte)
	if !zkverify.VerifyWHIRStarkV1(arena, zkverify.VKeyCommitmentRPoKoSV1(), piDigest, proofBytes) {
		return nil, ErrSelfVerifyFailed
	}

	return &RescueBundle{
		TargetAddress:      targetAddr,
		AlgID:              alg,
		NewPublicKeyRaw:    newPubRaw,
		NewKeyPopSignature: popSigWire,
		PopDigest:          popDigest,
		PublicInputs:       pi,
		ProofWitness:       proofBytes,
	}, nil
}
