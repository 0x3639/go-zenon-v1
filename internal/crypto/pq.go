package crypto

import (
	"bytes"
	"crypto/ed25519"
	"crypto/mldsa"
	"crypto/rand"
	"crypto/sha3"
	"encoding/hex"
	"errors"
	"io"

	"github.com/0x3639/go-zenon-v1/internal/crypto/zkverify"
)

// Post-Quantum & Transitional Algorithm Identifiers (ZNN-SPEC-PHASE1-v4 / ZNN-IMP-PQ-V1 §4.1).
const (
	AlgEd25519         uint8 = 0x00                        // Legacy RFC 8032 (disabled at H_inc >= H_sunset)
	AlgMLDSA44         uint8 = 0x01                        // Final NIST FIPS 204 (Go 1.27+ stdlib crypto/mldsa)
	AlgFNDSA512        uint8 = 0x02                        // Pinned fn-dsa v0.3.0 format (32B seed, 1281B SK, 897B PK, 666B sig, integer-only verify; see M-3)
	AlgSLHDSA128s      uint8 = 0x03                        // Final NIST FIPS 205 (SLH-DSA-SHAKE-128s pure Keccak)
	AlgXMSSShake22     uint8 = 0x04                        // Final NIST SP 800-208 (reserved for Phase 1B validator emergency)
	AlgFNDSA512Final   uint8 = 0x05                        // Reserved for final ratified NIST FIPS 206 standard
	AlgProofWHIRSha3V1 uint8 = zkverify.AlgProofWHIRSha3V1 // Pure-SHA3-256 coset-bundled DEEP-FRI STARK (wire tag WHIR-SHA3-v1; 144-bit proven Johnson / 256-bit capacity)
	AlgHybridEdMLDSA44 uint8 = 0x81                        // Transitional Ed25519 AND ML-DSA-44 (0x02 or AuthRegistry only; disabled at H_sunset)

	Ed25519PubKeySize = ed25519.PublicKeySize                 // 32
	Ed25519SigSize    = ed25519.SignatureSize                 // 64
	HybridPubKeySize  = Ed25519PubKeySize + MLDSA44PubKeySize // 1344
	HybridSigSize     = Ed25519SigSize + MLDSA44SigSize       // 2484

	WireEd25519PubSize    = 1 + Ed25519PubKeySize    // 33
	WireEd25519SigSize    = 1 + Ed25519SigSize       // 65
	WireMLDSA44PubSize    = 1 + MLDSA44PubKeySize    // 1313
	WireMLDSA44SigSize    = 1 + MLDSA44SigSize       // 2421
	WireFNDSA512PubSize   = 1 + FNDSA512PubKeySize   // 898
	WireFNDSA512SigSize   = 1 + FNDSA512SigSize      // 667
	WireSLHDSA128sPubSize = 1 + SLHDSA128sPubKeySize // 33
	WireSLHDSA128sSigSize = 1 + SLHDSA128sSigSize    // 7857
	WireHybridPubSize     = 1 + HybridPubKeySize     // 1345
	WireHybridSigSize     = 1 + HybridSigSize        // 2485

	MaxSingleProofWitnessBytes = zkverify.MaxSingleProofWitnessBytes // 128 KiB hard cap per AccountBlock
	EquiXSolutionSize          = 16                                  // 8 x uint16 little-endian indices

	DomainAccountBlockV2 = "zenon-ab:v2"
	DomainMomentumV3     = "zenon-mom:v3"
	DomainAuthPopV3      = "zenon-auth-pop:v3"
	DomainPQAddressV1    = "zenon-pq-addr:v1"
	DomainPQSLIP0010V1   = "zenon-pq-slip0010:v1"
	DomainTLSExporterV1  = "zenon-tls-pq-auth:v1"
)

var (
	ErrUnsupportedPQAlg     = errors.New("crypto: unsupported signature algorithm ID")
	ErrInvalidWirePublicKey = errors.New("crypto: invalid wire public key encoding")
	ErrInvalidWireSignature = errors.New("crypto: invalid wire signature encoding")
	ErrInvalidDomainContext = errors.New("crypto: domain context must be 1..255 printable ASCII bytes (0x20..0x7e)")
	ErrInvalidBoundMsgLen   = errors.New("crypto: bound signing message digest must be 32 bytes")
)

// IsSupportedUserAuthAlg reports whether algID is a recognized Phase 1A user/validator
// signature suite ({0x00, 0x01, 0x02, 0x03, 0x81}).
func IsSupportedUserAuthAlg(algID uint8) bool {
	switch algID {
	case AlgEd25519, AlgMLDSA44, AlgFNDSA512, AlgSLHDSA128s, AlgHybridEdMLDSA44:
		return true
	default:
		return false
	}
}

// IsPurePQAlg reports whether algID is a pure post-quantum signature suite
// permitted after Spork #14 LegacyCryptoSunsetSpork ({0x01, 0x02, 0x03}).
func IsPurePQAlg(algID uint8) bool {
	switch algID {
	case AlgMLDSA44, AlgFNDSA512, AlgSLHDSA128s:
		return true
	default:
		return false
	}
}

// ExpectedWirePubKeySize returns the exact wire public-key length ([algID] || rawPub)
// for a supported signature suite.
func ExpectedWirePubKeySize(algID uint8) (int, bool) {
	switch algID {
	case AlgEd25519:
		return WireEd25519PubSize, true
	case AlgMLDSA44:
		return WireMLDSA44PubSize, true
	case AlgFNDSA512:
		return WireFNDSA512PubSize, true
	case AlgSLHDSA128s:
		return WireSLHDSA128sPubSize, true
	case AlgHybridEdMLDSA44:
		return WireHybridPubSize, true
	default:
		return 0, false
	}
}

// ExpectedWireSigSize returns the exact wire signature length ([algID] || rawSig)
// for a supported signature suite.
func ExpectedWireSigSize(algID uint8) (int, bool) {
	switch algID {
	case AlgEd25519:
		return WireEd25519SigSize, true
	case AlgMLDSA44:
		return WireMLDSA44SigSize, true
	case AlgFNDSA512:
		return WireFNDSA512SigSize, true
	case AlgSLHDSA128s:
		return WireSLHDSA128sSigSize, true
	case AlgHybridEdMLDSA44:
		return WireHybridSigSize, true
	default:
		return 0, false
	}
}

// ValidatePublicKeyWire validates the 1-byte algID tag and exact wire byte length
// of pubWire without panicking on empty or malformed slices.
func ValidatePublicKeyWire(pubWire []byte) (uint8, error) {
	if len(pubWire) == 0 {
		return 0, ErrInvalidWirePublicKey
	}
	algID := pubWire[0]
	want, ok := ExpectedWirePubKeySize(algID)
	if !ok {
		return 0, ErrUnsupportedPQAlg
	}
	if len(pubWire) != want {
		return 0, ErrInvalidWirePublicKey
	}
	return algID, nil
}

// ValidateSignatureWire validates the 1-byte algID tag and exact wire byte length
// of sigWire without panicking on empty or malformed slices.
func ValidateSignatureWire(sigWire []byte) (uint8, error) {
	if len(sigWire) == 0 {
		return 0, ErrInvalidWireSignature
	}
	algID := sigWire[0]
	want, ok := ExpectedWireSigSize(algID)
	if !ok {
		return 0, ErrUnsupportedPQAlg
	}
	if len(sigWire) != want {
		return 0, ErrInvalidWireSignature
	}
	return algID, nil
}

// ValidateDomainContext enforces non-empty, <=255-byte printable ASCII (0x20..0x7e,
// strictly NUL-free) context strings so BoundSigningDigest's 0x00 delimiter is
// strictly injective and FIPS 204/205 valid.
func ValidateDomainContext(domainCtx string) error {
	if len(domainCtx) == 0 || len(domainCtx) > 255 {
		return ErrInvalidDomainContext
	}
	for i := 0; i < len(domainCtx); i++ {
		c := domainCtx[i]
		if c < 0x20 || c > 0x7e {
			return ErrInvalidDomainContext
		}
	}
	return nil
}

// BoundSigningDigest computes:
//
//	SHA3-256(domainCtx || [0x00] || [algID] || SHA3-256(pubWire)[32] || msg32[32])
//
// binding both algID and the complete public key (including both halves of 0x81)
// to prevent hybrid stripping (0x81 -> 0x00 / 0x01) and key-splicing attacks (R4-01).
func BoundSigningDigest(domainCtx string, pubWire []byte, msg32 []byte) ([32]byte, error) {
	var zero [32]byte
	algID, err := ValidatePublicKeyWire(pubWire)
	if err != nil {
		return zero, err
	}
	pubHash := sha3.Sum256(pubWire)
	return ComputeBoundSigningDigestFromHash(domainCtx, algID, pubHash, msg32)
}

// ComputeBoundSigningDigestFromHash computes BoundSigningDigest using a precomputed
// SHA3-256(pubWire) digest, avoiding redundant hashing of 1.3 KB public keys on hot paths.
func ComputeBoundSigningDigestFromHash(domainCtx string, algID uint8, pubWireHash [32]byte, msg32 []byte) ([32]byte, error) {
	var out [32]byte
	if err := ValidateDomainContext(domainCtx); err != nil {
		return out, err
	}
	if !IsSupportedUserAuthAlg(algID) {
		return out, ErrUnsupportedPQAlg
	}
	if len(msg32) != 32 {
		return out, ErrInvalidBoundMsgLen
	}
	h := sha3.New256()
	_, _ = h.Write([]byte(domainCtx))
	_, _ = h.Write([]byte{0x00, algID})
	_, _ = h.Write(pubWireHash[:])
	_, _ = h.Write(msg32)
	h.Sum(out[:0])
	return out, nil
}

// ParsedPQPublicKey holds an immutable, pre-validated verifier key (including
// parsed Go 1.27 mldsa.PublicKey with cached raw bytes + prehashed tr, NTT-domain
// FN-DSA-512 h, and canonically validated non-torsion Ed25519 public keys) suitable
// for concurrent lock-free reuse in ActiveKeyCache across Stage-2/3 worker goroutines.
type ParsedPQPublicKey struct {
	algID       uint8
	pubHash     [32]byte
	pubWire     []byte
	edPub       [Ed25519PubKeySize]byte
	mldsaPub    *mldsa.PublicKey
	fndsaPub    *FNDSA512VerifyingKey
	slhPub      [SLHDSA128sPubKeySize]byte
	approxBytes int
}

// ParsePQPublicKey validates pubWire's algorithm ID, wire length, and internal
// cryptographic structure (including canonical non-small-order Ed25519 validation
// for 0x00 and 0x81), returning an immutable *ParsedPQPublicKey.
func ParsePQPublicKey(pubWire []byte) (*ParsedPQPublicKey, error) {
	algID, err := ValidatePublicKeyWire(pubWire)
	if err != nil {
		return nil, err
	}
	wireCopy := make([]byte, len(pubWire))
	copy(wireCopy, pubWire)
	p := &ParsedPQPublicKey{
		algID:   algID,
		pubHash: sha3.Sum256(wireCopy),
		pubWire: wireCopy,
	}

	switch algID {
	case AlgEd25519:
		if err := ValidateEd25519PublicKey(wireCopy[1:]); err != nil {
			return nil, ErrInvalidWirePublicKey
		}
		copy(p.edPub[:], wireCopy[1:])
		p.approxBytes = 256
	case AlgMLDSA44:
		pk, err := ParseMLDSA44PublicKey(wireCopy[1:])
		if err != nil {
			return nil, err
		}
		p.mldsaPub = pk
		p.approxBytes = 4224
	case AlgFNDSA512:
		vk, err := ParseFNDSA512PublicKey(wireCopy[1:])
		if err != nil {
			return nil, err
		}
		p.fndsaPub = vk
		p.approxBytes = 2176
	case AlgSLHDSA128s:
		copy(p.slhPub[:], wireCopy[1:])
		p.approxBytes = 256
	case AlgHybridEdMLDSA44:
		if err := ValidateEd25519PublicKey(wireCopy[1 : 1+Ed25519PubKeySize]); err != nil {
			return nil, ErrInvalidWirePublicKey
		}
		copy(p.edPub[:], wireCopy[1:1+Ed25519PubKeySize])
		pk, err := ParseMLDSA44PublicKey(wireCopy[1+Ed25519PubKeySize:])
		if err != nil {
			return nil, err
		}
		p.mldsaPub = pk
		p.approxBytes = 4288
	default:
		return nil, ErrUnsupportedPQAlg
	}
	return p, nil
}

// AlgID returns the 1-byte algorithm identifier.
func (p *ParsedPQPublicKey) AlgID() uint8 { return p.algID }

// PubKeyHash returns SHA3-256(pubWire).
func (p *ParsedPQPublicKey) PubKeyHash() [32]byte { return p.pubHash }

// PubKeyWire returns a fresh defensive copy of the canonical [algID] || rawPub wire slice.
func (p *ParsedPQPublicKey) PubKeyWire() []byte {
	out := make([]byte, len(p.pubWire))
	copy(out, p.pubWire)
	return out
}

// ApproxBytes returns the estimated RAM footprint in bytes for ActiveKeyCache accounting.
func (p *ParsedPQPublicKey) ApproxBytes() int { return p.approxBytes }

// VerifyBound verifies a wire-formatted signature ([algID] || rawSig) over a
// 32-byte message digest msg32 under BoundSigningDigest(domainCtx, pubWire, msg32).
// For 0x81 (AlgHybridEdMLDSA44), BOTH the Ed25519 and ML-DSA-44 halves MUST verify.
func (p *ParsedPQPublicKey) VerifyBound(domainCtx string, msg32 []byte, sigWire []byte) bool {
	if p == nil {
		return false
	}
	sigAlg, err := ValidateSignatureWire(sigWire)
	if err != nil || sigAlg != p.algID {
		return false
	}
	digest, err := ComputeBoundSigningDigestFromHash(domainCtx, p.algID, p.pubHash, msg32)
	if err != nil {
		return false
	}
	rawSig := sigWire[1:]

	switch p.algID {
	case AlgEd25519:
		return VerifyEd25519(p.edPub[:], digest[:], rawSig)
	case AlgMLDSA44:
		return VerifyMLDSA44Parsed(p.mldsaPub, digest[:], rawSig, domainCtx)
	case AlgFNDSA512:
		return p.fndsaPub != nil && p.fndsaPub.VerifyRaw([]byte(domainCtx), digest[:], rawSig)
	case AlgSLHDSA128s:
		return VerifySLHDSA128s(p.slhPub[:], digest[:], rawSig, domainCtx)
	case AlgHybridEdMLDSA44:
		edSig := rawSig[:Ed25519SigSize]
		mldsaSig := rawSig[Ed25519SigSize:]
		return VerifyEd25519(p.edPub[:], digest[:], edSig) &&
			VerifyMLDSA44Parsed(p.mldsaPub, digest[:], mldsaSig, domainCtx)
	default:
		return false
	}
}

// VerifyHybridMLDSAHalfBound verifies ONLY the ML-DSA-44 half of an existing 0x81
// hybrid key over the full 0x81-bound digest (used exclusively by post-sunset
// AuthRegistry.UpgradeHybridToPureMLDSA44 per Ch 13 §4.2).
// To eliminate signature malleability in the unused 64-byte Ed25519 slot (L-1),
// sigWire[1 : 1+Ed25519SigSize] MUST be all-zero bytes.
func (p *ParsedPQPublicKey) VerifyHybridMLDSAHalfBound(domainCtx string, msg32 []byte, sigWire []byte) bool {
	if p == nil || p.algID != AlgHybridEdMLDSA44 || p.mldsaPub == nil {
		return false
	}
	sigAlg, err := ValidateSignatureWire(sigWire)
	if err != nil || sigAlg != AlgHybridEdMLDSA44 {
		return false
	}
	var zeroEd [Ed25519SigSize]byte
	if !bytes.Equal(sigWire[1:1+Ed25519SigSize], zeroEd[:]) {
		return false
	}
	digest, err := ComputeBoundSigningDigestFromHash(domainCtx, AlgHybridEdMLDSA44, p.pubHash, msg32)
	if err != nil {
		return false
	}
	mldsaSig := sigWire[1+Ed25519SigSize:]
	return VerifyMLDSA44Parsed(p.mldsaPub, digest[:], mldsaSig, domainCtx)
}

// VerifyPQBound parses pubWire and verifies sigWire over BoundSigningDigest(domainCtx, pubWire, msg32).
func VerifyPQBound(domainCtx string, pubWire, msg32, sigWire []byte) bool {
	parsed, err := ParsePQPublicKey(pubWire)
	if err != nil {
		return false
	}
	return parsed.VerifyBound(domainCtx, msg32, sigWire)
}

// PQKeyPair holds a unified post-quantum or transitional keypair capable of
// producing canonical wire-formatted BoundSigningDigest signatures.
type PQKeyPair struct {
	algID     uint8
	pubWire   []byte
	edPriv    ed25519.PrivateKey
	mldsaPriv *mldsa.PrivateKey
	fndsaPriv [FNDSA512PrivKeySize]byte
	slhPriv   [SLHDSA128sPrivKeySize]byte
}

// NewEd25519PQKeyPair constructs an AlgEd25519 (0x00) v2 BoundSigningDigest keypair from a 32-byte seed.
func NewEd25519PQKeyPair(seed32 []byte) (*PQKeyPair, error) {
	pub, priv, err := Ed25519KeyPairFromSeed(seed32)
	if err != nil {
		return nil, err
	}
	pubWire := make([]byte, WireEd25519PubSize)
	pubWire[0] = AlgEd25519
	copy(pubWire[1:], pub)
	return &PQKeyPair{
		algID:   AlgEd25519,
		pubWire: pubWire,
		edPriv:  priv,
	}, nil
}

// NewMLDSA44PQKeyPair constructs an AlgMLDSA44 (0x01) keypair from a 32-byte seed.
func NewMLDSA44PQKeyPair(seed32 []byte) (*PQKeyPair, error) {
	rawPub, sk, err := MLDSA44KeyPairFromSeed(seed32)
	if err != nil {
		return nil, err
	}
	pubWire := make([]byte, WireMLDSA44PubSize)
	pubWire[0] = AlgMLDSA44
	copy(pubWire[1:], rawPub)
	return &PQKeyPair{
		algID:     AlgMLDSA44,
		pubWire:   pubWire,
		mldsaPriv: sk,
	}, nil
}

// NewFNDSA512PQKeyPair constructs an AlgFNDSA512 (0x02) keypair from an already-derived 32-byte keygen seed.
func NewFNDSA512PQKeyPair(keygenSeed32 [32]byte) (*PQKeyPair, error) {
	rawPub, rawPriv := KeygenFNDSA512FromSeed(keygenSeed32)
	pubWire := make([]byte, WireFNDSA512PubSize)
	pubWire[0] = AlgFNDSA512
	copy(pubWire[1:], rawPub[:])
	return &PQKeyPair{
		algID:     AlgFNDSA512,
		pubWire:   pubWire,
		fndsaPriv: rawPriv,
	}, nil
}

// NewSLHDSA128sPQKeyPair constructs an AlgSLHDSA128s (0x03) keypair from a 48-byte FIPS 205 seed.
func NewSLHDSA128sPQKeyPair(seed48 []byte) (*PQKeyPair, error) {
	rawPub, rawPriv, err := SLHDSA128sKeyPairFromSeed(seed48)
	if err != nil {
		return nil, err
	}
	pubWire := make([]byte, WireSLHDSA128sPubSize)
	pubWire[0] = AlgSLHDSA128s
	copy(pubWire[1:], rawPub[:])
	return &PQKeyPair{
		algID:   AlgSLHDSA128s,
		pubWire: pubWire,
		slhPriv: rawPriv,
	}, nil
}

// NewHybridEdMLDSA44KeyPair constructs an AlgHybridEdMLDSA44 (0x81) keypair from
// independent 32-byte Ed25519 and ML-DSA-44 seeds.
func NewHybridEdMLDSA44KeyPair(edSeed32, mldsaSeed32 []byte) (*PQKeyPair, error) {
	edPub, edPriv, err := Ed25519KeyPairFromSeed(edSeed32)
	if err != nil {
		return nil, err
	}
	mldsaPub, mldsaSk, err := MLDSA44KeyPairFromSeed(mldsaSeed32)
	if err != nil {
		clear(edPriv)
		return nil, err
	}
	pubWire := make([]byte, WireHybridPubSize)
	pubWire[0] = AlgHybridEdMLDSA44
	copy(pubWire[1:1+Ed25519PubKeySize], edPub)
	copy(pubWire[1+Ed25519PubKeySize:], mldsaPub)
	return &PQKeyPair{
		algID:     AlgHybridEdMLDSA44,
		pubWire:   pubWire,
		edPriv:    edPriv,
		mldsaPriv: mldsaSk,
	}, nil
}

// DerivePQKeyPairFromSLIP0010 derives a PQKeyPair for algID in {0x01, 0x02, 0x03}
// at m/44'/73404'/1'/<algID>'/<accountIndex>' from a BIP-39 seed (ZNN-IMP-PQ-V1 §4.1).
func DerivePQKeyPairFromSLIP0010(bip39Seed []byte, algID uint8, accountIndex uint32) (*PQKeyPair, error) {
	leaf, err := DeriveZenonPQKey(bip39Seed, algID, accountIndex)
	if err != nil {
		return nil, err
	}
	defer leaf.Zeroize()

	switch algID {
	case AlgMLDSA44:
		return NewMLDSA44PQKeyPair(leaf.Key[:])
	case AlgFNDSA512:
		kseed := DeriveFNDSA512KeygenSeed(leaf.Key)
		defer clear(kseed[:])
		return NewFNDSA512PQKeyPair(kseed)
	case AlgSLHDSA128s:
		sseed := DeriveSLHDSA128sKeygenSeed(leaf.Key)
		defer clear(sseed[:])
		return NewSLHDSA128sPQKeyPair(sseed[:])
	default:
		return nil, ErrUnsupportedPQAlg
	}
}

// AlgID returns the keypair's 1-byte algorithm identifier.
func (kp *PQKeyPair) AlgID() uint8 { return kp.algID }

// PublicKeyWire returns a fresh copy of [algID] || rawPub.
func (kp *PQKeyPair) PublicKeyWire() []byte {
	out := make([]byte, len(kp.pubWire))
	copy(out, kp.pubWire)
	return out
}

// Zeroize overwrites mutable secret-key buffers held in package-owned memory
// (edPriv, fndsaPriv, slhPriv) and releases the stdlib *mldsa.PrivateKey reference
// (whose internal fields are unexported in Go 1.27 crypto/mldsa).
func (kp *PQKeyPair) Zeroize() {
	if kp == nil {
		return
	}
	clear(kp.edPriv)
	clear(kp.fndsaPriv[:])
	clear(kp.slhPriv[:])
	kp.mldsaPriv = nil
}

// ExtractPureMLDSA44KeyPair extracts the pure AlgMLDSA44 (0x01) half of an
// AlgHybridEdMLDSA44 (0x81) keypair (used to sign the 0x01 PoP for
// AuthRegistry.UpgradeHybridToPureMLDSA44).
func (kp *PQKeyPair) ExtractPureMLDSA44KeyPair() (*PQKeyPair, error) {
	if kp == nil || kp.algID != AlgHybridEdMLDSA44 || kp.mldsaPriv == nil || len(kp.pubWire) != WireHybridPubSize {
		return nil, ErrUnsupportedPQAlg
	}
	pubWire := make([]byte, WireMLDSA44PubSize)
	pubWire[0] = AlgMLDSA44
	copy(pubWire[1:], kp.pubWire[1+Ed25519PubKeySize:])
	return &PQKeyPair{
		algID:     AlgMLDSA44,
		pubWire:   pubWire,
		mldsaPriv: kp.mldsaPriv,
	}, nil
}

// SignHybridMLDSAHalfBound signs msg32 under BoundSigningDigest(domainCtx, kp.pubWire, msg32)
// for an AlgHybridEdMLDSA44 (0x81) keypair using ONLY its ML-DSA-44 half, filling the
// unused 64-byte Ed25519 slot with canonical zero bytes as required by post-sunset
// VerifyHybridMLDSAHalfBound (AuthRegistry.UpgradeHybridToPureMLDSA44).
func (kp *PQKeyPair) SignHybridMLDSAHalfBound(domainCtx string, msg32 []byte) ([]byte, error) {
	if kp == nil || kp.algID != AlgHybridEdMLDSA44 || kp.mldsaPriv == nil {
		return nil, ErrUnsupportedPQAlg
	}
	digest, err := BoundSigningDigest(domainCtx, kp.pubWire, msg32)
	if err != nil {
		return nil, err
	}
	mldsaSig, err := SignMLDSA44Hedged(kp.mldsaPriv, digest[:], domainCtx)
	if err != nil {
		return nil, err
	}
	out := make([]byte, WireHybridSigSize)
	out[0] = AlgHybridEdMLDSA44
	// out[1 : 1+Ed25519SigSize] intentionally left all-zero (non-malleable L-1 invariant).
	copy(out[1+Ed25519SigSize:], mldsaSig)
	return out, nil
}

// SignLegacyEd25519 produces a raw 64-byte RFC 8032 Ed25519 signature over msg32
// strictly when kp.algID == AlgEd25519 (for pre-Spork #10 v1 AccountBlocks and
// Momentum v1..v2 headers), returning ErrUnsupportedPQAlg for all non-Ed25519 suites.
func (kp *PQKeyPair) SignLegacyEd25519(msg32 []byte) ([Ed25519SigSize]byte, error) {
	var zero [Ed25519SigSize]byte
	if kp == nil || kp.algID != AlgEd25519 {
		return zero, ErrUnsupportedPQAlg
	}
	if len(msg32) != 32 {
		return zero, ErrInvalidBoundMsgLen
	}
	return SignEd25519(kp.edPriv, msg32)
}

// SignBound produces the canonical wire signature ([algID] || rawSig) over
// BoundSigningDigest(domainCtx, kp.pubWire, msg32) using hedged CSPRNG randomness
// from crypto/rand for all PQ suites (ML-DSA-44, FN-DSA-512, SLH-DSA-SHAKE-128s,
// and the ML-DSA-44 half of 0x81). Prefer SignBound for all production signing.
func (kp *PQKeyPair) SignBound(domainCtx string, msg32 []byte) ([]byte, error) {
	if kp == nil {
		return nil, ErrUnsupportedPQAlg
	}
	digest, err := BoundSigningDigest(domainCtx, kp.pubWire, msg32)
	if err != nil {
		return nil, err
	}

	switch kp.algID {
	case AlgEd25519:
		rawSig, err := SignEd25519(kp.edPriv, digest[:])
		if err != nil {
			return nil, err
		}
		out := make([]byte, WireEd25519SigSize)
		out[0] = AlgEd25519
		copy(out[1:], rawSig[:])
		return out, nil

	case AlgMLDSA44:
		rawSig, err := SignMLDSA44Hedged(kp.mldsaPriv, digest[:], domainCtx)
		if err != nil {
			return nil, err
		}
		out := make([]byte, WireMLDSA44SigSize)
		out[0] = AlgMLDSA44
		copy(out[1:], rawSig)
		return out, nil

	case AlgFNDSA512:
		rawSig, err := SignFNDSA512Hedged(kp.fndsaPriv[:], digest[:], domainCtx)
		if err != nil {
			return nil, err
		}
		out := make([]byte, WireFNDSA512SigSize)
		out[0] = AlgFNDSA512
		copy(out[1:], rawSig[:])
		return out, nil

	case AlgSLHDSA128s:
		var addrnd [SLHDSA128sN]byte
		if _, err := io.ReadFull(rand.Reader, addrnd[:]); err != nil {
			return nil, err
		}
		rawSig, err := SignSLHDSA128sHedged(kp.slhPriv[:], digest[:], domainCtx, addrnd)
		if err != nil {
			return nil, err
		}
		out := make([]byte, WireSLHDSA128sSigSize)
		out[0] = AlgSLHDSA128s
		copy(out[1:], rawSig[:])
		return out, nil

	case AlgHybridEdMLDSA44:
		edSig, err := SignEd25519(kp.edPriv, digest[:])
		if err != nil {
			return nil, err
		}
		mldsaSig, err := SignMLDSA44Hedged(kp.mldsaPriv, digest[:], domainCtx)
		if err != nil {
			return nil, err
		}
		out := make([]byte, WireHybridSigSize)
		out[0] = AlgHybridEdMLDSA44
		copy(out[1:1+Ed25519SigSize], edSig[:])
		copy(out[1+Ed25519SigSize:], mldsaSig)
		return out, nil

	default:
		return nil, ErrUnsupportedPQAlg
	}
}

// SignBoundDeterministic produces a deterministic wire signature ([algID] || rawSig)
// over BoundSigningDigest(domainCtx, kp.pubWire, msg32). Prefer SignBound in
// production; deterministic signing is intended for KATs and reproducible tests.
func (kp *PQKeyPair) SignBoundDeterministic(domainCtx string, msg32 []byte) ([]byte, error) {
	if kp == nil {
		return nil, ErrUnsupportedPQAlg
	}
	digest, err := BoundSigningDigest(domainCtx, kp.pubWire, msg32)
	if err != nil {
		return nil, err
	}

	switch kp.algID {
	case AlgEd25519:
		rawSig, err := SignEd25519(kp.edPriv, digest[:])
		if err != nil {
			return nil, err
		}
		out := make([]byte, WireEd25519SigSize)
		out[0] = AlgEd25519
		copy(out[1:], rawSig[:])
		return out, nil

	case AlgMLDSA44:
		rawSig, err := SignMLDSA44Deterministic(kp.mldsaPriv, digest[:], domainCtx)
		if err != nil {
			return nil, err
		}
		out := make([]byte, WireMLDSA44SigSize)
		out[0] = AlgMLDSA44
		copy(out[1:], rawSig)
		return out, nil

	case AlgFNDSA512:
		rawSig, err := SignFNDSA512Deterministic(kp.fndsaPriv[:], digest[:], domainCtx)
		if err != nil {
			return nil, err
		}
		out := make([]byte, WireFNDSA512SigSize)
		out[0] = AlgFNDSA512
		copy(out[1:], rawSig[:])
		return out, nil

	case AlgSLHDSA128s:
		rawSig, err := SignSLHDSA128sDeterministic(kp.slhPriv[:], digest[:], domainCtx)
		if err != nil {
			return nil, err
		}
		out := make([]byte, WireSLHDSA128sSigSize)
		out[0] = AlgSLHDSA128s
		copy(out[1:], rawSig[:])
		return out, nil

	case AlgHybridEdMLDSA44:
		edSig, err := SignEd25519(kp.edPriv, digest[:])
		if err != nil {
			return nil, err
		}
		mldsaSig, err := SignMLDSA44Deterministic(kp.mldsaPriv, digest[:], domainCtx)
		if err != nil {
			return nil, err
		}
		out := make([]byte, WireHybridSigSize)
		out[0] = AlgHybridEdMLDSA44
		copy(out[1:1+Ed25519SigSize], edSig[:])
		copy(out[1+Ed25519SigSize:], mldsaSig)
		return out, nil

	default:
		return nil, ErrUnsupportedPQAlg
	}
}

// Canonical Go 1.27+ ML-DSA-44 startup self-test KAT digests (Ch 10 §2, Ch 14 §4.1, Ch 24 §2).
const (
	katMLDSA44PubKeySHA3      = "941049da6dbfb141f770f075f7968f243cd4533e9719f121be0eb7c5f8ee7645"
	katMLDSA44LowLevelSigSHA3 = "621b16f8e3e2c7c064aec7ab540f1f64b1d1665feef964f07c6cded92d99f33b"
	katMLDSA44BoundDigestHex  = "f79b6f58918590a542c285d49fec08cde4ca1abc4d47ccb77b78b078569e542f"
	katMLDSA44BoundSigSHA3    = "b7444ca31c5c802bd2cdc7f3fd5c76d1e2bce8655bfd44dd96a099e26c8608cf"
)

// AssertMLDSAReady verifies both the low-level Go 1.27+ crypto/mldsa KAT and the
// v4 BoundSigningDigest KAT at startup, panicking fail-closed if GOFIPS140=v1.0.0
// or toolchain misconfiguration disables or alters ML-DSA-44 (ZNN-IMP-PQ-V1 §4.1).
func AssertMLDSAReady() {
	ensureMLDSAReady()
}

func assertMLDSAReadyCore() {
	var seed [32]byte
	for i := range seed {
		seed[i] = byte(i + 1)
	}
	sk, err := mldsa.NewPrivateKey(mldsa.MLDSA44(), seed[:])
	if err != nil {
		panic("crypto/mldsa disabled (ensure GOFIPS140 is off or >=v1.26.0): " + err.Error())
	}
	rawPub := sk.PublicKey().Bytes()
	gotPubSum := sha3.Sum256(rawPub)
	wantPubSum, _ := hex.DecodeString(katMLDSA44PubKeySHA3)
	if !bytes.Equal(gotPubSum[:], wantPubSum) {
		panic("crypto/mldsa public-key KAT mismatch")
	}

	lowSig, err := sk.SignDeterministic([]byte("zenon-v3-kat"), &mldsa.Options{Context: DomainAccountBlockV2})
	if err != nil {
		panic("crypto/mldsa low-level deterministic sign failed: " + err.Error())
	}
	gotLowSum := sha3.Sum256(lowSig)
	wantLowSum, _ := hex.DecodeString(katMLDSA44LowLevelSigSHA3)
	if !bytes.Equal(gotLowSum[:], wantLowSum) {
		panic("crypto/mldsa low-level signature KAT mismatch")
	}

	pubWire := make([]byte, WireMLDSA44PubSize)
	pubWire[0] = AlgMLDSA44
	copy(pubWire[1:], rawPub)

	msg32 := sha3.Sum256([]byte("zenon-v4-bound-ab-kat"))
	digest, err := BoundSigningDigest(DomainAccountBlockV2, pubWire, msg32[:])
	if err != nil {
		panic("crypto/mldsa BoundSigningDigest failed: " + err.Error())
	}
	wantDigest, _ := hex.DecodeString(katMLDSA44BoundDigestHex)
	if !bytes.Equal(digest[:], wantDigest) {
		panic("crypto/mldsa v4 BoundSigningDigest transcript mismatch")
	}

	boundSig, err := sk.SignDeterministic(digest[:], &mldsa.Options{Context: DomainAccountBlockV2})
	if err != nil {
		panic("crypto/mldsa bound deterministic sign failed: " + err.Error())
	}
	gotBoundSum := sha3.Sum256(boundSig)
	wantBoundSum, _ := hex.DecodeString(katMLDSA44BoundSigSHA3)
	if !bytes.Equal(gotBoundSum[:], wantBoundSum) {
		panic("crypto/mldsa v4 BoundSigningDigest signature KAT mismatch")
	}

	pk, err := mldsa.NewPublicKey(mldsa.MLDSA44(), rawPub)
	if err != nil {
		panic("crypto/mldsa NewPublicKey failed during self-test: " + err.Error())
	}
	if err := mldsa.Verify(pk, digest[:], boundSig, &mldsa.Options{Context: DomainAccountBlockV2}); err != nil {
		panic("crypto/mldsa v4 BoundSigningDigest self-verification failed: " + err.Error())
	}
}
