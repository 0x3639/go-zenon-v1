package wallet

import (
	"errors"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

var (
	// ErrLegacySigningUnsupported indicates that a non-Ed25519 Post-Quantum signer
	// was asked to produce a legacy raw-hash Ed25519 (v1 AccountBlock / Momentum v1..v2) signature.
	ErrLegacySigningUnsupported = errors.New("wallet: legacy v1 Ed25519 signing unsupported for non-Ed25519 PQ signer")
	// ErrInvalidPQSigner indicates a nil or malformed PQKeyPair signer.
	ErrInvalidPQSigner = errors.New("wallet: nil or invalid PQ keypair signer")
)

// BlockSigner abstracts both classical Ed25519 (*KeyPair) and Post-Quantum /
// BoundSigningDigest (*PQKeyPair) signers across AccountBlock v1..v2 and
// Momentum v1..v3 (ZNN-IMP-PQ-V1 Landmine #7, F-10.3).
type BlockSigner interface {
	// SignerAddress returns the Zenon account or producer address (0x00 or 0x02).
	SignerAddress() types.Address
	// AlgID returns the 1-byte signature suite ID ({0x00, 0x01, 0x02, 0x03, 0x81}).
	AlgID() uint8
	// Valid reports whether the signer holds initialized public/private key material
	// and a non-zero address.
	Valid() bool
	// PublicKeyV1 returns a defensive copy of the raw 32-byte Ed25519 public key when
	// AlgID() == AlgEd25519, or nil for non-Ed25519 PQ signers.
	PublicKeyV1() []byte
	// SignV1 signs a raw 32-byte block/momentum hash using classical Ed25519 (64B),
	// returning ErrLegacySigningUnsupported when AlgID() != AlgEd25519.
	SignV1(hash32 []byte) ([]byte, error)
	// PublicKeyWire returns a defensive copy of the canonical [algID] || rawPub wire
	// public key for AccountBlock v2 and PQ Momentum v3 headers.
	PublicKeyWire() []byte
	// SignBound signs msg32 under BoundSigningDigest(domainCtx, PublicKeyWire(), msg32),
	// returning the canonical [algID] || rawSig wire signature.
	SignBound(domainCtx string, msg32 []byte) ([]byte, error)
}

var (
	_ BlockSigner = (*KeyPair)(nil)
	_ BlockSigner = (*PQKeyPair)(nil)
)

// SignerAddress implements BlockSigner for *KeyPair.
func (kp *KeyPair) SignerAddress() types.Address {
	if kp == nil {
		return types.ZeroAddress
	}
	return kp.Address
}

// AlgID implements BlockSigner for *KeyPair.
func (*KeyPair) AlgID() uint8 {
	return crypto.AlgEd25519
}

// Valid implements BlockSigner for *KeyPair.
func (kp *KeyPair) Valid() bool {
	return kp != nil &&
		len(kp.Public) == crypto.Ed25519PubKeySize &&
		len(kp.Private) == 64 &&
		kp.Address != types.ZeroAddress
}

// PublicKeyV1 implements BlockSigner for *KeyPair.
func (kp *KeyPair) PublicKeyV1() []byte {
	if !kp.Valid() {
		return nil
	}
	out := make([]byte, crypto.Ed25519PubKeySize)
	copy(out, kp.Public)
	return out
}

// SignV1 implements BlockSigner for *KeyPair.
func (kp *KeyPair) SignV1(hash32 []byte) ([]byte, error) {
	if !kp.Valid() {
		return nil, crypto.ErrInvalidEd25519PrivateKey
	}
	sig, err := kp.Sign(hash32)
	if err != nil {
		return nil, err
	}
	return sig[:], nil
}

// PublicKeyWire returns [0x00] || kp.Public (33 bytes) for AccountBlock v2 / BoundSigningDigest.
func (kp *KeyPair) PublicKeyWire() []byte {
	if !kp.Valid() {
		return nil
	}
	out := make([]byte, crypto.WireEd25519PubSize)
	out[0] = crypto.AlgEd25519
	copy(out[1:], kp.Public)
	return out
}

// SignBound signs msg32 under BoundSigningDigest(domainCtx, [0x00]||kp.Public, msg32),
// returning [0x00] || sig64 (65 bytes).
func (kp *KeyPair) SignBound(domainCtx string, msg32 []byte) ([]byte, error) {
	if !kp.Valid() {
		return nil, crypto.ErrInvalidEd25519PrivateKey
	}
	pubWire := kp.PublicKeyWire()
	digest, err := crypto.BoundSigningDigest(domainCtx, pubWire, msg32)
	if err != nil {
		return nil, err
	}
	rawSig, err := kp.Sign(digest[:])
	if err != nil {
		return nil, err
	}
	out := make([]byte, crypto.WireEd25519SigSize)
	out[0] = crypto.AlgEd25519
	copy(out[1:], rawSig[:])
	return out, nil
}

// PQKeyPair binds a *crypto.PQKeyPair ({0x00, 0x01, 0x02, 0x03, 0x81}) to either its
// native derived 0x02 PQ user address or an in-place AuthRegistry-rotated 0x00/0x02 address.
type PQKeyPair struct {
	Address types.Address
	Key     *crypto.PQKeyPair
}

// NewPQKeyPair constructs a PQKeyPair bound to key's natively derived Zenon address
// (0x02 z1q{2,f,g,t}... for PQ/hybrid suites, or 0x00 for AlgEd25519).
func NewPQKeyPair(key *crypto.PQKeyPair) (*PQKeyPair, error) {
	if key == nil {
		return nil, ErrInvalidPQSigner
	}
	pubWire := key.PublicKeyWire()
	if _, err := crypto.ValidatePublicKeyWire(pubWire); err != nil {
		return nil, err
	}
	var addr types.Address
	if key.AlgID() == crypto.AlgEd25519 {
		addr = types.PubKeyToAddress(pubWire[1:])
	} else {
		var err error
		addr, err = types.DerivePQAddressFromWire(pubWire)
		if err != nil {
			return nil, err
		}
	}
	return &PQKeyPair{
		Address: addr,
		Key:     key,
	}, nil
}

// NewPQKeyPairForAddress constructs a PQKeyPair signing on behalf of an explicit
// user/validator address (such as an AuthRegistry-rotated 0x00 Pillar or cold vault).
func NewPQKeyPairForAddress(addr types.Address, key *crypto.PQKeyPair) (*PQKeyPair, error) {
	if key == nil || addr == types.ZeroAddress || !types.IsAllowedUserSenderClass(addr) {
		return nil, ErrInvalidPQSigner
	}
	if _, err := crypto.ValidatePublicKeyWire(key.PublicKeyWire()); err != nil {
		return nil, err
	}
	return &PQKeyPair{
		Address: addr,
		Key:     key,
	}, nil
}

// DerivePQForIndex derives a native 0x02 PQKeyPair for algID in {0x01, 0x02, 0x03}
// at m/44'/73404'/1'/<algID>'/<index>' from this KeyStore's seed (supporting both
// BIP-39 and standalone 256-bit SeedModePQ256 KeyStores).
func (ks *KeyStore) DerivePQForIndex(algID uint8, index uint32) (*PQKeyPair, error) {
	if ks == nil {
		return nil, ErrKeyStoreLocked
	}
	ks.mu.RLock()
	if len(ks.Seed) == 0 {
		ks.mu.RUnlock()
		return nil, ErrKeyStoreLocked
	}
	seedCopy := make([]byte, len(ks.Seed))
	copy(seedCopy, ks.Seed)
	ks.mu.RUnlock()
	defer clear(seedCopy)

	pqKey, err := crypto.DerivePQKeyPairFromSLIP0010(seedCopy, algID, index)
	if err != nil {
		return nil, err
	}
	out, err := NewPQKeyPair(pqKey)
	if err != nil {
		pqKey.Zeroize()
		return nil, err
	}
	return out, nil
}

// DeriveHybridForIndex derives a 0x02 AlgHybridEdMLDSA44 (0x81) PQKeyPair combining
// SLIP-0010 Ed25519 at m/44'/73404'/<index>' and ML-DSA-44 at m/44'/73404'/1'/1'/<index>'.
func (ks *KeyStore) DeriveHybridForIndex(index uint32) (*PQKeyPair, error) {
	if ks == nil {
		return nil, ErrKeyStoreLocked
	}
	ks.mu.RLock()
	if len(ks.Seed) == 0 {
		ks.mu.RUnlock()
		return nil, ErrKeyStoreLocked
	}
	if len(ks.Entropy) == 0 {
		ks.mu.RUnlock()
		return nil, ErrBIP39Required
	}
	seedCopy := make([]byte, len(ks.Seed))
	copy(seedCopy, ks.Seed)
	ks.mu.RUnlock()
	defer clear(seedCopy)

	edLeaf, err := crypto.DeriveZenonKey(seedCopy, index)
	if err != nil {
		return nil, err
	}
	defer edLeaf.Zeroize()

	pqLeaf, err := crypto.DeriveZenonPQKey(seedCopy, crypto.AlgMLDSA44, index)
	if err != nil {
		return nil, err
	}
	defer pqLeaf.Zeroize()

	hybridKey, err := crypto.NewHybridEdMLDSA44KeyPair(edLeaf.Key[:], pqLeaf.Key[:])
	if err != nil {
		return nil, err
	}
	out, err := NewPQKeyPair(hybridKey)
	if err != nil {
		hybridKey.Zeroize()
		return nil, err
	}
	return out, nil
}

// DeriveSignerForAlg derives a BlockSigner for algID in {0x00, 0x01, 0x02, 0x03, 0x81} at index.
func (ks *KeyStore) DeriveSignerForAlg(algID uint8, index uint32) (BlockSigner, error) {
	switch algID {
	case crypto.AlgEd25519:
		return ks.DeriveForIndexPath(index)
	case crypto.AlgHybridEdMLDSA44:
		return ks.DeriveHybridForIndex(index)
	case crypto.AlgMLDSA44, crypto.AlgFNDSA512, crypto.AlgSLHDSA128s:
		return ks.DerivePQForIndex(algID, index)
	default:
		return nil, crypto.ErrUnsupportedPQAlg
	}
}

// FindPQAddress searches derived indices [0, maxSearchIndex) across PQ/hybrid suites
// (prioritizing ks.DefaultAlgID when non-zero) for a native 0x02 PQ user address.
func (ks *KeyStore) FindPQAddress(addr types.Address, maxSearchIndex uint32) (*PQKeyPair, uint8, uint32, error) {
	if ks == nil {
		return nil, 0, 0, ErrKeyStoreLocked
	}
	if !types.IsPQUserAddress(addr) {
		return nil, 0, 0, ErrAddressNotFound
	}
	limit := maxSearchIndex
	if limit == 0 {
		limit = MaxSearchIndex
	}

	ks.mu.RLock()
	defAlg := ks.DefaultAlgID
	hasBIP39 := len(ks.Entropy) > 0
	ks.mu.RUnlock()

	candidates := make([]uint8, 0, 4)
	addCand := func(a uint8) {
		if a == crypto.AlgEd25519 {
			return
		}
		if a == crypto.AlgHybridEdMLDSA44 && !hasBIP39 {
			return
		}
		for _, existing := range candidates {
			if existing == a {
				return
			}
		}
		candidates = append(candidates, a)
	}
	if defAlg != 0 {
		addCand(defAlg)
	}
	addCand(crypto.AlgMLDSA44)
	addCand(crypto.AlgFNDSA512)
	addCand(crypto.AlgSLHDSA128s)
	addCand(crypto.AlgHybridEdMLDSA44)

	for _, alg := range candidates {
		for i := uint32(0); i < limit; i++ {
			var (
				kp  *PQKeyPair
				err error
			)
			if alg == crypto.AlgHybridEdMLDSA44 {
				kp, err = ks.DeriveHybridForIndex(i)
			} else {
				kp, err = ks.DerivePQForIndex(alg, i)
			}
			if err != nil {
				return nil, 0, 0, err
			}
			if kp.Address == addr {
				return kp, alg, i, nil
			}
			kp.Zeroize()
		}
	}
	return nil, 0, 0, ErrAddressNotFound
}

// SignAccountBlockHashV2 signs a 32-byte AccountBlock v2 header hash under
// BoundSigningDigest(crypto.DomainAccountBlockV2, pubWire, blockHash[:]).
func SignAccountBlockHashV2(signer BlockSigner, blockHash types.Hash) (pubWire, sigWire []byte, err error) {
	if signer == nil || !signer.Valid() {
		return nil, nil, ErrInvalidPQSigner
	}
	pubWire = signer.PublicKeyWire()
	sigWire, err = signer.SignBound(crypto.DomainAccountBlockV2, blockHash[:])
	if err != nil {
		return nil, nil, err
	}
	return pubWire, sigWire, nil
}

// SignMomentumHashV3 signs a 32-byte Momentum v3 hash:
//   - Classical AlgEd25519 (0x00) unrotated Pillar: raw 32B pubKey + 64B Ed25519 signature over momentumHash.
//   - Post-Quantum / Hybrid ({0x01, 0x02, 0x03, 0x81}): [algID]||rawPub + BoundSigningDigest(DomainMomentumV3).
func SignMomentumHashV3(signer BlockSigner, momentumHash types.Hash) (pubKey, sig []byte, err error) {
	if signer == nil || !signer.Valid() {
		return nil, nil, ErrInvalidPQSigner
	}
	if signer.AlgID() == crypto.AlgEd25519 {
		pubKey = signer.PublicKeyV1()
		sig, err = signer.SignV1(momentumHash[:])
		if err != nil {
			return nil, nil, err
		}
		return pubKey, sig, nil
	}
	pubKey = signer.PublicKeyWire()
	sig, err = signer.SignBound(crypto.DomainMomentumV3, momentumHash[:])
	if err != nil {
		return nil, nil, err
	}
	return pubKey, sig, nil
}

// SignerAddress implements BlockSigner for *PQKeyPair.
func (p *PQKeyPair) SignerAddress() types.Address {
	if p == nil {
		return types.ZeroAddress
	}
	return p.Address
}

// AlgID implements BlockSigner for *PQKeyPair.
func (p *PQKeyPair) AlgID() uint8 {
	if p == nil || p.Key == nil {
		return 0xff
	}
	return p.Key.AlgID()
}

// Valid implements BlockSigner for *PQKeyPair.
func (p *PQKeyPair) Valid() bool {
	if p == nil || p.Key == nil || p.Address == types.ZeroAddress {
		return false
	}
	_, err := crypto.ValidatePublicKeyWire(p.Key.PublicKeyWire())
	return err == nil
}

// PublicKeyV1 returns the 32-byte raw Ed25519 key iff AlgID() == AlgEd25519, else nil.
func (p *PQKeyPair) PublicKeyV1() []byte {
	if !p.Valid() || p.Key.AlgID() != crypto.AlgEd25519 {
		return nil
	}
	wire := p.Key.PublicKeyWire()
	if len(wire) != crypto.WireEd25519PubSize {
		return nil
	}
	out := make([]byte, crypto.Ed25519PubKeySize)
	copy(out, wire[1:])
	return out
}

// SignV1 signs a raw 32-byte block/momentum hash using classical Ed25519 (64B)
// when AlgID() == AlgEd25519, and returns ErrLegacySigningUnsupported for all
// non-Ed25519 PQKeyPairs.
func (p *PQKeyPair) SignV1(hash32 []byte) ([]byte, error) {
	if !p.Valid() {
		return nil, ErrInvalidPQSigner
	}
	if p.Key.AlgID() != crypto.AlgEd25519 {
		return nil, ErrLegacySigningUnsupported
	}
	sig, err := p.Key.SignLegacyEd25519(hash32)
	if err != nil {
		return nil, err
	}
	return sig[:], nil
}

// PublicKeyWire implements BlockSigner for *PQKeyPair.
func (p *PQKeyPair) PublicKeyWire() []byte {
	if !p.Valid() {
		return nil
	}
	return p.Key.PublicKeyWire()
}

// SignBound implements BlockSigner for *PQKeyPair.
func (p *PQKeyPair) SignBound(domainCtx string, msg32 []byte) ([]byte, error) {
	if !p.Valid() {
		return nil, ErrInvalidPQSigner
	}
	return p.Key.SignBound(domainCtx, msg32)
}

// Zeroize wipes secret key buffers held by p.Key.
func (p *PQKeyPair) Zeroize() {
	if p == nil || p.Key == nil {
		return
	}
	p.Key.Zeroize()
}
