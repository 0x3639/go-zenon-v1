package wallet

import (
	"crypto/ed25519"
	"crypto/rand"
	"errors"
	"sync"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

const (
	// EntropyBytes128 is 128-bit entropy (12 BIP-39 words).
	EntropyBytes128 = 16
	// DefaultEntropyBytes is 256-bit entropy (24 BIP-39 words).
	DefaultEntropyBytes = 32
	// MaxSearchIndex is the default maximum number of derived accounts scanned by FindAddress.
	MaxSearchIndex uint32 = 128
)

var (
	ErrInvalidEntropyLength = errors.New("wallet: entropy must be 16 or 32 bytes")
	ErrKeyStoreLocked       = errors.New("wallet: keystore is zeroized or uninitialized")
	ErrAddressNotFound      = errors.New("wallet: address not found within search index limit")
)

// KeyPair holds a derived Ed25519 keypair and its corresponding Zenon user Address.
type KeyPair struct {
	Public  ed25519.PublicKey
	Private ed25519.PrivateKey
	Address types.Address
}

// Sign signs msg with this KeyPair's Ed25519 private key.
func (kp *KeyPair) Sign(msg []byte) ([64]byte, error) {
	if kp == nil {
		return [64]byte{}, crypto.ErrInvalidEd25519PrivateKey
	}
	return crypto.SignEd25519(kp.Private, msg)
}

// Verify verifies sig over msg against this KeyPair's Ed25519 public key.
func (kp *KeyPair) Verify(msg, sig []byte) bool {
	if kp == nil {
		return false
	}
	return crypto.VerifyEd25519(kp.Public, msg, sig)
}

// Zeroize overwrites the private key bytes with zeros.
func (kp *KeyPair) Zeroize() {
	if kp == nil {
		return
	}
	clear(kp.Private)
	kp.Private = nil
}

// KeyStore holds decrypted BIP-39 entropy, seed, mnemonic, and BaseAddress (index 0).
// Callers must invoke Zeroize() when done to wipe sensitive key material from memory.
type KeyStore struct {
	mu          sync.RWMutex
	Entropy     []byte
	Seed        []byte
	Mnemonic    string
	mnemonicBuf []byte
	BaseAddress types.Address
}

// NewRandomKeyStore generates a new KeyStore with 32 bytes (256 bits) of CSPRNG entropy.
func NewRandomKeyStore() (*KeyStore, error) {
	entropy := make([]byte, DefaultEntropyBytes)
	defer clear(entropy)
	if _, err := rand.Read(entropy); err != nil {
		return nil, err
	}
	return NewKeyStoreFromEntropy(entropy)
}

// NewKeyStoreFromEntropy constructs a KeyStore from 16-byte or 32-byte raw BIP-39 entropy.
func NewKeyStoreFromEntropy(entropy []byte) (*KeyStore, error) {
	if len(entropy) != EntropyBytes128 && len(entropy) != DefaultEntropyBytes {
		return nil, ErrInvalidEntropyLength
	}
	entCopy := make([]byte, len(entropy))
	copy(entCopy, entropy)

	mnemonic, err := crypto.EntropyToMnemonic(entCopy)
	if err != nil {
		clear(entCopy)
		return nil, err
	}
	mnemonicBuf := []byte(mnemonic)
	seed := crypto.MnemonicToSeed(mnemonic, "")

	ks := &KeyStore{
		Entropy:     entCopy,
		Seed:        seed,
		Mnemonic:    mnemonic,
		mnemonicBuf: mnemonicBuf,
	}

	kp0, err := ks.DeriveForIndexPath(0)
	if err != nil {
		ks.Zeroize()
		return nil, err
	}
	ks.BaseAddress = kp0.Address
	kp0.Zeroize()

	return ks, nil
}

// NewKeyStoreFromMnemonic constructs a KeyStore from a valid 12-word or 24-word BIP-39 English mnemonic.
func NewKeyStoreFromMnemonic(mnemonic string) (*KeyStore, error) {
	entropy, err := crypto.MnemonicToEntropy(mnemonic)
	if err != nil {
		return nil, err
	}
	defer clear(entropy)
	return NewKeyStoreFromEntropy(entropy)
}

// DeriveForIndexPath derives the SLIP-0010 Ed25519 KeyPair at m/44'/73404'/<index>'.
func (ks *KeyStore) DeriveForIndexPath(index uint32) (*KeyPair, error) {
	if ks == nil {
		return nil, ErrKeyStoreLocked
	}
	ks.mu.RLock()
	if len(ks.Entropy) == 0 || len(ks.Seed) == 0 {
		ks.mu.RUnlock()
		return nil, ErrKeyStoreLocked
	}
	entCopy := make([]byte, len(ks.Entropy))
	copy(entCopy, ks.Entropy)
	seedCopy := make([]byte, len(ks.Seed))
	copy(seedCopy, ks.Seed)
	ks.mu.RUnlock()
	defer clear(entCopy)
	defer clear(seedCopy)

	derived, err := crypto.DeriveZenonKey(seedCopy, index)
	if err != nil {
		return nil, err
	}
	defer derived.Zeroize()

	pub, priv := derived.Ed25519KeyPair()
	return &KeyPair{
		Public:  pub,
		Private: priv,
		Address: types.PubKeyToAddress(pub),
	}, nil
}

// DeriveForIndex derives the SLIP-0010 Ed25519 KeyPair at m/44'/73404'/<index>'.
func (ks *KeyStore) DeriveForIndex(index uint32) (*KeyPair, error) {
	return ks.DeriveForIndexPath(index)
}

// GetKeyPair derives the SLIP-0010 Ed25519 KeyPair at m/44'/73404'/<index>'.
func (ks *KeyStore) GetKeyPair(index uint32) (*KeyPair, error) {
	return ks.DeriveForIndexPath(index)
}

// FindAddress searches derived indices [0, maxSearchIndex) for addr.
// If maxSearchIndex == 0, defaults to MaxSearchIndex (128).
// Intermediate non-matching keypairs are immediately zeroized.
func (ks *KeyStore) FindAddress(addr types.Address, maxSearchIndex uint32) (*KeyPair, uint32, error) {
	if ks == nil {
		return nil, 0, ErrKeyStoreLocked
	}
	limit := maxSearchIndex
	if limit == 0 {
		limit = MaxSearchIndex
	}
	for i := uint32(0); i < limit; i++ {
		kp, err := ks.DeriveForIndexPath(i)
		if err != nil {
			return nil, 0, err
		}
		if kp.Address == addr {
			return kp, i, nil
		}
		kp.Zeroize()
	}
	return nil, 0, ErrAddressNotFound
}

// Zeroize overwrites raw entropy, BIP-39 seed, and mnemonic buffer bytes in place and clears metadata.
func (ks *KeyStore) Zeroize() {
	if ks == nil {
		return
	}
	ks.mu.Lock()
	defer ks.mu.Unlock()
	clear(ks.Entropy)
	clear(ks.Seed)
	clear(ks.mnemonicBuf)
	ks.Entropy = nil
	ks.Seed = nil
	ks.mnemonicBuf = nil
	ks.Mnemonic = ""
	ks.BaseAddress = types.ZeroAddress
}
