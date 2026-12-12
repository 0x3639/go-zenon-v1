package wallet

import (
	"bytes"
	"crypto/aes"
	"crypto/cipher"
	"crypto/rand"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

const (
	KeyFileVersion           = 1
	KeyFileVersionV2         = 2
	KeyFileCipherName        = "aes-256-gcm"
	KeyFileKDF               = "argon2.IDKey"
	Argon2Time        uint32 = 1
	Argon2Memory      uint32 = 65536
	Argon2Threads     uint8  = 4
	Argon2KeyLen      uint32 = 32
	Argon2SaltLen            = 16
	GCMNonceLen              = 12
	GCMTagLen                = 16
	KeyFileAAD               = "zenon"
)

var (
	ErrUnsupportedKeyFileVersion = errors.New("wallet: unsupported keyfile version")
	ErrUnsupportedCipher         = errors.New("wallet: unsupported keyfile cipher")
	ErrUnsupportedKDF            = errors.New("wallet: unsupported keyfile KDF")
	ErrInvalidNonceLength        = errors.New("wallet: invalid AES-GCM nonce length (must be 12 bytes)")
	ErrInvalidSaltLength         = errors.New("wallet: invalid Argon2id salt length (must be 16 bytes)")
	ErrInvalidCipherData         = errors.New("wallet: invalid keyfile cipherData")
	ErrDecryptFailed             = errors.New("wallet: keyfile decryption failed")
	ErrKeyFileAddressMismatch    = errors.New("wallet: decrypted baseAddress does not match keyfile baseAddress")
	ErrEmptyKeyFilePath          = errors.New("wallet: empty keyfile path")
	ErrInvalidHexBytes           = errors.New("wallet: invalid 0x-prefixed hex string")
)

// HexBytes encodes and decodes raw bytes as a "0x"-prefixed lowercase hex JSON string.
type HexBytes []byte

// MarshalJSON implements json.Marshaler.
func (h HexBytes) MarshalJSON() ([]byte, error) {
	out := make([]byte, len(h)*2+4)
	out[0] = '"'
	out[1] = '0'
	out[2] = 'x'
	hex.Encode(out[3:len(out)-1], h)
	out[len(out)-1] = '"'
	return out, nil
}

// UnmarshalJSON implements json.Unmarshaler.
func (h *HexBytes) UnmarshalJSON(data []byte) error {
	if bytes.Equal(bytes.TrimSpace(data), []byte("null")) {
		*h = nil
		return nil
	}
	var s string
	if err := json.Unmarshal(data, &s); err != nil {
		return err
	}
	if !strings.HasPrefix(s, "0x") && !strings.HasPrefix(s, "0X") {
		return ErrInvalidHexBytes
	}
	raw, err := hex.DecodeString(s[2:])
	if err != nil {
		return ErrInvalidHexBytes
	}
	*h = raw
	return nil
}

// Argon2Params stores the Argon2id salt parameter in a Zenon KeyFile.
type Argon2Params struct {
	Salt HexBytes `json:"salt"`
}

// CryptoData stores the AES-256-GCM ciphertext, nonce, and Argon2id parameters in a Zenon KeyFile.
// Field declaration order matches canonical on-disk keyfile JSON key order:
// cipherName, kdf, cipherData, nonce, argon2Params.
type CryptoData struct {
	CipherName   string       `json:"cipherName"`
	KDF          string       `json:"kdf"`
	CipherData   HexBytes     `json:"cipherData"`
	Nonce        HexBytes     `json:"nonce"`
	Argon2Params Argon2Params `json:"argon2Params"`
}

// KeyFile represents the on-disk JSON wallet file format (spec/03 §1.6, spec/04 §3.4).
// Version 1 preserves canonical Phase-0 field layout verbatim; Version 2 adds
// authenticated DefaultAlgID and SeedMode metadata for PQ and standalone 256-bit
// rotation-seed wallets without breaking Version 1 compatibility.
type KeyFile struct {
	Path         string        `json:"Path"`
	BaseAddress  types.Address `json:"baseAddress"`
	Crypto       CryptoData    `json:"crypto"`
	Version      int           `json:"version"`
	Timestamp    int64         `json:"timestamp"`
	DefaultAlgID *uint8        `json:"defaultAlgId,omitempty"`
	SeedMode     string        `json:"seedMode,omitempty"`
}

func keyFileV2AAD(seedMode string, algID uint8, baseAddr types.Address) []byte {
	return []byte(fmt.Sprintf("zenon:v2:%s:%d:%s", seedMode, algID, baseAddr.String()))
}

// Encrypt encrypts ks into a KeyFile using the current Unix timestamp
// (Version 1 for classical BIP-39 wallets; Version 2 automatically for standalone PQ-seed wallets).
func (ks *KeyStore) Encrypt(password string) (*KeyFile, error) {
	return ks.EncryptAt(password, time.Now().Unix())
}

// EncryptV2 encrypts ks into a KeyFile Version 2 recording defaultAlgID ({0x00, 0x01, 0x02, 0x03, 0x81})
// and authenticating the metadata in AES-256-GCM AAD.
func (ks *KeyStore) EncryptV2(password string, defaultAlgID uint8) (*KeyFile, error) {
	return ks.EncryptV2At(password, defaultAlgID, time.Now().Unix())
}

// EncryptAt encrypts ks's raw entropy into a KeyFile with an explicit Unix timestamp.
func (ks *KeyStore) EncryptAt(password string, timestamp int64) (*KeyFile, error) {
	if ks == nil {
		return nil, ErrKeyStoreLocked
	}
	ks.mu.RLock()
	isPQOnly := len(ks.PQSeed) == PQSeedBytes && len(ks.Entropy) == 0
	defAlg := ks.DefaultAlgID
	ks.mu.RUnlock()
	if isPQOnly || defAlg != crypto.AlgEd25519 {
		return ks.EncryptV2At(password, defAlg, timestamp)
	}

	ks.mu.RLock()
	if !isValidEntropyLength(len(ks.Entropy)) {
		ks.mu.RUnlock()
		return nil, ErrKeyStoreLocked
	}
	entCopy := make([]byte, len(ks.Entropy))
	copy(entCopy, ks.Entropy)
	baseAddr := ks.BaseAddress
	ks.mu.RUnlock()
	defer clear(entCopy)

	return sealKeyFilePayload(password, entCopy, []byte(KeyFileAAD), baseAddr, KeyFileVersion, timestamp, nil, "")
}

// EncryptV2At encrypts ks into a Version 2 KeyFile with an explicit Unix timestamp.
func (ks *KeyStore) EncryptV2At(password string, defaultAlgID uint8, timestamp int64) (*KeyFile, error) {
	if ks == nil {
		return nil, ErrKeyStoreLocked
	}
	if defaultAlgID != crypto.AlgEd25519 && !crypto.IsSupportedUserAuthAlg(defaultAlgID) {
		return nil, crypto.ErrUnsupportedPQAlg
	}

	ks.mu.RLock()
	var (
		secret   []byte
		seedMode string
	)
	if len(ks.PQSeed) == PQSeedBytes && len(ks.Entropy) == 0 {
		if !isStandalonePQAlg(defaultAlgID) {
			ks.mu.RUnlock()
			return nil, crypto.ErrUnsupportedPQAlg
		}
		secret = make([]byte, PQSeedBytes)
		copy(secret, ks.PQSeed)
		seedMode = SeedModePQ256
	} else if isValidEntropyLength(len(ks.Entropy)) {
		secret = make([]byte, len(ks.Entropy))
		copy(secret, ks.Entropy)
		seedMode = SeedModeBIP39
	} else {
		ks.mu.RUnlock()
		return nil, ErrKeyStoreLocked
	}
	ks.mu.RUnlock()
	defer clear(secret)

	var baseAddr types.Address
	switch defaultAlgID {
	case crypto.AlgEd25519:
		kp, err := ks.DeriveForIndexPath(0)
		if err != nil {
			return nil, err
		}
		baseAddr = kp.Address
		kp.Zeroize()
	case crypto.AlgHybridEdMLDSA44:
		kp, err := ks.DeriveHybridForIndex(0)
		if err != nil {
			return nil, err
		}
		baseAddr = kp.Address
		kp.Zeroize()
	default:
		kp, err := ks.DerivePQForIndex(defaultAlgID, 0)
		if err != nil {
			return nil, err
		}
		baseAddr = kp.Address
		kp.Zeroize()
	}

	algCopy := defaultAlgID
	aad := keyFileV2AAD(seedMode, algCopy, baseAddr)
	return sealKeyFilePayload(password, secret, aad, baseAddr, KeyFileVersionV2, timestamp, &algCopy, seedMode)
}

func sealKeyFilePayload(
	password string,
	plaintext []byte,
	aad []byte,
	baseAddr types.Address,
	version int,
	timestamp int64,
	defaultAlg *uint8,
	seedMode string,
) (*KeyFile, error) {
	salt := make([]byte, Argon2SaltLen)
	if _, err := rand.Read(salt); err != nil {
		return nil, err
	}
	nonce := make([]byte, GCMNonceLen)
	if _, err := rand.Read(nonce); err != nil {
		return nil, err
	}

	pwBytes := []byte(password)
	defer clear(pwBytes)
	key := crypto.Argon2idKey(pwBytes, salt, Argon2Time, Argon2Memory, Argon2Threads, Argon2KeyLen)
	clear(pwBytes)
	defer clear(key)

	block, err := aes.NewCipher(key)
	if err != nil {
		return nil, err
	}
	gcm, err := cipher.NewGCM(block)
	if err != nil {
		return nil, err
	}
	ciphertext := gcm.Seal(nil, nonce, plaintext, aad)

	return &KeyFile{
		BaseAddress: baseAddr,
		Crypto: CryptoData{
			Argon2Params: Argon2Params{Salt: salt},
			CipherData:   ciphertext,
			CipherName:   KeyFileCipherName,
			KDF:          KeyFileKDF,
			Nonce:        nonce,
		},
		Timestamp:    timestamp,
		Version:      version,
		DefaultAlgID: defaultAlg,
		SeedMode:     seedMode,
	}, nil
}

// ValidateHeader validates KeyFile metadata, cipher/KDF identifiers, 12-byte GCM nonce,
// and 16-byte Argon2id salt BEFORE running Argon2id (preventing slow CPU/RAM DoS on corrupt files).
func (kf *KeyFile) ValidateHeader() error {
	if kf == nil {
		return ErrInvalidCipherData
	}
	switch kf.Version {
	case KeyFileVersion:
		if kf.DefaultAlgID != nil || kf.SeedMode != "" {
			return ErrInvalidCipherData
		}
	case KeyFileVersionV2:
		if kf.DefaultAlgID == nil {
			return ErrInvalidCipherData
		}
		alg := *kf.DefaultAlgID
		if alg != crypto.AlgEd25519 && !crypto.IsSupportedUserAuthAlg(alg) {
			return ErrInvalidCipherData
		}
		switch kf.SeedMode {
		case SeedModeBIP39:
		case SeedModePQ256:
			if !isStandalonePQAlg(alg) {
				return ErrInvalidCipherData
			}
		default:
			return ErrInvalidCipherData
		}
	default:
		return ErrUnsupportedKeyFileVersion
	}
	if kf.Crypto.CipherName != KeyFileCipherName {
		return ErrUnsupportedCipher
	}
	if kf.Crypto.KDF != KeyFileKDF {
		return ErrUnsupportedKDF
	}
	if len(kf.Crypto.Nonce) != GCMNonceLen {
		return ErrInvalidNonceLength
	}
	if len(kf.Crypto.Argon2Params.Salt) != Argon2SaltLen {
		return ErrInvalidSaltLength
	}
	if len(kf.Crypto.CipherData) < GCMTagLen {
		return ErrInvalidCipherData
	}
	return nil
}

// Decrypt validates the KeyFile header (including 12-byte nonce before Argon2id),
// decrypts the entropy or standalone 256-bit PQ seed using Argon2id + AES-256-GCM,
// reconstructs the KeyStore, and verifies that the derived BaseAddress matches kf.BaseAddress.
func (kf *KeyFile) Decrypt(password string) (*KeyStore, error) {
	if err := kf.ValidateHeader(); err != nil {
		return nil, err
	}

	pwBytes := []byte(password)
	defer clear(pwBytes)
	key := crypto.Argon2idKey(
		pwBytes,
		kf.Crypto.Argon2Params.Salt,
		Argon2Time,
		Argon2Memory,
		Argon2Threads,
		Argon2KeyLen,
	)
	clear(pwBytes)
	defer clear(key)

	block, err := aes.NewCipher(key)
	if err != nil {
		return nil, err
	}
	gcm, err := cipher.NewGCM(block)
	if err != nil {
		return nil, err
	}

	aad := []byte(KeyFileAAD)
	if kf.Version == KeyFileVersionV2 {
		aad = keyFileV2AAD(kf.SeedMode, *kf.DefaultAlgID, kf.BaseAddress)
	}

	secret, err := gcm.Open(nil, kf.Crypto.Nonce, kf.Crypto.CipherData, aad)
	if err != nil {
		return nil, ErrDecryptFailed
	}
	defer clear(secret)

	if kf.Version == KeyFileVersion {
		ks, err := NewKeyStoreFromEntropy(secret)
		if err != nil {
			return nil, err
		}
		if ks.BaseAddress != kf.BaseAddress {
			ks.Zeroize()
			return nil, ErrKeyFileAddressMismatch
		}
		return ks, nil
	}

	alg := *kf.DefaultAlgID
	if kf.SeedMode == SeedModePQ256 {
		ks, err := NewKeyStoreFromPQSeed(secret, alg)
		if err != nil {
			return nil, err
		}
		if ks.BaseAddress != kf.BaseAddress {
			ks.Zeroize()
			return nil, ErrKeyFileAddressMismatch
		}
		return ks, nil
	}

	ks, err := NewKeyStoreFromEntropy(secret)
	if err != nil {
		return nil, err
	}
	ks.DefaultAlgID = alg
	var expectedAddr types.Address
	switch alg {
	case crypto.AlgEd25519:
		expectedAddr = ks.BaseAddress
	case crypto.AlgHybridEdMLDSA44:
		kp, dErr := ks.DeriveHybridForIndex(0)
		if dErr != nil {
			ks.Zeroize()
			return nil, dErr
		}
		expectedAddr = kp.Address
		kp.Zeroize()
	default:
		kp, dErr := ks.DerivePQForIndex(alg, 0)
		if dErr != nil {
			ks.Zeroize()
			return nil, dErr
		}
		expectedAddr = kp.Address
		kp.Zeroize()
	}
	if expectedAddr != kf.BaseAddress {
		ks.Zeroize()
		return nil, ErrKeyFileAddressMismatch
	}
	ks.BaseAddress = expectedAddr
	return ks, nil
}

// Write atomically persists kf to path using a 0600 temp file (.keyfile-*.tmp),
// fsyncing file contents, renaming into place, and fsyncing the parent directory.
func (kf *KeyFile) Write(path string) error {
	if kf == nil {
		return ErrInvalidCipherData
	}
	if path == "" {
		path = kf.Path
	}
	if path == "" {
		return ErrEmptyKeyFilePath
	}

	cleanPath := filepath.Clean(path)
	dir := filepath.Dir(cleanPath)
	if err := os.MkdirAll(dir, 0700); err != nil {
		return err
	}

	toWrite := *kf
	toWrite.Path = cleanPath
	data, err := json.MarshalIndent(&toWrite, "", "    ")
	if err != nil {
		return err
	}

	tmp, err := os.CreateTemp(dir, ".keyfile-*.tmp")
	if err != nil {
		return err
	}
	tmpName := tmp.Name()
	cleanup := true
	defer func() {
		if cleanup {
			_ = tmp.Close()
			_ = os.Remove(tmpName)
		}
	}()

	if err := tmp.Chmod(0600); err != nil {
		return err
	}
	if _, err := tmp.Write(data); err != nil {
		return err
	}
	if err := tmp.Sync(); err != nil {
		return err
	}
	if err := tmp.Close(); err != nil {
		return err
	}
	if err := os.Rename(tmpName, cleanPath); err != nil {
		return err
	}
	cleanup = false

	dirFile, err := os.Open(dir)
	if err == nil {
		_ = dirFile.Sync()
		_ = dirFile.Close()
	}

	kf.Path = cleanPath
	return nil
}

// ReadKeyFile reads and unmarshals a Zenon KeyFile from disk.
func ReadKeyFile(path string) (*KeyFile, error) {
	if path == "" {
		return nil, ErrEmptyKeyFilePath
	}
	cleanPath := filepath.Clean(path)
	data, err := os.ReadFile(cleanPath)
	if err != nil {
		return nil, err
	}
	var kf KeyFile
	if err := json.Unmarshal(data, &kf); err != nil {
		return nil, err
	}
	kf.Path = cleanPath
	return &kf, nil
}
