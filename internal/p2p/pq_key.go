package p2p

import (
	"crypto/mldsa"
	"crypto/rand"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
)

// NetworkPQPrivateKeyFilename is the canonical filename under <DataPath> storing
// the 32-byte ML-DSA-44 host identity seed xi as 64 lowercase ASCII hex characters.
const NetworkPQPrivateKeyFilename = "network-pq-private-key"

// MLDSA44Libp2pProtoKeyType is the protobuf KeyType enum value (0x101 = 257)
// assigned to ML-DSA-44 public/private keys inside go-libp2p's crypto.pb schema.
const MLDSA44Libp2pProtoKeyType int32 = 0x101

// mldsa44Libp2pProtoPubHeader is the exact canonical protobuf prefix of
// pb.PublicKey{Type: KeyType(0x101), Data: rawPub[1312]}:
//
//	0x08, 0x81, 0x02 (field 1 varint = 257)
//	0x12, 0xa0, 0x0a (field 2 bytes len = 1312)
var mldsa44Libp2pProtoPubHeader = [6]byte{0x08, 0x81, 0x02, 0x12, 0xa0, 0x0a}

// MLDSA44PubKeyToLibp2pDigest computes SHA2-256(ProtobufPublicKey(KeyType_MLDSA44, rawPub)),
// matching go-libp2p peer.IDFromPublicKey's canonical 32-byte multihash digest (D-6).
func MLDSA44PubKeyToLibp2pDigest(rawPub []byte) ([32]byte, error) {
	if len(rawPub) != crypto.MLDSA44PubKeySize {
		return [32]byte{}, fmt.Errorf("%w: expected %d-byte ML-DSA-44 public key, got %d", ErrInvalidPQPrivateKey, crypto.MLDSA44PubKeySize, len(rawPub))
	}
	h := sha256.New()
	_, _ = h.Write(mldsa44Libp2pProtoPubHeader[:])
	_, _ = h.Write(rawPub)
	var out [32]byte
	_ = h.Sum(out[:0])
	return out, nil
}

// MLDSA44PubKeyToNodeID derives the bijective 64-byte Post-Quantum NodeID for a
// 1,312-byte raw ML-DSA-44 public key (D-6).
func MLDSA44PubKeyToNodeID(rawPub []byte) (NodeID, error) {
	digest, err := MLDSA44PubKeyToLibp2pDigest(rawPub)
	if err != nil {
		return NodeID{}, err
	}
	return PQNodeIDFromDigest(digest)
}

// PQPrivateKey holds a 32-byte FIPS 204 ML-DSA-44 host seed xi, its parsed
// *mldsa.PrivateKey, 1,312-byte raw public key, and bijective 64-byte PQ NodeID.
type PQPrivateKey struct {
	seed [crypto.MLDSA44SeedSize]byte
	pub  [crypto.MLDSA44PubKeySize]byte
	sk   *mldsa.PrivateKey
	id   NodeID
}

// GeneratePQPrivateKey generates a fresh CSPRNG 32-byte ML-DSA-44 host key.
func GeneratePQPrivateKey() (*PQPrivateKey, error) {
	var seed [crypto.MLDSA44SeedSize]byte
	defer clear(seed[:])
	if _, err := rand.Read(seed[:]); err != nil {
		return nil, fmt.Errorf("p2p: reading CSPRNG for PQ key: %w", err)
	}
	return PQPrivateKeyFromSeed(seed[:])
}

// PQPrivateKeyFromSeed constructs a PQPrivateKey from a 32-byte ML-DSA-44 seed xi.
func PQPrivateKeyFromSeed(seed []byte) (*PQPrivateKey, error) {
	if len(seed) != crypto.MLDSA44SeedSize {
		return nil, fmt.Errorf("%w: expected %d-byte seed, got %d", ErrInvalidPQPrivateKey, crypto.MLDSA44SeedSize, len(seed))
	}
	pubBytes, sk, err := crypto.MLDSA44KeyPairFromSeed(seed)
	if err != nil {
		return nil, fmt.Errorf("%w: %v", ErrInvalidPQPrivateKey, err)
	}
	nodeID, err := MLDSA44PubKeyToNodeID(pubBytes)
	if err != nil {
		return nil, err
	}
	k := &PQPrivateKey{
		sk: sk,
		id: nodeID,
	}
	copy(k.seed[:], seed)
	copy(k.pub[:], pubBytes)
	return k, nil
}

// PQPrivateKeyFromHex parses a 64-char ASCII hex ML-DSA-44 seed.
func PQPrivateKeyFromHex(s string) (*PQPrivateKey, error) {
	trimmed := strings.TrimSpace(s)
	if len(trimmed) != 64 {
		return nil, fmt.Errorf("%w: expected 64 hex chars, got %d", ErrInvalidPQPrivateKey, len(trimmed))
	}
	raw, err := hex.DecodeString(trimmed)
	if err != nil {
		return nil, fmt.Errorf("%w: %v", ErrInvalidPQPrivateKey, err)
	}
	defer clear(raw)
	return PQPrivateKeyFromSeed(raw)
}

// LoadPQPrivateKey loads a PQPrivateKey from path without creating or overwriting it.
func LoadPQPrivateKey(path string) (*PQPrivateKey, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	defer clear(data)
	return PQPrivateKeyFromHex(string(data))
}

// SavePQPrivateKey atomically persists key to path with 0600 permissions as 64
// lowercase ASCII hex characters, fsyncing both file and parent directory.
func SavePQPrivateKey(path string, key *PQPrivateKey) error {
	if key == nil || key.sk == nil {
		return fmt.Errorf("%w: nil key", ErrInvalidPQPrivateKey)
	}
	dir := filepath.Dir(path)
	if err := os.MkdirAll(dir, 0o700); err != nil {
		return fmt.Errorf("p2p: creating PQ key directory: %w", err)
	}

	tmpFile, err := os.CreateTemp(dir, ".network-pq-private-key-*.tmp")
	if err != nil {
		return fmt.Errorf("p2p: creating temp PQ key file: %w", err)
	}
	tmpPath := tmpFile.Name()
	cleanup := true
	defer func() {
		if cleanup {
			_ = os.Remove(tmpPath)
		}
	}()

	if err := tmpFile.Chmod(0o600); err != nil {
		_ = tmpFile.Close()
		return fmt.Errorf("p2p: chmod temp PQ key file: %w", err)
	}

	hexBuf := make([]byte, 64)
	hex.Encode(hexBuf, key.seed[:])
	defer clear(hexBuf)

	if _, err := tmpFile.Write(hexBuf); err != nil {
		_ = tmpFile.Close()
		return fmt.Errorf("p2p: writing temp PQ key file: %w", err)
	}
	if err := tmpFile.Sync(); err != nil {
		_ = tmpFile.Close()
		return fmt.Errorf("p2p: syncing temp PQ key file: %w", err)
	}
	if err := tmpFile.Close(); err != nil {
		return fmt.Errorf("p2p: closing temp PQ key file: %w", err)
	}
	if err := os.Rename(tmpPath, path); err != nil {
		return fmt.Errorf("p2p: renaming PQ key file: %w", err)
	}
	cleanup = false

	if d, err := os.Open(dir); err == nil {
		_ = d.Sync()
		_ = d.Close()
	}
	return nil
}

// LoadOrGeneratePQPrivateKey loads the PQ key at path if present, or generates
// and atomically persists a new key when path does not exist.
func LoadOrGeneratePQPrivateKey(path string) (*PQPrivateKey, error) {
	key, err := LoadPQPrivateKey(path)
	if err == nil {
		return key, nil
	}
	if !errors.Is(err, os.ErrNotExist) {
		return nil, err
	}
	key, err = GeneratePQPrivateKey()
	if err != nil {
		return nil, err
	}
	if err := SavePQPrivateKey(path, key); err != nil {
		key.Zeroize()
		return nil, err
	}
	return key, nil
}

// Seed returns a copy of the 32-byte ML-DSA-44 seed xi. Callers must clear it when done.
func (k *PQPrivateKey) Seed() [crypto.MLDSA44SeedSize]byte {
	if k == nil {
		return [crypto.MLDSA44SeedSize]byte{}
	}
	return k.seed
}

// Hex returns the 64-char lowercase hex representation of the 32-byte seed.
func (k *PQPrivateKey) Hex() string {
	if k == nil {
		return ""
	}
	return hex.EncodeToString(k.seed[:])
}

// PublicKeyBytes returns a defensive copy of the 1,312-byte raw ML-DSA-44 public key.
func (k *PQPrivateKey) PublicKeyBytes() []byte {
	if k == nil {
		return nil
	}
	out := make([]byte, crypto.MLDSA44PubKeySize)
	copy(out, k.pub[:])
	return out
}

// PublicKeyWire returns [AlgMLDSA44 (0x01)] || rawPub (1,313 bytes).
func (k *PQPrivateKey) PublicKeyWire() []byte {
	if k == nil {
		return nil
	}
	out := make([]byte, crypto.WireMLDSA44PubSize)
	out[0] = crypto.AlgMLDSA44
	copy(out[1:], k.pub[:])
	return out
}

// NodeID returns the bijective 64-byte Post-Quantum NodeID (D-6).
func (k *PQPrivateKey) NodeID() NodeID {
	if k == nil {
		return NodeID{}
	}
	return k.id
}

// SignBoundExporter signs a 32-byte TLS 1.3 exporter binding challenge under
// BoundSigningDigest(crypto.DomainTLSExporterV1, PublicKeyWire(), challenge32),
// returning the raw 2,420-byte ML-DSA-44 signature.
func (k *PQPrivateKey) SignBoundExporter(challenge32 []byte) ([]byte, error) {
	if k == nil || k.sk == nil {
		return nil, ErrInvalidPQPrivateKey
	}
	digest, err := crypto.BoundSigningDigest(crypto.DomainTLSExporterV1, k.PublicKeyWire(), challenge32)
	if err != nil {
		return nil, err
	}
	return crypto.SignMLDSA44Deterministic(k.sk, digest[:], crypto.DomainTLSExporterV1)
}

// SignLibp2pEnvelope signs arbitrary data (such as go-libp2p SignedPeerRecord
// envelopes) using deterministic ML-DSA-44 under a dedicated libp2p-record context.
func (k *PQPrivateKey) SignLibp2pEnvelope(data []byte) ([]byte, error) {
	if k == nil || k.sk == nil {
		return nil, ErrInvalidPQPrivateKey
	}
	return crypto.SignMLDSA44Deterministic(k.sk, data, "zenon-libp2p-record:v1")
}

// Zeroize wipes the secret seed bytes and drops the private key reference.
func (k *PQPrivateKey) Zeroize() {
	if k == nil {
		return
	}
	clear(k.seed[:])
	k.sk = nil
}
