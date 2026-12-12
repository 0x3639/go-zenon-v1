// Package tlspq implements Zenon's Post-Quantum libp2p security transport
// (/znn/tls-pq/1.0.0) combining Go 1.27 TLS 1.3 X25519MLKEM768 key exchange
// with FIPS 204 ML-DSA-44 RFC 8446 exporter binding and a 1:1 bijective
// mapping between libp2p ML-DSA-44 peer.IDs and 64-byte p2p.NodeIDs (D-6).
package tlspq

import (
	"crypto/subtle"
	"errors"
	"fmt"

	lp2pcrypto "github.com/libp2p/go-libp2p/core/crypto"
	"github.com/libp2p/go-libp2p/core/crypto/pb"
	"github.com/libp2p/go-libp2p/core/peer"
	mh "github.com/multiformats/go-multihash"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
)

const (
	// KeyTypeMLDSA44 is the protobuf KeyType registered in go-libp2p for ML-DSA-44.
	KeyTypeMLDSA44 = pb.KeyType(p2p.MLDSA44Libp2pProtoKeyType)

	libp2pRecordDomain = "zenon-libp2p-record:v1"
)

func init() {
	lp2pcrypto.PubKeyUnmarshallers[KeyTypeMLDSA44] = UnmarshalMLDSA44PublicKey
	lp2pcrypto.PrivKeyUnmarshallers[KeyTypeMLDSA44] = UnmarshalMLDSA44PrivateKey
}

// MLDSA44PubKey implements go-libp2p's crypto.PubKey for a 1,312-byte ML-DSA-44 public key.
type MLDSA44PubKey struct {
	raw [crypto.MLDSA44PubKeySize]byte
}

// UnmarshalMLDSA44PublicKey parses and validates a 1,312-byte raw ML-DSA-44 public key.
func UnmarshalMLDSA44PublicKey(data []byte) (lp2pcrypto.PubKey, error) {
	if _, err := crypto.ParseMLDSA44PublicKey(data); err != nil {
		return nil, err
	}
	pk := &MLDSA44PubKey{}
	copy(pk.raw[:], data)
	return pk, nil
}

// Type implements lp2pcrypto.Key.
func (k *MLDSA44PubKey) Type() pb.KeyType {
	return KeyTypeMLDSA44
}

// Raw implements lp2pcrypto.Key.
func (k *MLDSA44PubKey) Raw() ([]byte, error) {
	if k == nil {
		return nil, p2p.ErrInvalidPQPrivateKey
	}
	out := make([]byte, crypto.MLDSA44PubKeySize)
	copy(out, k.raw[:])
	return out, nil
}

// Equals implements lp2pcrypto.Key.
func (k *MLDSA44PubKey) Equals(other lp2pcrypto.Key) bool {
	if k == nil || other == nil || other.Type() != KeyTypeMLDSA44 {
		return false
	}
	if opk, ok := other.(*MLDSA44PubKey); ok {
		return subtle.ConstantTimeCompare(k.raw[:], opk.raw[:]) == 1
	}
	raw, err := other.Raw()
	if err != nil {
		return false
	}
	return subtle.ConstantTimeCompare(k.raw[:], raw) == 1
}

// Verify implements lp2pcrypto.PubKey for libp2p peer records and envelopes.
func (k *MLDSA44PubKey) Verify(data, sig []byte) (bool, error) {
	if k == nil {
		return false, p2p.ErrInvalidPQPrivateKey
	}
	return crypto.VerifyMLDSA44(k.raw[:], data, sig, libp2pRecordDomain), nil
}

// MLDSA44PrivKey implements go-libp2p's crypto.PrivKey over a *p2p.PQPrivateKey.
type MLDSA44PrivKey struct {
	key *p2p.PQPrivateKey
	pub *MLDSA44PubKey
}

// PQPrivKeyToLibp2p wraps a *p2p.PQPrivateKey as a go-libp2p crypto.PrivKey.
func PQPrivKeyToLibp2p(k *p2p.PQPrivateKey) (lp2pcrypto.PrivKey, error) {
	if k == nil {
		return nil, p2p.ErrInvalidPQPrivateKey
	}
	seed := k.Seed()
	defer clear(seed[:])
	cloned, err := p2p.PQPrivateKeyFromSeed(seed[:])
	if err != nil {
		return nil, err
	}
	pub := &MLDSA44PubKey{}
	copy(pub.raw[:], cloned.PublicKeyBytes())
	return &MLDSA44PrivKey{
		key: cloned,
		pub: pub,
	}, nil
}

// UnmarshalMLDSA44PrivateKey parses a 32-byte ML-DSA-44 seed into a go-libp2p PrivKey.
func UnmarshalMLDSA44PrivateKey(data []byte) (lp2pcrypto.PrivKey, error) {
	k, err := p2p.PQPrivateKeyFromSeed(data)
	if err != nil {
		return nil, err
	}
	pub := &MLDSA44PubKey{}
	copy(pub.raw[:], k.PublicKeyBytes())
	return &MLDSA44PrivKey{
		key: k,
		pub: pub,
	}, nil
}

// Type implements lp2pcrypto.Key.
func (k *MLDSA44PrivKey) Type() pb.KeyType {
	return KeyTypeMLDSA44
}

// Raw returns a copy of the 32-byte ML-DSA-44 seed.
func (k *MLDSA44PrivKey) Raw() ([]byte, error) {
	if k == nil || k.key == nil {
		return nil, p2p.ErrInvalidPQPrivateKey
	}
	seed := k.key.Seed()
	out := make([]byte, len(seed))
	copy(out, seed[:])
	clear(seed[:])
	return out, nil
}

// Equals implements lp2pcrypto.Key.
func (k *MLDSA44PrivKey) Equals(other lp2pcrypto.Key) bool {
	if k == nil || k.pub == nil || other == nil || other.Type() != KeyTypeMLDSA44 {
		return false
	}
	if osk, ok := other.(*MLDSA44PrivKey); ok && osk.pub != nil {
		return k.pub.Equals(osk.pub)
	}
	raw, err := other.Raw()
	if err != nil {
		return false
	}
	defer clear(raw)
	selfRaw, err := k.Raw()
	if err != nil {
		return false
	}
	defer clear(selfRaw)
	return subtle.ConstantTimeCompare(selfRaw, raw) == 1
}

// Sign implements lp2pcrypto.PrivKey for libp2p peer records and envelopes.
func (k *MLDSA44PrivKey) Sign(data []byte) ([]byte, error) {
	if k == nil || k.key == nil {
		return nil, p2p.ErrInvalidPQPrivateKey
	}
	return k.key.SignLibp2pEnvelope(data)
}

// GetPublic implements lp2pcrypto.PrivKey.
func (k *MLDSA44PrivKey) GetPublic() lp2pcrypto.PubKey {
	if k == nil {
		return nil
	}
	return k.pub
}

// PeerIDFromMLDSAPubKey derives the canonical 34-byte SHA2-256 multihash peer.ID
// for a 1,312-byte raw ML-DSA-44 public key.
func PeerIDFromMLDSAPubKey(rawPub []byte) (peer.ID, error) {
	pk, err := UnmarshalMLDSA44PublicKey(rawPub)
	if err != nil {
		return "", err
	}
	return peer.IDFromPublicKey(pk)
}

// PeerIDFromPQNodeID maps a 64-byte Post-Quantum NodeID bijectively to its
// canonical 34-byte SHA2-256 libp2p peer.ID (D-6).
func PeerIDFromPQNodeID(id p2p.NodeID) (peer.ID, error) {
	digest, ok := id.PQDigest()
	if !ok {
		return "", fmt.Errorf("tlspq: node ID is not a PQ node ID: %w", p2p.ErrInvalidNodeID)
	}
	encoded, err := mh.Encode(digest[:], mh.SHA2_256)
	if err != nil {
		return "", fmt.Errorf("tlspq: encoding SHA2-256 multihash: %w", err)
	}
	return peer.ID(encoded), nil
}

// PQNodeIDFromPeerID maps a 34-byte SHA2-256 multihash libp2p peer.ID bijectively
// to its 64-byte Post-Quantum NodeID (D-6). Identity-multihash peer.IDs (such as
// classical Secp256k1 or Ed25519 keys) are rejected.
func PQNodeIDFromPeerID(pid peer.ID) (p2p.NodeID, error) {
	var id p2p.NodeID
	if pid == "" {
		return id, p2p.ErrInvalidNodeID
	}
	if _, err := pid.ExtractPublicKey(); !errors.Is(err, peer.ErrNoPublicKey) {
		return id, fmt.Errorf("tlspq: peer ID %s carries an inline identity key, not a PQ SHA2-256 multihash: %w", pid, p2p.ErrInvalidNodeID)
	}
	decoded, err := mh.Decode([]byte(pid))
	if err != nil {
		return id, fmt.Errorf("tlspq: decoding peer ID multihash %s: %w", pid, err)
	}
	if decoded.Code != mh.SHA2_256 || decoded.Length != 32 || len(decoded.Digest) != 32 {
		return id, fmt.Errorf("tlspq: unsupported multihash code=0x%x len=%d: %w", decoded.Code, decoded.Length, p2p.ErrInvalidNodeID)
	}
	var digest [32]byte
	copy(digest[:], decoded.Digest)
	return p2p.PQNodeIDFromDigest(digest)
}
