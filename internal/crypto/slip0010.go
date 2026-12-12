package crypto

import (
	"crypto/ed25519"
	"crypto/hmac"
	"crypto/sha512"
	"encoding/binary"
	"errors"
	"strconv"
	"strings"
)

const (
	// SLIP0010HardenedOffset is the minimum index for hardened derivation (2^31).
	SLIP0010HardenedOffset uint32 = 0x80000000
	// ZenonBIP44Purpose is BIP-44 purpose 44.
	ZenonBIP44Purpose uint32 = 44
	// ZenonCoinType is Zenon's registered SLIP-0044 coin type (73404).
	ZenonCoinType uint32 = 73404
	// ZenonPQGeneration is the hardened PQ generation subtree index (1') in m/44'/73404'/1'/<algId>'/<accountIndex>'.
	ZenonPQGeneration uint32 = 1
)

var (
	ErrSLIP0010NonHardened    = errors.New("crypto: SLIP-0010 ed25519 requires hardened derivation index")
	ErrSLIP0010InvalidPath    = errors.New("crypto: invalid SLIP-0010 derivation path")
	ErrSLIP0010IndexRange     = errors.New("crypto: SLIP-0010 child index exceeds 2^31 - 1")
	ErrSLIP0010UnsupportedAlg = errors.New("crypto: unsupported post-quantum SLIP-0010 algorithm ID")
)

var (
	slip0010Ed25519SeedKey = []byte("ed25519 seed")
	slip0010PQSeedKey      = []byte("zenon-pq-slip0010:v1")
)

// SLIP0010Key holds an Ed25519 SLIP-0010 extended private key and chain code.
type SLIP0010Key struct {
	Key       [32]byte
	ChainCode [32]byte
}

// SLIP0010MasterKey derives the master SLIP-0010 Ed25519 node from a BIP-39 seed.
func SLIP0010MasterKey(seed []byte) SLIP0010Key {
	mac := hmac.New(sha512.New, slip0010Ed25519SeedKey)
	_, _ = mac.Write(seed)
	var sum [64]byte
	mac.Sum(sum[:0])

	var out SLIP0010Key
	copy(out.Key[:], sum[0:32])
	copy(out.ChainCode[:], sum[32:64])
	clear(sum[:])
	return out
}

// DeriveChild derives a hardened child node for an already-offset index >= 0x80000000.
func (k SLIP0010Key) DeriveChild(index uint32) (SLIP0010Key, error) {
	if index < SLIP0010HardenedOffset {
		return SLIP0010Key{}, ErrSLIP0010NonHardened
	}
	var data [37]byte
	data[0] = 0x00
	copy(data[1:33], k.Key[:])
	binary.BigEndian.PutUint32(data[33:37], index)

	mac := hmac.New(sha512.New, k.ChainCode[:])
	_, _ = mac.Write(data[:])
	var sum [64]byte
	mac.Sum(sum[:0])
	clear(data[:])

	var out SLIP0010Key
	copy(out.Key[:], sum[0:32])
	copy(out.ChainCode[:], sum[32:64])
	clear(sum[:])
	return out, nil
}

// DeriveHardened derives hardened child index i' (computing i + 0x80000000).
func (k SLIP0010Key) DeriveHardened(i uint32) (SLIP0010Key, error) {
	if i >= SLIP0010HardenedOffset {
		return SLIP0010Key{}, ErrSLIP0010IndexRange
	}
	return k.DeriveChild(i + SLIP0010HardenedOffset)
}

// DeriveSLIP0010Path derives an Ed25519 SLIP-0010 key along a hardened path like "m/44'/73404'/0'".
func DeriveSLIP0010Path(seed []byte, path string) (SLIP0010Key, error) {
	if path == "" {
		return SLIP0010Key{}, ErrSLIP0010InvalidPath
	}
	parts := strings.Split(path, "/")
	if parts[0] != "m" {
		return SLIP0010Key{}, ErrSLIP0010InvalidPath
	}

	cur := SLIP0010MasterKey(seed)
	for _, seg := range parts[1:] {
		if len(seg) == 0 {
			cur.Zeroize()
			return SLIP0010Key{}, ErrSLIP0010InvalidPath
		}
		last := seg[len(seg)-1]
		if last != '\'' && last != 'h' && last != 'H' {
			cur.Zeroize()
			return SLIP0010Key{}, ErrSLIP0010NonHardened
		}
		if len(seg) < 2 {
			cur.Zeroize()
			return SLIP0010Key{}, ErrSLIP0010InvalidPath
		}
		val, err := strconv.ParseUint(seg[:len(seg)-1], 10, 32)
		if err != nil || val >= uint64(SLIP0010HardenedOffset) {
			cur.Zeroize()
			return SLIP0010Key{}, ErrSLIP0010InvalidPath
		}
		next, err := cur.DeriveHardened(uint32(val))
		cur.Zeroize()
		if err != nil {
			return SLIP0010Key{}, err
		}
		cur = next
	}
	return cur, nil
}

// DeriveZenonKey derives the standard Zenon account key at m/44'/73404'/<accountIndex>'.
func DeriveZenonKey(seed []byte, accountIndex uint32) (SLIP0010Key, error) {
	if accountIndex >= SLIP0010HardenedOffset {
		return SLIP0010Key{}, ErrSLIP0010IndexRange
	}
	k := SLIP0010MasterKey(seed)
	k1, err := k.DeriveHardened(ZenonBIP44Purpose)
	k.Zeroize()
	if err != nil {
		return SLIP0010Key{}, err
	}
	k2, err := k1.DeriveHardened(ZenonCoinType)
	k1.Zeroize()
	if err != nil {
		return SLIP0010Key{}, err
	}
	k3, err := k2.DeriveHardened(accountIndex)
	k2.Zeroize()
	if err != nil {
		return SLIP0010Key{}, err
	}
	return k3, nil
}

// Ed25519KeyPair constructs the Ed25519 public and 64-byte private key from this SLIP-0010 seed.
func (k SLIP0010Key) Ed25519KeyPair() (ed25519.PublicKey, ed25519.PrivateKey) {
	priv := ed25519.NewKeyFromSeed(k.Key[:])
	pub := make(ed25519.PublicKey, ed25519.PublicKeySize)
	copy(pub, priv[32:])
	return pub, priv
}

// Zeroize overwrites sensitive key and chain-code bytes with zeros.
func (k *SLIP0010Key) Zeroize() {
	clear(k.Key[:])
	clear(k.ChainCode[:])
}

// SLIP0010PQMasterKey derives the post-quantum master SLIP-0010 node from a
// BIP-39 seed using HMAC-SHA512(Key = "zenon-pq-slip0010:v1", Data = seed)
// for computational PRF isolation from classical Ed25519 keys (ZNN-IMP-PQ-V1 §4.1).
func SLIP0010PQMasterKey(seed []byte) SLIP0010Key {
	mac := hmac.New(sha512.New, slip0010PQSeedKey)
	_, _ = mac.Write(seed)
	var sum [64]byte
	mac.Sum(sum[:0])

	var out SLIP0010Key
	copy(out.Key[:], sum[0:32])
	copy(out.ChainCode[:], sum[32:64])
	clear(sum[:])
	return out
}

// DeriveSLIP0010PQPath derives a post-quantum SLIP-0010 key along an arbitrary
// hardened path starting from SLIP0010PQMasterKey(seed).
func DeriveSLIP0010PQPath(seed []byte, path string) (SLIP0010Key, error) {
	if path == "" {
		return SLIP0010Key{}, ErrSLIP0010InvalidPath
	}
	parts := strings.Split(path, "/")
	if parts[0] != "m" {
		return SLIP0010Key{}, ErrSLIP0010InvalidPath
	}

	cur := SLIP0010PQMasterKey(seed)
	for _, seg := range parts[1:] {
		if len(seg) == 0 {
			cur.Zeroize()
			return SLIP0010Key{}, ErrSLIP0010InvalidPath
		}
		last := seg[len(seg)-1]
		if last != '\'' && last != 'h' && last != 'H' {
			cur.Zeroize()
			return SLIP0010Key{}, ErrSLIP0010NonHardened
		}
		if len(seg) < 2 {
			cur.Zeroize()
			return SLIP0010Key{}, ErrSLIP0010InvalidPath
		}
		val, err := strconv.ParseUint(seg[:len(seg)-1], 10, 32)
		if err != nil || val >= uint64(SLIP0010HardenedOffset) {
			cur.Zeroize()
			return SLIP0010Key{}, ErrSLIP0010InvalidPath
		}
		next, err := cur.DeriveHardened(uint32(val))
		cur.Zeroize()
		if err != nil {
			return SLIP0010Key{}, err
		}
		cur = next
	}
	return cur, nil
}

// DeriveZenonPQKey derives the canonical post-quantum account leaf at
// m / 44' / 73404' / 1' / <algID>' / <accountIndex>' for algID in {0x01, 0x02, 0x03}.
func DeriveZenonPQKey(seed []byte, algID uint8, accountIndex uint32) (SLIP0010Key, error) {
	if algID != 0x01 && algID != 0x02 && algID != 0x03 {
		return SLIP0010Key{}, ErrSLIP0010UnsupportedAlg
	}
	if accountIndex >= SLIP0010HardenedOffset {
		return SLIP0010Key{}, ErrSLIP0010IndexRange
	}
	k0 := SLIP0010PQMasterKey(seed)
	k1, err := k0.DeriveHardened(ZenonBIP44Purpose)
	k0.Zeroize()
	if err != nil {
		return SLIP0010Key{}, err
	}
	k2, err := k1.DeriveHardened(ZenonCoinType)
	k1.Zeroize()
	if err != nil {
		return SLIP0010Key{}, err
	}
	k3, err := k2.DeriveHardened(ZenonPQGeneration)
	k2.Zeroize()
	if err != nil {
		return SLIP0010Key{}, err
	}
	k4, err := k3.DeriveHardened(uint32(algID))
	k3.Zeroize()
	if err != nil {
		return SLIP0010Key{}, err
	}
	k5, err := k4.DeriveHardened(accountIndex)
	k4.Zeroize()
	if err != nil {
		return SLIP0010Key{}, err
	}
	return k5, nil
}
