package crypto

import (
	"crypto/mldsa"
	"crypto/rand"
	"errors"
	"sync"
)

const (
	// MLDSA44SeedSize is the 32-byte FIPS 204 key-generation seed xi.
	MLDSA44SeedSize = 32
	// MLDSA44PubKeySize is the 1,312-byte FIPS 204 ML-DSA-44 raw public key size.
	MLDSA44PubKeySize = mldsa.MLDSA44PublicKeySize
	// MLDSA44SigSize is the 2,420-byte FIPS 204 ML-DSA-44 raw signature size.
	MLDSA44SigSize = mldsa.MLDSA44SignatureSize
)

var (
	ErrInvalidMLDSA44Seed       = errors.New("crypto: invalid ML-DSA-44 32-byte seed")
	ErrInvalidMLDSA44PublicKey  = errors.New("crypto: invalid ML-DSA-44 public key")
	ErrInvalidMLDSA44Signature  = errors.New("crypto: invalid ML-DSA-44 signature")
	ErrInvalidMLDSA44ContextLen = errors.New("crypto: ML-DSA-44 context exceeds 255 bytes")
)

// ensureMLDSAReady runs assertMLDSAReadyCore once and, via sync.OnceFunc, re-panics
// on every subsequent call if the startup KAT failed (preventing fail-open after recover, LOW-2).
var ensureMLDSAReady = sync.OnceFunc(assertMLDSAReadyCore)

// MLDSA44KeyPairFromSeed derives a FIPS 204 ML-DSA-44 private key and its
// 1,312-byte raw public key from a 32-byte seed xi using Go 1.27+ crypto/mldsa.
func MLDSA44KeyPairFromSeed(seed []byte) ([]byte, *mldsa.PrivateKey, error) {
	ensureMLDSAReady()
	if len(seed) != MLDSA44SeedSize {
		return nil, nil, ErrInvalidMLDSA44Seed
	}
	sk, err := mldsa.NewPrivateKey(mldsa.MLDSA44(), seed)
	if err != nil {
		return nil, nil, err
	}
	return sk.PublicKey().Bytes(), sk, nil
}

// ParseMLDSA44PublicKey parses and validates a 1,312-byte raw ML-DSA-44 public key
// into Go 1.27's *mldsa.PublicKey (which caches raw bytes + prehashed tr and
// re-derives matrix A during verification).
func ParseMLDSA44PublicKey(rawPub []byte) (*mldsa.PublicKey, error) {
	ensureMLDSAReady()
	if len(rawPub) != MLDSA44PubKeySize {
		return nil, ErrInvalidMLDSA44PublicKey
	}
	pk, err := mldsa.NewPublicKey(mldsa.MLDSA44(), rawPub)
	if err != nil {
		return nil, ErrInvalidMLDSA44PublicKey
	}
	return pk, nil
}

// SignMLDSA44Hedged signs msg with FIPS 204 hedged randomness from crypto/rand
// under domainCtx (len <= 255), returning the raw 2,420-byte signature.
func SignMLDSA44Hedged(sk *mldsa.PrivateKey, msg []byte, domainCtx string) ([]byte, error) {
	ensureMLDSAReady()
	if sk == nil {
		return nil, ErrInvalidMLDSA44Seed
	}
	if len(domainCtx) > 255 {
		return nil, ErrInvalidMLDSA44ContextLen
	}
	return sk.Sign(rand.Reader, msg, &mldsa.Options{Context: domainCtx})
}

// SignMLDSA44Deterministic signs msg deterministically under sk with FIPS 204
// domain context (len <= 255), returning the raw 2,420-byte signature.
func SignMLDSA44Deterministic(sk *mldsa.PrivateKey, msg []byte, domainCtx string) ([]byte, error) {
	ensureMLDSAReady()
	if sk == nil {
		return nil, ErrInvalidMLDSA44Seed
	}
	if len(domainCtx) > 255 {
		return nil, ErrInvalidMLDSA44ContextLen
	}
	return sk.SignDeterministic(msg, &mldsa.Options{Context: domainCtx})
}

// VerifyMLDSA44 verifies a raw 2,420-byte ML-DSA-44 signature over msg with domainCtx.
func VerifyMLDSA44(rawPub, msg, rawSig []byte, domainCtx string) bool {
	ensureMLDSAReady()
	if len(rawPub) != MLDSA44PubKeySize || len(rawSig) != MLDSA44SigSize || len(domainCtx) > 255 {
		return false
	}
	pk, err := mldsa.NewPublicKey(mldsa.MLDSA44(), rawPub)
	if err != nil {
		return false
	}
	return mldsa.Verify(pk, msg, rawSig, &mldsa.Options{Context: domainCtx}) == nil
}

// VerifyMLDSA44Parsed verifies a raw 2,420-byte ML-DSA-44 signature against an
// already-parsed *mldsa.PublicKey.
func VerifyMLDSA44Parsed(pk *mldsa.PublicKey, msg, rawSig []byte, domainCtx string) bool {
	ensureMLDSAReady()
	if pk == nil || len(rawSig) != MLDSA44SigSize || len(domainCtx) > 255 {
		return false
	}
	return mldsa.Verify(pk, msg, rawSig, &mldsa.Options{Context: domainCtx}) == nil
}
