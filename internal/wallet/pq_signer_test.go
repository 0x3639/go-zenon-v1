package wallet_test

import (
	"bytes"
	"errors"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/wallet"
)

func TestPQKeyPair_BlockSigner_Ed25519LegacyV1AndMLDSA44Bound(t *testing.T) {
	t.Parallel()

	var seed [32]byte
	seed[0] = 0x5a
	edCore, err := crypto.NewEd25519PQKeyPair(seed[:])
	if err != nil {
		t.Fatal(err)
	}
	edSigner, err := wallet.NewPQKeyPair(edCore)
	if err != nil {
		t.Fatal(err)
	}
	var msg [32]byte
	msg[0] = 0xab
	sigV1, err := edSigner.SignV1(msg[:])
	if err != nil {
		t.Fatalf("Ed25519 PQKeyPair.SignV1: %v", err)
	}
	if !crypto.VerifyEd25519(edSigner.PublicKeyV1(), msg[:], sigV1) {
		t.Fatal("Ed25519 PQKeyPair.SignV1 failed VerifyEd25519")
	}

	mlCore, err := crypto.NewMLDSA44PQKeyPair(seed[:])
	if err != nil {
		t.Fatal(err)
	}
	mlSigner, err := wallet.NewPQKeyPair(mlCore)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := mlSigner.SignV1(msg[:]); !errors.Is(err, wallet.ErrLegacySigningUnsupported) {
		t.Fatalf("ML-DSA-44 PQKeyPair.SignV1 = %v, want ErrLegacySigningUnsupported", err)
	}
	boundSig, err := mlSigner.SignBound(crypto.DomainMomentumV3, msg[:])
	if err != nil {
		t.Fatalf("ML-DSA-44 SignBound: %v", err)
	}
	parsed, err := crypto.ParsePQPublicKey(mlSigner.PublicKeyWire())
	if err != nil {
		t.Fatal(err)
	}
	if !parsed.VerifyBound(crypto.DomainMomentumV3, msg[:], boundSig) || bytes.Equal(mlSigner.PublicKeyV1(), []byte{1}) {
		t.Fatal("ML-DSA-44 SignBound failed VerifyBound")
	}
}
