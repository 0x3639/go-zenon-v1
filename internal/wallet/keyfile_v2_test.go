package wallet_test

import (
	"bytes"
	"encoding/json"
	"errors"
	"path/filepath"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/wallet"
)

func TestKeyFileV2BIP39AndStandalonePQSeedRoundTripAndTamperRejection(t *testing.T) {
	t.Parallel()

	// 1. Standalone 256-bit PQ seed KeyStore (no classical BIP-39 mnemonic).
	for _, alg := range []uint8{crypto.AlgMLDSA44, crypto.AlgFNDSA512, crypto.AlgSLHDSA128s} {
		ks, err := wallet.NewRandomPQSeedKeyStore(alg)
		if err != nil {
			t.Fatalf("NewRandomPQSeedKeyStore(0x%02x): %v", alg, err)
		}
		if ks.Mnemonic() != "" {
			t.Fatalf("standalone PQ seed keystore unexpectedly produced mnemonic")
		}
		if _, err := ks.DeriveForIndexPath(0); !errors.Is(err, wallet.ErrBIP39Required) {
			t.Fatalf("DeriveForIndexPath on standalone PQ seed err = %v, want ErrBIP39Required", err)
		}
		if !types.IsPQUserAddress(ks.BaseAddress) {
			t.Fatalf("BaseAddress %s is not a 0x02 PQ user address", ks.BaseAddress)
		}

		kf, err := ks.Encrypt("pq-passphrase")
		if err != nil {
			t.Fatalf("Encrypt standalone PQ seed: %v", err)
		}
		if kf.Version != wallet.KeyFileVersionV2 || kf.SeedMode != wallet.SeedModePQ256 || kf.DefaultAlgID == nil || *kf.DefaultAlgID != alg {
			t.Fatalf("unexpected KeyFile v2 metadata: ver=%d mode=%q alg=%v", kf.Version, kf.SeedMode, kf.DefaultAlgID)
		}

		p := filepath.Join(t.TempDir(), "pq.key")
		if err := kf.Write(p); err != nil {
			t.Fatalf("kf.Write: %v", err)
		}
		mgr := wallet.NewManager(filepath.Dir(p))
		defer mgr.Stop()

		opened, err := mgr.Open(p, "pq-passphrase")
		if err != nil {
			t.Fatalf("mgr.Open v2: %v", err)
		}
		if opened.BaseAddress != ks.BaseAddress || opened.DefaultAlgID != alg || opened.SeedMode != wallet.SeedModePQ256 {
			t.Fatalf("opened v2 mismatch: addr=%s alg=%d mode=%s", opened.BaseAddress, opened.DefaultAlgID, opened.SeedMode)
		}

		kp3, err := opened.DerivePQForIndex(alg, 3)
		if err != nil {
			t.Fatalf("DerivePQForIndex(3): %v", err)
		}
		found, foundAlg, foundIdx, err := opened.FindPQAddress(kp3.Address, 8)
		if err != nil || foundAlg != alg || foundIdx != 3 || !bytes.Equal(found.PublicKeyWire(), kp3.PublicKeyWire()) {
			t.Fatalf("FindPQAddress = (alg=%d idx=%d err=%v), want (alg=%d idx=3)", foundAlg, foundIdx, err, alg)
		}
		found.Zeroize()

		var h types.Hash
		h[0] = 0xab
		pubW, sigW, err := wallet.SignAccountBlockHashV2(kp3, h)
		if err != nil || !crypto.VerifyPQBound(crypto.DomainAccountBlockV2, pubW, h[:], sigW) {
			t.Fatalf("SignAccountBlockHashV2 failed for alg 0x%02x: %v", alg, err)
		}
		mPub, mSig, err := wallet.SignMomentumHashV3(kp3, h)
		if err != nil || !crypto.VerifyPQBound(crypto.DomainMomentumV3, mPub, h[:], mSig) {
			t.Fatalf("SignMomentumHashV3 failed for alg 0x%02x: %v", alg, err)
		}
		kp3.Zeroize()

		// Metadata tampering on KeyFile v2 MUST fail closed via AES-256-GCM AAD!
		tampered := *kf
		otherAlg := uint8(crypto.AlgMLDSA44)
		if alg == crypto.AlgMLDSA44 {
			otherAlg = crypto.AlgFNDSA512
		}
		tampered.DefaultAlgID = &otherAlg
		if _, err := tampered.Decrypt("pq-passphrase"); !errors.Is(err, wallet.ErrDecryptFailed) {
			t.Fatalf("tampered DefaultAlgID err = %v, want ErrDecryptFailed", err)
		}

		tamperedAddr := *kf
		tamperedAddr.BaseAddress[5] ^= 0xff
		if _, err := tamperedAddr.Decrypt("pq-passphrase"); !errors.Is(err, wallet.ErrDecryptFailed) {
			t.Fatalf("tampered BaseAddress err = %v, want ErrDecryptFailed", err)
		}
		ks.Zeroize()
	}

	// 2. BIP-39 KeyStore encrypted as Version 1 (zero extra JSON fields) vs Version 2 (Hybrid 0x81 & pure PQ).
	bipKS, err := wallet.NewRandomKeyStore()
	if err != nil {
		t.Fatalf("NewRandomKeyStore: %v", err)
	}
	defer bipKS.Zeroize()

	kfV1, err := bipKS.Encrypt("v1-pass")
	if err != nil {
		t.Fatalf("Encrypt v1: %v", err)
	}
	rawV1, err := json.Marshal(kfV1)
	if err != nil {
		t.Fatalf("json.Marshal v1: %v", err)
	}
	if bytes.Contains(rawV1, []byte("defaultAlgId")) || bytes.Contains(rawV1, []byte("seedMode")) {
		t.Fatalf("Version 1 KeyFile JSON leaked v2 fields: %s", rawV1)
	}

	kfHybrid, err := bipKS.EncryptV2("v2-hybrid", crypto.AlgHybridEdMLDSA44)
	if err != nil {
		t.Fatalf("EncryptV2 hybrid: %v", err)
	}
	decHybrid, err := kfHybrid.Decrypt("v2-hybrid")
	if err != nil {
		t.Fatalf("Decrypt v2 hybrid: %v", err)
	}
	defer decHybrid.Zeroize()
	hkp0, err := bipKS.DeriveHybridForIndex(0)
	if err != nil {
		t.Fatalf("DeriveHybridForIndex(0): %v", err)
	}
	defer hkp0.Zeroize()
	if decHybrid.BaseAddress != hkp0.Address || !types.IsPQUserAddress(decHybrid.BaseAddress) {
		t.Fatalf("hybrid v2 BaseAddress = %s, want %s", decHybrid.BaseAddress, hkp0.Address)
	}

	// Re-encrypting a PQ-default BIP-39 v2 KeyStore via Encrypt() MUST preserve v2 metadata (LOW-2).
	reEncHybrid, err := decHybrid.Encrypt("v2-hybrid-new")
	if err != nil {
		t.Fatalf("decHybrid.Encrypt: %v", err)
	}
	if reEncHybrid.Version != wallet.KeyFileVersionV2 || reEncHybrid.DefaultAlgID == nil || *reEncHybrid.DefaultAlgID != crypto.AlgHybridEdMLDSA44 {
		t.Fatalf("re-encrypted PQ-default BIP-39 KeyStore lost v2 metadata: ver=%d alg=%v", reEncHybrid.Version, reEncHybrid.DefaultAlgID)
	}
	reDec, err := reEncHybrid.Decrypt("v2-hybrid-new")
	if err != nil || reDec.BaseAddress != decHybrid.BaseAddress {
		t.Fatalf("reDec.Decrypt = (%v, %v), want %s", reDec, err, decHybrid.BaseAddress)
	}
	reDec.Zeroize()

	// SeedMode AAD tamper ("bip39" -> "pq-256") on a 32-byte-entropy ML-DSA-44 BIP-39 v2 KeyFile MUST fail GCM AAD!
	ent32 := bytes.Repeat([]byte{0x42}, 32)
	bip32KS, err := wallet.NewKeyStoreFromEntropy(ent32)
	if err != nil {
		t.Fatalf("NewKeyStoreFromEntropy(32B): %v", err)
	}
	defer bip32KS.Zeroize()
	kfBipMLDSA, err := bip32KS.EncryptV2("bip32-pass", crypto.AlgMLDSA44)
	if err != nil {
		t.Fatalf("bip32KS.EncryptV2: %v", err)
	}
	tamperedMode := *kfBipMLDSA
	tamperedMode.SeedMode = wallet.SeedModePQ256
	if _, err := tamperedMode.Decrypt("bip32-pass"); !errors.Is(err, wallet.ErrDecryptFailed) {
		t.Fatalf("tampered SeedMode err = %v, want ErrDecryptFailed", err)
	}
}
