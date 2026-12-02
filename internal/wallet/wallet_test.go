package wallet

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"sync"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/types"
)

// Official Zenon devnet-keygen 24-word mnemonic from spec/08 §4.2.
const devnetMnemonic = "abstract affair idle position alien fluid board ordinary exist afraid chapter wood wood guide sun walnut crew perfect place firm poverty model side million"

func TestKeyStoreDevnetMnemonicDerivationAndZeroize(t *testing.T) {
	t.Parallel()

	ks, err := NewKeyStoreFromMnemonic(devnetMnemonic)
	if err != nil {
		t.Fatalf("NewKeyStoreFromMnemonic(devnet): %v", err)
	}
	if len(ks.Entropy) != DefaultEntropyBytes || len(ks.Seed) != 64 {
		t.Fatalf("unexpected entropy/seed lengths: %d / %d", len(ks.Entropy), len(ks.Seed))
	}
	if ks.Mnemonic != devnetMnemonic {
		t.Fatalf("mnemonic mismatch")
	}

	// Derive accounts 0..9 (matching devnet-keygen spec/08 §4.2), all distinct user addresses.
	seen := make(map[types.Address]uint32, 10)
	var kp9 *KeyPair
	for i := uint32(0); i < 10; i++ {
		kp, err := ks.DeriveForIndexPath(i)
		if err != nil {
			t.Fatalf("DeriveForIndexPath(%d): %v", i, err)
		}
		if !kp.Address.IsUserAddress() || kp.Address.IsEmbeddedAddress() || kp.Address.IsZero() {
			t.Fatalf("index %d produced invalid user address %s", i, kp.Address)
		}
		if prev, dup := seen[kp.Address]; dup {
			t.Fatalf("duplicate address at index %d and %d", prev, i)
		}
		seen[kp.Address] = i
		if i == 0 && kp.Address != ks.BaseAddress {
			t.Fatalf("BaseAddress %s != index 0 address %s", ks.BaseAddress, kp.Address)
		}

		// Sign & verify round-trip
		msg := []byte("zenon devnet momentum")
		sig, err := kp.Sign(msg)
		if err != nil {
			t.Fatalf("Sign[%d]: %v", i, err)
		}
		if !kp.Verify(msg, sig[:]) {
			t.Fatalf("Verify[%d] rejected valid signature", i)
		}
		if i == 9 {
			kp9 = kp
		} else {
			kp.Zeroize()
		}
	}

	// FindAddress locates index 9 and rejects an address absent from 0..127.
	found, idx, err := ks.FindAddress(kp9.Address, MaxSearchIndex)
	if err != nil || idx != 9 || found.Address != kp9.Address {
		t.Fatalf("FindAddress(9) = (%v, %d, %v)", found, idx, err)
	}
	found.Zeroize()
	kp9.Zeroize()

	if _, _, err := ks.FindAddress(types.PillarContract, 16); !errors.Is(err, ErrAddressNotFound) {
		t.Fatalf("FindAddress(missing) err = %v, want %v", err, ErrAddressNotFound)
	}

	// Verify 128-bit (12-word) entropy keystore works and invalid lengths fail.
	ent16 := bytes.Repeat([]byte{0x42}, 16)
	ks12, err := NewKeyStoreFromEntropy(ent16)
	if err != nil {
		t.Fatalf("128-bit KeyStore failed: %v", err)
	}
	ks12.Zeroize()
	if _, err := NewKeyStoreFromEntropy(make([]byte, 20)); !errors.Is(err, ErrInvalidEntropyLength) {
		t.Fatalf("20-byte entropy err = %v, want %v", err, ErrInvalidEntropyLength)
	}

	// Verify Zeroize scrubs backing arrays in place (Entropy, Seed, mnemonicBuf, and derived KeyPair.Private)!
	kpDerived, err := ks.GetKeyPair(0)
	if err != nil {
		t.Fatalf("GetKeyPair(0): %v", err)
	}
	kpDerived2, err := ks.DeriveForIndex(0)
	if err != nil || kpDerived2.Address != kpDerived.Address {
		t.Fatalf("DeriveForIndex(0) = (%v, %v)", kpDerived2, err)
	}
	kpDerived2.Zeroize()

	privBacking := kpDerived.Private
	kpDerived.Zeroize()
	for i, b := range privBacking {
		if b != 0 {
			t.Fatalf("KeyPair.Private backing byte %d not zeroized: %#x", i, b)
		}
	}
	if kpDerived.Private != nil {
		t.Fatal("KeyPair.Zeroize did not nil Private slice")
	}

	entBacking := ks.Entropy
	seedBacking := ks.Seed
	mnemBacking := ks.mnemonicBuf
	if len(mnemBacking) == 0 || string(mnemBacking) != devnetMnemonic {
		t.Fatalf("mnemonicBuf not populated properly")
	}
	ks.Zeroize()
	for i, b := range entBacking {
		if b != 0 {
			t.Fatalf("Entropy backing byte %d not zeroized: %#x", i, b)
		}
	}
	for i, b := range seedBacking {
		if b != 0 {
			t.Fatalf("Seed backing byte %d not zeroized: %#x", i, b)
		}
	}
	for i, b := range mnemBacking {
		if b != 0 {
			t.Fatalf("mnemonicBuf backing byte %d not zeroized: %#x", i, b)
		}
	}
	if ks.BaseAddress != types.ZeroAddress || ks.Mnemonic != "" || ks.mnemonicBuf != nil {
		t.Fatal("Zeroize did not clear BaseAddress/Mnemonic/mnemonicBuf")
	}
	if _, err := ks.DeriveForIndexPath(0); !errors.Is(err, ErrKeyStoreLocked) {
		t.Fatalf("DeriveForIndexPath after Zeroize err = %v, want %v", err, ErrKeyStoreLocked)
	}
	if _, err := ks.DeriveForIndex(0); !errors.Is(err, ErrKeyStoreLocked) {
		t.Fatalf("DeriveForIndex after Zeroize err = %v, want %v", err, ErrKeyStoreLocked)
	}
	if _, err := ks.GetKeyPair(0); !errors.Is(err, ErrKeyStoreLocked) {
		t.Fatalf("GetKeyPair after Zeroize err = %v, want %v", err, ErrKeyStoreLocked)
	}
	var emptyKS KeyStore
	if _, err := emptyKS.GetKeyPair(0); !errors.Is(err, ErrKeyStoreLocked) {
		t.Fatalf("empty KeyStore GetKeyPair err = %v, want %v", err, ErrKeyStoreLocked)
	}
}

func TestKeyFileEncryptDecryptSchemaAtomicWriteAndFastReject(t *testing.T) {
	t.Parallel()

	ks, err := NewKeyStoreFromMnemonic(devnetMnemonic)
	if err != nil {
		t.Fatal(err)
	}
	defer ks.Zeroize()

	const password = "devnet"
	const ts int64 = 1700000000

	kf, err := ks.EncryptAt(password, ts)
	if err != nil {
		t.Fatalf("EncryptAt: %v", err)
	}

	dir := t.TempDir()
	path := filepath.Join(dir, "devnet-wallet.json")
	if err := kf.Write(path); err != nil {
		t.Fatalf("KeyFile.Write: %v", err)
	}

	// Verify 0600 permissions and no leftover .keyfile-*.tmp files.
	info, err := os.Stat(path)
	if err != nil {
		t.Fatalf("Stat: %v", err)
	}
	if perm := info.Mode().Perm(); perm != 0600 {
		t.Fatalf("keyfile permissions = %o, want 0600", perm)
	}
	entries, err := os.ReadDir(dir)
	if err != nil || len(entries) != 1 || entries[0].Name() != "devnet-wallet.json" {
		t.Fatalf("unexpected files in dir after atomic write: %v (err=%v)", entries, err)
	}

	// Verify exact JSON schema keys on disk.
	rawJSON, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	var schemaCheck map[string]any
	if err := json.Unmarshal(rawJSON, &schemaCheck); err != nil {
		t.Fatalf("invalid keyfile JSON: %v", err)
	}
	for _, key := range []string{"Path", "baseAddress", "crypto", "timestamp", "version"} {
		if _, ok := schemaCheck[key]; !ok {
			t.Fatalf("missing required keyfile JSON key %q", key)
		}
	}
	cryptoMap, ok := schemaCheck["crypto"].(map[string]any)
	if !ok {
		t.Fatal("crypto field is not a JSON object")
	}
	if cryptoMap["cipherName"] != "aes-256-gcm" || cryptoMap["kdf"] != "argon2.IDKey" {
		t.Fatalf("unexpected cipherName/kdf: %v", cryptoMap)
	}

	// ReadKeyFile + Decrypt round-trip
	loaded, err := ReadKeyFile(path)
	if err != nil {
		t.Fatalf("ReadKeyFile: %v", err)
	}
	decrypted, err := loaded.Decrypt(password)
	if err != nil {
		t.Fatalf("Decrypt: %v", err)
	}
	defer decrypted.Zeroize()
	if !bytes.Equal(decrypted.Entropy, ks.Entropy) ||
		!bytes.Equal(decrypted.Seed, ks.Seed) ||
		decrypted.Mnemonic != ks.Mnemonic ||
		decrypted.BaseAddress != ks.BaseAddress {
		t.Fatal("decrypted KeyStore does not match original")
	}

	// Wrong password fails
	if _, err := loaded.Decrypt("wrong-password"); !errors.Is(err, ErrDecryptFailed) {
		t.Fatalf("wrong password err = %v, want %v", err, ErrDecryptFailed)
	}

	// Address mismatch fails (and never returns a non-nil KeyStore)
	badAddrKF := *loaded
	badAddrKF.BaseAddress = types.ZeroAddress
	if gotKS, err := badAddrKF.Decrypt(password); !errors.Is(err, ErrKeyFileAddressMismatch) || gotKS != nil {
		t.Fatalf("address mismatch = (%v, %v), want (nil, %v)", gotKS, err, ErrKeyFileAddressMismatch)
	}

	// Bad-nonce MUST fail BEFORE running Argon2id (fast rejection < 20ms)!
	badNonceKF := *loaded
	badNonceKF.Crypto.Nonce = HexBytes{1, 2, 3, 4}
	start := time.Now()
	if _, err := badNonceKF.Decrypt(password); !errors.Is(err, ErrInvalidNonceLength) {
		t.Fatalf("bad nonce err = %v, want %v", err, ErrInvalidNonceLength)
	}
	if elapsed := time.Since(start); elapsed > 20*time.Millisecond {
		t.Fatalf("bad nonce took %v; expected fast pre-Argon2id rejection", elapsed)
	}

	// Other header rejections before Argon2id
	badSaltKF := *loaded
	badSaltKF.Crypto.Argon2Params.Salt = HexBytes{1, 2, 3}
	if _, err := badSaltKF.Decrypt(password); !errors.Is(err, ErrInvalidSaltLength) {
		t.Fatalf("bad salt err = %v, want %v", err, ErrInvalidSaltLength)
	}
	badVerKF := *loaded
	badVerKF.Version = 2
	if _, err := badVerKF.Decrypt(password); !errors.Is(err, ErrUnsupportedKeyFileVersion) {
		t.Fatalf("bad version err = %v, want %v", err, ErrUnsupportedKeyFileVersion)
	}
	badCipherKF := *loaded
	badCipherKF.Crypto.CipherName = "aes-128-ctr"
	if _, err := badCipherKF.Decrypt(password); !errors.Is(err, ErrUnsupportedCipher) {
		t.Fatalf("bad cipher err = %v, want %v", err, ErrUnsupportedCipher)
	}
	badKDF := *loaded
	badKDF.Crypto.KDF = "scrypt"
	if _, err := badKDF.Decrypt(password); !errors.Is(err, ErrUnsupportedKDF) {
		t.Fatalf("bad kdf err = %v, want %v", err, ErrUnsupportedKDF)
	}
}

func TestManagerLifecycleConcurrencyAndStopZeroize(t *testing.T) {
	t.Parallel()

	dir := t.TempDir()
	ks, err := NewRandomKeyStore()
	if err != nil {
		t.Fatal(err)
	}
	kp3, err := ks.DeriveForIndexPath(3)
	if err != nil {
		t.Fatal(err)
	}
	targetAddr := kp3.Address
	kp3.Zeroize()

	kf, err := ks.Encrypt("secret-pass")
	if err != nil {
		t.Fatal(err)
	}
	ks.Zeroize()

	walletPath := filepath.Join(dir, "validator.json")
	if err := kf.Write(walletPath); err != nil {
		t.Fatal(err)
	}
	// Hidden temp file & subdirectory should be ignored by ListKeyFiles.
	if err := os.WriteFile(filepath.Join(dir, ".keyfile-stale.tmp"), []byte("{}"), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.Mkdir(filepath.Join(dir, "subdir"), 0700); err != nil {
		t.Fatal(err)
	}

	mgr := NewManager(dir)
	files, err := mgr.ListKeyFiles()
	if err != nil || len(files) != 1 || files[0] != walletPath {
		t.Fatalf("ListKeyFiles = (%v, %v), want [%s]", files, err, walletPath)
	}

	opened, err := mgr.Open("validator.json", "secret-pass")
	if err != nil {
		t.Fatalf("Manager.Open: %v", err)
	}
	entBacking := opened.Entropy

	if got, ok := mgr.Get("validator.json"); !ok || got != opened {
		t.Fatal("Manager.Get did not find open keystore")
	}
	if gotAbs, ok := mgr.Get(walletPath); !ok || gotAbs != opened {
		t.Fatal("Manager.Get(abs) did not find open keystore")
	}

	// Verify Close zeroizes and removes, and re-opening works before Stop.
	if !mgr.Close(walletPath) {
		t.Fatal("Manager.Close returned false for open keystore")
	}
	if _, ok := mgr.Get("validator.json"); ok {
		t.Fatal("Manager.Get returned closed keystore")
	}
	for i, b := range entBacking {
		if b != 0 {
			t.Fatalf("Manager.Close did not zeroize entropy byte %d", i)
		}
	}
	opened, err = mgr.Open("validator.json", "secret-pass")
	if err != nil {
		t.Fatalf("Manager.Open after Close: %v", err)
	}
	entBacking = opened.Entropy

	// Concurrent reads + Stop under -race
	var wg sync.WaitGroup
	for g := 0; g < 4; g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < 5; i++ {
				if kp, _, idx, err := mgr.FindAddress(targetAddr); err == nil {
					if idx != 3 || kp.Address != targetAddr {
						t.Errorf("FindAddress mismatch: idx=%d", idx)
					}
					kp.Zeroize()
				}
				if kp, err := opened.DeriveForIndexPath(0); err == nil {
					kp.Zeroize()
				}
			}
		}()
	}

	time.Sleep(time.Millisecond)
	mgr.Stop()
	mgr.Stop() // idempotent
	wg.Wait()

	// Backing entropy slice must be zeroized after Stop()!
	for i, b := range entBacking {
		if b != 0 {
			t.Fatalf("Manager.Stop did not zeroize entropy byte %d", i)
		}
	}

	// Opening after Stop returns ErrManagerStopped
	if _, err := mgr.Open("validator.json", "secret-pass"); !errors.Is(err, ErrManagerStopped) {
		t.Fatalf("Open after Stop err = %v, want %v", err, ErrManagerStopped)
	}
}
