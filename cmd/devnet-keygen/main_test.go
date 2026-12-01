package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/node"
	"github.com/0x3639/go-zenon-v1/internal/wallet"
)

func TestDeriveDevnetAccountsDeterministic(t *testing.T) {
	ks1, acc1, err := DeriveDevnetAccounts()
	if err != nil {
		t.Fatalf("DeriveDevnetAccounts (1): %v", err)
	}
	defer ks1.Zeroize()

	ks2, acc2, err := DeriveDevnetAccounts()
	if err != nil {
		t.Fatalf("DeriveDevnetAccounts (2): %v", err)
	}
	defer ks2.Zeroize()

	if len(acc1) != 10 {
		t.Fatalf("got %d accounts, want 10", len(acc1))
	}
	seen := make(map[string]bool, 10)
	for i := range acc1 {
		defer acc1[i].Zeroize()
		defer acc2[i].Zeroize()
		if acc1[i].Address != acc2[i].Address {
			t.Fatalf("account[%d] non-deterministic: %s != %s", i, acc1[i].Address, acc2[i].Address)
		}
		addrStr := acc1[i].Address.String()
		if seen[addrStr] {
			t.Fatalf("duplicate address at index %d: %s", i, addrStr)
		}
		seen[addrStr] = true
	}
}

func TestGenerateForceAndVerifyGenesis(t *testing.T) {
	outDir := t.TempDir()

	// 1. Fresh generation succeeds.
	var stdout, stderr bytes.Buffer
	if rc := run([]string{"-out", outDir}, &stdout, &stderr); rc != 0 {
		t.Fatalf("generate failed rc=%d stderr=%s", rc, stderr.String())
	}
	if !strings.Contains(stdout.String(), "devnet artifacts generated") {
		t.Fatalf("unexpected stdout: %s", stdout.String())
	}

	// 2. Without -force, re-running refuses to overwrite cleanly.
	stdout.Reset()
	stderr.Reset()
	if rc := run([]string{"-out", outDir}, &stdout, &stderr); rc == 0 {
		t.Fatalf("expected non-zero rc without -force on existing output")
	}

	// 3. With -force, re-running overwrites cleanly.
	stdout.Reset()
	stderr.Reset()
	if rc := run([]string{"-out", outDir, "-force"}, &stdout, &stderr); rc != 0 {
		t.Fatalf("-force failed rc=%d stderr=%s", rc, stderr.String())
	}

	// 4. Verify encrypted keyfile decrypts with password "devnet" and derives all 10 accounts identically.
	keyfilePath := filepath.Join(outDir, "wallet", DevnetKeyfileName)
	kf, err := wallet.ReadKeyFile(keyfilePath)
	if err != nil {
		t.Fatalf("ReadKeyFile: %v", err)
	}
	ks, err := kf.Decrypt(DevnetPassword)
	if err != nil {
		t.Fatalf("Decrypt keyfile with %q: %v", DevnetPassword, err)
	}
	defer ks.Zeroize()

	ksRef, accRef, err := DeriveDevnetAccounts()
	if err != nil {
		t.Fatalf("DeriveDevnetAccounts: %v", err)
	}
	defer ksRef.Zeroize()
	for i := uint32(0); i < DevnetAccountCount; i++ {
		defer accRef[i].Zeroize()
		kp, err := ks.DeriveForIndexPath(i)
		if err != nil {
			t.Fatalf("DeriveForIndexPath(%d): %v", i, err)
		}
		if kp.Address != accRef[i].Address {
			kp.Zeroize()
			t.Fatalf("decrypted account[%d] mismatch: %s != %s", i, kp.Address, accRef[i].Address)
		}
		kp.Zeroize()
	}

	// 5. -verify-genesis succeeds on generated genesis.json and fails on corrupt JSON.
	genesisPath := filepath.Join(outDir, "genesis.json")
	stdout.Reset()
	stderr.Reset()
	if rc := run([]string{"-verify-genesis", genesisPath}, &stdout, &stderr); rc != 0 {
		t.Fatalf("-verify-genesis failed rc=%d stderr=%s", rc, stderr.String())
	}
	if !strings.Contains(stdout.String(), "genesis verified:") {
		t.Fatalf("unexpected verify output: %s", stdout.String())
	}

	badPath := filepath.Join(outDir, "bad-genesis.json")
	_ = os.WriteFile(badPath, []byte(`{"ChainIdentifier": 0}`), 0o600)
	stdout.Reset()
	stderr.Reset()
	if rc := run([]string{"-verify-genesis", badPath}, &stdout, &stderr); rc == 0 {
		t.Fatalf("-verify-genesis must fail on invalid genesis")
	}

	// 6. All 6 generated node configs parse and validate via node.LoadConfig.
	for _, spec := range DevnetTopology {
		cfgPath := filepath.Join(outDir, "nodes", spec.Name, node.DefaultConfigFilename)
		cfg, err := node.LoadConfig(cfgPath, "")
		if err != nil {
			t.Fatalf("LoadConfig(%s): %v", spec.Name, err)
		}
		if spec.ProducerIndex >= 0 && cfg.Producer == nil {
			t.Fatalf("expected Producer configured for %s", spec.Name)
		}
		if spec.ProducerIndex < 0 && cfg.Producer != nil {
			t.Fatalf("unexpected Producer configured for %s", spec.Name)
		}
	}
}
