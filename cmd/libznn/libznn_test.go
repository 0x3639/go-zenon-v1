package main

import (
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/node"
	"github.com/0x3639/go-zenon-v1/internal/wallet"
)

type syncBuffer struct {
	mu  sync.Mutex
	buf bytes.Buffer
}

func (b *syncBuffer) Write(p []byte) (int, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.buf.Write(p)
}

func (b *syncBuffer) String() string {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.buf.String()
}

func (b *syncBuffer) Reset() {
	b.mu.Lock()
	defer b.mu.Unlock()
	b.buf.Reset()
}

func TestControllerRejectsEmptyBadJSONAndDoubleStart(t *testing.T) {
	var stdout, stderr bytes.Buffer
	ctrl := newController(&stdout, &stderr)

	// Safe idempotent no-op when stopped (prints nothing).
	ctrl.Stop()
	if stdout.Len() != 0 {
		t.Fatalf("Stop on stopped node should be a silent no-op, got %q", stdout.String())
	}

	// Empty and malformed JSON return 1 without panicking.
	if rc := ctrl.RunWithConfigJSON(""); rc != 1 {
		t.Fatalf("empty JSON rc=%d, want 1", rc)
	}
	if rc := ctrl.RunWithConfigJSON("   "); rc != 1 {
		t.Fatalf("whitespace JSON rc=%d, want 1", rc)
	}
	if rc := ctrl.RunWithConfigJSON("{not-json"); rc != 1 {
		t.Fatalf("malformed JSON rc=%d, want 1", rc)
	}
	if rc := ctrl.RunWithConfigJSON(`{"LogLevel": "invalid-level"}`); rc != 1 {
		t.Fatalf("invalid config rc=%d, want 1", rc)
	}
	if ctrl.IsRunning() {
		t.Fatalf("controller should not be running after failed starts")
	}

	// Prepare a valid genesis + config JSON and start cleanly.
	dir := t.TempDir()
	p1 := node.NewDeterministicKeyPair(0x01)
	sporkKP := node.NewDeterministicKeyPair(0x02)
	genCfg, err := node.BuildTestGenesis(555, 1_700_000_000, []*wallet.KeyPair{p1}, sporkKP, nil, nil)
	if err != nil {
		t.Fatalf("BuildTestGenesis: %v", err)
	}
	genRaw, err := node.MarshalGenesisJSON(genCfg)
	if err != nil {
		t.Fatalf("MarshalGenesisJSON: %v", err)
	}
	genPath := filepath.Join(dir, "genesis.json")
	if err := os.WriteFile(genPath, genRaw, 0o600); err != nil {
		t.Fatalf("WriteFile genesis: %v", err)
	}

	cfgJSON := fmt.Sprintf(`{
		"DataPath": %q,
		"GenesisFile": %q,
		"LogLevel": "error",
		"RPC": {"EnableHTTP": true, "HTTPHost": "127.0.0.1", "HTTPPort": 0, "EnableWS": false},
		"Net": {"ListenHost": "127.0.0.1", "ListenPort": 0, "Seeders": [], "PeerstoreDir": ""}
	}`, dir, genPath)

	// Start returns 0 non-blockingly.
	if rc := ctrl.RunWithConfigJSON(cfgJSON); rc != 0 {
		t.Fatalf("valid RunWithConfigJSON rc=%d, want 0 (stderr=%s)", rc, stderr.String())
	}
	if !ctrl.IsRunning() {
		t.Fatalf("expected controller running after rc=0")
	}

	// Already-running returns 1 cleanly without crashing or stopping the active node.
	if rc := ctrl.RunWithConfigJSON(cfgJSON); rc != 1 {
		ctrl.Stop()
		t.Fatalf("double start rc=%d, want 1", rc)
	}

	// Stop blocks until teardown completes and prints exact StoppedBanner.
	stdout.Reset()
	ctrl.Stop()
	if ctrl.IsRunning() {
		t.Fatalf("expected controller stopped")
	}
	if stdout.String() != StoppedBanner {
		t.Fatalf("Stop stdout = %q, want %q", stdout.String(), StoppedBanner)
	}

	// Second Stop is an idempotent no-op (does not print banner again).
	stdout.Reset()
	ctrl.Stop()
	if stdout.Len() != 0 {
		t.Fatalf("second Stop should be silent no-op, got %q", stdout.String())
	}
}

func TestControllerConcurrentStopAndRestartSerialization(t *testing.T) {
	var stdout, stderr syncBuffer
	ctrl := newController(&stdout, &stderr)

	dir := t.TempDir()
	p1 := node.NewDeterministicKeyPair(0x11)
	sporkKP := node.NewDeterministicKeyPair(0x12)
	genCfg, err := node.BuildTestGenesis(556, 1_700_000_000, []*wallet.KeyPair{p1}, sporkKP, nil, nil)
	if err != nil {
		t.Fatalf("BuildTestGenesis: %v", err)
	}
	genRaw, err := node.MarshalGenesisJSON(genCfg)
	if err != nil {
		t.Fatalf("MarshalGenesisJSON: %v", err)
	}
	genPath := filepath.Join(dir, "genesis.json")
	if err := os.WriteFile(genPath, genRaw, 0o600); err != nil {
		t.Fatalf("WriteFile genesis: %v", err)
	}

	cfgJSON := fmt.Sprintf(`{
		"DataPath": %q,
		"GenesisFile": %q,
		"LogLevel": "error",
		"RPC": {"EnableHTTP": true, "HTTPHost": "127.0.0.1", "HTTPPort": 0, "EnableWS": false},
		"Net": {"ListenHost": "127.0.0.1", "ListenPort": 0, "Seeders": [], "PeerstoreDir": ""}
	}`, dir, genPath)

	// Phase 1: 4 concurrent Stop() calls must serialize behind full teardown and
	// print StoppedBanner exactly once; no caller may observe IsRunning()==true on return.
	if rc := ctrl.RunWithConfigJSON(cfgJSON); rc != 0 {
		t.Fatalf("start 1 rc=%d (stderr=%s)", rc, stderr.String())
	}
	stdout.Reset()

	var wg sync.WaitGroup
	startGate := make(chan struct{})
	runningAfterStop := make(chan bool, 4)
	for i := 0; i < 4; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			<-startGate
			ctrl.Stop()
			runningAfterStop <- ctrl.IsRunning()
		}()
	}
	close(startGate)
	wg.Wait()
	close(runningAfterStop)

	for stillRunning := range runningAfterStop {
		if stillRunning {
			t.Fatalf("concurrent Stop() returned before teardown completed")
		}
	}
	if count := strings.Count(stdout.String(), StoppedBanner); count != 1 {
		t.Fatalf("expected StoppedBanner printed once, got %d (%q)", count, stdout.String())
	}

	// Phase 2: Concurrent Stop() + immediate restart RunWithConfigJSON() on the
	// SAME DataPath must serialize cleanly without colliding on .lock or listeners.
	if rc := ctrl.RunWithConfigJSON(cfgJSON); rc != 0 {
		t.Fatalf("start 2 rc=%d (stderr=%s)", rc, stderr.String())
	}
	stdout.Reset()
	stderr.Reset()

	stopStarted := make(chan struct{})
	stopDone := make(chan struct{})
	go func() {
		close(stopStarted)
		ctrl.Stop()
		close(stopDone)
	}()
	<-stopStarted

	// Hammer RunWithConfigJSON concurrently while Stop() is tearing down; as soon
	// as Stop() releases c.mu (after .lock release), restart MUST succeed with rc=0!
	restartDeadline := time.Now().Add(5 * time.Second)
	restarted := false
	for time.Now().Before(restartDeadline) {
		if rc := ctrl.RunWithConfigJSON(cfgJSON); rc == 0 {
			restarted = true
			break
		}
		time.Sleep(5 * time.Millisecond)
	}
	<-stopDone
	if !restarted {
		t.Fatalf("concurrent restart failed after Stop() (stderr=%s)", stderr.String())
	}
	if !ctrl.IsRunning() {
		t.Fatalf("expected controller running after clean restart")
	}

	// Final clean stop.
	ctrl.Stop()
	if ctrl.IsRunning() {
		t.Fatalf("expected controller stopped after final Stop()")
	}
}
