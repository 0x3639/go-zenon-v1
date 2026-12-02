package node

import (
	"bufio"
	"context"
	"crypto/rand"
	"encoding/base64"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/chain"
	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/p2p/switcher"
	"github.com/0x3639/go-zenon-v1/internal/pow"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/0x3639/go-zenon-v1/internal/wallet"
)

// -----------------------------------------------------------------------------
// 1. Config Overlay, Platform Default DataPath, ~ Expansion & Secret Redaction
// -----------------------------------------------------------------------------

func TestConfigOverlayAndSecretRedaction(t *testing.T) {
	// Verify platform DataPath rules (spec/08 §4.1).
	homeFn := func() (string, error) { return "/home/alice", nil }
	envFn := func(k string) string {
		if k == "LOCALAPPDATA" {
			return `C:\Users\alice\AppData\Local`
		}
		return ""
	}
	if got := defaultDataPathForOS("darwin", homeFn, envFn); got != filepath.Join("/home/alice", "Library", "znn") {
		t.Fatalf("darwin default path = %q", got)
	}
	if got := defaultDataPathForOS("linux", homeFn, envFn); got != filepath.Join("/home/alice", ".znn") {
		t.Fatalf("linux default path = %q", got)
	}
	if got := defaultDataPathForOS("windows", homeFn, envFn); !strings.HasSuffix(got, "znn") || !strings.Contains(got, "AppData") {
		t.Fatalf("windows default path = %q", got)
	}

	// Verify case-insensitive overlay, ~ expansion, PeerstoreDir="", and Password redaction.
	dir := t.TempDir()
	cfgPath := filepath.Join(dir, "config.json")
	secret := "super-secret-pillar-password-999"
	rawJSON := fmt.Sprintf(`{
		"datapath": %q,
		"walletpath": "~/custom-wallet",
		"genesisfile": "~/custom-genesis.json",
		"name": "my-pillar",
		"loglevel": "DEBUG",
		"producer": {
			"address": "z1qqjnwjjpnue8xmmpanz6csze6tcmtzzdtfsww7",
			"index": 2,
			"keyfilepath": "~/keys/pillar.json",
			"password": %q
		},
		"rpc": {
			"enablehttp": false,
			"httpport": 45997
		},
		"net": {
			"p2pbackend": "libp2p",
			"peerstoredir": ""
		}
	}`, dir, secret)
	if err := os.WriteFile(cfgPath, []byte(rawJSON), 0o600); err != nil {
		t.Fatalf("WriteFile config.json: %v", err)
	}

	cfg, err := LoadConfig(cfgPath, "")
	if err != nil {
		t.Fatalf("LoadConfig: %v", err)
	}
	if cfg.Name != "my-pillar" || cfg.LogLevel != "DEBUG" {
		t.Fatalf("unexpected name/loglevel: %q / %q", cfg.Name, cfg.LogLevel)
	}
	if cfg.RPC.EnableHTTP {
		t.Fatalf("expected EnableHTTP=false from overlay")
	}
	if !cfg.RPC.EnableWS || cfg.RPC.HTTPPort != 45997 || cfg.RPC.WSPort != 35998 {
		t.Fatalf("overlay clobbered unspecified RPC defaults: %+v", cfg.RPC)
	}
	if cfg.Net.P2PBackend != "libp2p" || cfg.EffectivePeerstoreDir() != "" {
		t.Fatalf("unexpected net config: backend=%q peerstore=%q", cfg.Net.P2PBackend, cfg.EffectivePeerstoreDir())
	}
	home, _ := os.UserHomeDir()
	if home != "" {
		if !strings.HasPrefix(cfg.WalletPath, home) || !strings.HasPrefix(cfg.GenesisFile, home) || !strings.HasPrefix(cfg.Producer.KeyFilePath, home) {
			t.Fatalf("~ expansion failed: wallet=%q genesis=%q key=%q", cfg.WalletPath, cfg.GenesisFile, cfg.Producer.KeyFilePath)
		}
	}

	// Secret redaction checks: raw secret MUST NEVER appear in String(), GoString(), %v, %#v, or Redacted().
	formatted := []string{
		cfg.String(),
		cfg.GoString(),
		fmt.Sprintf("%v", cfg),
		fmt.Sprintf("%#v", cfg),
		cfg.Producer.String(),
		cfg.Producer.GoString(),
		fmt.Sprintf("%v", cfg.Producer),
	}
	for i, s := range formatted {
		if strings.Contains(s, secret) {
			t.Fatalf("formatted[%d] leaked raw password: %s", i, s)
		}
		if !strings.Contains(s, RedactedSecret) {
			t.Fatalf("formatted[%d] missing %q redaction marker: %s", i, RedactedSecret, s)
		}
	}
	// Actual cfg.Producer.Password remains usable for keyfile decryption.
	if cfg.Producer.Password != secret {
		t.Fatalf("cfg.Producer.Password was unexpectedly mutated")
	}
}

// -----------------------------------------------------------------------------
// 2. Singleton DataPath .lock flock + Clean Restart Without GenesisFile
// -----------------------------------------------------------------------------

func TestDataDirFlockPreventsDoubleStartAndReopensCleanly(t *testing.T) {
	dir := t.TempDir()
	p1 := NewDeterministicKeyPair(0x01)
	sporkKP := NewDeterministicKeyPair(0x55)

	genCfg, err := BuildTestGenesis(321, 1_700_000_000, []*wallet.KeyPair{p1}, sporkKP, nil, nil)
	if err != nil {
		t.Fatalf("BuildTestGenesis: %v", err)
	}

	emptyPS := ""
	cfg := DefaultConfig()
	cfg.DataPath = dir
	cfg.WalletPath = filepath.Join(dir, "wallet")
	cfg.LogLevel = "error"
	cfg.RPC.EnableHTTP = false
	cfg.RPC.EnableWS = false
	cfg.Net.PeerstoreDir = &emptyPS

	n1, err := New(cfg, Options{
		GenesisConfig:       genCfg,
		SharedCacheBytes:    4 << 20,
		PebbleMemTableBytes: 2 << 20,
		DisableP2P:          true,
		DisableDiscovery:    true,
		DisableAutoSlotLoop: true,
		LogWriter:           io.Discard,
	})
	if err != nil {
		t.Fatalf("New n1: %v", err)
	}
	if err := n1.Start(context.Background()); err != nil {
		t.Fatalf("Start n1: %v", err)
	}
	genHash := n1.GenesisHash()

	// Starting a second node against the SAME DataPath MUST fail with ErrDataDirLocked!
	n2, err := New(cfg, Options{
		GenesisConfig:       genCfg,
		SharedCacheBytes:    4 << 20,
		PebbleMemTableBytes: 2 << 20,
		DisableP2P:          true,
		LogWriter:           io.Discard,
	})
	if err != nil {
		t.Fatalf("New n2: %v", err)
	}
	if err := n2.Start(context.Background()); !errors.Is(err, ErrDataDirLocked) {
		_ = n2.Stop()
		_ = n1.Stop()
		t.Fatalf("expected ErrDataDirLocked on concurrent DataPath start, got %v", err)
	}

	// Idempotent Stop releases the flock cleanly.
	if err := n1.Stop(); err != nil {
		t.Fatalf("Stop n1 (1st): %v", err)
	}
	if err := n1.Stop(); err != nil {
		t.Fatalf("Stop n1 (2nd idempotent): %v", err)
	}

	// Now a fresh node can reopen the SAME DataPath WITHOUT passing GenesisConfig!
	n3, err := New(cfg, Options{
		SharedCacheBytes:    4 << 20,
		PebbleMemTableBytes: 2 << 20,
		DisableP2P:          true,
		LogWriter:           io.Discard,
	})
	if err != nil {
		t.Fatalf("New n3: %v", err)
	}
	if err := n3.Start(context.Background()); err != nil {
		t.Fatalf("reopen existing DataPath failed: %v", err)
	}
	defer func() { _ = n3.Stop() }()

	if n3.GenesisHash() != genHash || n3.MomentumPool().Height() != 1 {
		t.Fatalf("reopened genesis mismatch: hash=%s want=%s h=%d", n3.GenesisHash(), genHash, n3.MomentumPool().Height())
	}
}

// -----------------------------------------------------------------------------
// 3. Minimal RFC 6455 Test WebSocket Client (pure stdlib)
// -----------------------------------------------------------------------------

type testWSClient struct {
	conn net.Conn
	br   *bufio.Reader
}

func dialTestWS(t *testing.T, addr string) *testWSClient {
	t.Helper()
	conn, err := net.DialTimeout("tcp", addr, 5*time.Second)
	if err != nil {
		t.Fatalf("dial WS %s: %v", addr, err)
	}
	var keyBytes [16]byte
	_, _ = rand.Read(keyBytes[:])
	key := base64.StdEncoding.EncodeToString(keyBytes[:])

	req := fmt.Sprintf(
		"GET / HTTP/1.1\r\nHost: %s\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: %s\r\nSec-WebSocket-Version: 13\r\n\r\n",
		addr, key,
	)
	if _, err := conn.Write([]byte(req)); err != nil {
		_ = conn.Close()
		t.Fatalf("WS upgrade write: %v", err)
	}
	br := bufio.NewReader(conn)
	statusLine, err := br.ReadString('\n')
	if err != nil || !strings.Contains(statusLine, "101") {
		_ = conn.Close()
		t.Fatalf("WS upgrade failed: status=%q err=%v", statusLine, err)
	}
	for {
		line, err := br.ReadString('\n')
		if err != nil {
			_ = conn.Close()
			t.Fatalf("WS upgrade header read: %v", err)
		}
		if line == "\r\n" {
			break
		}
	}
	return &testWSClient{conn: conn, br: br}
}

func (c *testWSClient) writeText(payload []byte) error {
	var mask [4]byte
	_, _ = rand.Read(mask[:])
	var hdr []byte
	hdr = append(hdr, 0x81) // FIN + text frame
	n := len(payload)
	switch {
	case n < 126:
		hdr = append(hdr, 0x80|byte(n))
	case n < 65536:
		hdr = append(hdr, 0x80|126, byte(n>>8), byte(n))
	default:
		var b [8]byte
		binary.BigEndian.PutUint64(b[:], uint64(n))
		hdr = append(hdr, 0x80|127)
		hdr = append(hdr, b[:]...)
	}
	hdr = append(hdr, mask[:]...)
	masked := make([]byte, n)
	for i := range payload {
		masked[i] = payload[i] ^ mask[i%4]
	}
	if _, err := c.conn.Write(append(hdr, masked...)); err != nil {
		return err
	}
	return nil
}

func (c *testWSClient) readText(timeout time.Duration) ([]byte, error) {
	_ = c.conn.SetReadDeadline(time.Now().Add(timeout))
	for {
		var hdr [2]byte
		if _, err := io.ReadFull(c.br, hdr[:]); err != nil {
			return nil, err
		}
		opcode := hdr[0] & 0x0f
		masked := hdr[1]&0x80 != 0
		plen := uint64(hdr[1] & 0x7f)
		switch plen {
		case 126:
			var b [2]byte
			if _, err := io.ReadFull(c.br, b[:]); err != nil {
				return nil, err
			}
			plen = uint64(binary.BigEndian.Uint16(b[:]))
		case 127:
			var b [8]byte
			if _, err := io.ReadFull(c.br, b[:]); err != nil {
				return nil, err
			}
			plen = binary.BigEndian.Uint64(b[:])
		}
		var maskKey [4]byte
		if masked {
			if _, err := io.ReadFull(c.br, maskKey[:]); err != nil {
				return nil, err
			}
		}
		data := make([]byte, plen)
		if _, err := io.ReadFull(c.br, data); err != nil {
			return nil, err
		}
		if masked {
			for i := range data {
				data[i] ^= maskKey[i%4]
			}
		}
		if opcode == 0x9 { // ping -> ignore or pong
			continue
		}
		return data, nil
	}
}

func (c *testWSClient) close() {
	_ = c.conn.Close()
}

// -----------------------------------------------------------------------------
// 4. Multi-Node 3-Pillar + Observer Integration Test:
//    Production, P2P Propagation, HTTP + WS Subscriptions, & Live Spork Cutovers
// -----------------------------------------------------------------------------

func TestMultiNode_ThreePillarsAndObserver_P2P_RPC_WS_AndLiveSporkActivations(t *testing.T) {
	// Capture baseline goroutines before launching 4 full nodes.
	runtime.GC()
	baselineGoroutines := runtime.NumGoroutine()

	const (
		chainID   uint64 = 777
		genesisTs int64  = 1_700_000_000
	)

	// Fast SporkEnforcementDelay=2 so all 4 sporks activate and enforce live within a few slots.
	pCfg := common.AlphanetParams().Config()
	pCfg.ChainIdentifier = chainID
	pCfg.GenesisTimestampSec = genesisTs
	pCfg.SporkEnforcementDelay = 2

	p1Key := NewDeterministicKeyPair(0x11)
	p2Key := NewDeterministicKeyPair(0x22)
	p3Key := NewDeterministicKeyPair(0x33)
	sporkKey := NewDeterministicKeyPair(0x44)
	userKey := NewDeterministicKeyPair(0x55)
	recipientKey := NewDeterministicKeyPair(0x66)
	pCfg.SporkAddress = sporkKey.Address

	params, err := common.NewProtocolParams(pCfg)
	if err != nil {
		t.Fatalf("NewProtocolParams: %v", err)
	}

	pillarsKeys := []*wallet.KeyPair{p1Key, p2Key, p3Key}
	genCfg, err := BuildTestGenesis(chainID, genesisTs, pillarsKeys, sporkKey, []*wallet.KeyPair{userKey}, params)
	if err != nil {
		t.Fatalf("BuildTestGenesis: %v", err)
	}

	// Shared deterministic MockClock anchored at genesisTs + 10s (first production slot).
	clk := common.NewMockClock(time.Unix(genesisTs+10, 0).UTC())
	ctx := context.Background()

	// Start 3 Pillars + 1 Observer, all in P2PBackend="auto" (starting on Legacy DevP2P).
	pillarNodes := make([]*MockNode, 3)
	pillarByAddr := make(map[types.Address]*MockNode, 3)
	for i, kp := range pillarsKeys {
		n, err := NewMockNode(ctx, MockNodeOptions{
			Name:              fmt.Sprintf("pillar-%d", i+1),
			DataPath:          filepath.Join(t.TempDir(), fmt.Sprintf("p%d", i+1)),
			GenesisConfig:     genCfg,
			Params:            params,
			ProducerKey:       kp,
			Clock:             clk,
			P2PBackend:        switcher.ModeAuto,
			EnableRPC:         i == 0, // enable RPC on pillar-1 as well as observer
			SporkPollInterval: 30 * time.Millisecond,
		})
		if err != nil {
			t.Fatalf("start pillar-%d: %v", i+1, err)
		}
		pillarNodes[i] = n
		pillarByAddr[kp.Address] = n
	}

	observer, err := NewMockNode(ctx, MockNodeOptions{
		Name:              "observer",
		DataPath:          filepath.Join(t.TempDir(), "observer"),
		GenesisConfig:     genCfg,
		Params:            params,
		ProducerKey:       nil, // non-producing observer!
		Clock:             clk,
		P2PBackend:        switcher.ModeAuto,
		EnableRPC:         true,
		SporkPollInterval: 30 * time.Millisecond,
	})
	if err != nil {
		for _, p := range pillarNodes {
			_ = p.Stop()
		}
		t.Fatalf("start observer: %v", err)
	}

	allNodes := []*MockNode{pillarNodes[0], pillarNodes[1], pillarNodes[2], observer}
	stopped := false
	stopAll := func() {
		if stopped {
			return
		}
		stopped = true
		for _, n := range allNodes {
			if err := n.Stop(); err != nil {
				t.Errorf("Stop %s: %v", n.Config().Name, err)
			}
		}
	}
	defer stopAll()

	// Confirm all 4 nodes start on Legacy DevP2P backend before Libp2pSpork activates.
	for _, n := range allNodes {
		if got := n.P2P().ActiveBackend(); got != switcher.ModeLegacy {
			t.Fatalf("%s initial backend = %q, want %q", n.Config().Name, got, switcher.ModeLegacy)
		}
	}

	// Helper to mesh all 4 nodes via current active P2P transport (Legacy enode or libp2p multiaddr).
	connectMesh := func(wantMinPeers int) {
		t.Helper()
		for i := 0; i < len(allNodes); i++ {
			for j := i + 1; j < len(allNodes); j++ {
				target := allNodes[j].SelfDialAddr()
				if target == "" {
					t.Fatalf("%s has empty SelfDialAddr()", allNodes[j].Config().Name)
				}
				_ = allNodes[i].P2P().AddPeer(target)
			}
		}
		deadline := time.Now().Add(10 * time.Second)
		for time.Now().Before(deadline) {
			ok := true
			for _, n := range allNodes {
				if n.P2P().PeerCount() < wantMinPeers {
					ok = false
					break
				}
			}
			if ok {
				return
			}
			time.Sleep(25 * time.Millisecond)
		}
		for _, n := range allNodes {
			t.Logf("peer count %s (%s): %d", n.Config().Name, n.P2P().ActiveBackend(), n.P2P().PeerCount())
		}
		t.Fatalf("timed out waiting for %d-peer mesh convergence", wantMinPeers)
	}

	// Wait for all 4 nodes to converge to targetHeight with identical frontier Hash.
	waitHeight := func(targetHeight uint64) types.Hash {
		t.Helper()
		deadline := time.Now().Add(10 * time.Second)
		for time.Now().Before(deadline) {
			allAtTarget := true
			var refHash types.Hash
			for i, n := range allNodes {
				h := n.MomentumPool().Height()
				if h < targetHeight {
					allAtTarget = false
					break
				}
				hash := n.MomentumPool().Hash()
				if i == 0 {
					refHash = hash
				} else if hash != refHash {
					allAtTarget = false
					break
				}
			}
			if allAtTarget && refHash != types.ZeroHash {
				return refHash
			}
			time.Sleep(20 * time.Millisecond)
		}
		for _, n := range allNodes {
			t.Logf("node %s: h=%d hash=%s", n.Config().Name, n.MomentumPool().Height(), n.MomentumPool().Hash())
		}
		t.Fatalf("timed out waiting for all 4 nodes to converge at height %d", targetHeight)
		return types.ZeroHash
	}

	// Produce the next on-grid 10-second slot on whichever Pillar is elected by LegacyDposV1.
	nextSlotUnix := uint64(genesisTs + 10)
	produceNext := func() *MockNode {
		t.Helper()
		clk.SetUnix(int64(nextSlotUnix))
		electedAddr, err := pillarNodes[0].ResolveSlotProducer(nextSlotUnix)
		if err != nil {
			t.Fatalf("ResolveSlotProducer(%d): %v", nextSlotUnix, err)
		}
		producer, ok := pillarByAddr[electedAddr]
		if !ok {
			t.Fatalf("elected producer %s is not one of our 3 pillars", electedAddr)
		}
		res, err := producer.ProduceSlotAt(ctx, nextSlotUnix)
		if err != nil {
			t.Fatalf("ProduceSlotAt(%s, ts=%d): %v", producer.Config().Name, nextSlotUnix, err)
		}
		if !res.Broadcasted {
			t.Fatalf("expected momentum h=%d to be broadcast", res.Detailed.Momentum.Height)
		}
		nextSlotUnix += 10
		waitHeight(res.Detailed.Momentum.Height)
		return producer
	}

	// Connect Legacy DevP2P mesh (3 peers per node in full K4 mesh).
	connectMesh(3)

	// Subscribe to ledger.subscribe(["momentums"]) over real RFC 6455 WebSocket on observer!
	ws := dialTestWS(t, observer.WSAddr())
	defer ws.close()

	subReq := `{"jsonrpc":"2.0","id":10,"method":"ledger.subscribe","params":["momentums"]}`
	if err := ws.writeText([]byte(subReq)); err != nil {
		t.Fatalf("WS write subscribe: %v", err)
	}
	subRespRaw, err := ws.readText(5 * time.Second)
	if err != nil {
		t.Fatalf("WS read subscribe response: %v", err)
	}
	var subResp struct {
		Result string `json:"result"`
	}
	if err := json.Unmarshal(subRespRaw, &subResp); err != nil || !strings.HasPrefix(subResp.Result, "0x") {
		t.Fatalf("unexpected WS subscribe response: %s", string(subRespRaw))
	}

	// Produce height 2 via elected Pillar -> propagates over Legacy RLPx to all 4 nodes ->
	// observer pushes momentum event over WS!
	produceNext()

	wsEventRaw, err := ws.readText(5 * time.Second)
	if err != nil {
		t.Fatalf("WS read momentum push notification: %v", err)
	}
	var wsPush struct {
		Method string `json:"method"`
		Params struct {
			Subscription string `json:"subscription"`
			Result       []struct {
				Hash   string `json:"hash"`
				Height uint64 `json:"height"`
			} `json:"result"`
		} `json:"params"`
	}
	if err := json.Unmarshal(wsEventRaw, &wsPush); err != nil {
		t.Fatalf("decode WS push %q: %v", string(wsEventRaw), err)
	}
	if wsPush.Method != "ledger.subscription" || wsPush.Params.Subscription != subResp.Result ||
		len(wsPush.Params.Result) != 1 || wsPush.Params.Result[0].Height != 2 ||
		wsPush.Params.Result[0].Hash != observer.MomentumPool().Hash().String() {
		t.Fatalf("unexpected WS momentum push: %s", string(wsEventRaw))
	}

	// Verify HTTP JSON-RPC endpoints on observer (rpc.modules, stats.networkInfo, embedded.pillar.getAll).
	modRaw, err := observer.HTTPCall("rpc.modules", []any{})
	if err != nil {
		t.Fatalf("rpc.modules: %v", err)
	}
	var modules map[string]string
	if err := json.Unmarshal(modRaw, &modules); err != nil || len(modules) != 15 {
		t.Fatalf("expected 15 RPC namespaces, got %d (%s)", len(modules), string(modRaw))
	}
	netRaw, err := observer.HTTPCall("stats.networkInfo", []any{})
	if err != nil {
		t.Fatalf("stats.networkInfo: %v", err)
	}
	var netInfo struct {
		NumPeers int `json:"numPeers"`
	}
	if err := json.Unmarshal(netRaw, &netInfo); err != nil || netInfo.NumPeers < 3 {
		t.Fatalf("observer stats.networkInfo numPeers=%d, want >= 3", netInfo.NumPeers)
	}

	// Submit a real signed user ZNN transfer via HTTP ledger.publishRawTransaction on observer!
	transferAmt := common.FromUint64(123_456_789)
	sendBlk, err := observer.BuildSignedUserSend(userKey, recipientKey.Address, types.ZnnTokenStandard, transferAmt, nil, pow.AccountBlockBasePlasma)
	if err != nil {
		t.Fatalf("BuildSignedUserSend: %v", err)
	}
	if _, err := observer.HTTPCall("ledger.publishRawTransaction", []any{sendBlk}); err != nil {
		t.Fatalf("HTTP ledger.publishRawTransaction: %v", err)
	}
	// Wait briefly for TxMsg gossip to reach the pillars, then produce height 3.
	time.Sleep(150 * time.Millisecond)
	produceNext()

	// Verify the send block confirmed on ALL 4 nodes!
	for _, n := range allNodes {
		ms, rel := n.MomentumPool().GetFrontierMomentumStore()
		confirmed, err := ms.GetAccountBlockByHash(sendBlk.Hash)
		rel()
		if err != nil || confirmed == nil || confirmed.Hash != sendBlk.Hash {
			t.Fatalf("%s missing confirmed user send %s (err=%v)", n.Config().Name, sendBlk.Hash, err)
		}
	}

	// -------------------------------------------------------------------------
	// Live Spork Activation: DynamicPlasmaSpork, EmbeddedRefundSpork,
	// EpochRewardTermsSpork, and Libp2pSpork!
	// -------------------------------------------------------------------------
	sporksToActivate := []types.SporkId{
		types.DynamicPlasmaSpork,
		types.EmbeddedRefundSpork,
		types.EpochRewardTermsSpork,
		types.Libp2pSpork,
	}
	for _, sporkID := range sporksToActivate {
		actBlk, err := observer.BuildActivateSporkSend(sporkKey, sporkID, pow.EmbeddedSimplePlasma)
		if err != nil {
			t.Fatalf("BuildActivateSporkSend(%s): %v", sporkID, err)
		}
		if _, err := observer.HTTPCall("ledger.publishRawTransaction", []any{actBlk}); err != nil {
			t.Fatalf("publish ActivateSpork(%s): %v", sporkID, err)
		}
	}
	// Allow TxMsg gossip to reach all pillars.
	time.Sleep(200 * time.Millisecond)

	// Produce momentums to activate and enforce all 4 sporks:
	//   - Height 4 confirms the 4 ActivateSpork user sends (populating SporkContract FIFO mailbox),
	//   - Height 5 auto-receives all 4 SporkContract ContractReceives (setting EnforcementHeight = 4 + 2 = 6),
	//   - Height 6 reaches EnforcementHeight = 6 so ALL 4 sporks enforce simultaneously on all 4 nodes!
	for step := 0; step < 3; step++ {
		produceNext()
	}

	// Assert ALL 4 sporks are now active and enforced on ALL 4 nodes at height 6!
	for _, n := range allNodes {
		ms, rel := n.MomentumPool().GetFrontierMomentumStore()
		frontier, fErr := ms.Frontier()
		for _, sid := range sporksToActivate {
			if !ms.IsSporkActive(sid) {
				rel()
				t.Fatalf("%s: spork %s not active at height %d", n.Config().Name, sid, frontier.Height)
			}
		}
		rel()
		if fErr != nil || frontier == nil {
			t.Fatalf("%s: Frontier err=%v", n.Config().Name, fErr)
		}
	}

	// Wait for live Libp2pSpork cutover: SwitcherServer on ALL 4 nodes MUST automatically
	// transition from "legacy" -> "libp2p"!
	cutoverDeadline := time.Now().Add(10 * time.Second)
	for time.Now().Before(cutoverDeadline) {
		allLibp2p := true
		for _, n := range allNodes {
			if n.P2P().ActiveBackend() != switcher.ModeLibp2p {
				allLibp2p = false
				break
			}
		}
		if allLibp2p {
			break
		}
		time.Sleep(30 * time.Millisecond)
	}
	for _, n := range allNodes {
		if got := n.P2P().ActiveBackend(); got != switcher.ModeLibp2p {
			t.Fatalf("%s failed to cut over to libp2p after Libp2pSpork: active=%q", n.Config().Name, got)
		}
	}

	// Re-mesh over Modern libp2p (/znn/eth/1 + Noise XX + Yamux) and produce 2 post-DP
	// v2 momentums (Heights 7 & 8), verifying propagation across all 4 nodes with 0 divergence!
	connectMesh(3)
	produceNext()
	produceNext()

	for _, n := range allNodes {
		frontier, fErr := n.MomentumPool().Frontier()
		if fErr != nil || frontier == nil {
			t.Fatalf("%s: Frontier err=%v", n.Config().Name, fErr)
		}
		if frontier.Version != 2 || frontier.NextFusionPrice < pow.MinResourcePrice || frontier.NextWorkPrice < pow.MinResourcePrice {
			t.Fatalf("%s: post-DP momentum must be v2 with valid prices, got ver=%d pF=%d pW=%d",
				n.Config().Name, frontier.Version, frontier.NextFusionPrice, frontier.NextWorkPrice)
		}
	}

	// Verify final state hash equality across all 4 nodes and HTTP ledger.getFrontierMomentum.
	finalH := observer.MomentumPool().Height()
	finalHash := observer.MomentumPool().Hash()
	for _, n := range allNodes {
		if n.MomentumPool().Height() != finalH || n.MomentumPool().Hash() != finalHash {
			t.Fatalf("consensus divergence on %s: (%d, %s) != (%d, %s)",
				n.Config().Name, n.MomentumPool().Height(), n.MomentumPool().Hash(), finalH, finalHash)
		}
	}
	frontRaw, err := observer.HTTPCall("ledger.getFrontierMomentum", []any{})
	if err != nil {
		t.Fatalf("HTTP ledger.getFrontierMomentum: %v", err)
	}
	var frontResp struct {
		Version uint64 `json:"version"`
		Height  uint64 `json:"height"`
		Hash    string `json:"hash"`
	}
	if err := json.Unmarshal(frontRaw, &frontResp); err != nil {
		t.Fatalf("unmarshal frontier RPC: %v", err)
	}
	if frontResp.Version != 2 || frontResp.Height != finalH || frontResp.Hash != finalHash.String() {
		t.Fatalf("RPC frontier mismatch: %+v vs (%d, %s)", frontResp, finalH, finalHash)
	}

	// Close WS client and stop all 4 nodes cleanly; verify zero leaked goroutines/snapshots.
	ws.close()
	stopAll()

	// Allow runtime / Pebble / libp2p background workers a short drain window.
	drainDeadline := time.Now().Add(3 * time.Second)
	for time.Now().Before(drainDeadline) {
		runtime.GC()
		if runtime.NumGoroutine() <= baselineGoroutines+12 {
			break
		}
		time.Sleep(50 * time.Millisecond)
	}
	finalG := runtime.NumGoroutine()
	if finalG > baselineGoroutines+16 {
		t.Fatalf("goroutine leak after stopping 4 full nodes: baseline=%d afterStop=%d", baselineGoroutines, finalG)
	}
}

// -----------------------------------------------------------------------------
// 4. Concurrent HTTP + WS RPC Traffic vs Node.Stop() (Deadlock Regression Test)
// -----------------------------------------------------------------------------

func TestNodeStopDoesNotDeadlockWithConcurrentHTTPRPCAndWS(t *testing.T) {
	ctx := context.Background()
	p1 := NewDeterministicKeyPair(0x51)
	sporkKP := NewDeterministicKeyPair(0x52)
	genCfg, err := BuildTestGenesis(777, 1_700_000_000, []*wallet.KeyPair{p1}, sporkKP, nil, nil)
	if err != nil {
		t.Fatalf("BuildTestGenesis: %v", err)
	}
	pCfg := common.AlphanetParams().Config()
	pCfg.ChainIdentifier = 777
	pCfg.GenesisTimestampSec = 1_700_000_000
	pCfg.SporkAddress = sporkKP.Address
	pCfg.SporkEnforcementDelay = 2
	params, err := common.NewProtocolParams(pCfg)
	if err != nil {
		t.Fatalf("NewProtocolParams: %v", err)
	}

	m, err := NewMockNode(ctx, MockNodeOptions{
		Name:          "rpc-stop-node",
		DataPath:      t.TempDir(),
		GenesisConfig: genCfg,
		Params:        params,
		ProducerKey:   p1,
		EnableRPC:     true,
		P2PBackend:    switcher.ModeAuto,
	})
	if err != nil {
		t.Fatalf("NewMockNode: %v", err)
	}

	httpURL := "http://" + m.HTTPAddr()
	wsAddr := m.WSAddr()

	stopTraffic := make(chan struct{})
	var httpOK atomic.Int64
	var wsOK atomic.Int64
	var wg sync.WaitGroup

	// Hammer HTTP stats.networkInfo and stats.syncInfo concurrently.
	for i := 0; i < 4; i++ {
		wg.Add(1)
		go func(worker int) {
			defer wg.Done()
			method := "stats.networkInfo"
			if worker%2 == 1 {
				method = "stats.syncInfo"
			}
			for {
				select {
				case <-stopTraffic:
					return
				default:
					if _, err := callHTTPURL(httpURL, method, []any{}); err == nil {
						httpOK.Add(1)
					}
				}
			}
		}(i)
	}

	// Hammer live RFC 6455 WebSocket connections with stats.networkInfo & stats.syncInfo.
	for i := 0; i < 2; i++ {
		ws := dialTestWS(t, wsAddr)
		wg.Add(1)
		go func(worker int, conn *testWSClient) {
			defer wg.Done()
			defer conn.close()
			req := []byte(`{"jsonrpc":"2.0","id":1,"method":"stats.networkInfo","params":[]}`)
			if worker%2 == 1 {
				req = []byte(`{"jsonrpc":"2.0","id":2,"method":"stats.syncInfo","params":[]}`)
			}
			for {
				select {
				case <-stopTraffic:
					return
				default:
					if err := conn.writeText(req); err != nil {
						return
					}
					if _, err := conn.readText(1 * time.Second); err != nil {
						return
					}
					wsOK.Add(1)
				}
			}
		}(i, ws)
	}

	// Concurrently read Node accessors while Stop() runs.
	wg.Add(1)
	go func() {
		defer wg.Done()
		for {
			select {
			case <-stopTraffic:
				return
			default:
				_ = m.MomentumPool()
				_ = m.P2P()
				_ = m.RPC()
				_ = m.HTTPAddr()
				_ = m.WSAddr()
				_ = m.SelfDialAddr()
			}
		}
	}()

	// Ensure active HTTP + WS traffic is genuinely in flight before invoking Stop().
	warmupDeadline := time.Now().Add(3 * time.Second)
	for time.Now().Before(warmupDeadline) {
		if httpOK.Load() >= 10 && wsOK.Load() >= 10 {
			break
		}
		time.Sleep(5 * time.Millisecond)
	}
	if httpOK.Load() == 0 || wsOK.Load() == 0 {
		close(stopTraffic)
		wg.Wait()
		_ = m.Stop()
		t.Fatalf("expected active HTTP/WS RPC traffic before Stop: httpOK=%d wsOK=%d", httpOK.Load(), wsOK.Load())
	}

	// Stop() MUST NOT deadlock with in-flight WS handlers or stall 5s on HTTP shutdown.
	startStop := time.Now()
	stopDone := make(chan error, 1)
	go func() {
		stopDone <- m.Stop()
	}()

	select {
	case err := <-stopDone:
		if err != nil {
			close(stopTraffic)
			wg.Wait()
			t.Fatalf("Node.Stop() returned error: %v", err)
		}
	case <-time.After(3 * time.Second):
		close(stopTraffic)
		t.Fatalf("Node.Stop() deadlocked/timed out under concurrent HTTP+WS RPC load")
	}
	elapsed := time.Since(startStop)

	close(stopTraffic)
	wg.Wait()

	if elapsed >= 2*time.Second {
		t.Fatalf("Node.Stop() stalled for %v under concurrent HTTP+WS load (want < 2s)", elapsed)
	}

	// Verify live subsystem accessors return nil after Stop().
	if m.RPC() != nil || m.P2P() != nil || m.ProtocolManager() != nil ||
		m.MomentumPool() != nil || m.AccountPool() != nil || m.Consensus() != nil ||
		m.Supervisor() != nil || m.MomentumVM() != nil || m.NomStore() != nil ||
		m.ChainCache() != nil || m.PillarWorker() != nil {
		t.Fatalf("expected all live subsystem accessors to be nil after Stop()")
	}
}

func callHTTPURL(url, method string, params any) (json.RawMessage, error) {
	reqBody, err := json.Marshal(map[string]any{
		"jsonrpc": "2.0",
		"id":      1,
		"method":  method,
		"params":  params,
	})
	if err != nil {
		return nil, err
	}
	client := &http.Client{Timeout: 1 * time.Second}
	resp, err := client.Post(url, "application/json", strings.NewReader(string(reqBody)))
	if err != nil {
		return nil, err
	}
	defer resp.Body.Close()
	raw, err := io.ReadAll(resp.Body)
	if err != nil {
		return nil, err
	}
	var env struct {
		Result json.RawMessage `json:"result"`
		Error  *struct {
			Code    int    `json:"code"`
			Message string `json:"message"`
		} `json:"error"`
	}
	if err := json.Unmarshal(raw, &env); err != nil {
		return nil, err
	}
	if env.Error != nil {
		return nil, fmt.Errorf("rpc error %d: %s", env.Error.Code, env.Error.Message)
	}
	return env.Result, nil
}

// -----------------------------------------------------------------------------
// 5. Genesis Reopen Mismatch, Auto-Discovery, 0700 DataPath, PeerIP & Fail-Stop
// -----------------------------------------------------------------------------

func TestReopenGenesisMismatchAndAutoDiscoverGenesisJSON(t *testing.T) {
	baseDir := t.TempDir()
	dataDir := filepath.Join(baseDir, "znn-data")
	if err := os.MkdirAll(dataDir, 0o755); err != nil {
		t.Fatalf("MkdirAll: %v", err)
	}

	p1 := NewDeterministicKeyPair(0x31)
	sporkKP := NewDeterministicKeyPair(0x32)
	genCfg, err := BuildTestGenesis(321, 1_700_000_000, []*wallet.KeyPair{p1}, sporkKP, nil, nil)
	if err != nil {
		t.Fatalf("BuildTestGenesis: %v", err)
	}
	rawGen, err := MarshalGenesisJSON(genCfg)
	if err != nil {
		t.Fatalf("MarshalGenesisJSON: %v", err)
	}
	// Place genesis.json inside DataPath with neither GenesisConfig nor GenesisFile set.
	if err := os.WriteFile(filepath.Join(dataDir, "genesis.json"), rawGen, 0o600); err != nil {
		t.Fatalf("WriteFile genesis.json: %v", err)
	}

	cfg := DefaultConfig()
	cfg.DataPath = dataDir
	cfg.WalletPath = filepath.Join(dataDir, "wallet")
	cfg.LogLevel = "error"
	cfg.RPC.EnableHTTP = false
	cfg.RPC.EnableWS = false
	// Leave cfg.Net.PeerstoreDir == nil (default) to verify separate libp2p-peerstore DB creation.

	if cfg.RPC.HTTPCors != nil || cfg.RPC.WSOrigins != nil {
		t.Fatalf("DefaultConfig HTTPCors/WSOrigins = (%v, %v), want (nil, nil)", cfg.RPC.HTTPCors, cfg.RPC.WSOrigins)
	}

	n1, err := New(cfg, Options{
		SharedCacheBytes:    4 << 20,
		PebbleMemTableBytes: 2 << 20,
		DisableP2P:          true,
		DisableDiscovery:    true,
		DisableAutoSlotLoop: true,
		LogWriter:           io.Discard,
	})
	if err != nil {
		t.Fatalf("New n1: %v", err)
	}
	if err := n1.Start(context.Background()); err != nil {
		t.Fatalf("Start n1 (auto-discover <DataPath>/genesis.json): %v", err)
	}
	if runtime.GOOS != "windows" {
		if fi, statErr := os.Stat(dataDir); statErr != nil || fi.Mode().Perm() != 0o700 {
			_ = n1.Stop()
			t.Fatalf("DataPath mode = %v (err=%v), want 0700", fi.Mode().Perm(), statErr)
		}
	}
	if _, statErr := os.Stat(filepath.Join(dataDir, "network", "libp2p-peerstore")); statErr != nil {
		_ = n1.Stop()
		t.Fatalf("expected <DataPath>/network/libp2p-peerstore directory to exist: %v", statErr)
	}
	if err := n1.Stop(); err != nil {
		t.Fatalf("Stop n1: %v", err)
	}

	// Reopening with a mismatched GenesisConfig MUST fail closed with ErrGenesisMismatch!
	wrongGen, err := BuildTestGenesis(999, 1_700_000_000, []*wallet.KeyPair{p1}, sporkKP, nil, nil)
	if err != nil {
		t.Fatalf("BuildTestGenesis wrongGen: %v", err)
	}
	emptyPS := ""
	cfg.Net.PeerstoreDir = &emptyPS
	nBad, err := New(cfg, Options{
		GenesisConfig:       wrongGen,
		SharedCacheBytes:    4 << 20,
		PebbleMemTableBytes: 2 << 20,
		DisableP2P:          true,
		LogWriter:           io.Discard,
	})
	if err != nil {
		t.Fatalf("New nBad: %v", err)
	}
	if startErr := nBad.Start(context.Background()); !errors.Is(startErr, ErrGenesisMismatch) {
		_ = nBad.Stop()
		t.Fatalf("expected ErrGenesisMismatch on mismatched reopen, got %v", startErr)
	}

	// Reopening with the matching GenesisConfig succeeds cleanly.
	nGood, err := New(cfg, Options{
		GenesisConfig:       genCfg,
		SharedCacheBytes:    4 << 20,
		PebbleMemTableBytes: 2 << 20,
		DisableP2P:          true,
		LogWriter:           io.Discard,
	})
	if err != nil {
		t.Fatalf("New nGood: %v", err)
	}
	if err := nGood.Start(context.Background()); err != nil {
		t.Fatalf("Start nGood with matching GenesisConfig: %v", err)
	}
	_ = nGood.Stop()
}

func TestExtractPeerIPAndFatalErrorPropagation(t *testing.T) {
	cases := []struct {
		in   string
		want string
	}{
		{"", ""},
		{"203.0.113.5:35995", "203.0.113.5"},
		{"[::1]:35995", "::1"},
		{"/ip4/203.0.113.5/tcp/35995/p2p/12D3KooWExample", "203.0.113.5"},
		{"/ip6/::1/tcp/35995", "::1"},
		{"/dns4/pillar.example.org/tcp/35995/p2p/12D3KooWExample", "pillar.example.org"},
	}
	for _, tc := range cases {
		if got := extractPeerIP(tc.in); got != tc.want {
			t.Fatalf("extractPeerIP(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}

	if !IsFatalStateError(fmt.Errorf("wrap: %w", chain.ErrCanonicalStateUncertain)) {
		t.Fatalf("expected ErrCanonicalStateUncertain to be fatal")
	}
	if !IsFatalStateError(fmt.Errorf("wrap: %w", chain.ErrUnknownActiveSpork)) {
		t.Fatalf("expected ErrUnknownActiveSpork to be fatal")
	}

	n, err := New(DefaultConfig(), Options{DisableP2P: true, LogWriter: io.Discard})
	if err != nil {
		t.Fatalf("New: %v", err)
	}
	select {
	case <-n.FatalDone():
		t.Fatalf("FatalDone closed prematurely")
	default:
	}
	n.recordFatalError(chain.ErrUnknownActiveSpork)
	select {
	case <-n.FatalDone():
	default:
		t.Fatalf("expected FatalDone closed after recordFatalError")
	}
	if !errors.Is(n.FatalError(), chain.ErrUnknownActiveSpork) {
		t.Fatalf("FatalError = %v, want ErrUnknownActiveSpork", n.FatalError())
	}
}
