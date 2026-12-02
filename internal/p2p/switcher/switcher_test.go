package switcher

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"net"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/p2p/legacy"
	"github.com/0x3639/go-zenon-v1/internal/p2p/libp2p"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

func mustKey(t *testing.T) *p2p.PrivateKey {
	t.Helper()
	k, err := p2p.GeneratePrivateKey()
	if err != nil {
		t.Fatalf("GeneratePrivateKey: %v", err)
	}
	t.Cleanup(k.Zeroize)
	return k
}

func freeLoopbackAddr(t *testing.T) string {
	t.Helper()
	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("net.Listen: %v", err)
	}
	addr := ln.Addr().String()
	_ = ln.Close()
	return addr
}

func TestSwitcherLiveCutoverSamePortAndRetryBackoff(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	keySw := mustKey(t)
	keyLegacyPeer := mustKey(t)
	keyLibp2pPeer := mustKey(t)

	// Shared TCP port bound first by LegacyServer, then cleanly released and rebound by Libp2pServer!
	sharedAddr := freeLoopbackAddr(t)

	legacyGotMsg := make(chan p2p.Msg, 1)
	libp2pGotMsg := make(chan p2p.Msg, 1)

	var sporkActive atomic.Bool
	swappedCh := make(chan p2p.Server, 1)
	var attempts atomic.Int32

	sharedProto := p2p.Protocol{
		Name:    "eth",
		Version: 61,
		Length:  9,
		Run: func(peer p2p.Peer, rw p2p.MsgReadWriter) error {
			msg, err := rw.ReadMsg()
			if err != nil {
				return err
			}
			if bytes.Equal(msg.Payload, []byte{0xc1, 0x01}) {
				legacyGotMsg <- msg
			} else if bytes.Equal(msg.Payload, []byte{0xc1, 0x02}) {
				libp2pGotMsg <- msg
			}
			_, err = rw.ReadMsg()
			return err
		},
	}

	lpCfg := libp2p.ServerConfig{
		Key:        keySw,
		Name:       "switcher-node",
		ListenAddr: sharedAddr,
		Protocols:  []p2p.Protocol{sharedProto},
		DisableDHT: true,
	}

	sw, err := NewServer(Config{
		Key:     keySw,
		Backend: ModeAuto,
		Legacy: legacy.ServerConfig{
			Key:         keySw,
			Name:        "switcher-node",
			ListenAddr:  sharedAddr,
			Protocols:   []p2p.Protocol{sharedProto},
			NoDiscovery: true,
		},
		Libp2p: lpCfg,
		IsSporkActive: func(id types.SporkId) bool {
			return id == types.Libp2pSpork && sporkActive.Load()
		},
		PollInterval:  25 * time.Millisecond,
		SwapRetryBase: 20 * time.Millisecond,
		SwapRetryMax:  80 * time.Millisecond,
		// Fail the first libp2p construction attempt to prove retry backoff recovers cleanly!
		NewLibp2p: func() (p2p.Server, error) {
			if attempts.Add(1) == 1 {
				return nil, errors.New("simulated transient bind error")
			}
			return libp2p.NewServer(lpCfg)
		},
		OnSwapped: func(active p2p.Server) {
			swappedCh <- active
		},
	})
	if err != nil {
		t.Fatalf("NewServer: %v", err)
	}

	if err := sw.Start(ctx); err != nil {
		t.Fatalf("sw.Start: %v", err)
	}
	defer sw.Stop()

	if sw.ActiveBackend() != ModeLegacy {
		t.Fatalf("initial backend = %q, want %q", sw.ActiveBackend(), ModeLegacy)
	}
	if sw.SelfID() != keySw.NodeID() {
		t.Fatal("SelfID mismatch")
	}

	// 1. Verify Legacy DevP2P works before Libp2pSpork activates
	legPeer, err := legacy.NewServer(legacy.ServerConfig{
		Key:         keyLegacyPeer,
		Name:        "legacy-client",
		ListenAddr:  "127.0.0.1:0",
		NoDiscovery: true,
		Protocols: []p2p.Protocol{{
			Name:    "eth",
			Version: 61,
			Length:  9,
			Run: func(peer p2p.Peer, rw p2p.MsgReadWriter) error {
				if err := p2p.Send(rw, 0x10, []byte{0xc1, 0x01}); err != nil {
					return err
				}
				_, err := rw.ReadMsg()
				return err
			},
		}},
	})
	if err != nil {
		t.Fatal(err)
	}
	if err := legPeer.Start(ctx); err != nil {
		t.Fatal(err)
	}
	defer legPeer.Stop()

	if err := sw.AddPeer(legPeer.SelfEnode()); err != nil {
		t.Fatalf("sw.AddPeer(legacy): %v", err)
	}
	select {
	case m := <-legacyGotMsg:
		if m.Code != 0x10 {
			t.Fatalf("unexpected legacy msg code 0x%x", m.Code)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for legacy message pre-cutover")
	}

	// 2. Activate Libp2pSpork -> Switcher stops LegacyServer outside mu, retries transient error,
	//    and binds Libp2pServer on the EXACT same port!
	sporkActive.Store(true)

	select {
	case <-swappedCh:
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for live cutover to libp2p")
	}
	if sw.ActiveBackend() != ModeLibp2p {
		t.Fatalf("post-cutover backend = %q, want %q", sw.ActiveBackend(), ModeLibp2p)
	}
	if attempts.Load() < 2 {
		t.Fatalf("expected >= 2 libp2p start attempts (testing backoff retry), got %d", attempts.Load())
	}

	// 3. Connect a real Libp2pServer peer post-cutover and verify /znn/eth/1 traffic!
	lpPeer, err := libp2p.NewServer(libp2p.ServerConfig{
		Key:        keyLibp2pPeer,
		Name:       "libp2p-client",
		ListenAddr: "127.0.0.1:0",
		DisableDHT: true,
		Protocols: []p2p.Protocol{{
			Name:    "eth",
			Version: 61,
			Length:  9,
			Run: func(peer p2p.Peer, rw p2p.MsgReadWriter) error {
				if err := p2p.Send(rw, 0x10, []byte{0xc1, 0x02}); err != nil {
					return err
				}
				_, err := rw.ReadMsg()
				return err
			},
		}},
	})
	if err != nil {
		t.Fatal(err)
	}
	if err := lpPeer.Start(ctx); err != nil {
		t.Fatal(err)
	}
	defer lpPeer.Stop()

	if err := sw.AddPeer(lpPeer.ListenAddr()); err != nil {
		t.Fatalf("sw.AddPeer(libp2p): %v", err)
	}
	select {
	case m := <-libp2pGotMsg:
		if m.Code != 0x10 {
			t.Fatalf("unexpected libp2p msg code 0x%x", m.Code)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for libp2p message post-cutover")
	}
	if sw.PeerCount() != 1 {
		t.Fatalf("post-cutover PeerCount = %d, want 1", sw.PeerCount())
	}

	// Clean idempotent Stop
	if err := sw.Stop(); err != nil {
		t.Fatalf("sw.Stop: %v", err)
	}
	if err := sw.Stop(); err != nil {
		t.Fatalf("second sw.Stop: %v", err)
	}
}

func TestSwitcherModesAndStopDuringRetryBackoff(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	key := mustKey(t)

	// Invalid backend mode rejected
	if _, err := NewServer(Config{Key: key, Backend: "bogus"}); !errors.Is(err, ErrInvalidBackendMode) {
		t.Fatalf("expected ErrInvalidBackendMode, got %v", err)
	}

	// "auto" with Libp2pSpork already active starts directly in libp2p mode
	swDirect, err := NewServer(Config{
		Key:     key,
		Backend: "",
		Libp2p: libp2p.ServerConfig{
			Key:        key,
			ListenAddr: "127.0.0.1:0",
			DisableDHT: true,
		},
		IsSporkActive: func(id types.SporkId) bool {
			return id == types.Libp2pSpork
		},
	})
	if err != nil {
		t.Fatal(err)
	}
	if err := swDirect.Start(ctx); err != nil {
		t.Fatal(err)
	}
	if swDirect.ActiveBackend() != ModeLibp2p {
		t.Fatalf("expected direct libp2p start, got %q", swDirect.ActiveBackend())
	}
	if err := swDirect.Stop(); err != nil {
		t.Fatal(err)
	}

	// Explicit "legacy" mode must stay on legacy even when Libp2pSpork is active!
	swLegacyOnly, err := NewServer(Config{
		Key:     mustKey(t),
		Backend: ModeLegacy,
		Legacy: legacy.ServerConfig{
			ListenAddr:  "127.0.0.1:0",
			NoDiscovery: true,
		},
		IsSporkActive: func(id types.SporkId) bool {
			return id == types.Libp2pSpork
		},
		PollInterval: 10 * time.Millisecond,
	})
	if err != nil {
		t.Fatal(err)
	}
	if err := swLegacyOnly.Start(ctx); err != nil {
		t.Fatal(err)
	}
	time.Sleep(50 * time.Millisecond)
	if swLegacyOnly.ActiveBackend() != ModeLegacy {
		t.Fatalf("explicit legacy mode swapped unexpectedly to %q", swLegacyOnly.ActiveBackend())
	}
	if err := swLegacyOnly.Stop(); err != nil {
		t.Fatal(err)
	}

	// Stop during a long swap retry backoff (60s) must return immediately without hanging!
	var retrying atomic.Bool
	swBackoff, err := NewServer(Config{
		Key:     mustKey(t),
		Backend: ModeAuto,
		Legacy: legacy.ServerConfig{
			ListenAddr:  "127.0.0.1:0",
			NoDiscovery: true,
		},
		IsSporkActive: func(id types.SporkId) bool {
			return id == types.Libp2pSpork && retrying.Load()
		},
		PollInterval:  10 * time.Millisecond,
		SwapRetryBase: 60 * time.Second,
		SwapRetryMax:  60 * time.Second,
		NewLibp2p: func() (p2p.Server, error) {
			return nil, errors.New("always failing during backoff test")
		},
	})
	if err != nil {
		t.Fatal(err)
	}
	if err := swBackoff.Start(ctx); err != nil {
		t.Fatal(err)
	}
	retrying.Store(true)
	time.Sleep(40 * time.Millisecond)

	startStop := time.Now()
	if err := swBackoff.Stop(); err != nil {
		t.Fatalf("swBackoff.Stop: %v", err)
	}
	if elapsed := time.Since(startStop); elapsed > 2*time.Second {
		t.Fatalf("Stop() during 60s swap backoff took %v (expected immediate cancel)", elapsed)
	}
}

func TestBuildCutoverBootstrapPeersInboundOutboundAndSeeders(t *testing.T) {
	t.Parallel()
	selfKey := mustKey(t)
	outKey := mustKey(t)
	inKey := mustKey(t)
	seedKey := mustKey(t)

	outPID, err := libp2p.PeerIDFromNodeID(outKey.NodeID())
	if err != nil {
		t.Fatal(err)
	}
	inPID, err := libp2p.PeerIDFromNodeID(inKey.NodeID())
	if err != nil {
		t.Fatal(err)
	}
	seedPID, err := libp2p.PeerIDFromNodeID(seedKey.NodeID())
	if err != nil {
		t.Fatal(err)
	}

	peers := []p2p.PeerInfo{
		// Outbound peer: RemoteAddr TCP port is the dialable listen port (35995)
		{
			ID:         outKey.NodeID(),
			RemoteAddr: "198.51.100.10:35995",
			ListenPort: 35995,
			Inbound:    false,
		},
		// Inbound peer: RemoteAddr has client's ephemeral TCP port (59123), ListenPort has advertised 35996!
		{
			ID:         inKey.NodeID(),
			RemoteAddr: "203.0.113.20:59123",
			ListenPort: 35996,
			Inbound:    true,
		},
		// Self ID must be skipped
		{
			ID:         selfKey.NodeID(),
			RemoteAddr: "198.51.100.99:35995",
			ListenPort: 35995,
		},
	}

	seedEnode := fmt.Sprintf("enode://%s@192.0.2.33:35997", seedKey.NodeID().Hex())
	dupEnode := fmt.Sprintf("enode://%s@198.51.100.10:35995", outKey.NodeID().Hex())

	got := BuildCutoverBootstrapPeers(selfKey.NodeID(), peers, []string{seedEnode, dupEnode, "enode://bad"}, nil)
	want := []string{
		fmt.Sprintf("/ip4/198.51.100.10/tcp/35995/p2p/%s", outPID.String()),
		fmt.Sprintf("/ip4/203.0.113.20/tcp/35996/p2p/%s", inPID.String()),
		fmt.Sprintf("/ip4/192.0.2.33/tcp/35997/p2p/%s", seedPID.String()),
	}
	if len(got) != len(want) {
		t.Fatalf("BuildCutoverBootstrapPeers len = %d (%v), want %d (%v)", len(got), got, len(want), want)
	}
	for i := range want {
		if got[i] != want[i] {
			t.Fatalf("BuildCutoverBootstrapPeers[%d] = %q, want %q", i, got[i], want[i])
		}
	}
}

func TestSwitcherTwoNodeAutoReconnectAcrossSporkWithEmptyBootstrapPeers(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	keyA := mustKey(t)
	keyB := mustKey(t)
	addrA := freeLoopbackAddr(t)
	addrB := freeLoopbackAddr(t)

	var sporkActive atomic.Bool
	postSporkMsgOnB := make(chan p2p.Msg, 4)

	makeProto := func(isNodeA bool) p2p.Protocol {
		return p2p.Protocol{
			Name:    "eth",
			Version: 61,
			Length:  9,
			Run: func(peer p2p.Peer, rw p2p.MsgReadWriter) error {
				if isNodeA && sporkActive.Load() {
					_ = p2p.Send(rw, 0x10, []byte{0xc1, 0x99})
				}
				for {
					msg, err := rw.ReadMsg()
					if err != nil {
						return err
					}
					if !isNodeA && bytes.Equal(msg.Payload, []byte{0xc1, 0x99}) {
						select {
						case postSporkMsgOnB <- msg:
						default:
						}
					}
				}
			},
		}
	}

	// Neither swA nor swB has ANY Libp2p.BootstrapPeers configured!
	swA, err := NewServer(Config{
		Key:     keyA,
		Backend: ModeAuto,
		Legacy: legacy.ServerConfig{
			Key:         keyA,
			Name:        "sw-a",
			ListenAddr:  addrA,
			Protocols:   []p2p.Protocol{makeProto(true)},
			NoDiscovery: true,
		},
		Libp2p: libp2p.ServerConfig{
			Key:               keyA,
			Name:              "sw-a",
			ListenAddr:        addrA,
			Protocols:         []p2p.Protocol{makeProto(true)},
			MinConnectedPeers: 1,
			DialLoopInterval:  30 * time.Millisecond,
			DisableDHT:        true,
		},
		IsSporkActive: func(id types.SporkId) bool {
			return id == types.Libp2pSpork && sporkActive.Load()
		},
		PollInterval:  25 * time.Millisecond,
		SwapRetryBase: 20 * time.Millisecond,
		SwapRetryMax:  80 * time.Millisecond,
	})
	if err != nil {
		t.Fatal(err)
	}
	swB, err := NewServer(Config{
		Key:     keyB,
		Backend: ModeAuto,
		Legacy: legacy.ServerConfig{
			Key:         keyB,
			Name:        "sw-b",
			ListenAddr:  addrB,
			Protocols:   []p2p.Protocol{makeProto(false)},
			NoDiscovery: true,
		},
		Libp2p: libp2p.ServerConfig{
			Key:               keyB,
			Name:              "sw-b",
			ListenAddr:        addrB,
			Protocols:         []p2p.Protocol{makeProto(false)},
			MinConnectedPeers: 1,
			DialLoopInterval:  30 * time.Millisecond,
			DisableDHT:        true,
		},
		IsSporkActive: func(id types.SporkId) bool {
			return id == types.Libp2pSpork && sporkActive.Load()
		},
		PollInterval:  25 * time.Millisecond,
		SwapRetryBase: 20 * time.Millisecond,
		SwapRetryMax:  80 * time.Millisecond,
	})
	if err != nil {
		t.Fatal(err)
	}

	if err := swA.Start(ctx); err != nil {
		t.Fatal(err)
	}
	defer swA.Stop()
	if err := swB.Start(ctx); err != nil {
		t.Fatal(err)
	}
	defer swB.Stop()

	// Pre-spork: connect A -> B over Legacy DevP2P
	enodeB := fmt.Sprintf("enode://%s@%s", keyB.NodeID().Hex(), addrB)
	if err := swA.AddPeer(enodeB); err != nil {
		t.Fatalf("swA.AddPeer(B): %v", err)
	}
	deadline := time.Now().Add(5 * time.Second)
	for (swA.PeerCount() < 1 || swB.PeerCount() < 1) && time.Now().Before(deadline) {
		time.Sleep(15 * time.Millisecond)
	}
	if swA.PeerCount() != 1 || swB.PeerCount() != 1 {
		t.Fatalf("pre-spork peer counts = (%d, %d), want (1, 1)", swA.PeerCount(), swB.PeerCount())
	}

	// Activate Libp2pSpork WITHOUT any manual AddPeer call!
	// Both nodes must migrate their connected Legacy peer hints into Libp2p.BootstrapPeers,
	// swap to libp2p on the same ports, and automatically reconnect over /znn/eth/1!
	sporkActive.Store(true)

	select {
	case m := <-postSporkMsgOnB:
		if m.Code != 0x10 {
			t.Fatalf("unexpected post-spork msg code 0x%x", m.Code)
		}
	case <-time.After(8 * time.Second):
		t.Fatalf("timed out waiting for automatic post-spork libp2p reconnect & msg (A backend=%q peers=%d boot=%v; B backend=%q peers=%d boot=%v)",
			swA.ActiveBackend(), swA.PeerCount(), swA.BootstrapPeers(),
			swB.ActiveBackend(), swB.PeerCount(), swB.BootstrapPeers(),
		)
	}

	if swA.ActiveBackend() != ModeLibp2p || swB.ActiveBackend() != ModeLibp2p {
		t.Fatalf("backends = (%q, %q), want (%q, %q)", swA.ActiveBackend(), swB.ActiveBackend(), ModeLibp2p, ModeLibp2p)
	}
	pidB, _ := libp2p.PeerIDFromNodeID(keyB.NodeID())
	pidA, _ := libp2p.PeerIDFromNodeID(keyA.NodeID())
	if len(swA.BootstrapPeers()) == 0 || !strings.HasSuffix(swA.BootstrapPeers()[0], "/p2p/"+pidB.String()) {
		t.Fatalf("swA migrated BootstrapPeers = %v, expected peer B %s", swA.BootstrapPeers(), pidB)
	}
	if len(swB.BootstrapPeers()) == 0 || !strings.HasSuffix(swB.BootstrapPeers()[0], "/p2p/"+pidA.String()) {
		t.Fatalf("swB migrated BootstrapPeers = %v, expected inbound peer A's listen port & ID %s", swB.BootstrapPeers(), pidA)
	}
}
