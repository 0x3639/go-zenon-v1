package libp2p_test

import (
	"bytes"
	"context"
	"sync/atomic"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/p2p/legacy"
	"github.com/0x3639/go-zenon-v1/internal/p2p/libp2p"
	"github.com/0x3639/go-zenon-v1/internal/p2p/libp2p/tlspq"
	"github.com/0x3639/go-zenon-v1/internal/p2p/switcher"
	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
	"github.com/libp2p/go-libp2p/core/peer"
)

func TestLibp2pPurePQTransportExchangeAndNoiseRejection(t *testing.T) {
	t.Parallel()

	pqA, err := p2p.GeneratePQPrivateKey()
	if err != nil {
		t.Fatalf("GeneratePQPrivateKey A: %v", err)
	}
	pqB, err := p2p.GeneratePQPrivateKey()
	if err != nil {
		t.Fatalf("GeneratePQPrivateKey B: %v", err)
	}
	secpC, err := p2p.GeneratePrivateKey()
	if err != nil {
		t.Fatalf("GeneratePrivateKey C: %v", err)
	}

	gotMsg := make(chan []byte, 2)
	proto := p2p.Protocol{
		Name:    "eth",
		Version: 61,
		Length:  16,
		Run: func(peer p2p.Peer, rw p2p.MsgReadWriter) error {
			if !peer.ID().IsPQNodeID() {
				t.Errorf("peer %s is not a PQNodeID", peer.ID())
			}
			if !peer.Inbound() {
				if err := p2p.Send(rw, 0x10, []byte("pq-block-gossip")); err != nil {
					return err
				}
			}
			for {
				msg, err := rw.ReadMsg()
				if err != nil {
					return err
				}
				select {
				case gotMsg <- msg.Payload:
				default:
				}
			}
		},
	}

	ctx, cancel := context.WithTimeout(context.Background(), 15*time.Second)
	defer cancel()

	srvA, err := libp2p.NewServer(libp2p.ServerConfig{
		PQKey:             pqA,
		UsePQIdentity:     true,
		RequirePQSecurity: true,
		ReadQueueByteCap:  64 << 20,
		ListenAddr:        "127.0.0.1:0",
		Protocols:         []p2p.Protocol{proto},
		DisableDHT:        true,
	})
	if err != nil {
		t.Fatalf("NewServer A: %v", err)
	}
	if err := srvA.Start(ctx); err != nil {
		t.Fatalf("srvA.Start: %v", err)
	}
	defer func() { _ = srvA.Stop() }()

	if srvA.SelfID() != pqA.NodeID() || !srvA.SelfID().IsPQNodeID() {
		t.Fatalf("srvA.SelfID() = %s, want PQNodeID %s", srvA.SelfID(), pqA.NodeID())
	}

	srvB, err := libp2p.NewServer(libp2p.ServerConfig{
		PQKey:             pqB,
		UsePQIdentity:     true,
		RequirePQSecurity: true,
		ListenAddr:        "127.0.0.1:0",
		Protocols:         []p2p.Protocol{proto},
		BootstrapPeers:    []string{srvA.ListenAddr()},
		DisableDHT:        true,
	})
	if err != nil {
		t.Fatalf("NewServer B: %v", err)
	}
	if err := srvB.Start(ctx); err != nil {
		t.Fatalf("srvB.Start: %v", err)
	}
	defer func() { _ = srvB.Stop() }()

	select {
	case payload := <-gotMsg:
		if !bytes.Equal(payload, []byte("pq-block-gossip")) {
			t.Fatalf("payload = %q, want pq-block-gossip", payload)
		}
	case <-ctx.Done():
		t.Fatalf("timed out waiting for pure-PQ /znn/tls-pq/1.0.0 peer message")
	}

	// Verify connection security on active host connection is strictly /znn/tls-pq/1.0.0.
	conns := srvB.Host().Network().ConnsToPeer(srvA.PeerID())
	if len(conns) == 0 || conns[0].ConnState().Security != tlspq.ProtocolID {
		t.Fatalf("srvB->srvA security = %v, want %q", conns, tlspq.ProtocolID)
	}

	// Classical Noise-only node C MUST NOT be able to connect to pure-PQ node A.
	srvC, err := libp2p.NewServer(libp2p.ServerConfig{
		Key:        secpC,
		ListenAddr: "127.0.0.1:0",
		Protocols:  []p2p.Protocol{proto},
		DisableDHT: true,
	})
	if err != nil {
		t.Fatalf("NewServer C: %v", err)
	}
	if err := srvC.Start(ctx); err != nil {
		t.Fatalf("srvC.Start: %v", err)
	}
	defer func() { _ = srvC.Stop() }()

	// Pure-PQ server A rejects AddPeer with classical Secp256k1 multiaddr immediately.
	if err := srvA.AddPeer(srvC.ListenAddr()); err == nil {
		t.Fatalf("pure-PQ server unexpectedly accepted classical Secp256k1 AddPeer multiaddr")
	}
	// Classical Noise-only server C dialing A's multiaddr directly via Host.Connect must fail security negotiation.
	aiA, err := peer.AddrInfoFromString(srvA.ListenAddr())
	if err != nil {
		t.Fatalf("AddrInfoFromString(srvA): %v", err)
	}
	dialCtx, dialCancel := context.WithTimeout(ctx, 3*time.Second)
	err = srvC.Host().Connect(dialCtx, *aiA)
	dialCancel()
	if err == nil {
		t.Fatalf("Noise-only host C unexpectedly completed Host.Connect to pure-PQ server A")
	}
	mappedPID, err := libp2p.PeerIDFromAnyNodeID(srvA.SelfID())
	if err != nil || mappedPID != srvA.PeerID() {
		t.Fatalf("PeerIDFromAnyNodeID mismatch: %v != %v (err=%v)", mappedPID, srvA.PeerID(), err)
	}
	if srvA.PeerCount() != 1 {
		t.Fatalf("srvA.PeerCount() = %d, want 1 (only srvB)", srvA.PeerCount())
	}
}

func TestSwitcherLiveCutoverToPurePQAtSpork14Sunset(t *testing.T) {
	t.Parallel()

	secpKey, err := p2p.GeneratePrivateKey()
	if err != nil {
		t.Fatalf("GeneratePrivateKey: %v", err)
	}
	pqKey, err := p2p.GeneratePQPrivateKey()
	if err != nil {
		t.Fatalf("GeneratePQPrivateKey: %v", err)
	}

	var libp2pActive atomic.Bool
	var sunsetActive atomic.Bool
	isSporkActive := func(id types.SporkId) bool {
		switch id {
		case types.Libp2pSpork:
			return libp2pActive.Load()
		case types.LegacyCryptoSunsetSpork:
			return sunsetActive.Load()
		default:
			return false
		}
	}

	ctx, cancel := context.WithTimeout(context.Background(), 15*time.Second)
	defer cancel()

	// ModeLegacy MUST fail closed if LegacyCryptoSunsetSpork is already active at Start.
	sunsetActive.Store(true)
	refusedSw, err := switcher.NewServer(switcher.Config{
		Key:           secpKey,
		PQKey:         pqKey,
		Backend:       switcher.ModeLegacy,
		IsSporkActive: isSporkActive,
	})
	if err != nil {
		t.Fatalf("switcher.NewServer legacy: %v", err)
	}
	if err := refusedSw.Start(ctx); err == nil {
		_ = refusedSw.Stop()
		t.Fatalf("expected ModeLegacy Start to fail when LegacyCryptoSunsetSpork is active")
	}

	// Reset sporks to Phase 0 -> start in Legacy -> activate Libp2pSpork -> activate LegacyCryptoSunsetSpork!
	sunsetActive.Store(false)
	libp2pActive.Store(false)

	sw, err := switcher.NewServer(switcher.Config{
		Key:     secpKey,
		PQKey:   pqKey,
		Backend: switcher.ModeAuto,
		Legacy: legacy.ServerConfig{
			Key:         secpKey,
			ListenAddr:  "127.0.0.1:0",
			NoDiscovery: true,
		},
		Libp2p: libp2p.ServerConfig{
			Key:        secpKey,
			PQKey:      pqKey,
			ListenAddr: "127.0.0.1:0",
			DisableDHT: true,
		},
		IsSporkActive: isSporkActive,
		PollInterval:  25 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("switcher.NewServer auto: %v", err)
	}
	if err := sw.Start(ctx); err != nil {
		t.Fatalf("sw.Start: %v", err)
	}
	defer func() { _ = sw.Stop() }()

	if sw.ActiveBackend() != switcher.ModeLegacy || sw.IsPQOnlyActive() {
		t.Fatalf("initial state: backend=%q pqOnly=%v", sw.ActiveBackend(), sw.IsPQOnlyActive())
	}
	if sw.SelfID() != secpKey.NodeID() {
		t.Fatalf("initial SelfID = %s, want classical %s", sw.SelfID(), secpKey.NodeID())
	}

	// Step 1: Activate Libp2pSpork -> hybrid libp2p backend.
	libp2pActive.Store(true)
	deadline := time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) {
		if sw.ActiveBackend() == switcher.ModeLibp2p {
			break
		}
		time.Sleep(20 * time.Millisecond)
	}
	if sw.ActiveBackend() != switcher.ModeLibp2p || sw.IsPQOnlyActive() {
		t.Fatalf("after Libp2pSpork: backend=%q pqOnly=%v", sw.ActiveBackend(), sw.IsPQOnlyActive())
	}

	// Step 2: Activate Spork #14 (LegacyCryptoSunsetSpork) -> pure-PQ /znn/tls-pq/1.0.0 cutover!
	sunsetActive.Store(true)
	deadline = time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) {
		if sw.IsPQOnlyActive() {
			break
		}
		time.Sleep(20 * time.Millisecond)
	}
	if !sw.IsPQOnlyActive() || sw.ActiveBackend() != switcher.ModeLibp2p {
		t.Fatalf("after LegacyCryptoSunsetSpork: backend=%q pqOnly=%v", sw.ActiveBackend(), sw.IsPQOnlyActive())
	}
	if sw.SelfID() != pqKey.NodeID() || !sw.SelfID().IsPQNodeID() {
		t.Fatalf("post-sunset SelfID = %s, want PQNodeID %s", sw.SelfID(), pqKey.NodeID())
	}
}

func TestSwitcherThreeNodeMeshPreservesConnectivityAcrossSpork14Cutover(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(context.Background(), 25*time.Second)
	defer cancel()

	var sunsetActive atomic.Bool
	isSporkActive := func(id types.SporkId) bool {
		switch id {
		case types.Libp2pSpork:
			return true
		case types.LegacyCryptoSunsetSpork:
			return sunsetActive.Load()
		default:
			return false
		}
	}

	idleProto := p2p.Protocol{
		Name:    "eth",
		Version: 61,
		Length:  16,
		Run: func(_ p2p.Peer, rw p2p.MsgReadWriter) error {
			for {
				if _, err := rw.ReadMsg(); err != nil {
					return err
				}
			}
		},
	}

	const numNodes = 3
	nodes := make([]*switcher.SwitcherServer, numNodes)
	pqKeys := make([]*p2p.PQPrivateKey, numNodes)
	polls := []time.Duration{20 * time.Millisecond, 35 * time.Millisecond, 50 * time.Millisecond}

	for i := 0; i < numNodes; i++ {
		secpK, err := p2p.GeneratePrivateKey()
		if err != nil {
			t.Fatalf("GeneratePrivateKey %d: %v", i, err)
		}
		pqK, err := p2p.GeneratePQPrivateKey()
		if err != nil {
			t.Fatalf("GeneratePQPrivateKey %d: %v", i, err)
		}
		pqKeys[i] = pqK

		var boot []string
		for j := 0; j < i; j++ {
			boot = append(boot, nodes[j].ListenAddr())
		}
		sw, err := switcher.NewServer(switcher.Config{
			Key:     secpK,
			PQKey:   pqK,
			Backend: switcher.ModeAuto,
			Libp2p: libp2p.ServerConfig{
				Key:              secpK,
				PQKey:            pqK,
				ListenAddr:       "127.0.0.1:0",
				Protocols:        []p2p.Protocol{idleProto},
				BootstrapPeers:   boot,
				DialLoopInterval: 100 * time.Millisecond,
				PeerDBEngine:     storage.NewMemEngine(),
				DisableDHT:       true,
			},
			IsSporkActive: isSporkActive,
			PollInterval:  polls[i],
			SwapRetryBase: 25 * time.Millisecond,
			SwapRetryMax:  150 * time.Millisecond,
		})
		if err != nil {
			t.Fatalf("switcher.NewServer %d: %v", i, err)
		}
		if err := sw.Start(ctx); err != nil {
			t.Fatalf("sw[%d].Start: %v", i, err)
		}
		nodes[i] = sw
		defer func(s *switcher.SwitcherServer) { _ = s.Stop() }(sw)
	}

	// Wait for full 3-node hybrid mesh (PeerCount() == 2 on every node) before Spork #14.
	waitMesh := func(stage string) {
		t.Helper()
		deadline := time.Now().Add(10 * time.Second)
		for time.Now().Before(deadline) {
			ok := true
			for i, sw := range nodes {
				if sw.PeerCount() != numNodes-1 {
					ok = false
					break
				}
				if stage == "post-sunset" && (!sw.IsPQOnlyActive() || sw.SelfID() != pqKeys[i].NodeID()) {
					ok = false
					break
				}
			}
			if ok {
				return
			}
			time.Sleep(30 * time.Millisecond)
		}
		for i, sw := range nodes {
			t.Logf("%s node[%d]: backend=%q pqOnly=%v peers=%d self=%s",
				stage, i, sw.ActiveBackend(), sw.IsPQOnlyActive(), sw.PeerCount(), sw.SelfID())
		}
		t.Fatalf("3-node mesh failed to converge at stage %s", stage)
	}

	waitMesh("pre-sunset")

	// Verify pre-sunset hybrid peers authenticated each other's PQID over /znn/tls-pq/1.0.0.
	for i, sw := range nodes {
		for _, pi := range sw.Peers() {
			if !pi.PQID.IsPQNodeID() {
				t.Fatalf("pre-sunset node[%d] peer %s missing authenticated PQID", i, pi.ID)
			}
		}
	}

	// Activate Spork #14 live with staggered poll intervals and NO manual AddPeer calls!
	sunsetActive.Store(true)
	waitMesh("post-sunset")
}

func TestSwitcherForcedLegacyModeShutsDownOnLiveSpork14Sunset(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()

	secpK, err := p2p.GeneratePrivateKey()
	if err != nil {
		t.Fatalf("GeneratePrivateKey: %v", err)
	}
	var libp2pActive, sunsetActive atomic.Bool
	sw, err := switcher.NewServer(switcher.Config{
		Key:     secpK,
		Backend: switcher.ModeLegacy,
		Legacy: legacy.ServerConfig{
			Key:         secpK,
			ListenAddr:  "127.0.0.1:0",
			NoDiscovery: true,
		},
		IsSporkActive: func(id types.SporkId) bool {
			if id == types.Libp2pSpork {
				return libp2pActive.Load()
			}
			if id == types.LegacyCryptoSunsetSpork {
				return sunsetActive.Load()
			}
			return false
		},
		PollInterval: 20 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("switcher.NewServer: %v", err)
	}
	if err := sw.Start(ctx); err != nil {
		t.Fatalf("sw.Start: %v", err)
	}
	defer func() { _ = sw.Stop() }()

	// Libp2pSpork alone MUST NOT cut over an operator-forced ModeLegacy node.
	libp2pActive.Store(true)
	time.Sleep(80 * time.Millisecond)
	if sw.ActiveBackend() != switcher.ModeLegacy {
		t.Fatalf("ModeLegacy unexpectedly switched on Libp2pSpork: %q", sw.ActiveBackend())
	}

	// LegacyCryptoSunsetSpork (Spork #14) MUST shut down Legacy RLPx fail-closed!
	sunsetActive.Store(true)
	deadline := time.Now().Add(3 * time.Second)
	for time.Now().Before(deadline) {
		if sw.IsPQOnlyActive() && sw.ActiveBackend() == "" {
			break
		}
		time.Sleep(20 * time.Millisecond)
	}
	if !sw.IsPQOnlyActive() || sw.ActiveBackend() != "" {
		t.Fatalf("forced ModeLegacy failed to shut down after Spork #14: backend=%q pqOnly=%v", sw.ActiveBackend(), sw.IsPQOnlyActive())
	}

	// Forced ModeLegacy WITH a PQKey present MUST ALSO shut down RLPx fail-closed at Spork #14 (R2-L6)!
	sunsetActive.Store(false)
	pqK, _ := p2p.GeneratePQPrivateKey()
	swWithPQ, err := switcher.NewServer(switcher.Config{
		Key:     secpK,
		PQKey:   pqK,
		Backend: switcher.ModeLegacy,
		Legacy: legacy.ServerConfig{
			Key:         secpK,
			ListenAddr:  "127.0.0.1:0",
			NoDiscovery: true,
		},
		IsSporkActive: func(id types.SporkId) bool {
			return id == types.LegacyCryptoSunsetSpork && sunsetActive.Load()
		},
		PollInterval: 20 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("switcher.NewServer ModeLegacy+PQKey: %v", err)
	}
	if err := swWithPQ.Start(ctx); err != nil {
		t.Fatalf("swWithPQ.Start: %v", err)
	}
	defer func() { _ = swWithPQ.Stop() }()
	sunsetActive.Store(true)
	deadline = time.Now().Add(3 * time.Second)
	for time.Now().Before(deadline) {
		if swWithPQ.IsPQOnlyActive() && swWithPQ.ActiveBackend() == "" {
			return
		}
		time.Sleep(20 * time.Millisecond)
	}
	t.Fatalf("forced ModeLegacy with PQKey failed to shut down after Spork #14: backend=%q pqOnly=%v", swWithPQ.ActiveBackend(), swWithPQ.IsPQOnlyActive())
}

func TestPQCutoverIsolatedPathsPQSeedersLaggingSyncAndWildcardHost(t *testing.T) {
	t.Parallel()

	ctx, cancel := context.WithTimeout(context.Background(), 25*time.Second)
	defer cancel()

	idleProto := p2p.Protocol{
		Name:    "eth",
		Version: 61,
		Length:  16,
		Run: func(_ p2p.Peer, rw p2p.MsgReadWriter) error {
			for {
				if _, err := rw.ReadMsg(); err != nil {
					return err
				}
			}
		},
	}

	// 1. Test BuildPQCutoverDialHints + RecentPeers + inbound ListenPort + LUP-179 non-exemption
	//    WITHOUT PeerDBEngine (PeerDBEngine == nil, killing hints-only mutants, R2-L6)
	//    AND verify wildcard host "0.0.0.0:0" is preserved across cutover (R2-M2)!
	secp1, _ := p2p.GeneratePrivateKey()
	pq1, _ := p2p.GeneratePQPrivateKey()
	secp2, _ := p2p.GeneratePrivateKey()
	pq2, _ := p2p.GeneratePQPrivateKey()

	var sunset1 atomic.Bool
	sw1, err := switcher.NewServer(switcher.Config{
		Key:     secp1,
		PQKey:   pq1,
		Backend: switcher.ModeAuto,
		Libp2p: libp2p.ServerConfig{
			Key:              secp1,
			PQKey:            pq1,
			ListenAddr:       "0.0.0.0:0",
			Protocols:        []p2p.Protocol{idleProto},
			DialLoopInterval: 80 * time.Millisecond,
			PeerDBEngine:     nil, // strictly NO persistent PeerDB!
			DisableDHT:       true,
		},
		IsSporkActive: func(id types.SporkId) bool {
			if id == types.Libp2pSpork {
				return true
			}
			return id == types.LegacyCryptoSunsetSpork && sunset1.Load()
		},
		PollInterval:  20 * time.Millisecond,
		SwapRetryBase: 20 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("sw1 NewServer: %v", err)
	}
	if err := sw1.Start(ctx); err != nil {
		t.Fatalf("sw1.Start: %v", err)
	}
	defer func() { _ = sw1.Stop() }()

	// Peer 2 dials INBOUND into sw1 (so sw1 only learns Peer 2's ListenPort from ProtoHandshake!),
	// then disconnects BEFORE sw1 cuts over so sw1 MUST rely on RecentPeers(2m) + inbound ListenPort!
	var sunset2 atomic.Bool
	sw2, err := switcher.NewServer(switcher.Config{
		Key:     secp2,
		PQKey:   pq2,
		Backend: switcher.ModeAuto,
		Libp2p: libp2p.ServerConfig{
			Key:            secp2,
			PQKey:          pq2,
			ListenAddr:     "0.0.0.0:0",
			Protocols:      []p2p.Protocol{idleProto},
			BootstrapPeers: []string{sw1.ListenAddr()},
			PeerDBEngine:   nil,
			DisableDHT:     true,
		},
		IsSporkActive: func(id types.SporkId) bool {
			if id == types.Libp2pSpork {
				return true
			}
			return id == types.LegacyCryptoSunsetSpork && sunset2.Load()
		},
		PollInterval:  20 * time.Millisecond,
		SwapRetryBase: 20 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("sw2 NewServer: %v", err)
	}
	if err := sw2.Start(ctx); err != nil {
		t.Fatalf("sw2.Start: %v", err)
	}
	defer func() { _ = sw2.Stop() }()

	deadline := time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) && sw1.PeerCount() == 0 {
		time.Sleep(20 * time.Millisecond)
	}
	if sw1.PeerCount() != 1 {
		t.Fatalf("pre-cutover sw1.PeerCount() = %d, want 1", sw1.PeerCount())
	}

	// Cut over sw2 FIRST (disconnecting from sw1 so sw2 moves into sw1's RecentPeers!),
	// then cut over sw1 120ms later (sw2 has no PQ hint to sw1's PQ ID except sw1 dialing sw2 via RecentPeers + inbound ListenPort!).
	sunset2.Store(true)
	deadline = time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) && !sw2.IsPQOnlyActive() {
		time.Sleep(20 * time.Millisecond)
	}
	time.Sleep(80 * time.Millisecond)
	sunset1.Store(true)

	deadline = time.Now().Add(6 * time.Second)
	for time.Now().Before(deadline) {
		if sw1.IsPQOnlyActive() && sw2.IsPQOnlyActive() && sw1.PeerCount() == 1 && sw2.PeerCount() == 1 {
			break
		}
		time.Sleep(25 * time.Millisecond)
	}
	if !sw1.IsPQOnlyActive() || sw1.PeerCount() != 1 {
		t.Fatalf("hints-only RecentPeers+inbound ListenPort cutover failed: pqOnly=%v peers=%d hints=%v",
			sw1.IsPQOnlyActive(), sw1.PeerCount(), sw1.DialHints())
	}
	// Migrated PQ hints MUST stay in DialHints and NEVER join BootstrapPeers (LUP-179)!
	if len(sw1.BootstrapPeers()) != 0 || len(sw1.DialHints()) == 0 {
		t.Fatalf("expected PQ hints in DialHints only (not BootstrapPeers): boot=%v hints=%v", sw1.BootstrapPeers(), sw1.DialHints())
	}

	// 2. Test PeerDB PQ upsert ON ITS OWN (fresh server post-restart with empty DialHints/BootstrapPeers, R2-L6)
	//    AND verify hybrid maintain loop does NOT accumulate PeerDB failCount on connected PQ alias (R2-L1)!
	dbEng := storage.NewMemEngine()
	secp3, _ := p2p.GeneratePrivateKey()
	pq3, _ := p2p.GeneratePQPrivateKey()
	srv3Hybrid, err := libp2p.NewServer(libp2p.ServerConfig{
		Key:               secp3,
		PQKey:             pq3,
		ListenAddr:        "127.0.0.1:0",
		Protocols:         []p2p.Protocol{idleProto},
		MinConnectedPeers: 8, // keep an outbound deficit so maintainPeersOnce runs!
		DialLoopInterval:  60 * time.Millisecond,
		PeerDBEngine:      dbEng,
		DisableDHT:        true,
	})
	if err != nil {
		t.Fatalf("srv3Hybrid NewServer: %v", err)
	}
	secp4, _ := p2p.GeneratePrivateKey()
	pq4, _ := p2p.GeneratePQPrivateKey()
	srv4Hybrid, err := libp2p.NewServer(libp2p.ServerConfig{
		Key:        secp4,
		PQKey:      pq4,
		ListenAddr: "127.0.0.1:0",
		Protocols:  []p2p.Protocol{idleProto},
		DisableDHT: true,
	})
	if err != nil {
		t.Fatalf("srv4Hybrid NewServer: %v", err)
	}
	if err := srv4Hybrid.Start(ctx); err != nil {
		t.Fatalf("srv4Hybrid.Start: %v", err)
	}
	srv4Bound := srv4Hybrid.ListenAddr()
	_, srv4Port, _ := libp2p.ExtractRemoteIPPort(srv4Bound)
	if err := srv3Hybrid.Start(ctx); err != nil {
		_ = srv4Hybrid.Stop()
		t.Fatalf("srv3Hybrid.Start: %v", err)
	}
	if err := srv3Hybrid.AddPeer(srv4Bound); err != nil {
		t.Fatalf("srv3Hybrid.AddPeer: %v", err)
	}
	deadline = time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) && srv3Hybrid.PeerCount() == 0 {
		time.Sleep(20 * time.Millisecond)
	}
	// Let several maintainPeersOnce ticks run under outbound deficit -> PQ alias FailCount MUST stay 0 (R2-L1)!
	time.Sleep(220 * time.Millisecond)
	pq4PID := srv4Hybrid.PQPeerID()
	rec4, ok := srv3Hybrid.PeerDB().Get(pq4PID)
	if !ok || rec4.FailCount != 0 {
		_ = srv3Hybrid.Stop()
		_ = srv4Hybrid.Stop()
		t.Fatalf("PeerDB PQ record = (ok=%v failCount=%d), want ok=true failCount=0", ok, rec4.FailCount)
	}
	_ = srv3Hybrid.Stop()
	_ = srv4Hybrid.Stop()

	// Restart Peer 4 in pure-PQ mode on the SAME port, and boot Peer 3 in pure-PQ mode with ONLY dbEng (zero BootstrapPeers, zero DialHints)!
	srv4Pure, err := libp2p.NewServer(libp2p.ServerConfig{
		PQKey:             pq4,
		UsePQIdentity:     true,
		RequirePQSecurity: true,
		ReadQueueByteCap:  1024, // clamped to >= p2p.MaxMsgSize (R2-L6)
		ListenAddr:        "127.0.0.1:" + itoaPort(srv4Port),
		Protocols:         []p2p.Protocol{idleProto},
		DisableDHT:        true,
	})
	if err != nil {
		t.Fatalf("srv4Pure NewServer: %v", err)
	}
	if srv4Pure.EffectiveReadQueueByteCap() != int64(p2p.MaxMsgSize) {
		t.Fatalf("EffectiveReadQueueByteCap = %d, want clamped %d", srv4Pure.EffectiveReadQueueByteCap(), p2p.MaxMsgSize)
	}
	if err := srv4Pure.Start(ctx); err != nil {
		t.Fatalf("srv4Pure.Start: %v", err)
	}
	defer func() { _ = srv4Pure.Stop() }()

	srv3Pure, err := libp2p.NewServer(libp2p.ServerConfig{
		PQKey:             pq3,
		UsePQIdentity:     true,
		RequirePQSecurity: true,
		ListenAddr:        "127.0.0.1:0",
		Protocols:         []p2p.Protocol{idleProto},
		PeerDBEngine:      dbEng, // ONLY PeerDB PQ upsert can connect srv3Pure -> srv4Pure!
		DisableDHT:        true,
	})
	if err != nil {
		t.Fatalf("srv3Pure NewServer: %v", err)
	}
	if err := srv3Pure.Start(ctx); err != nil {
		t.Fatalf("srv3Pure.Start: %v", err)
	}
	defer func() { _ = srv3Pure.Stop() }()

	deadline = time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) && srv3Pure.PeerCount() == 0 {
		time.Sleep(20 * time.Millisecond)
	}
	if srv3Pure.PeerCount() != 1 {
		t.Fatalf("PeerDB-only PQ seed failed to connect post-sunset: peers=%d", srv3Pure.PeerCount())
	}

	// 3. Test UsePQIdentity pre-sunset merging PQSeeders (R2-M1) AND lagging pre-sunset hybrid node
	//    connecting to a post-sunset pure-PQ peer via AddPeer(pqListenAddr) (R2-L3)
	//    AND missing-PQKey shutdown at Spork #14 (R2-L6)!
	pq5, _ := p2p.GeneratePQPrivateKey()
	secp5, _ := p2p.GeneratePrivateKey()
	sw5UsePQ, err := switcher.NewServer(switcher.Config{
		Key:       secp5,
		PQKey:     pq5,
		Backend:   switcher.ModeAuto, // fresh Genesis node with ModeAuto + UsePQIdentity + PQSeeders!
		PQSeeders: []string{srv4Pure.ListenAddr()},
		Libp2p: libp2p.ServerConfig{
			Key:           secp5,
			PQKey:         pq5,
			UsePQIdentity: true,
			ListenAddr:    "127.0.0.1:0",
			Protocols:     []p2p.Protocol{idleProto},
			DisableDHT:    true,
		},
	})
	if err != nil {
		t.Fatalf("sw5UsePQ NewServer: %v", err)
	}
	if err := sw5UsePQ.Start(ctx); err != nil {
		t.Fatalf("sw5UsePQ.Start: %v", err)
	}
	defer func() { _ = sw5UsePQ.Stop() }()
	deadline = time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) && sw5UsePQ.PeerCount() == 0 {
		time.Sleep(20 * time.Millisecond)
	}
	if sw5UsePQ.PeerCount() != 1 {
		t.Fatalf("UsePQIdentity node failed to bootstrap from PQSeeders pre-sunset: boot=%v", sw5UsePQ.BootstrapPeers())
	}

	// Lagging pre-sunset node with UsePQIdentity=true (RequirePQSecurity=false) connects to BOTH
	// post-sunset pure-PQ srv4Pure AND pre-sunset hybrid peers (R2-M1 / R2-L3 recovery path)!
	secpLag, _ := p2p.GeneratePrivateKey()
	pqLag, _ := p2p.GeneratePQPrivateKey()
	srvLag, err := libp2p.NewServer(libp2p.ServerConfig{
		Key:           secpLag,
		PQKey:         pqLag,
		UsePQIdentity: true,
		ListenAddr:    "127.0.0.1:0",
		Protocols:     []p2p.Protocol{idleProto},
		DisableDHT:    true,
	})
	if err != nil {
		t.Fatalf("srvLag NewServer: %v", err)
	}
	if err := srvLag.Start(ctx); err != nil {
		t.Fatalf("srvLag.Start: %v", err)
	}
	defer func() { _ = srvLag.Stop() }()
	if err := srvLag.AddPeer(srv4Pure.ListenAddr()); err != nil {
		t.Fatalf("srvLag.AddPeer(purePQ): %v", err)
	}
	deadline = time.Now().Add(5 * time.Second)
	for time.Now().Before(deadline) && srvLag.PeerCount() == 0 {
		time.Sleep(20 * time.Millisecond)
	}
	if srvLag.PeerCount() != 1 {
		t.Fatalf("lagging pre-sunset UsePQIdentity node failed to connect to post-sunset pure-PQ peer")
	}

	// Missing PQKey on ModeAuto libp2p node MUST shut down fail-closed when Spork #14 activates (R2-L6)!
	secpNoPQ, _ := p2p.GeneratePrivateKey()
	var sunsetNoPQ atomic.Bool
	swNoPQ, err := switcher.NewServer(switcher.Config{
		Key:     secpNoPQ,
		Backend: switcher.ModeLibp2p,
		Libp2p: libp2p.ServerConfig{
			Key:        secpNoPQ,
			ListenAddr: "127.0.0.1:0",
			DisableDHT: true,
		},
		IsSporkActive: func(id types.SporkId) bool {
			return id == types.LegacyCryptoSunsetSpork && sunsetNoPQ.Load()
		},
		PollInterval: 20 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("swNoPQ NewServer: %v", err)
	}
	if err := swNoPQ.Start(ctx); err != nil {
		t.Fatalf("swNoPQ.Start: %v", err)
	}
	defer func() { _ = swNoPQ.Stop() }()
	sunsetNoPQ.Store(true)
	deadline = time.Now().Add(3 * time.Second)
	for time.Now().Before(deadline) && (!swNoPQ.IsPQOnlyActive() || swNoPQ.ActiveBackend() != "") {
		time.Sleep(20 * time.Millisecond)
	}
	if !swNoPQ.IsPQOnlyActive() || swNoPQ.ActiveBackend() != "" {
		t.Fatalf("missing-PQKey switcher failed to shut down at Spork #14: backend=%q pqOnly=%v", swNoPQ.ActiveBackend(), swNoPQ.IsPQOnlyActive())
	}
}

func itoaPort(p uint16) string {
	var buf [6]byte
	i := len(buf)
	v := int(p)
	if v == 0 {
		return "0"
	}
	for v > 0 {
		i--
		buf[i] = byte('0' + v%10)
		v /= 10
	}
	return string(buf[i:])
}
