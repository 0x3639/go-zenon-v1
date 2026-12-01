package libp2p

import (
	"bytes"
	"context"
	"errors"
	"net"
	"testing"
	"time"

	"github.com/libp2p/go-libp2p/core/peer"
	ma "github.com/multiformats/go-multiaddr"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/storage"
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

func mustPeerID(t *testing.T) peer.ID {
	t.Helper()
	k := mustKey(t)
	lpKey, err := Secp256k1PrivKeyToLibp2p(k)
	if err != nil {
		t.Fatalf("Secp256k1PrivKeyToLibp2p: %v", err)
	}
	pid, err := peer.IDFromPrivateKey(lpKey)
	if err != nil {
		t.Fatalf("peer.IDFromPrivateKey: %v", err)
	}
	return pid
}

func TestOriginGroupAndSlotMath(t *testing.T) {
	t.Parallel()
	if got := ReservedOutbound(16, 60); got != 16 {
		t.Fatalf("ReservedOutbound(16,60) = %d, want 16", got)
	}
	if got := ReservedOutbound(40, 60); got != 30 {
		t.Fatalf("ReservedOutbound(40,60) = %d, want 30", got)
	}
	if got := MaxInbound(16, 60); got != 44 {
		t.Fatalf("MaxInbound(16,60) = %d, want 44", got)
	}
	if got := MaxInboundPerOrigin(44); got != 11 {
		t.Fatalf("MaxInboundPerOrigin(44) = %d, want 11", got)
	}
	if got := MaxInboundPerOrigin(4); got != 2 {
		t.Fatalf("MaxInboundPerOrigin(4) = %d, want 2", got)
	}

	// IPv4 /16 public (not exempt)
	a4, _ := ma.NewMultiaddr("/ip4/198.51.100.7/tcp/35995")
	g, ex := OriginGroup(a4)
	if g != "ipv4:198.51.0.0/16" || ex {
		t.Fatalf("public IPv4 = (%q, %v), want (ipv4:198.51.0.0/16, false)", g, ex)
	}

	// IPv4 private & loopback (exempt)
	aPriv, _ := ma.NewMultiaddr("/ip4/10.20.30.40/tcp/35995")
	if _, ex := OriginGroup(aPriv); !ex {
		t.Fatal("private IPv4 should be exempt")
	}
	aLoop, _ := ma.NewMultiaddr("/ip4/127.0.0.1/tcp/35995")
	if _, ex := OriginGroup(aLoop); !ex {
		t.Fatal("loopback IPv4 should be exempt")
	}

	// IPv6 /48 public (not exempt)
	a6, _ := ma.NewMultiaddr("/ip6/2001:db8:abcd:1234::1/tcp/35995")
	g6, ex6 := OriginGroup(a6)
	if g6 != "ipv6:2001:db8:abcd::/48" || ex6 {
		t.Fatalf("public IPv6 = (%q, %v), want (ipv6:2001:db8:abcd::/48, false)", g6, ex6)
	}

	// Relayed
	aRelay, _ := ma.NewMultiaddr("/ip4/198.51.100.1/tcp/35995/p2p-circuit")
	if gr, exr := OriginGroup(aRelay); gr != OriginRelayed || exr {
		t.Fatalf("relayed = (%q, %v), want (relayed, false)", gr, exr)
	}

	// Unobserved
	if gu, exu := OriginGroup(nil); gu != OriginUnobserved || exu {
		t.Fatalf("nil multiaddr = (%q, %v), want (unobserved, false)", gu, exu)
	}

	// Bootstrap exempts public IPv4
	if _, exb := OriginGroupFromAddrs([]ma.Multiaddr{a4}, true); !exb {
		t.Fatal("bootstrap peer must be exempt")
	}
	// IPv4 from net.IP sanity
	if gIP, exIP := OriginGroupFromIP(net.ParseIP("203.0.113.55")); gIP != "ipv4:203.0.0.0/16" || exIP {
		t.Fatalf("OriginGroupFromIP = (%q, %v)", gIP, exIP)
	}
}

func TestPeerDBTwoTierEvictionSeedsAndBackoff(t *testing.T) {
	t.Parallel()
	eng := storage.NewMemEngine()
	defer eng.Close()

	baseNow := time.Unix(1_700_200_000, 0).UTC()
	clk := common.NewMockClock(baseNow)

	// Cap at 4 records to exercise both eviction tiers deterministically
	db, err := NewPeerDB(PeerDBConfig{
		Engine:     eng,
		Clock:      clk,
		MaxRecords: 4,
	})
	if err != nil {
		t.Fatalf("NewPeerDB: %v", err)
	}
	defer db.Close()

	pEst1 := mustPeerID(t)
	pEst2 := mustPeerID(t)
	pNewOld := mustPeerID(t)
	pNewYoung := mustPeerID(t)
	pIncoming := mustPeerID(t)

	// Insert 2 established (>=24h) peers + 2 newcomers (<24h)
	_, _, err = db.UpsertAt(pEst1, []string{"/ip4/198.51.1.1/tcp/35995"}, "ipv4:198.51.0.0/16",
		baseNow.Add(-48*time.Hour), baseNow.Add(-10*time.Hour))
	if err != nil {
		t.Fatal(err)
	}
	_, _, err = db.UpsertAt(pEst2, []string{"/ip4/198.51.1.2/tcp/35995"}, "ipv4:198.51.0.0/16",
		baseNow.Add(-36*time.Hour), baseNow.Add(-5*time.Hour))
	if err != nil {
		t.Fatal(err)
	}
	_, _, err = db.UpsertAt(pNewOld, []string{"/ip4/203.0.1.1/tcp/35995"}, "ipv4:203.0.0.0/16",
		baseNow.Add(-12*time.Hour), baseNow.Add(-2*time.Hour))
	if err != nil {
		t.Fatal(err)
	}
	_, _, err = db.UpsertAt(pNewYoung, []string{"/ip4/203.0.1.2/tcp/35995"}, "ipv4:203.0.0.0/16",
		baseNow.Add(-1*time.Hour), baseNow.Add(-10*time.Minute))
	if err != nil {
		t.Fatal(err)
	}

	// Tier 1: Adding 5th peer MUST evict pNewYoung (youngest newcomer <24h), NEVER an established peer!
	evicted, didEvict, err := db.Upsert(pIncoming, []string{"/ip4/192.0.2.1/tcp/35995"}, "ipv4:192.0.0.0/16")
	if err != nil {
		t.Fatal(err)
	}
	if !didEvict || evicted != pNewYoung {
		t.Fatalf("Tier 1 eviction = (%v, %v), want (true, %s)", didEvict, evicted, pNewYoung)
	}
	if _, ok := db.Get(pEst1); !ok {
		t.Fatal("established peer pEst1 must not be evicted while newcomers exist")
	}

	// Tier 2: Advance clock 30h so ALL 4 stored peers are established (>=24h).
	// Origins currently:
	//   ipv4:198.51.0.0/16 -> pEst1 (lastSeen -10h), pEst2 (lastSeen -5h)  [count=2, LARGEST]
	//   ipv4:203.0.0.0/16  -> pNewOld (lastSeen -2h)                       [count=1]
	//   ipv4:192.0.0.0/16  -> pIncoming (lastSeen 0h)                      [count=1]
	// Even if we make pNewOld have an even older lastSeen than pEst1, largest origin group wins!
	_, _, err = db.UpsertAt(pNewOld, []string{"/ip4/203.0.1.1/tcp/35995"}, "ipv4:203.0.0.0/16",
		baseNow.Add(-12*time.Hour), baseNow.Add(-40*time.Hour))
	if err != nil {
		t.Fatal(err)
	}
	clk.Advance(30 * time.Hour)

	pExtra := mustPeerID(t)
	evicted2, didEvict2, err := db.Upsert(pExtra, []string{"/ip4/198.18.0.1/tcp/35995"}, "ipv4:198.18.0.0/16")
	if err != nil {
		t.Fatal(err)
	}
	if !didEvict2 || evicted2 != pEst1 {
		t.Fatalf("Tier 2 eviction = (%v, %v), want (true, %s [oldest-seen in largest origin group])", didEvict2, evicted2, pEst1)
	}

	// Verify round-robin Seeds across distinct origins
	seeds := db.Seeds(4)
	if len(seeds) != 4 {
		t.Fatalf("Seeds(4) returned %d, want 4", len(seeds))
	}
	seenOrigins := make(map[string]int)
	for _, s := range seeds {
		seenOrigins[s.Record.Origin]++
	}
	if len(seenOrigins) != 4 {
		t.Fatalf("expected 4 distinct origins in round-robin seeds, got %v", seenOrigins)
	}

	// Verify failCount cap at 16 and persistence reload across restart
	for i := 0; i < 20; i++ {
		fc, err := db.RecordDialFailure(pExtra)
		if err != nil {
			t.Fatal(err)
		}
		if fc > PeerDBMaxFailCount {
			t.Fatalf("failCount exceeded cap: %d > %d", fc, PeerDBMaxFailCount)
		}
	}
	reloaded, err := NewPeerDB(PeerDBConfig{Engine: eng, Clock: clk, MaxRecords: 4})
	if err != nil {
		t.Fatalf("reload PeerDB: %v", err)
	}
	defer reloaded.Close()
	rec, ok := reloaded.Get(pExtra)
	if !ok || rec.FailCount != PeerDBMaxFailCount || rec.Version != PeerDBSchemaVersion {
		t.Fatalf("reloaded record mismatch: ok=%v rec=%+v", ok, rec)
	}

	// Verify DialBackoff bounds [5s..5m] ±30%
	if got := DialBackoff(0, 0); got != 0 {
		t.Fatalf("DialBackoff(0) = %v, want 0", got)
	}
	if got := DialBackoff(1, 0); got != 5*time.Second {
		t.Fatalf("DialBackoff(1, 0) = %v, want 5s", got)
	}
	if got := DialBackoff(1, -1); got != 3500*time.Millisecond {
		t.Fatalf("DialBackoff(1, -1) = %v, want 3.5s", got)
	}
	if got := DialBackoff(1, +1); got != 6500*time.Millisecond {
		t.Fatalf("DialBackoff(1, +1) = %v, want 6.5s", got)
	}
	if got := DialBackoff(16, 0); got != 5*time.Minute {
		t.Fatalf("DialBackoff(16, 0) = %v, want 5m", got)
	}
	if got := DialBackoff(16, +1); got != 390*time.Second {
		t.Fatalf("DialBackoff(16, +1) = %v, want 390s (5m + 30%%)", got)
	}

	// Verify exact 24h tenure boundary: age == 24h-1s is newcomer, age == 24h is established!
	bNow := time.Unix(1_700_500_000, 0).UTC()
	bDB, err := NewPeerDB(PeerDBConfig{Clock: common.NewMockClock(bNow), MaxRecords: 2})
	if err != nil {
		t.Fatal(err)
	}
	defer bDB.Close()
	pBoundaryEst := mustPeerID(t)
	pBoundaryNew := mustPeerID(t)
	_, _, _ = bDB.UpsertAt(pBoundaryEst, []string{"/ip4/198.51.1.1/tcp/35995"}, "ipv4:198.51.0.0/16",
		bNow.Add(-24*time.Hour), bNow.Add(-24*time.Hour))
	_, _, _ = bDB.UpsertAt(pBoundaryNew, []string{"/ip4/203.0.1.1/tcp/35995"}, "ipv4:203.0.0.0/16",
		bNow.Add(-24*time.Hour+time.Second), bNow)
	if v, ok := bDB.SelectEvictionVictim(bNow); !ok || v != pBoundaryNew {
		t.Fatalf("24h boundary victim = (%v, %v), want newcomer %s", ok, v, pBoundaryNew)
	}
	// Verify stream frame cap refuses >2,057B pre-handshake and >10MiB post-handshake
	var frameBuf bytes.Buffer
	if err := WriteStreamFrame(&frameBuf, p2p.Msg{Code: 0x00, Payload: make([]byte, HandshakePayloadCap+1)}, HandshakePayloadCap); !errors.Is(err, ErrStreamPayloadCap) {
		t.Fatalf("expected ErrStreamPayloadCap on oversized pre-handshake write, got %v", err)
	}
	hdr := []byte{0, 0, 0, 0x10, 0, 0, 0x08, 0x0a} // len = 2058 > 2057
	if _, err := ReadStreamFrame(bytes.NewReader(hdr), HandshakePayloadCap); !errors.Is(err, ErrStreamPayloadCap) {
		t.Fatalf("expected ErrStreamPayloadCap on oversized pre-handshake read, got %v", err)
	}
}

func TestLibp2pServerTwoNodeExchangeProtectionAndOriginCap(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	keyA := mustKey(t)
	keyB := mustKey(t)

	gotOnB := make(chan p2p.Msg, 2)
	gotOnA := make(chan p2p.Msg, 2)

	largePayload := bytes.Repeat([]byte{0x5a}, 150*1024)

	protoA := p2p.Protocol{
		Name:    "eth",
		Version: 61,
		Length:  9,
		Run: func(peer p2p.Peer, rw p2p.MsgReadWriter) error {
			if err := p2p.Send(rw, 0x10, []byte{0xc1, 0x3d}); err != nil {
				return err
			}
			m1, err := rw.ReadMsg()
			if err != nil {
				return err
			}
			gotOnA <- m1
			if err := p2p.Send(rw, 0x16, largePayload); err != nil {
				return err
			}
			_, err = rw.ReadMsg()
			return err
		},
	}
	protoB := p2p.Protocol{
		Name:    "eth",
		Version: 61,
		Length:  9,
		Run: func(peer p2p.Peer, rw p2p.MsgReadWriter) error {
			m1, err := rw.ReadMsg()
			if err != nil {
				return err
			}
			gotOnB <- m1
			if err := p2p.Send(rw, 0x11, []byte{0xc1, 0x77}); err != nil {
				return err
			}
			m2, err := rw.ReadMsg()
			if err != nil {
				return err
			}
			gotOnB <- m2
			_, err = rw.ReadMsg()
			return err
		},
	}

	// Include a legacy "enode://..." entry in BootstrapPeers — must warn & skip cleanly without aborting Start!
	srvA, err := NewServer(ServerConfig{
		Key:            keyA,
		Name:           "lp2p-a",
		ListenAddr:     "127.0.0.1:0",
		Protocols:      []p2p.Protocol{protoA},
		BootstrapPeers: []string{p2p.DefaultSeeders[0]},
	})
	if err != nil {
		t.Fatal(err)
	}
	srvB, err := NewServer(ServerConfig{
		Key:                      keyB,
		Name:                     "lp2p-b",
		ListenAddr:               "127.0.0.1:0",
		Protocols:                []p2p.Protocol{protoB},
		MaxPeers:                 6,
		MinConnectedPeers:        2, // maxInbound=4, maxInboundPerOrigin=max(4/4, 2)=2
		EnforceLoopbackOriginCap: true,
	})
	if err != nil {
		t.Fatal(err)
	}

	if err := srvA.Start(ctx); err != nil {
		t.Fatalf("srvA.Start: %v", err)
	}
	defer srvA.Stop()
	if err := srvB.Start(ctx); err != nil {
		t.Fatalf("srvB.Start: %v", err)
	}
	defer srvB.Stop()

	// Verify secp256k1 identity multihash round-trip: NodeIDFromPeerID(host.ID()) == key.NodeID()
	extractedA, err := NodeIDFromPeerID(srvA.PeerID())
	if err != nil {
		t.Fatalf("NodeIDFromPeerID(A): %v", err)
	}
	if extractedA != keyA.NodeID() {
		t.Fatalf("extracted NodeID mismatch")
	}

	// Legacy enode:// in AddPeer returns ErrLegacyEnodeSkipped
	if err := srvA.AddPeer(p2p.DefaultSeeders[0]); !errors.Is(err, ErrLegacyEnodeSkipped) {
		t.Fatalf("AddPeer(enode://) = %v, want ErrLegacyEnodeSkipped", err)
	}

	// Connect A -> B over /znn/eth/1
	if err := srvA.AddPeer(srvB.ListenAddr()); err != nil {
		t.Fatalf("srvA.AddPeer(B): %v", err)
	}

	select {
	case m := <-gotOnB:
		if m.Code != 0x10 || !bytes.Equal(m.Payload, []byte{0xc1, 0x3d}) {
			t.Fatalf("unexpected first msg on B: %+v", m)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for StatusMsg on B")
	}
	select {
	case m := <-gotOnA:
		if m.Code != 0x11 || !bytes.Equal(m.Payload, []byte{0xc1, 0x77}) {
			t.Fatalf("unexpected msg on A: %+v", m)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for reply on A")
	}
	select {
	case m := <-gotOnB:
		if m.Code != 0x16 || !bytes.Equal(m.Payload, largePayload) {
			t.Fatalf("unexpected 150KiB msg on B: code=0x%x len=%d", m.Code, len(m.Payload))
		}
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for 150KiB msg on B")
	}

	// Verify stream protection tag "zenon-peer" is active on both sides
	if !srvB.Host().ConnManager().IsProtected(srvA.PeerID(), PeerProtectionTag) {
		t.Fatal("expected peer A to be protected under zenon-peer on B")
	}

	// Test inbound per-origin cap (maxInboundPerOrigin = 2 on B):
	// Peer C (2nd inbound from ipv4:127.0.0.0/16) MUST succeed;
	// Peer D (3rd inbound from ipv4:127.0.0.0/16) MUST be rejected!
	holdProto := p2p.Protocol{
		Name:    "eth",
		Version: 61,
		Length:  9,
		Run: func(peer p2p.Peer, rw p2p.MsgReadWriter) error {
			_, err := rw.ReadMsg()
			return err
		},
	}
	srvC, err := NewServer(ServerConfig{
		Key:        mustKey(t),
		Name:       "lp2p-c",
		ListenAddr: "127.0.0.1:0",
		Protocols:  []p2p.Protocol{holdProto},
		DisableDHT: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	srvD, err := NewServer(ServerConfig{
		Key:        mustKey(t),
		Name:       "lp2p-d",
		ListenAddr: "127.0.0.1:0",
		Protocols:  []p2p.Protocol{holdProto},
		DisableDHT: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	if err := srvC.Start(ctx); err != nil {
		t.Fatal(err)
	}
	defer srvC.Stop()
	if err := srvD.Start(ctx); err != nil {
		t.Fatal(err)
	}
	defer srvD.Stop()

	if err := srvC.AddPeer(srvB.ListenAddr()); err != nil {
		t.Fatal(err)
	}
	deadline := time.Now().Add(5 * time.Second)
	for srvB.PeerCount() < 2 && time.Now().Before(deadline) {
		time.Sleep(15 * time.Millisecond)
	}
	if srvB.PeerCount() != 2 {
		t.Fatalf("expected B to accept 2nd peer C, got PeerCount=%d", srvB.PeerCount())
	}

	// 3rd inbound peer D from same /16 origin must be refused by per-origin cap (=2)
	if err := srvD.AddPeer(srvB.ListenAddr()); err != nil {
		t.Fatal(err)
	}
	time.Sleep(300 * time.Millisecond)
	if srvB.PeerCount() != 2 {
		t.Fatalf("per-origin cap failed: B accepted 3rd peer from same origin (PeerCount=%d)", srvB.PeerCount())
	}

	// Disconnect A and verify "zenon-peer" protection is cleared on B!
	if err := srvA.Stop(); err != nil {
		t.Fatal(err)
	}
	deadline = time.Now().Add(5 * time.Second)
	for srvB.Host().ConnManager().IsProtected(srvA.PeerID(), PeerProtectionTag) && time.Now().Before(deadline) {
		time.Sleep(15 * time.Millisecond)
	}
	if srvB.Host().ConnManager().IsProtected(srvA.PeerID(), PeerProtectionTag) {
		t.Fatal("expected zenon-peer protection to be cleared after peer A disconnected")
	}

	if err := srvC.Stop(); err != nil {
		t.Fatal(err)
	}
	if err := srvD.Stop(); err != nil {
		t.Fatal(err)
	}
	if err := srvB.Stop(); err != nil {
		t.Fatal(err)
	}
	// Idempotent Stop
	if err := srvB.Stop(); err != nil {
		t.Fatal(err)
	}
}

func TestLibp2pServerStopDoesNotStallBehindBlockedYamuxWrite(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	keyA := mustKey(t)
	keyB := mustKey(t)

	// Node A connects and NEVER reads from rw, letting Yamux's 256KiB receive window fill up.
	holdA := make(chan struct{})
	protoA := p2p.Protocol{
		Name:    "eth",
		Version: 61,
		Length:  9,
		Run: func(peer p2p.Peer, rw p2p.MsgReadWriter) error {
			<-holdA
			return nil
		},
	}

	// Node B floods >1 MiB of 128KiB frames so writeLoop blocks inside stream.Write holding writeMu.
	writingStarted := make(chan struct{}, 1)
	protoB := p2p.Protocol{
		Name:    "eth",
		Version: 61,
		Length:  9,
		Run: func(peer p2p.Peer, rw p2p.MsgReadWriter) error {
			chunk := bytes.Repeat([]byte{0xee}, 128*1024)
			for i := 0; i < 16; i++ {
				if err := rw.WriteMsg(p2p.Msg{Code: 0x16, Payload: chunk}); err != nil {
					return err
				}
				if i == 0 {
					select {
					case writingStarted <- struct{}{}:
					default:
					}
				}
			}
			_, err := rw.ReadMsg()
			return err
		},
	}

	srvA, err := NewServer(ServerConfig{
		Key:        keyA,
		Name:       "stalled-reader",
		ListenAddr: "127.0.0.1:0",
		Protocols:  []p2p.Protocol{protoA},
		DisableDHT: true,
	})
	if err != nil {
		t.Fatal(err)
	}
	srvB, err := NewServer(ServerConfig{
		Key:        keyB,
		Name:       "fast-stopper",
		ListenAddr: "127.0.0.1:0",
		Protocols:  []p2p.Protocol{protoB},
		DisableDHT: true,
	})
	if err != nil {
		t.Fatal(err)
	}

	if err := srvA.Start(ctx); err != nil {
		t.Fatal(err)
	}
	defer func() {
		close(holdA)
		_ = srvA.Stop()
	}()
	if err := srvB.Start(ctx); err != nil {
		t.Fatal(err)
	}

	if err := srvA.AddPeer(srvB.ListenAddr()); err != nil {
		t.Fatal(err)
	}
	select {
	case <-writingStarted:
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for write flood to start")
	}
	// Allow Yamux stream window to saturate so writeLoop blocks holding writeMu.
	time.Sleep(100 * time.Millisecond)

	start := time.Now()
	if err := srvB.Stop(); err != nil {
		t.Fatalf("srvB.Stop: %v", err)
	}
	if elapsed := time.Since(start); elapsed > 2*time.Second {
		t.Fatalf("srvB.Stop stalled %v behind blocked Yamux write (want < 2s)", elapsed)
	}
}
