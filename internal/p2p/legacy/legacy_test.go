package legacy

import (
	"bytes"
	"context"
	"encoding/binary"
	"errors"
	"net"
	"sync"
	"testing"
	"time"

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

func TestNodeDBVersionBondEvictionAndExpiry(t *testing.T) {
	t.Parallel()
	eng := storage.NewMemEngine()
	defer eng.Close()

	clk := common.NewMockClock(time.Unix(1_700_000_000, 0).UTC())
	db, err := NewNodeDB(eng, clk)
	if err != nil {
		t.Fatalf("NewNodeDB: %v", err)
	}
	defer db.Close()

	// Verify "version" -> ZigZagVarint(4)
	verBytes, closer, err := eng.Get([]byte("version"))
	if err != nil {
		t.Fatalf("Get version: %v", err)
	}
	ver, n := binary.Varint(verBytes)
	_ = closer.Close()
	if n <= 0 || ver != NodeDBVersion {
		t.Fatalf("stored version = %d (n=%d), want %d", ver, n, NodeDBVersion)
	}

	seedKey := mustKey(t)
	peerKey := mustKey(t)
	failKey := mustKey(t)

	seedNode := &p2p.Enode{ID: seedKey.NodeID(), IP: net.IPv4(127, 0, 0, 1), TCP: 35995, UDP: 35995}
	peerNode := &p2p.Enode{ID: peerKey.NodeID(), IP: net.IPv4(127, 0, 0, 2), TCP: 35995, UDP: 35995}
	failNode := &p2p.Enode{ID: failKey.NodeID(), IP: net.IPv4(127, 0, 0, 3), TCP: 35995, UDP: 35995}

	if err := db.UpdateNode(seedNode); err != nil {
		t.Fatal(err)
	}
	if err := db.UpdateNode(peerNode); err != nil {
		t.Fatal(err)
	}
	if err := db.UpdateNode(failNode); err != nil {
		t.Fatal(err)
	}

	// Bond peerNode
	if db.HasBond(peerNode.ID, NodeDBExpiration) {
		t.Fatal("peerNode should not be bonded before UpdateLastPong")
	}
	if err := db.UpdateLastPong(peerNode.ID, clk.Now()); err != nil {
		t.Fatal(err)
	}
	if !db.HasBond(peerNode.ID, NodeDBExpiration) {
		t.Fatal("peerNode should be bonded after UpdateLastPong")
	}

	// Evict failNode at >= 5 consecutive findnode failures
	for i := 1; i <= 4; i++ {
		evicted, err := db.RecordFindFail(failNode.ID)
		if err != nil {
			t.Fatal(err)
		}
		if evicted {
			t.Fatalf("failNode evicted early on failure %d", i)
		}
		if got := db.FindFails(failNode.ID); got != i {
			t.Fatalf("FindFails = %d, want %d", got, i)
		}
	}
	evicted, err := db.RecordFindFail(failNode.ID)
	if err != nil {
		t.Fatal(err)
	}
	if !evicted {
		t.Fatal("failNode should be evicted on 5th failure")
	}
	if _, ok := db.Node(failNode.ID); ok {
		t.Fatal("failNode still present after eviction")
	}

	// Advance > 24h: bonded peerNode expires, unbonded seedNode is preserved!
	clk.Advance(25 * time.Hour)
	seedIDs := map[p2p.NodeID]struct{}{seedNode.ID: {}}
	expired, err := db.ExpireNodes(NodeDBExpiration, seedIDs)
	if err != nil {
		t.Fatal(err)
	}
	if expired != 1 {
		t.Fatalf("expired = %d, want 1", expired)
	}
	if _, ok := db.Node(peerNode.ID); ok {
		t.Fatal("expired peerNode should have been deleted")
	}
	if _, ok := db.Node(seedNode.ID); !ok {
		t.Fatal("unbonded seedNode must be preserved across 24h expiry")
	}
}

func TestDiscoveryV4LoopbackPingPongBondAndFindNode(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	keyA := mustKey(t)
	keyB := mustKey(t)
	keyC := mustKey(t)

	discA, err := NewDiscoveryV4(DiscoveryV4Config{Key: keyA, ListenAddr: "127.0.0.1:0"})
	if err != nil {
		t.Fatalf("NewDiscoveryV4 A: %v", err)
	}
	defer discA.Stop()
	discB, err := NewDiscoveryV4(DiscoveryV4Config{Key: keyB, ListenAddr: "127.0.0.1:0"})
	if err != nil {
		t.Fatalf("NewDiscoveryV4 B: %v", err)
	}
	defer discB.Stop()

	// Seed B's routing table with 15 nodes (forces > 12 chunking across 2 neighbors packets!)
	cNode := &p2p.Enode{ID: keyC.NodeID(), IP: net.IPv4(127, 0, 0, 1), TCP: 35999, UDP: 35999}
	discB.AddNode(cNode)
	for i := 0; i < 14; i++ {
		k := mustKey(t)
		discB.AddNode(&p2p.Enode{ID: k.NodeID(), IP: net.IPv4(10, 0, 0, byte(i+1)), TCP: 35995, UDP: 35995})
	}

	if err := discA.Start(ctx); err != nil {
		t.Fatal(err)
	}
	if err := discB.Start(ctx); err != nil {
		t.Fatal(err)
	}

	// Verify raw unbonded findnode from A to B is IGNORED (requires prior ping->pong bond!)
	rawFind := encodeFindNodeRLP(findNodePacket{
		Target:     keyC.NodeID(),
		Expiration: uint64(time.Now().Add(DiscV4Expiration).Unix()),
	})
	rawPkt, _, err := EncodeDiscV4Packet(keyA, PacketFindNode, rawFind)
	if err != nil {
		t.Fatal(err)
	}
	// Send from a standalone UDP socket with keyA (never pinged B) -> must receive NO reply
	probeConn, err := net.ListenUDP("udp", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 0})
	if err != nil {
		t.Fatal(err)
	}
	defer probeConn.Close()
	if _, err := probeConn.WriteToUDP(rawPkt, discB.LocalAddr()); err != nil {
		t.Fatal(err)
	}
	_ = probeConn.SetReadDeadline(time.Now().Add(150 * time.Millisecond))
	buf := make([]byte, 1500)
	if n, _, readErr := probeConn.ReadFromUDP(buf); readErr == nil {
		t.Fatalf("unbonded findnode unexpectedly received %d-byte reply", n)
	}

	// Verify MAC tamper rejection
	tampered := append([]byte(nil), rawPkt...)
	tampered[0] ^= 0xff
	if _, _, _, _, err := DecodeDiscV4Packet(tampered); !errors.Is(err, ErrDiscBadMAC) {
		t.Fatalf("expected ErrDiscBadMAC on tampered packet, got %v", err)
	}
	if _, _, _, _, err := DecodeDiscV4Packet(make([]byte, 97)); !errors.Is(err, ErrDiscPacketTooSmall) {
		t.Fatalf("expected ErrDiscPacketTooSmall, got %v", err)
	}
	if _, _, _, _, err := DecodeDiscV4Packet(make([]byte, 1281)); !errors.Is(err, ErrDiscPacketTooLarge) {
		t.Fatalf("expected ErrDiscPacketTooLarge, got %v", err)
	}

	// Now A pings B (B replies pong AND reciprocally pings A -> bidirectional bond established!)
	if err := discA.Ping(ctx, discB.SelfEnode()); err != nil {
		t.Fatalf("discA.Ping(B): %v", err)
	}
	// Wait briefly for B's reciprocal ping->pong to settle in B's nodeDB
	deadline := time.Now().Add(2 * time.Second)
	for !discB.db.HasBond(keyA.NodeID(), DiscV4BondExpiration) && time.Now().Before(deadline) {
		time.Sleep(10 * time.Millisecond)
	}
	if !discB.db.HasBond(keyA.NodeID(), DiscV4BondExpiration) {
		t.Fatal("B failed to record reciprocal bond for A")
	}

	// Bonded FindNode from A to B succeeds and returns all 15 neighbors across 2 datagrams (<=12/pkt)
	found, err := discA.FindNode(ctx, discB.SelfEnode(), keyC.NodeID())
	if err != nil {
		t.Fatalf("discA.FindNode(B): %v", err)
	}
	if len(found) < 15 {
		t.Fatalf("FindNode returned %d neighbors, want >= 15", len(found))
	}
	foundC := false
	for _, n := range found {
		if n.ID == keyC.NodeID() {
			foundC = true
			break
		}
	}
	if !foundC {
		t.Fatal("expected target node C in FindNode neighbors")
	}
}

func TestRLPxECIESHandshakeFramesAndPreHandshakeCap(t *testing.T) {
	t.Parallel()
	clientKey := mustKey(t)
	serverKey := mustKey(t)

	// 1. ECIES exact wire overhead (194 -> 307, 97 -> 210) & HMAC tamper check
	ct194, err := EncryptECIES(serverKey.PublicKey65(), make([]byte, authPlainLen))
	if err != nil {
		t.Fatalf("EncryptECIES 194: %v", err)
	}
	if len(ct194) != authWireLen {
		t.Fatalf("authMsg wire len = %d, want %d", len(ct194), authWireLen)
	}
	ct97, err := EncryptECIES(clientKey.PublicKey65(), make([]byte, authRespPlainLen))
	if err != nil {
		t.Fatalf("EncryptECIES 97: %v", err)
	}
	if len(ct97) != authRespWireLen {
		t.Fatalf("authResp wire len = %d, want %d", len(ct97), authRespWireLen)
	}
	badCT := append([]byte(nil), ct194...)
	badCT[len(badCT)-1] ^= 0x01
	srvScalar := serverKey.Bytes()
	if _, err := DecryptECIES(srvScalar, badCT); !errors.Is(err, ErrECIESBadMAC) {
		t.Fatalf("expected ErrECIESBadMAC, got %v", err)
	}

	// 2. Full RLPx handshake + Issue #108 2,057B pre-handshake cap + >64KiB doubling buffer
	cConn, sConn := net.Pipe()
	defer cConn.Close()
	defer sConn.Close()

	var (
		srvRC  *RLPxConn
		srvErr error
		wg     sync.WaitGroup
	)
	wg.Add(1)
	go func() {
		defer wg.Done()
		srvRC, srvErr = DoEncHandshakeServer(sConn, serverKey)
	}()

	cliRC, cliErr := DoEncHandshakeClient(cConn, clientKey, serverKey.NodeID())
	wg.Wait()
	if cliErr != nil {
		t.Fatalf("DoEncHandshakeClient: %v", cliErr)
	}
	if srvErr != nil {
		t.Fatalf("DoEncHandshakeServer: %v", srvErr)
	}
	if srvRC.RemoteID() != clientKey.NodeID() || cliRC.RemoteID() != serverKey.NodeID() {
		t.Fatalf("authenticated NodeID mismatch")
	}

	// Pre-handshake cap: client raises its OWN outbound limit to send an oversized 3,000B frame
	// while server is still in pre-handshake mode (2,057B cap) -> server MUST reject ErrRLPxFrameTooLarge
	// immediately after validating the 32B header without reading the body!
	cliRC.SetHandshakeComplete()
	bigPrePayload := bytes.Repeat([]byte{0x42}, 3000)
	writeDone := make(chan error, 1)
	go func() {
		writeDone <- cliRC.WriteMsg(p2p.Msg{Code: 0x00, Payload: bigPrePayload})
	}()
	_, err = srvRC.ReadMsg()
	_ = sConn.Close()
	<-writeDone
	if !errors.Is(err, ErrRLPxFrameTooLarge) {
		t.Fatalf("expected server to reject >2,057B pre-handshake frame with ErrRLPxFrameTooLarge, got %v", err)
	}

	// Fresh connection for normal handshake + post-handshake large payload (150 KiB > 64 KiB doubling buf)
	c2, s2 := net.Pipe()
	defer c2.Close()
	defer s2.Close()
	wg.Add(1)
	go func() {
		defer wg.Done()
		srvRC, srvErr = DoEncHandshakeServer(s2, serverKey)
	}()
	cliRC, cliErr = DoEncHandshakeClient(c2, clientKey, serverKey.NodeID())
	wg.Wait()
	if cliErr != nil || srvErr != nil {
		t.Fatalf("second handshake failed: cli=%v srv=%v", cliErr, srvErr)
	}

	// Exchange valid pre-handshake base handshake (<= 2,057B)
	hsPayload := p2p.EncodeProtoHandshake(p2p.ProtoHandshake{
		Version:    p2p.BaseProtocolVersion,
		Name:       "znn-test",
		Caps:       []p2p.Cap{{Name: "eth", Version: 61}},
		ListenPort: 35995,
		ID:         clientKey.NodeID(),
	})
	errCh := make(chan error, 1)
	go func() {
		errCh <- cliRC.WriteMsg(p2p.Msg{Code: p2p.HandshakeMsgCode, Payload: hsPayload})
	}()
	gotHS, err := srvRC.ReadMsg()
	if err != nil {
		t.Fatalf("srvRC.ReadMsg handshake: %v", err)
	}
	if err := <-errCh; err != nil {
		t.Fatalf("cliRC.WriteMsg handshake: %v", err)
	}
	if gotHS.Code != p2p.HandshakeMsgCode || !bytes.Equal(gotHS.Payload, hsPayload) {
		t.Fatalf("handshake payload mismatch")
	}

	// Lift limits on both sides and send a 150 KiB message exercising 64 KiB doubling buffer
	cliRC.SetHandshakeComplete()
	srvRC.SetHandshakeComplete()
	largePayload := bytes.Repeat([]byte{0xab}, 150*1024)
	go func() {
		errCh <- cliRC.WriteMsg(p2p.Msg{Code: 0x16, Payload: largePayload})
	}()
	gotLarge, err := srvRC.ReadMsg()
	if err != nil {
		t.Fatalf("srvRC.ReadMsg 150KiB: %v", err)
	}
	if err := <-errCh; err != nil {
		t.Fatalf("cliRC.WriteMsg 150KiB: %v", err)
	}
	if gotLarge.Code != 0x16 || !bytes.Equal(gotLarge.Payload, largePayload) {
		t.Fatalf("150KiB payload mismatch (len=%d)", len(gotLarge.Payload))
	}

	// Verify header MAC tamper is rejected BEFORE header decryption!
	c3, s3 := net.Pipe()
	defer c3.Close()
	defer s3.Close()
	wg.Add(1)
	go func() {
		defer wg.Done()
		srvRC, srvErr = DoEncHandshakeServer(s3, serverKey)
	}()
	cliRC, cliErr = DoEncHandshakeClient(c3, clientKey, serverKey.NodeID())
	wg.Wait()
	if cliErr != nil || srvErr != nil {
		t.Fatalf("third handshake failed: cli=%v srv=%v", cliErr, srvErr)
	}
	go func() {
		// Write 32 garbage bytes (corrupt header + headerMAC)
		_, _ = c3.Write(bytes.Repeat([]byte{0xde}, 32))
	}()
	if _, err := srvRC.ReadMsg(); !errors.Is(err, ErrRLPxBadHeaderMAC) {
		t.Fatalf("expected ErrRLPxBadHeaderMAC on corrupt header, got %v", err)
	}
}

func TestLegacyServerLoopbackTwoNodeSubprotocol(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	keyA := mustKey(t)
	keyB := mustKey(t)

	gotOnB := make(chan p2p.Msg, 1)
	gotOnA := make(chan p2p.Msg, 1)

	protoA := p2p.Protocol{
		Name:    "eth",
		Version: 61,
		Length:  9,
		Run: func(peer p2p.Peer, rw p2p.MsgReadWriter) error {
			if err := p2p.Send(rw, 0x10, []byte{0xc1, 0x3d}); err != nil {
				return err
			}
			msg, err := rw.ReadMsg()
			if err != nil {
				return err
			}
			gotOnA <- msg
			// Keep session open until stopped
			_, err = rw.ReadMsg()
			return err
		},
	}
	protoB := p2p.Protocol{
		Name:    "eth",
		Version: 61,
		Length:  9,
		Run: func(peer p2p.Peer, rw p2p.MsgReadWriter) error {
			msg, err := rw.ReadMsg()
			if err != nil {
				return err
			}
			gotOnB <- msg
			if err := p2p.Send(rw, 0x11, []byte{0xc1, 0x42}); err != nil {
				return err
			}
			_, err = rw.ReadMsg()
			return err
		},
	}

	srvA, err := NewServer(ServerConfig{
		Key:        keyA,
		Name:       "node-a",
		ListenAddr: "127.0.0.1:0",
		Protocols:  []p2p.Protocol{protoA},
	})
	if err != nil {
		t.Fatal(err)
	}
	srvB, err := NewServer(ServerConfig{
		Key:        keyB,
		Name:       "node-b",
		ListenAddr: "127.0.0.1:0",
		Protocols:  []p2p.Protocol{protoB},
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

	if err := srvA.AddPeer(srvB.SelfEnode()); err != nil {
		t.Fatalf("srvA.AddPeer: %v", err)
	}

	select {
	case m := <-gotOnB:
		if m.Code != 0x10 || !bytes.Equal(m.Payload, []byte{0xc1, 0x3d}) {
			t.Fatalf("unexpected msg on B: %+v", m)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for msg on B")
	}

	select {
	case m := <-gotOnA:
		if m.Code != 0x11 || !bytes.Equal(m.Payload, []byte{0xc1, 0x42}) {
			t.Fatalf("unexpected msg on A: %+v", m)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("timed out waiting for msg on A")
	}

	if srvA.PeerCount() != 1 || srvB.PeerCount() != 1 {
		t.Fatalf("peer counts = (%d, %d), want (1, 1)", srvA.PeerCount(), srvB.PeerCount())
	}
	peersA := srvA.Peers()
	if len(peersA) != 1 || peersA[0].ID != keyB.NodeID() || peersA[0].Name != "node-b" || peersA[0].Inbound {
		t.Fatalf("unexpected peersA: %+v", peersA)
	}

	if err := srvA.Stop(); err != nil {
		t.Fatalf("srvA.Stop: %v", err)
	}
	if err := srvB.Stop(); err != nil {
		t.Fatalf("srvB.Stop: %v", err)
	}
	// Idempotent Stop
	if err := srvA.Stop(); err != nil {
		t.Fatalf("second srvA.Stop: %v", err)
	}
}

func TestLegacyPeerDisconnectDoesNotStallBehindBlockedWrite(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	clientKey := mustKey(t)
	serverKey := mustKey(t)

	cConn, sConn := net.Pipe()
	defer cConn.Close()
	defer sConn.Close()

	var (
		srvRC  *RLPxConn
		srvErr error
		wg     sync.WaitGroup
	)
	wg.Add(1)
	go func() {
		defer wg.Done()
		srvRC, srvErr = DoEncHandshakeServer(sConn, serverKey)
	}()
	cliRC, cliErr := DoEncHandshakeClient(cConn, clientKey, serverKey.NodeID())
	wg.Wait()
	if cliErr != nil || srvErr != nil || srvRC == nil {
		t.Fatalf("handshake failed: cli=%v srv=%v", cliErr, srvErr)
	}
	cliRC.SetHandshakeComplete()

	hs := p2p.ProtoHandshake{
		Version: p2p.BaseProtocolVersion,
		Name:    "stalled-remote",
		ID:      serverKey.NodeID(),
	}
	peer := newLegacyPeer(ctx, cliRC, hs, "pipe", false, nil)
	done := make(chan struct{})
	go func() {
		peer.run()
		close(done)
	}()

	// Queue a message while remote never reads from the unbuffered net.Pipe:
	// writeLoop acquires cliRC.writeMu and blocks on cConn.Write with a 20s deadline.
	if err := peer.WriteMsg(p2p.Msg{Code: 0x10, Payload: []byte{0xc1, 0x01}}); err != nil {
		t.Fatalf("peer.WriteMsg: %v", err)
	}
	time.Sleep(40 * time.Millisecond)

	start := time.Now()
	peer.Disconnect(p2p.DiscQuitting)
	select {
	case <-done:
	case <-time.After(2 * time.Second):
		t.Fatal("peer.Disconnect stalled behind blocked 20s writeLoop")
	}
	if elapsed := time.Since(start); elapsed > time.Second {
		t.Fatalf("stalled peer Disconnect took %v, want < 1s", elapsed)
	}
}
