package tlspq_test

import (
	"bytes"
	"context"
	"errors"
	"io"
	"net"
	"path/filepath"
	"testing"
	"time"

	lp2pcrypto "github.com/libp2p/go-libp2p/core/crypto"
	"github.com/libp2p/go-libp2p/core/peer"
	"github.com/libp2p/go-libp2p/core/record"
	"github.com/libp2p/go-libp2p/core/sec"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/p2p/libp2p/tlspq"
)

func TestBijectivePQNodeIDAndClassicalDisjointness(t *testing.T) {
	t.Parallel()

	pqKey, err := p2p.GeneratePQPrivateKey()
	if err != nil {
		t.Fatalf("GeneratePQPrivateKey: %v", err)
	}
	defer pqKey.Zeroize()

	nodeID := pqKey.NodeID()
	if !nodeID.IsPQNodeID() {
		t.Fatalf("expected IsPQNodeID() == true")
	}

	// Classical secp256k1 validators MUST reject PQNodeID (BE_32(PQNodeIDTag) > p_secp256k1).
	if err := crypto.ValidateNodeID64(nodeID[:]); err == nil {
		t.Fatalf("ValidateNodeID64 unexpectedly accepted PQNodeID")
	}
	if _, err := p2p.NodeIDFromBytes(nodeID[:]); err == nil {
		t.Fatalf("NodeIDFromBytes unexpectedly accepted PQNodeID")
	}
	if _, err := p2p.ParseNodeID(nodeID.Hex()); err == nil {
		t.Fatalf("ParseNodeID unexpectedly accepted PQNodeID")
	}

	// ParseAnyNodeID and DecodeProtoHandshakeAllowPQ MUST accept PQNodeID while
	// DecodeProtoHandshake (legacy RLPx / Noise) MUST reject it.
	parsedAny, err := p2p.ParseAnyNodeID(nodeID.Hex())
	if err != nil || parsedAny != nodeID {
		t.Fatalf("ParseAnyNodeID = (%v, %v), want %v", parsedAny, err, nodeID)
	}
	hsRaw := p2p.EncodeProtoHandshake(p2p.ProtoHandshake{
		Version:    p2p.BaseProtocolVersion,
		Name:       "pq-pillar",
		Caps:       []p2p.Cap{{Name: "eth", Version: 61}},
		ListenPort: 35995,
		ID:         nodeID,
	})
	if _, err := p2p.DecodeProtoHandshake(hsRaw); err == nil {
		t.Fatalf("DecodeProtoHandshake unexpectedly accepted PQNodeID")
	}
	decHS, err := p2p.DecodeProtoHandshakeAllowPQ(hsRaw)
	if err != nil || decHS.ID != nodeID {
		t.Fatalf("DecodeProtoHandshakeAllowPQ = (%v, %v)", decHS, err)
	}

	// Verify exact 1:1 bijection between go-libp2p peer.IDFromPublicKey(MLDSA44PubKey) and p2p.NodeID (D-6).
	lp2pPriv, err := tlspq.PQPrivKeyToLibp2p(pqKey)
	if err != nil {
		t.Fatalf("PQPrivKeyToLibp2p: %v", err)
	}
	canonicalPID, err := peer.IDFromPublicKey(lp2pPriv.GetPublic())
	if err != nil {
		t.Fatalf("peer.IDFromPublicKey: %v", err)
	}
	mappedPID, err := tlspq.PeerIDFromPQNodeID(nodeID)
	if err != nil {
		t.Fatalf("PeerIDFromPQNodeID: %v", err)
	}
	if mappedPID != canonicalPID {
		t.Fatalf("PeerIDFromPQNodeID = %s, want canonical peer.IDFromPublicKey %s", mappedPID, canonicalPID)
	}
	roundTripID, err := tlspq.PQNodeIDFromPeerID(canonicalPID)
	if err != nil {
		t.Fatalf("PQNodeIDFromPeerID: %v", err)
	}
	if roundTripID != nodeID {
		t.Fatalf("PQNodeIDFromPeerID = %s, want %s", roundTripID, nodeID)
	}

	// Verify go-libp2p protobuf marshal/unmarshal and SignedPeerRecord envelope work with MLDSA44PrivKey.
	pubProto, err := lp2pcrypto.MarshalPublicKey(lp2pPriv.GetPublic())
	if err != nil {
		t.Fatalf("MarshalPublicKey: %v", err)
	}
	unmarshaledPub, err := lp2pcrypto.UnmarshalPublicKey(pubProto)
	if err != nil || !unmarshaledPub.Equals(lp2pPriv.GetPublic()) {
		t.Fatalf("UnmarshalPublicKey mismatch: err=%v", err)
	}
	rec := peer.NewPeerRecord()
	rec.PeerID = canonicalPID
	env, err := record.Seal(rec, lp2pPriv)
	if err != nil {
		t.Fatalf("record.Seal with MLDSA44PrivKey: %v", err)
	}
	envBytes, err := env.Marshal()
	if err != nil {
		t.Fatalf("env.Marshal: %v", err)
	}
	var outRec peer.PeerRecord
	consumed, err := record.ConsumeTypedEnvelope(envBytes, &outRec)
	if err != nil || !consumed.PublicKey.Equals(lp2pPriv.GetPublic()) || outRec.PeerID != canonicalPID {
		t.Fatalf("ConsumeTypedEnvelope failed: err=%v peerID=%s", err, outRec.PeerID)
	}

	// Verify atomic disk persistence 0600 round-trip.
	keyPath := filepath.Join(t.TempDir(), p2p.NetworkPQPrivateKeyFilename)
	if err := p2p.SavePQPrivateKey(keyPath, pqKey); err != nil {
		t.Fatalf("SavePQPrivateKey: %v", err)
	}
	loaded, err := p2p.LoadOrGeneratePQPrivateKey(keyPath)
	if err != nil {
		t.Fatalf("LoadOrGeneratePQPrivateKey: %v", err)
	}
	defer loaded.Zeroize()
	if loaded.NodeID() != nodeID || !bytes.Equal(loaded.PublicKeyBytes(), pqKey.PublicKeyBytes()) {
		t.Fatalf("loaded PQPrivateKey mismatch")
	}
}

func TestTLSPQSecureTransportPurePQAndSunsetRejection(t *testing.T) {
	t.Parallel()

	pqA, err := p2p.GeneratePQPrivateKey()
	if err != nil {
		t.Fatalf("GeneratePQPrivateKey A: %v", err)
	}
	pqB, err := p2p.GeneratePQPrivateKey()
	if err != nil {
		t.Fatalf("GeneratePQPrivateKey B: %v", err)
	}

	trA, err := tlspq.NewTransport(tlspq.TransportConfig{
		PQKey:         pqA,
		RequirePurePQ: true,
	})
	if err != nil {
		t.Fatalf("NewTransport A: %v", err)
	}
	trB, err := tlspq.NewTransport(tlspq.TransportConfig{
		PQKey:         pqB,
		RequirePurePQ: true,
	})
	if err != nil {
		t.Fatalf("NewTransport B: %v", err)
	}

	pidA, _ := tlspq.PeerIDFromPQNodeID(pqA.NodeID())
	pidB, _ := tlspq.PeerIDFromPQNodeID(pqB.NodeID())

	ln, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatalf("net.Listen: %v", err)
	}
	defer ln.Close()

	ctx, cancel := context.WithTimeout(context.Background(), 10*time.Second)
	defer cancel()

	type serverRes struct {
		conn sec.SecureConn
		err  error
	}
	srvCh := make(chan serverRes, 1)
	go func() {
		raw, aErr := ln.Accept()
		if aErr != nil {
			srvCh <- serverRes{err: aErr}
			return
		}
		sc, sErr := trB.SecureInbound(ctx, raw, "")
		srvCh <- serverRes{conn: sc, err: sErr}
	}()

	rawClient, err := net.Dial("tcp", ln.Addr().String())
	if err != nil {
		t.Fatalf("net.Dial: %v", err)
	}
	clientConn, err := trA.SecureOutbound(ctx, rawClient, pidB)
	if err != nil {
		t.Fatalf("SecureOutbound: %v", err)
	}
	defer clientConn.Close()

	sr := <-srvCh
	if sr.err != nil {
		t.Fatalf("SecureInbound: %v", sr.err)
	}
	defer sr.conn.Close()

	if clientConn.RemotePeer() != pidB || sr.conn.RemotePeer() != pidA {
		t.Fatalf("peer mismatch: client saw %s (want %s), server saw %s (want %s)",
			clientConn.RemotePeer(), pidB, sr.conn.RemotePeer(), pidA)
	}
	if clientConn.ConnState().Security != tlspq.ProtocolID {
		t.Fatalf("ConnState().Security = %q, want %q", clientConn.ConnState().Security, tlspq.ProtocolID)
	}

	// Bidirectional encrypted payload over X25519MLKEM768 TLS 1.3 record layer.
	msg := []byte("post-quantum-exporter-bound-payload")
	go func() {
		_, _ = clientConn.Write(msg)
	}()
	got := make([]byte, len(msg))
	if _, err := io.ReadFull(sr.conn, got); err != nil || !bytes.Equal(got, msg) {
		t.Fatalf("encrypted stream read = (%q, %v), want %q", got, err, msg)
	}

	// Outbound dial expecting wrong peer ID MUST fail closed with sec.ErrPeerIDMismatch.
	pqWrong, _ := p2p.GeneratePQPrivateKey()
	pidWrong, _ := tlspq.PeerIDFromPQNodeID(pqWrong.NodeID())
	go func() {
		raw, aErr := ln.Accept()
		if aErr == nil {
			sc, sErr := trB.SecureInbound(ctx, raw, "")
			if sErr == nil {
				_ = sc.Close()
			}
		}
	}()
	rawClient2, err := net.Dial("tcp", ln.Addr().String())
	if err != nil {
		t.Fatalf("net.Dial 2: %v", err)
	}
	var mismatchErr sec.ErrPeerIDMismatch
	if _, err := trA.SecureOutbound(ctx, rawClient2, pidWrong); !errors.As(err, &mismatchErr) {
		t.Fatalf("SecureOutbound wrong peer err = %v, want sec.ErrPeerIDMismatch", err)
	}

	// RequirePurePQ MUST reject a hybrid Secp256k1 peer (post-Spork #14 sunset).
	secpPriv, _, err := lp2pcrypto.GenerateSecp256k1Key(nil)
	if err != nil {
		t.Fatalf("GenerateSecp256k1Key: %v", err)
	}
	pqHybrid, _ := p2p.GeneratePQPrivateKey()
	trHybrid, err := tlspq.NewTransport(tlspq.TransportConfig{
		PQKey:         pqHybrid,
		HostPrivKey:   secpPriv,
		RequirePurePQ: false,
	})
	if err != nil {
		t.Fatalf("NewTransport hybrid: %v", err)
	}
	go func() {
		raw, aErr := ln.Accept()
		if aErr == nil {
			srvCh <- serverRes{}
			_, sErr := trB.SecureInbound(ctx, raw, "")
			srvCh <- serverRes{err: sErr}
		}
	}()
	rawClient3, err := net.Dial("tcp", ln.Addr().String())
	if err != nil {
		t.Fatalf("net.Dial 3: %v", err)
	}
	_, _ = trHybrid.SecureOutbound(ctx, rawClient3, pidB)
	<-srvCh
	sr3 := <-srvCh
	if !errors.Is(sr3.err, tlspq.ErrClassicalIdentityForbidden) {
		t.Fatalf("RequirePurePQ server accepted or returned unexpected err for hybrid client: %v", sr3.err)
	}
}

func TestTLSPQExporterRoleAndSignatureTamperRejection(t *testing.T) {
	t.Parallel()

	pqInit, err := p2p.GeneratePQPrivateKey()
	if err != nil {
		t.Fatalf("GeneratePQPrivateKey initiator: %v", err)
	}
	pqResp, err := p2p.GeneratePQPrivateKey()
	if err != nil {
		t.Fatalf("GeneratePQPrivateKey responder: %v", err)
	}

	trInit, err := tlspq.NewTransport(tlspq.TransportConfig{PQKey: pqInit, RequirePurePQ: true})
	if err != nil {
		t.Fatalf("NewTransport initiator: %v", err)
	}
	trResp, err := tlspq.NewTransport(tlspq.TransportConfig{PQKey: pqResp, RequirePurePQ: true})
	if err != nil {
		t.Fatalf("NewTransport responder: %v", err)
	}

	exporter := bytes.Repeat([]byte{0x5a}, 32)
	frame, err := trInit.BuildAuthFrameForTest('I', exporter)
	if err != nil {
		t.Fatalf("BuildAuthFrameForTest pure-PQ: %v", err)
	}
	wantPID, _ := tlspq.PeerIDFromPQNodeID(pqInit.NodeID())
	if _, gotPID, err := trResp.VerifyAuthFrameForTest('I', exporter, frame); err != nil || gotPID != wantPID {
		t.Fatalf("VerifyAuthFrameForTest valid = (%s, %v), want %s", gotPID, err, wantPID)
	}

	// 1. Tamper 1 bit of exporter -> MUST fail closed (kills exporter-binding removal).
	badExp := append([]byte(nil), exporter...)
	badExp[0] ^= 0x01
	if _, _, err := trResp.VerifyAuthFrameForTest('I', badExp, frame); err == nil {
		t.Fatalf("VerifyAuthFrameForTest unexpectedly accepted mismatched TLS exporter")
	}

	// 2. Swap 'I'/'R' role -> MUST fail closed (kills role-reflection protection removal).
	if _, _, err := trResp.VerifyAuthFrameForTest('R', exporter, frame); err == nil {
		t.Fatalf("VerifyAuthFrameForTest unexpectedly accepted reflected role")
	}

	// 3. Flip 1 bit of ML-DSA-44 signature -> MUST fail closed.
	badSigFrame := append([]byte(nil), frame...)
	badSigFrame[len(badSigFrame)-1] ^= 0x80
	if _, _, err := trResp.VerifyAuthFrameForTest('I', exporter, badSigFrame); err == nil {
		t.Fatalf("VerifyAuthFrameForTest unexpectedly accepted tampered ML-DSA-44 signature")
	}

	// 4. Hybrid mode: tampering the trailing Secp256k1 host signature MUST fail closed.
	secpHost, _, err := lp2pcrypto.GenerateSecp256k1Key(nil)
	if err != nil {
		t.Fatalf("GenerateSecp256k1Key: %v", err)
	}
	trHybridInit, err := tlspq.NewTransport(tlspq.TransportConfig{
		PQKey:         pqInit,
		HostPrivKey:   secpHost,
		RequirePurePQ: false,
	})
	if err != nil {
		t.Fatalf("NewTransport hybrid init: %v", err)
	}
	trHybridResp, err := tlspq.NewTransport(tlspq.TransportConfig{
		PQKey:         pqResp,
		RequirePurePQ: false,
	})
	if err != nil {
		t.Fatalf("NewTransport hybrid resp: %v", err)
	}
	hybridFrame, err := trHybridInit.BuildAuthFrameForTest('I', exporter)
	if err != nil {
		t.Fatalf("BuildAuthFrameForTest hybrid: %v", err)
	}
	if _, _, err := trHybridResp.VerifyAuthFrameForTest('I', exporter, hybridFrame); err != nil {
		t.Fatalf("VerifyAuthFrameForTest valid hybrid: %v", err)
	}
	badHostSig := append([]byte(nil), hybridFrame...)
	badHostSig[len(badHostSig)-1] ^= 0x01
	if _, _, err := trHybridResp.VerifyAuthFrameForTest('I', exporter, badHostSig); err == nil {
		t.Fatalf("VerifyAuthFrameForTest unexpectedly accepted tampered hybrid Secp256k1 host signature")
	}

	// 5. Unsupported host key type (Ed25519 instead of Secp256k1/ML-DSA-44) MUST fail closed (R2-L6).
	edPriv, _, err := lp2pcrypto.GenerateEd25519Key(nil)
	if err != nil {
		t.Fatalf("GenerateEd25519Key: %v", err)
	}
	if _, err := tlspq.NewTransport(tlspq.TransportConfig{PQKey: pqInit, HostPrivKey: edPriv}); err == nil {
		t.Fatalf("NewTransport unexpectedly accepted unsupported Ed25519 HostPrivKey")
	}

	// 6. HandshakeTimeout MUST bound a stalled remote peer without hanging (R2-L6).
	trFastTimeout, err := tlspq.NewTransport(tlspq.TransportConfig{
		PQKey:            pqResp,
		RequirePurePQ:    true,
		HandshakeTimeout: 80 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("NewTransport fast timeout: %v", err)
	}
	cSide, sSide := net.Pipe()
	defer cSide.Close()
	defer sSide.Close()
	start := time.Now()
	if _, err := trFastTimeout.SecureInbound(context.Background(), sSide, ""); err == nil {
		t.Fatalf("expected SecureInbound to fail on stalled peer")
	}
	if elapsed := time.Since(start); elapsed > 2*time.Second {
		t.Fatalf("HandshakeTimeout failed to bound stalled peer: took %v", elapsed)
	}
}
