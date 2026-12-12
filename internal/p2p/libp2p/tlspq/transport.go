package tlspq

import (
	"context"
	"crypto/ed25519"
	"crypto/rand"
	"crypto/sha3"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"math/big"
	"net"
	"sync"
	"time"

	lp2pcrypto "github.com/libp2p/go-libp2p/core/crypto"
	"github.com/libp2p/go-libp2p/core/network"
	"github.com/libp2p/go-libp2p/core/peer"
	"github.com/libp2p/go-libp2p/core/protocol"
	"github.com/libp2p/go-libp2p/core/sec"

	"github.com/0x3639/go-zenon-v1/internal/crypto"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
)

const (
	// ProtocolID is the multistream security transport ID for Zenon's Post-Quantum
	// TLS 1.3 (X25519MLKEM768) + ML-DSA-44 exporter-bound transport.
	ProtocolID protocol.ID = "/znn/tls-pq/1.0.0"

	authFrameVersion uint8 = 0x01

	// AuthModePurePQ authenticates the libp2p host identity purely via ML-DSA-44
	// (HostPub == MLDSA44PubKey, 0 classical signatures). Mandatory once
	// LegacyCryptoSunsetSpork (Spork #14) is active.
	AuthModePurePQ uint8 = 0x01

	// AuthModeHybridPreSunset binds both the host's ML-DSA-44 key and a pre-Spork-14
	// classical Secp256k1 libp2p host key to the X25519MLKEM768 TLS 1.3 exporter so
	// upgraded nodes gain PQ key exchange + ML-DSA-44 authentication prior to Spork #14
	// while remaining addressable at legacy-cutover Secp256k1 multiaddrs.
	AuthModeHybridPreSunset uint8 = 0x02

	roleInitiator byte = 'I'
	roleResponder byte = 'R'

	defaultHandshakeTimeout = 15 * time.Second
	maxAuthFrameBytes       = 8192
	maxClassicalBlobBytes   = 256
	exporterLen             = 32
	challengeDomainPrefix   = "zenon-tls-pq-challenge:v1"
	maxCachedPQPeers        = 4096
)

var (
	ErrClassicalIdentityForbidden = errors.New("tlspq: classical hybrid peer identity forbidden after LegacyCryptoSunsetSpork")
	ErrNonPQKeyExchange           = errors.New("tlspq: TLS 1.3 handshake did not negotiate X25519MLKEM768")
	ErrTLSResumptionForbidden     = errors.New("tlspq: TLS session resumption is forbidden")
	ErrInvalidAuthFrame           = errors.New("tlspq: invalid PQ exporter authentication frame")
	ErrInvalidMLDSAProof          = errors.New("tlspq: ML-DSA-44 exporter proof verification failed")
	ErrInvalidHostKeyProof        = errors.New("tlspq: hybrid host-key proof verification failed")
)

// TransportConfig configures a /znn/tls-pq/1.0.0 SecureTransport.
type TransportConfig struct {
	// PQKey is this node's mandatory ML-DSA-44 host key.
	PQKey *p2p.PQPrivateKey
	// HostPrivKey is the active go-libp2p Host identity private key:
	//   - *MLDSA44PrivKey in Pure-PQ mode (AuthModePurePQ).
	//   - Secp256k1 PrivKey in pre-Spork-14 hybrid mode (AuthModeHybridPreSunset).
	// If nil, defaults to PQPrivKeyToLibp2p(PQKey) (AuthModePurePQ).
	HostPrivKey lp2pcrypto.PrivKey
	// RequirePurePQ rejects AuthModeHybridPreSunset peers (enforced post-Spork #14).
	RequirePurePQ bool
	// HandshakeTimeout bounds the combined TLS 1.3 + ML-DSA-44 proof exchange
	// (defaults to 15s when <= 0).
	HandshakeTimeout time.Duration
}

// Transport implements go-libp2p's sec.SecureTransport for /znn/tls-pq/1.0.0.
type Transport struct {
	pqKey         *p2p.PQPrivateKey
	hostPriv      lp2pcrypto.PrivKey
	hostPubProto  []byte
	localPeer     peer.ID
	localMode     uint8
	requirePurePQ bool
	timeout       time.Duration
	tlsCert       tls.Certificate

	pqPeersMu   sync.RWMutex
	pqPeers     map[peer.ID]peer.ID
	pqPeerOrder []peer.ID
}

var _ sec.SecureTransport = (*Transport)(nil)

// NewTransport constructs a /znn/tls-pq/1.0.0 SecureTransport.
func NewTransport(cfg TransportConfig) (*Transport, error) {
	if cfg.PQKey == nil {
		return nil, p2p.ErrInvalidPQPrivateKey
	}
	hostPriv := cfg.HostPrivKey
	if hostPriv == nil {
		var err error
		hostPriv, err = PQPrivKeyToLibp2p(cfg.PQKey)
		if err != nil {
			return nil, err
		}
	}

	var mode uint8
	switch hostPriv.Type() {
	case KeyTypeMLDSA44:
		mode = AuthModePurePQ
		// Verify HostPrivKey matches cfg.PQKey when both are ML-DSA-44.
		rawPub, err := hostPriv.GetPublic().Raw()
		if err != nil {
			return nil, err
		}
		if string(rawPub) != string(cfg.PQKey.PublicKeyBytes()) {
			return nil, fmt.Errorf("%w: HostPrivKey ML-DSA-44 public key does not match PQKey", p2p.ErrInvalidPQPrivateKey)
		}
	case lp2pcrypto.Secp256k1:
		if cfg.RequirePurePQ {
			return nil, ErrClassicalIdentityForbidden
		}
		mode = AuthModeHybridPreSunset
	default:
		return nil, fmt.Errorf("tlspq: unsupported host identity key type %v", hostPriv.Type())
	}

	hostPubProto, err := lp2pcrypto.MarshalPublicKey(hostPriv.GetPublic())
	if err != nil {
		return nil, fmt.Errorf("tlspq: marshaling host public key: %w", err)
	}
	localPeer, err := peer.IDFromPublicKey(hostPriv.GetPublic())
	if err != nil {
		return nil, fmt.Errorf("tlspq: deriving local peer ID: %w", err)
	}

	cert, err := generateEphemeralRecordLayerCert()
	if err != nil {
		return nil, fmt.Errorf("tlspq: generating ephemeral TLS record-layer cert: %w", err)
	}

	timeout := cfg.HandshakeTimeout
	if timeout <= 0 {
		timeout = defaultHandshakeTimeout
	}

	return &Transport{
		pqKey:         cfg.PQKey,
		hostPriv:      hostPriv,
		hostPubProto:  hostPubProto,
		localPeer:     localPeer,
		localMode:     mode,
		requirePurePQ: cfg.RequirePurePQ,
		timeout:       timeout,
		tlsCert:       cert,
		pqPeers:       make(map[peer.ID]peer.ID, 64),
	}, nil
}

// PQPeerIDFor returns the verified 34-byte SHA2-256 ML-DSA-44 peer.ID most
// recently authenticated for remotePeer over /znn/tls-pq/1.0.0 (including peers
// whose primary pre-Spork-14 host identity was classical Secp256k1).
func (t *Transport) PQPeerIDFor(remotePeer peer.ID) (peer.ID, bool) {
	if t == nil || remotePeer == "" {
		return "", false
	}
	t.pqPeersMu.RLock()
	pqID, ok := t.pqPeers[remotePeer]
	t.pqPeersMu.RUnlock()
	return pqID, ok
}

func (t *Transport) recordAuthenticatedPQPeer(remotePeer peer.ID, mldsaPubRaw []byte) {
	if t == nil || remotePeer == "" {
		return
	}
	pqID, err := PeerIDFromMLDSAPubKey(mldsaPubRaw)
	if err != nil || pqID == "" {
		return
	}
	t.pqPeersMu.Lock()
	defer t.pqPeersMu.Unlock()
	if _, exists := t.pqPeers[remotePeer]; !exists {
		if len(t.pqPeers) >= maxCachedPQPeers && len(t.pqPeerOrder) > 0 {
			evict := t.pqPeerOrder[0]
			t.pqPeerOrder = t.pqPeerOrder[1:]
			delete(t.pqPeers, evict)
		}
		t.pqPeerOrder = append(t.pqPeerOrder, remotePeer)
	}
	t.pqPeers[remotePeer] = pqID
}

// ID implements sec.SecureTransport.
func (t *Transport) ID() protocol.ID {
	return ProtocolID
}

// SecureInbound upgrades an inbound connection using TLS 1.3 (X25519MLKEM768)
// followed by bidirectional ML-DSA-44 exporter authentication.
func (t *Transport) SecureInbound(ctx context.Context, insecure net.Conn, expectedPeer peer.ID) (sec.SecureConn, error) {
	return t.handshake(ctx, insecure, expectedPeer, true)
}

// SecureOutbound upgrades an outbound connection using TLS 1.3 (X25519MLKEM768)
// followed by bidirectional ML-DSA-44 exporter authentication.
func (t *Transport) SecureOutbound(ctx context.Context, insecure net.Conn, expectedPeer peer.ID) (sec.SecureConn, error) {
	if expectedPeer == "" {
		_ = insecure.Close()
		return nil, errors.New("tlspq: outbound handshake requires non-empty expected peer ID")
	}
	return t.handshake(ctx, insecure, expectedPeer, false)
}

func (t *Transport) baseTLSConfig() *tls.Config {
	return &tls.Config{
		Certificates:           []tls.Certificate{t.tlsCert},
		ClientAuth:             tls.NoClientCert,
		InsecureSkipVerify:     true, // Peer identity is authenticated via ML-DSA-44 over RFC 8446 exporter
		SessionTicketsDisabled: true,
		MinVersion:             tls.VersionTLS13,
		MaxVersion:             tls.VersionTLS13,
		CurvePreferences:       []tls.CurveID{tls.X25519MLKEM768},
		NextProtos:             []string{"znn-tls-pq-1"},
	}
}

func (t *Transport) handshake(
	ctx context.Context,
	insecure net.Conn,
	expectedPeer peer.ID,
	isServer bool,
) (sec.SecureConn, error) {
	if ctx == nil {
		ctx = context.Background()
	}
	hctx, cancel := context.WithTimeout(ctx, t.timeout)
	defer cancel()

	deadline, _ := hctx.Deadline()
	_ = insecure.SetDeadline(deadline)
	stopCancel := context.AfterFunc(hctx, func() {
		_ = insecure.Close()
	})

	var tlsConn *tls.Conn
	if isServer {
		tlsConn = tls.Server(insecure, t.baseTLSConfig())
	} else {
		tlsConn = tls.Client(insecure, t.baseTLSConfig())
	}

	if err := tlsConn.HandshakeContext(hctx); err != nil {
		stopCancel()
		_ = insecure.Close()
		return nil, fmt.Errorf("tlspq: TLS 1.3 handshake failed: %w", err)
	}

	cs := tlsConn.ConnectionState()
	if !cs.HandshakeComplete || cs.Version != tls.VersionTLS13 {
		stopCancel()
		_ = tlsConn.Close()
		return nil, errors.New("tlspq: incomplete or non-TLS1.3 connection state")
	}
	if cs.DidResume {
		stopCancel()
		_ = tlsConn.Close()
		return nil, ErrTLSResumptionForbidden
	}
	if cs.CurveID != tls.X25519MLKEM768 {
		stopCancel()
		_ = tlsConn.Close()
		return nil, fmt.Errorf("%w: negotiated curve 0x%04x", ErrNonPQKeyExchange, uint16(cs.CurveID))
	}

	exporter, err := cs.ExportKeyingMaterial(crypto.DomainTLSExporterV1, nil, exporterLen)
	if err != nil || len(exporter) != exporterLen {
		stopCancel()
		_ = tlsConn.Close()
		return nil, fmt.Errorf("tlspq: exporting RFC 8446 keying material: %w", err)
	}

	ourRole := roleInitiator
	theirRole := roleResponder
	if isServer {
		ourRole = roleResponder
		theirRole = roleInitiator
	}

	ourFrame, err := t.buildAuthFrame(ourRole, exporter)
	if err != nil {
		stopCancel()
		_ = tlsConn.Close()
		return nil, err
	}

	writeErrCh := make(chan error, 1)
	go func() {
		writeErrCh <- writeLengthPrefixedFrame(tlsConn, ourFrame)
	}()

	theirFrame, readErr := readLengthPrefixedFrame(tlsConn, maxAuthFrameBytes)
	writeErr := <-writeErrCh

	if !stopCancel() {
		_ = tlsConn.Close()
		return nil, hctx.Err()
	}
	_ = insecure.SetDeadline(time.Time{})
	_ = tlsConn.SetDeadline(time.Time{})

	if readErr != nil {
		_ = tlsConn.Close()
		return nil, fmt.Errorf("tlspq: reading remote PQ auth frame: %w", readErr)
	}
	if writeErr != nil {
		_ = tlsConn.Close()
		return nil, fmt.Errorf("tlspq: writing local PQ auth frame: %w", writeErr)
	}

	remotePub, remoteMLDSAPub, remotePeerID, err := t.verifyAuthFrame(theirRole, exporter, theirFrame)
	if err != nil {
		_ = tlsConn.Close()
		return nil, err
	}
	if expectedPeer != "" && remotePeerID != expectedPeer {
		_ = tlsConn.Close()
		return nil, sec.ErrPeerIDMismatch{Expected: expectedPeer, Actual: remotePeerID}
	}
	t.recordAuthenticatedPQPeer(remotePeerID, remoteMLDSAPub[:])

	return &secureConn{
		Conn:           tlsConn,
		localPeer:      t.localPeer,
		localPriv:      t.hostPriv,
		remotePeer:     remotePeerID,
		remotePub:      remotePub,
		remoteMLDSAPub: remoteMLDSAPub,
	}, nil
}

func computeExporterChallenge(role byte, mode uint8, exporter32, hostPubProto []byte) [32]byte {
	hostHash := sha3.Sum256(hostPubProto)
	h := sha3.New256()
	_, _ = h.Write([]byte(challengeDomainPrefix))
	_, _ = h.Write([]byte{0x00, role, mode})
	_, _ = h.Write(exporter32)
	_, _ = h.Write(hostHash[:])
	var out [32]byte
	_ = h.Sum(out[:0])
	return out
}

func computeHybridHostBinding(challenge32 [32]byte, mldsaPubRaw []byte) [32]byte {
	mldsaHash := sha3.Sum256(mldsaPubRaw)
	h := sha3.New256()
	_, _ = h.Write([]byte("zenon-tls-pq-hybrid-host:v1"))
	_, _ = h.Write(challenge32[:])
	_, _ = h.Write(mldsaHash[:])
	var out [32]byte
	_ = h.Sum(out[:0])
	return out
}

func (t *Transport) buildAuthFrame(role byte, exporter32 []byte) ([]byte, error) {
	mldsaPub := t.pqKey.PublicKeyBytes()
	challenge := computeExporterChallenge(role, t.localMode, exporter32, t.hostPubProto)
	mldsaSig, err := t.pqKey.SignBoundExporter(challenge[:])
	if err != nil {
		return nil, fmt.Errorf("tlspq: signing ML-DSA-44 exporter proof: %w", err)
	}

	baseLen := 2 + crypto.MLDSA44PubKeySize + crypto.MLDSA44SigSize
	if t.localMode == AuthModePurePQ {
		buf := make([]byte, baseLen)
		buf[0] = authFrameVersion
		buf[1] = AuthModePurePQ
		copy(buf[2:2+crypto.MLDSA44PubKeySize], mldsaPub)
		copy(buf[2+crypto.MLDSA44PubKeySize:], mldsaSig)
		return buf, nil
	}

	hybridMsg := computeHybridHostBinding(challenge, mldsaPub)
	hostSig, err := t.hostPriv.Sign(hybridMsg[:])
	if err != nil {
		return nil, fmt.Errorf("tlspq: signing hybrid host proof: %w", err)
	}
	if len(t.hostPubProto) > maxClassicalBlobBytes || len(hostSig) > maxClassicalBlobBytes {
		return nil, ErrInvalidAuthFrame
	}

	buf := make([]byte, baseLen+4+len(t.hostPubProto)+len(hostSig))
	buf[0] = authFrameVersion
	buf[1] = AuthModeHybridPreSunset
	off := 2
	copy(buf[off:off+crypto.MLDSA44PubKeySize], mldsaPub)
	off += crypto.MLDSA44PubKeySize
	copy(buf[off:off+crypto.MLDSA44SigSize], mldsaSig)
	off += crypto.MLDSA44SigSize
	binary.BigEndian.PutUint16(buf[off:off+2], uint16(len(t.hostPubProto)))
	off += 2
	copy(buf[off:off+len(t.hostPubProto)], t.hostPubProto)
	off += len(t.hostPubProto)
	binary.BigEndian.PutUint16(buf[off:off+2], uint16(len(hostSig)))
	off += 2
	copy(buf[off:off+len(hostSig)], hostSig)
	return buf, nil
}

func (t *Transport) verifyAuthFrame(
	expectedRole byte,
	exporter32 []byte,
	frame []byte,
) (lp2pcrypto.PubKey, [crypto.MLDSA44PubKeySize]byte, peer.ID, error) {
	var zeroMLDSA [crypto.MLDSA44PubKeySize]byte
	const minPureLen = 2 + crypto.MLDSA44PubKeySize + crypto.MLDSA44SigSize
	if len(frame) < minPureLen || frame[0] != authFrameVersion {
		return nil, zeroMLDSA, "", ErrInvalidAuthFrame
	}

	mode := frame[1]
	mldsaPubRaw := frame[2 : 2+crypto.MLDSA44PubKeySize]
	mldsaSigRaw := frame[2+crypto.MLDSA44PubKeySize : minPureLen]

	var mldsaPubArr [crypto.MLDSA44PubKeySize]byte
	copy(mldsaPubArr[:], mldsaPubRaw)

	mldsaLP2PPub, err := UnmarshalMLDSA44PublicKey(mldsaPubRaw)
	if err != nil {
		return nil, zeroMLDSA, "", fmt.Errorf("%w: %v", ErrInvalidMLDSAProof, err)
	}

	var (
		remoteHostPub      lp2pcrypto.PubKey
		remoteHostPubProto []byte
	)

	switch mode {
	case AuthModePurePQ:
		if len(frame) != minPureLen {
			return nil, zeroMLDSA, "", ErrInvalidAuthFrame
		}
		remoteHostPub = mldsaLP2PPub
		remoteHostPubProto, err = lp2pcrypto.MarshalPublicKey(remoteHostPub)
		if err != nil {
			return nil, zeroMLDSA, "", err
		}

	case AuthModeHybridPreSunset:
		if t.requirePurePQ {
			return nil, zeroMLDSA, "", ErrClassicalIdentityForbidden
		}
		rest := frame[minPureLen:]
		if len(rest) < 4 {
			return nil, zeroMLDSA, "", ErrInvalidAuthFrame
		}
		pubLen := int(binary.BigEndian.Uint16(rest[0:2]))
		if pubLen == 0 || pubLen > maxClassicalBlobBytes || len(rest) < 2+pubLen+2 {
			return nil, zeroMLDSA, "", ErrInvalidAuthFrame
		}
		remoteHostPubProto = rest[2 : 2+pubLen]
		sigLen := int(binary.BigEndian.Uint16(rest[2+pubLen : 4+pubLen]))
		if sigLen == 0 || sigLen > maxClassicalBlobBytes || len(rest) != 4+pubLen+sigLen {
			return nil, zeroMLDSA, "", ErrInvalidAuthFrame
		}
		hostSig := rest[4+pubLen:]

		remoteHostPub, err = lp2pcrypto.UnmarshalPublicKey(remoteHostPubProto)
		if err != nil || remoteHostPub.Type() != lp2pcrypto.Secp256k1 {
			return nil, zeroMLDSA, "", ErrInvalidHostKeyProof
		}
		challenge := computeExporterChallenge(expectedRole, mode, exporter32, remoteHostPubProto)
		hybridMsg := computeHybridHostBinding(challenge, mldsaPubRaw)
		ok, vErr := remoteHostPub.Verify(hybridMsg[:], hostSig)
		if vErr != nil || !ok {
			return nil, zeroMLDSA, "", ErrInvalidHostKeyProof
		}

	default:
		return nil, zeroMLDSA, "", ErrInvalidAuthFrame
	}

	// Mandatory FIPS 204 ML-DSA-44 verification over BoundSigningDigest(DomainTLSExporterV1, [0x01]||mldsaPubRaw, challenge).
	challenge := computeExporterChallenge(expectedRole, mode, exporter32, remoteHostPubProto)
	mldsaWire := make([]byte, crypto.WireMLDSA44PubSize)
	mldsaWire[0] = crypto.AlgMLDSA44
	copy(mldsaWire[1:], mldsaPubRaw)
	digest, err := crypto.BoundSigningDigest(crypto.DomainTLSExporterV1, mldsaWire, challenge[:])
	if err != nil || !crypto.VerifyMLDSA44(mldsaPubRaw, digest[:], mldsaSigRaw, crypto.DomainTLSExporterV1) {
		return nil, zeroMLDSA, "", ErrInvalidMLDSAProof
	}

	remotePeerID, err := peer.IDFromPublicKey(remoteHostPub)
	if err != nil {
		return nil, zeroMLDSA, "", err
	}
	return remoteHostPub, mldsaPubArr, remotePeerID, nil
}

func writeLengthPrefixedFrame(w io.Writer, payload []byte) error {
	if len(payload) == 0 || len(payload) > maxAuthFrameBytes {
		return ErrInvalidAuthFrame
	}
	buf := make([]byte, 4+len(payload))
	binary.BigEndian.PutUint32(buf[0:4], uint32(len(payload)))
	copy(buf[4:], payload)
	_, err := w.Write(buf)
	return err
}

func readLengthPrefixedFrame(r io.Reader, maxLen uint32) ([]byte, error) {
	var hdr [4]byte
	if _, err := io.ReadFull(r, hdr[:]); err != nil {
		return nil, err
	}
	n := binary.BigEndian.Uint32(hdr[:])
	if n == 0 || n > maxLen {
		return nil, ErrInvalidAuthFrame
	}
	buf := make([]byte, n)
	if _, err := io.ReadFull(r, buf); err != nil {
		return nil, err
	}
	return buf, nil
}

func generateEphemeralRecordLayerCert() (tls.Certificate, error) {
	pub, priv, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		return tls.Certificate{}, err
	}
	var serialBytes [16]byte
	if _, err := rand.Read(serialBytes[:]); err != nil {
		return tls.Certificate{}, err
	}
	serialBytes[0] &= 0x7f
	serialBytes[0] |= 0x01

	now := time.Now().UTC()
	tmpl := &x509.Certificate{
		SerialNumber:          new(big.Int).SetBytes(serialBytes[:]),
		Subject:               pkix.Name{CommonName: "zenon-tls-pq"},
		NotBefore:             now.Add(-1 * time.Hour),
		NotAfter:              now.Add(10 * 365 * 24 * time.Hour),
		KeyUsage:              x509.KeyUsageDigitalSignature,
		ExtKeyUsage:           []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth, x509.ExtKeyUsageClientAuth},
		BasicConstraintsValid: true,
	}
	der, err := x509.CreateCertificate(rand.Reader, tmpl, tmpl, pub, priv)
	if err != nil {
		return tls.Certificate{}, err
	}
	return tls.Certificate{
		Certificate: [][]byte{der},
		PrivateKey:  priv,
	}, nil
}

type secureConn struct {
	net.Conn
	localPeer      peer.ID
	localPriv      lp2pcrypto.PrivKey
	remotePeer     peer.ID
	remotePub      lp2pcrypto.PubKey
	remoteMLDSAPub [crypto.MLDSA44PubKeySize]byte
}

var _ sec.SecureConn = (*secureConn)(nil)

func (c *secureConn) LocalPeer() peer.ID                  { return c.localPeer }
func (c *secureConn) LocalPrivateKey() lp2pcrypto.PrivKey { return c.localPriv }
func (c *secureConn) RemotePeer() peer.ID                 { return c.remotePeer }
func (c *secureConn) RemotePublicKey() lp2pcrypto.PubKey  { return c.remotePub }
func (c *secureConn) RemoteMLDSA44PublicKey() []byte {
	out := make([]byte, crypto.MLDSA44PubKeySize)
	copy(out, c.remoteMLDSAPub[:])
	return out
}

func (c *secureConn) ConnState() network.ConnectionState {
	return network.ConnectionState{
		Security:                  ProtocolID,
		Transport:                 "tcp",
		UsedEarlyMuxerNegotiation: false,
	}
}
