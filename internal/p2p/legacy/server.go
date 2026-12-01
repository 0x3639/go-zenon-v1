package legacy

import (
	"context"
	"errors"
	"fmt"
	"net"
	"sync"
	"sync/atomic"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/storage"
)

// Default LegacyServer limits (spec/08 §1.1–§1.2, OWNERSHIP.tsv line 12).
const (
	DefaultLegacyMaxActiveDials = 16
	peerWriteQueueSize          = 64
	peerReadQueueSize           = 64
	discWriteTimeout            = 200 * time.Millisecond
)

// ServerConfig configures a LegacyServer (DevP2P Discovery v4 + RLPx TCP).
type ServerConfig struct {
	Key             *p2p.PrivateKey
	Name            string
	ListenAddr      string
	Protocols       []p2p.Protocol
	Seeders         []string
	MaxPeers        int
	MaxPendingPeers int
	MaxActiveDials  int
	NodeDBEngine    storage.KVEngine
	NoDiscovery     bool
	Clock           common.Clock
	Logger          common.Logger
}

// LegacyServer implements p2p.Server over Pre-EIP-8 RLPx TCP + Discovery v4 UDP.
type LegacyServer struct {
	cfg    ServerConfig
	selfID p2p.NodeID
	caps   []p2p.Cap
	clock  common.Clock
	logger common.Logger

	pendingSem chan struct{}
	dialSem    chan struct{}

	mu          sync.RWMutex
	listener    net.Listener
	disc        *DiscoveryV4
	nodeDB      *NodeDB
	peers       map[p2p.NodeID]*legacyPeer
	dialing     map[p2p.NodeID]struct{}
	handshaking map[net.Conn]struct{}
	started     bool
	stopped     bool
	tg          *common.TaskGroup
	peerWG      sync.WaitGroup
}

// NewServer constructs a LegacyServer ready to Start.
func NewServer(cfg ServerConfig) (*LegacyServer, error) {
	if cfg.Key == nil {
		return nil, p2p.ErrInvalidPrivateKey
	}
	if cfg.Name == "" {
		cfg.Name = p2p.DefaultNodeName
	}
	if cfg.ListenAddr == "" {
		cfg.ListenAddr = fmt.Sprintf("%s:%d", p2p.DefaultListenHost, p2p.DefaultListenPort)
	}
	if cfg.MaxPeers <= 0 {
		cfg.MaxPeers = p2p.DefaultMaxPeers
	}
	if cfg.MaxPendingPeers <= 0 {
		cfg.MaxPendingPeers = p2p.DefaultMaxPendingPeers
	}
	if cfg.MaxActiveDials <= 0 {
		cfg.MaxActiveDials = DefaultLegacyMaxActiveDials
	}
	clock := cfg.Clock
	if clock == nil {
		clock = common.NewRealClock()
	}

	caps := make([]p2p.Cap, 0, len(cfg.Protocols))
	for _, proto := range cfg.Protocols {
		caps = append(caps, p2p.Cap{Name: proto.Name, Version: proto.Version})
	}
	if len(caps) == 0 {
		caps = []p2p.Cap{{Name: "eth", Version: 61}}
	}

	return &LegacyServer{
		cfg:         cfg,
		selfID:      cfg.Key.NodeID(),
		caps:        caps,
		clock:       clock,
		logger:      cfg.Logger,
		pendingSem:  make(chan struct{}, cfg.MaxPendingPeers),
		dialSem:     make(chan struct{}, cfg.MaxActiveDials),
		peers:       make(map[p2p.NodeID]*legacyPeer),
		dialing:     make(map[p2p.NodeID]struct{}),
		handshaking: make(map[net.Conn]struct{}),
	}, nil
}

// Start binds TCP (and optionally UDP Discovery v4) and begins accepting/dialing peers.
func (s *LegacyServer) Start(ctx context.Context) error {
	s.mu.Lock()
	if s.started {
		s.mu.Unlock()
		return p2p.ErrServerRunning
	}
	if s.stopped {
		s.mu.Unlock()
		return p2p.ErrServerStopped
	}

	ln, err := net.Listen("tcp", s.cfg.ListenAddr)
	if err != nil {
		s.mu.Unlock()
		return fmt.Errorf("legacy p2p: listen TCP %q: %w", s.cfg.ListenAddr, err)
	}

	var parsedSeeds []*p2p.Enode
	for _, raw := range s.cfg.Seeders {
		en, err := p2p.ParseEnode(raw)
		if err != nil {
			if s.logger != nil {
				s.logger.Warn("legacy p2p: ignoring invalid seeder", "raw", raw, "err", err)
			}
			continue
		}
		parsedSeeds = append(parsedSeeds, en)
	}

	var disc *DiscoveryV4
	var nodeDB *NodeDB
	if !s.cfg.NoDiscovery {
		nodeDB, err = NewNodeDB(s.cfg.NodeDBEngine, s.clock)
		if err != nil {
			_ = ln.Close()
			s.mu.Unlock()
			return err
		}
		tcpPort := uint16(ln.Addr().(*net.TCPAddr).Port)
		discAddr := s.cfg.ListenAddr
		if tcpAddr, ok := ln.Addr().(*net.TCPAddr); ok {
			discAddr = fmt.Sprintf("%s:%d", tcpAddr.IP.String(), tcpAddr.Port)
		}
		disc, err = NewDiscoveryV4(DiscoveryV4Config{
			Key:        s.cfg.Key,
			ListenAddr: discAddr,
			TCPPort:    tcpPort,
			NodeDB:     nodeDB,
			Seeds:      parsedSeeds,
			Clock:      s.clock,
			Logger:     s.logger,
		})
		if err != nil {
			if _, cfgPort, splitErr := net.SplitHostPort(s.cfg.ListenAddr); splitErr == nil && cfgPort == "0" {
				if tcpAddr, ok := ln.Addr().(*net.TCPAddr); ok {
					disc, err = NewDiscoveryV4(DiscoveryV4Config{
						Key:        s.cfg.Key,
						ListenAddr: fmt.Sprintf("%s:0", tcpAddr.IP.String()),
						TCPPort:    tcpPort,
						NodeDB:     nodeDB,
						Seeds:      parsedSeeds,
						Clock:      s.clock,
						Logger:     s.logger,
					})
				}
			}
		}
		if err != nil {
			_ = nodeDB.Close()
			_ = ln.Close()
			s.mu.Unlock()
			return err
		}
	}

	s.listener = ln
	s.disc = disc
	s.nodeDB = nodeDB
	s.started = true
	s.tg = common.NewTaskGroup(ctx)
	s.mu.Unlock()

	if disc != nil {
		if err := disc.Start(s.tg.Context()); err != nil {
			_ = s.Stop()
			return err
		}
	}
	s.tg.Go(s.acceptLoop)

	for _, seed := range parsedSeeds {
		seedCopy := seed
		s.dialEnode(seedCopy)
	}
	return nil
}

// Stop shuts down listeners, disconnects all peers with DiscQuitting, and joins all goroutines.
func (s *LegacyServer) Stop() error {
	s.mu.Lock()
	if s.stopped {
		s.mu.Unlock()
		return nil
	}
	s.stopped = true
	ln := s.listener
	disc := s.disc
	nodeDB := s.nodeDB
	tg := s.tg
	activePeers := make([]*legacyPeer, 0, len(s.peers))
	for _, p := range s.peers {
		activePeers = append(activePeers, p)
	}
	hsConns := make([]net.Conn, 0, len(s.handshaking))
	for c := range s.handshaking {
		hsConns = append(hsConns, c)
	}
	s.mu.Unlock()

	if ln != nil {
		_ = ln.Close()
	}
	if disc != nil {
		_ = disc.Stop()
	}
	for _, c := range hsConns {
		_ = c.Close()
	}
	for _, p := range activePeers {
		p.Disconnect(p2p.DiscQuitting)
	}
	if tg != nil {
		tg.Stop()
	}
	s.peerWG.Wait()
	if nodeDB != nil {
		_ = nodeDB.Close()
	}
	return nil
}

// SelfID returns this server's 64-byte secp256k1 NodeID.
func (s *LegacyServer) SelfID() p2p.NodeID {
	return s.selfID
}

// ListenAddr returns the bound TCP address string (empty before Start).
func (s *LegacyServer) ListenAddr() string {
	s.mu.RLock()
	ln := s.listener
	s.mu.RUnlock()
	if ln == nil {
		return ""
	}
	return ln.Addr().String()
}

// SelfEnode returns the node's own enode:// endpoint string once started.
func (s *LegacyServer) SelfEnode() string {
	s.mu.RLock()
	ln := s.listener
	disc := s.disc
	s.mu.RUnlock()
	if ln == nil {
		return ""
	}
	tcpAddr := ln.Addr().(*net.TCPAddr)
	ip := tcpAddr.IP
	if ip == nil || ip.IsUnspecified() {
		ip = net.IPv4(127, 0, 0, 1)
	}
	udpPort := uint16(tcpAddr.Port)
	if disc != nil {
		udpPort = uint16(disc.LocalAddr().Port)
	}
	return (&p2p.Enode{
		ID:  s.selfID,
		IP:  ip,
		TCP: uint16(tcpAddr.Port),
		UDP: udpPort,
	}).String()
}

// Discovery returns the running DiscoveryV4 instance (nil if NoDiscovery).
func (s *LegacyServer) Discovery() *DiscoveryV4 {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.disc
}

// Peers returns a snapshot of currently connected peers.
func (s *LegacyServer) Peers() []p2p.PeerInfo {
	s.mu.RLock()
	defer s.mu.RUnlock()
	out := make([]p2p.PeerInfo, 0, len(s.peers))
	for _, p := range s.peers {
		out = append(out, p.info())
	}
	return out
}

// PeerCount returns the number of currently connected peers.
func (s *LegacyServer) PeerCount() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return len(s.peers)
}

// AddPeer parses an enode:// URL and initiates an outbound RLPx connection.
func (s *LegacyServer) AddPeer(raw string) error {
	en, err := p2p.ParseEnode(raw)
	if err != nil {
		return err
	}
	if en.ID == s.selfID {
		return p2p.DiscSelf
	}
	s.mu.RLock()
	running := s.started && !s.stopped
	s.mu.RUnlock()
	if !running {
		return p2p.ErrServerStopped
	}
	s.dialEnode(en)
	return nil
}

func (s *LegacyServer) dialEnode(en *p2p.Enode) {
	if en == nil || en.ID == s.selfID {
		return
	}
	s.mu.Lock()
	if !s.started || s.stopped {
		s.mu.Unlock()
		return
	}
	if _, connected := s.peers[en.ID]; connected {
		s.mu.Unlock()
		return
	}
	if _, busy := s.dialing[en.ID]; busy {
		s.mu.Unlock()
		return
	}
	s.dialing[en.ID] = struct{}{}
	tg := s.tg
	s.mu.Unlock()

	spawned := tg.Go(func(ctx context.Context) {
		defer func() {
			s.mu.Lock()
			delete(s.dialing, en.ID)
			s.mu.Unlock()
		}()
		select {
		case s.dialSem <- struct{}{}:
			defer func() { <-s.dialSem }()
		case <-ctx.Done():
			return
		}
		var d net.Dialer
		d.Timeout = 10 * time.Second
		conn, err := d.DialContext(ctx, "tcp", en.TCPAddr().String())
		if err != nil {
			return
		}
		s.setupConn(ctx, conn, en.ID, false)
	})
	if !spawned {
		s.mu.Lock()
		delete(s.dialing, en.ID)
		s.mu.Unlock()
	}
}

func (s *LegacyServer) acceptLoop(ctx context.Context) {
	for {
		conn, err := s.listener.Accept()
		if err != nil {
			if ctx.Err() != nil {
				return
			}
			s.mu.RLock()
			stopped := s.stopped
			s.mu.RUnlock()
			if stopped {
				return
			}
			continue
		}
		select {
		case s.pendingSem <- struct{}{}:
			c := conn
			if !s.tg.Go(func(hctx context.Context) {
				defer func() { <-s.pendingSem }()
				s.setupConn(hctx, c, p2p.NodeID{}, true)
			}) {
				<-s.pendingSem
				_ = c.Close()
			}
		default:
			_ = conn.Close()
		}
	}
}

func (s *LegacyServer) localProtoHandshake() p2p.ProtoHandshake {
	var port uint64
	if ln := s.listener; ln != nil {
		if ta, ok := ln.Addr().(*net.TCPAddr); ok {
			port = uint64(ta.Port)
		}
	}
	return p2p.ProtoHandshake{
		Version:    p2p.BaseProtocolVersion,
		Name:       s.cfg.Name,
		Caps:       s.caps,
		ListenPort: port,
		ID:         s.selfID,
	}
}

func (s *LegacyServer) matchProtocols(remoteCaps []p2p.Cap) []p2p.Protocol {
	if len(s.cfg.Protocols) == 0 {
		return nil
	}
	var matched []p2p.Protocol
	for _, proto := range s.cfg.Protocols {
		for _, rc := range remoteCaps {
			if proto.Name == rc.Name && proto.Version == rc.Version {
				matched = append(matched, proto)
				break
			}
		}
	}
	return matched
}

func (s *LegacyServer) setupConn(ctx context.Context, conn net.Conn, dialTarget p2p.NodeID, inbound bool) {
	s.mu.Lock()
	if s.stopped {
		s.mu.Unlock()
		_ = conn.Close()
		return
	}
	s.handshaking[conn] = struct{}{}
	s.mu.Unlock()
	untrackHandshake := func() {
		s.mu.Lock()
		delete(s.handshaking, conn)
		s.mu.Unlock()
	}
	defer untrackHandshake()

	var (
		rc  *RLPxConn
		err error
	)
	if inbound {
		rc, err = DoEncHandshakeServer(conn, s.cfg.Key)
	} else {
		rc, err = DoEncHandshakeClient(conn, s.cfg.Key, dialTarget)
	}
	if err != nil {
		_ = conn.Close()
		return
	}

	// Base P2P handshake (0x00) while pre-handshake frame cap (2,057B) is enforced.
	ourHS := s.localProtoHandshake()
	hsErrCh := make(chan error, 1)
	if !s.tg.Go(func(context.Context) {
		hsErrCh <- rc.WriteMsg(p2p.Msg{
			Code:    p2p.HandshakeMsgCode,
			Payload: p2p.EncodeProtoHandshake(ourHS),
		})
	}) {
		_ = rc.Close()
		return
	}
	firstMsg, readErr := rc.ReadMsg()
	writeErr := <-hsErrCh
	if readErr != nil || writeErr != nil {
		_ = rc.Close()
		return
	}
	if firstMsg.Code == p2p.DiscMsgCode {
		_ = rc.Close()
		return
	}
	if firstMsg.Code != p2p.HandshakeMsgCode {
		_ = rc.WriteDisc(p2p.DiscProtocolError, discWriteTimeout)
		_ = rc.Close()
		return
	}
	remoteHS, err := p2p.DecodeProtoHandshake(firstMsg.Payload)
	if err != nil {
		_ = rc.WriteDisc(p2p.DiscProtocolError, discWriteTimeout)
		_ = rc.Close()
		return
	}

	// Check peer identity, version, caps, and limits before lifting pre-handshake cap.
	if remoteHS.Version < p2p.BaseProtocolVersion {
		_ = rc.WriteDisc(p2p.DiscIncompatibleVersion, discWriteTimeout)
		_ = rc.Close()
		return
	}
	if remoteHS.ID != rc.RemoteID() {
		_ = rc.WriteDisc(p2p.DiscUnexpectedIdentity, discWriteTimeout)
		_ = rc.Close()
		return
	}
	if remoteHS.ID == s.selfID {
		_ = rc.WriteDisc(p2p.DiscSelf, discWriteTimeout)
		_ = rc.Close()
		return
	}

	matched := s.matchProtocols(remoteHS.Caps)
	if len(s.cfg.Protocols) > 0 && len(matched) == 0 {
		_ = rc.WriteDisc(p2p.DiscUselessPeer, discWriteTimeout)
		_ = rc.Close()
		return
	}

	peer := newLegacyPeer(ctx, rc, remoteHS, conn.RemoteAddr().String(), inbound, matched)

	s.mu.Lock()
	if s.stopped {
		s.mu.Unlock()
		_ = rc.WriteDisc(p2p.DiscQuitting, discWriteTimeout)
		_ = rc.Close()
		return
	}
	if _, exists := s.peers[remoteHS.ID]; exists {
		s.mu.Unlock()
		_ = rc.WriteDisc(p2p.DiscAlreadyConnected, discWriteTimeout)
		_ = rc.Close()
		return
	}
	if len(s.peers) >= s.cfg.MaxPeers {
		s.mu.Unlock()
		_ = rc.WriteDisc(p2p.DiscTooManyPeers, discWriteTimeout)
		_ = rc.Close()
		return
	}
	// Handshake & checkPeer succeeded: lift 2,057B frame cap to 10,485,769B!
	rc.SetHandshakeComplete()
	delete(s.handshaking, conn)
	s.peers[remoteHS.ID] = peer
	s.peerWG.Add(1)
	s.mu.Unlock()

	defer func() {
		s.mu.Lock()
		if cur, ok := s.peers[remoteHS.ID]; ok && cur == peer {
			delete(s.peers, remoteHS.ID)
		}
		s.mu.Unlock()
		s.peerWG.Done()
	}()

	peer.run()
}

type legacyPeer struct {
	rc         *RLPxConn
	id         p2p.NodeID
	name       string
	remoteAddr string
	inbound    bool
	caps       []p2p.Cap
	protocols  []p2p.Protocol

	tg         *common.TaskGroup
	writeCh    chan p2p.Msg
	readCh     chan p2p.Msg
	discOnce   sync.Once
	discReason atomic.Uint32
}

func newLegacyPeer(
	parent context.Context,
	rc *RLPxConn,
	hs p2p.ProtoHandshake,
	remoteAddr string,
	inbound bool,
	protocols []p2p.Protocol,
) *legacyPeer {
	p := &legacyPeer{
		rc:         rc,
		id:         hs.ID,
		name:       hs.Name,
		remoteAddr: remoteAddr,
		inbound:    inbound,
		caps:       append([]p2p.Cap(nil), hs.Caps...),
		protocols:  protocols,
		tg:         common.NewTaskGroup(parent),
		writeCh:    make(chan p2p.Msg, peerWriteQueueSize),
		readCh:     make(chan p2p.Msg, peerReadQueueSize),
	}
	p.discReason.Store(uint32(p2p.DiscRequested))
	return p
}

func (p *legacyPeer) ID() p2p.NodeID     { return p.id }
func (p *legacyPeer) Name() string       { return p.name }
func (p *legacyPeer) RemoteAddr() string { return p.remoteAddr }
func (p *legacyPeer) Inbound() bool      { return p.inbound }

func (p *legacyPeer) info() p2p.PeerInfo {
	return p2p.PeerInfo{
		ID:         p.id,
		Name:       p.name,
		RemoteAddr: p.remoteAddr,
		Inbound:    p.inbound,
		Caps:       append([]p2p.Cap(nil), p.caps...),
	}
}

func (p *legacyPeer) Disconnect(reason p2p.DiscReason) {
	p.discOnce.Do(func() {
		p.discReason.Store(uint32(reason))
		p.tg.Cancel()
		// Non-blocking best-effort disconnect frame: skips if writeLoop is already blocked
		// holding writeMu so Disconnect/Stop never stalls behind a 20s socket write.
		p.rc.TryWriteDisc(reason, discWriteTimeout)
		_ = p.rc.Close()
	})
}

func (p *legacyPeer) WriteMsg(msg p2p.Msg) error {
	if uint64(len(msg.Payload)) > uint64(p2p.MaxMsgSize) {
		return p2p.ErrMsgTooLarge
	}
	select {
	case p.writeCh <- msg:
		return nil
	case <-p.tg.Context().Done():
		return p2p.ErrServerStopped
	}
}

func (p *legacyPeer) ReadMsg() (p2p.Msg, error) {
	select {
	case msg := <-p.readCh:
		return msg, nil
	case <-p.tg.Context().Done():
		return p2p.Msg{}, p2p.ErrServerStopped
	}
}

func (p *legacyPeer) run() {
	p.tg.Go(p.readLoop)
	p.tg.Go(p.writeLoop)
	p.tg.Go(p.pingLoop)

	for _, proto := range p.protocols {
		pr := proto
		if pr.Run == nil {
			continue
		}
		p.tg.Go(func(context.Context) {
			err := pr.Run(p, p)
			reason := p2p.DiscSubprotocolError
			var dr p2p.DiscReason
			if err == nil {
				reason = p2p.DiscRequested
			} else if errors.As(err, &dr) {
				reason = dr
			}
			p.Disconnect(reason)
		})
	}

	<-p.tg.Context().Done()
	_ = p.rc.Close()
	p.tg.Stop()
}

func (p *legacyPeer) readLoop(ctx context.Context) {
	for {
		msg, err := p.rc.ReadMsg()
		if err != nil {
			p.Disconnect(p2p.DiscNetworkError)
			return
		}
		switch msg.Code {
		case p2p.DiscMsgCode:
			reason, _ := p2p.DecodeDiscReason(msg.Payload)
			p.discOnce.Do(func() {
				p.discReason.Store(uint32(reason))
				p.tg.Cancel()
				_ = p.rc.Close()
			})
			return
		case p2p.PingMsgCode:
			select {
			case p.writeCh <- p2p.Msg{Code: p2p.PongMsgCode, Payload: p2p.EmptyListRLP}:
			case <-ctx.Done():
				return
			}
		case p2p.PongMsgCode:
			// Pong received; keepalive verified.
		default:
			if msg.Code < p2p.BaseProtocolLength {
				p.Disconnect(p2p.DiscProtocolError)
				return
			}
			select {
			case p.readCh <- msg:
			case <-ctx.Done():
				return
			}
		}
	}
}

func (p *legacyPeer) writeLoop(ctx context.Context) {
	for {
		select {
		case msg := <-p.writeCh:
			if err := p.rc.WriteMsg(msg); err != nil {
				p.Disconnect(p2p.DiscNetworkError)
				return
			}
		case <-ctx.Done():
			return
		}
	}
}

func (p *legacyPeer) pingLoop(ctx context.Context) {
	ticker := time.NewTicker(RLPxPingInterval)
	defer ticker.Stop()
	for {
		select {
		case <-ticker.C:
			select {
			case p.writeCh <- p2p.Msg{Code: p2p.PingMsgCode, Payload: p2p.EmptyListRLP}:
			case <-ctx.Done():
				return
			}
		case <-ctx.Done():
			return
		}
	}
}
