package legacy

import (
	"bytes"
	"context"
	"errors"
	"io"
	"net"
	"runtime"
	"runtime/pprof"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/p2p"
)

// LUP-177 / #41 regression tests: inbound handshake admission must not let idle
// or trickling TCP clients from one source exhaust the pending pool.

// fakeOriginListener rewrites each accepted connection's remote IP so loopback
// tests can model distinct public source hosts.
type fakeOriginListener struct {
	net.Listener
	assign   func(n int) net.IP
	accepted atomic.Int64
}

func (l *fakeOriginListener) Accept() (net.Conn, error) {
	c, err := l.Listener.Accept()
	if err != nil {
		return nil, err
	}
	n := int(l.accepted.Add(1)) - 1
	ip := l.assign(n)
	if ip == nil {
		return c, nil
	}
	port := 0
	if ta, ok := c.RemoteAddr().(*net.TCPAddr); ok {
		port = ta.Port
	}
	return &fakeOriginConn{Conn: c, remote: &net.TCPAddr{IP: ip, Port: port}}, nil
}

type fakeOriginConn struct {
	net.Conn
	remote net.Addr
}

func (c *fakeOriginConn) RemoteAddr() net.Addr { return c.remote }

func (s *LegacyServer) pendingSnapshot() (inUse int, byIP map[string]int, handshaking int) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	byIP = make(map[string]int, len(s.pendingByIP))
	for k, v := range s.pendingByIP {
		byIP[k] = v
	}
	return len(s.pendingSem), byIP, len(s.handshaking)
}

func admissionHoldProto() p2p.Protocol {
	return p2p.Protocol{
		Name:    "eth",
		Version: 61,
		Length:  9,
		Run: func(peer p2p.Peer, rw p2p.MsgReadWriter) error {
			_, err := rw.ReadMsg()
			return err
		},
	}
}

func startAdmissionServer(t *testing.T, ctx context.Context, cfg ServerConfig, hook func(net.Listener) net.Listener) *LegacyServer {
	t.Helper()
	if cfg.Key == nil {
		cfg.Key = mustKey(t)
	}
	if cfg.ListenAddr == "" {
		cfg.ListenAddr = "127.0.0.1:0"
	}
	if len(cfg.Protocols) == 0 {
		cfg.Protocols = []p2p.Protocol{admissionHoldProto()}
	}
	cfg.NoDiscovery = true
	s, err := NewServer(cfg)
	if err != nil {
		t.Fatal(err)
	}
	s.listenerHook = hook
	if err := s.Start(ctx); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = s.Stop() })
	return s
}

func waitUntil(t *testing.T, timeout time.Duration, what string, cond func() bool) {
	t.Helper()
	deadline := time.Now().Add(timeout)
	for !cond() {
		if time.Now().After(deadline) {
			t.Fatalf("timed out after %v waiting for %s", timeout, what)
		}
		time.Sleep(10 * time.Millisecond)
	}
}

func dialIdle(t *testing.T, addr string) net.Conn {
	t.Helper()
	c, err := net.DialTimeout("tcp", addr, 2*time.Second)
	if err != nil {
		t.Fatalf("dial %s: %v", addr, err)
	}
	t.Cleanup(func() { _ = c.Close() })
	return c
}

// closeWatch records when the server closed a client connection. Any bytes the
// server sends first (e.g. its base protocol handshake frame) are discarded.
type closeWatch struct {
	done    chan struct{}
	elapsed time.Duration // since start; -1 if still open after max
}

func watchServerClose(c net.Conn, start time.Time, max time.Duration) *closeWatch {
	w := &closeWatch{done: make(chan struct{})}
	go func() {
		defer close(w.done)
		_ = c.SetReadDeadline(start.Add(max))
		_, err := io.Copy(io.Discard, c)
		var ne net.Error
		if errors.As(err, &ne) && ne.Timeout() {
			w.elapsed = -1
			return
		}
		w.elapsed = time.Since(start)
	}()
	return w
}

func (w *closeWatch) closedByServer() bool {
	select {
	case <-w.done:
		return w.elapsed >= 0
	default:
		return false
	}
}

func (w *closeWatch) wait() time.Duration {
	<-w.done
	return w.elapsed
}

func countClosed(ws []*closeWatch) int {
	n := 0
	for _, w := range ws {
		if w.closedByServer() {
			n++
		}
	}
	return n
}

// rawInboundHandshake completes the RLPx + base protocol handshake against addr
// and returns the first frame the server sends.
func rawInboundHandshake(t *testing.T, addr string, targetID p2p.NodeID) (p2p.Msg, net.Conn, error) {
	t.Helper()
	cliKey := mustKey(t)
	conn, err := net.DialTimeout("tcp", addr, 2*time.Second)
	if err != nil {
		return p2p.Msg{}, nil, err
	}
	rc, err := DoEncHandshakeClient(conn, cliKey, targetID)
	if err != nil {
		return p2p.Msg{}, conn, err
	}
	writeDone := make(chan error, 1)
	go func() {
		writeDone <- rc.WriteMsg(p2p.Msg{
			Code: p2p.HandshakeMsgCode,
			Payload: p2p.EncodeProtoHandshake(p2p.ProtoHandshake{
				Version:    p2p.BaseProtocolVersion,
				Name:       "raw-legit",
				Caps:       []p2p.Cap{{Name: "eth", Version: 61}},
				ListenPort: 35995,
				ID:         cliKey.NodeID(),
			}),
		})
	}()
	first, err := rc.ReadMsg()
	if werr := <-writeDone; err == nil {
		err = werr
	}
	return first, conn, err
}

// (a) Ten idle sockets from one public IP must not stop peers on other IPs from
// completing inbound handshakes, and the idle sockets must be cut at the 5s
// total handshake deadline (was 20s + 30s, with all legit inbound dropped).
func TestLegacyInboundIdleSocketsFromOneIPCannotStarveOtherPeers(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	const attackerSockets = 10
	attackerIP := net.IPv4(203, 0, 113, 66).To4()
	var attackPhase atomic.Bool
	attackPhase.Store(true)
	var fl *fakeOriginListener
	hook := func(ln net.Listener) net.Listener {
		fl = &fakeOriginListener{Listener: ln, assign: func(n int) net.IP {
			if attackPhase.Load() {
				return attackerIP
			}
			return net.IPv4(198, 51, 100, byte(1+n%250)).To4()
		}}
		return fl
	}
	srv := startAdmissionServer(t, ctx, ServerConfig{
		MaxPendingPeers: p2p.DefaultMaxPendingPeers, // 10, the shipped default
	}, hook)
	if srv.cfg.HandshakeTimeout != RLPxHandshakeTimeout || RLPxHandshakeTimeout != 5*time.Second {
		t.Fatalf("default handshake budget = %v (const %v), want 5s", srv.cfg.HandshakeTimeout, RLPxHandshakeTimeout)
	}

	start := time.Now()
	watches := make([]*closeWatch, attackerSockets)
	for i := range watches {
		watches[i] = watchServerClose(dialIdle(t, srv.ListenAddr()), start, 15*time.Second)
	}
	waitUntil(t, 3*time.Second, "attacker sockets accepted", func() bool {
		return fl.accepted.Load() >= attackerSockets
	})

	// Only DefaultLegacyMaxPendingPerIP sockets may occupy pending slots; the
	// rest are closed straight away.
	const overCap = attackerSockets - DefaultLegacyMaxPendingPerIP
	waitUntil(t, 2*time.Second, "over-cap attacker sockets closed", func() bool {
		return countClosed(watches) >= overCap
	})
	time.Sleep(200 * time.Millisecond)
	if n := countClosed(watches); n != overCap {
		t.Fatalf("attacker sockets closed immediately = %d, want %d", n, overCap)
	}
	var held []*closeWatch
	for _, w := range watches {
		if !w.closedByServer() {
			held = append(held, w)
		}
	}
	inUse, byIP, _ := srv.pendingSnapshot()
	if inUse != DefaultLegacyMaxPendingPerIP || byIP[attackerIP.String()] != DefaultLegacyMaxPendingPerIP || len(byIP) != 1 {
		t.Fatalf("pending after attack: inUse=%d byIP=%v", inUse, byIP)
	}

	// Legitimate peers from other public IPs complete their handshakes while the
	// attacker's sockets are still idle (well inside the 5s budget).
	attackPhase.Store(false)
	const legit = 3
	for i := 0; i < legit; i++ {
		p := startAdmissionServer(t, ctx, ServerConfig{}, nil)
		if err := p.AddPeer(srv.SelfEnode()); err != nil {
			t.Fatal(err)
		}
	}
	waitUntil(t, 3*time.Second, "legit inbound peers admitted", func() bool { return srv.PeerCount() == legit })
	if elapsed := time.Since(start); elapsed >= RLPxHandshakeTimeout {
		t.Fatalf("legit peers needed %v, i.e. they waited for the attacker's slots to expire", elapsed)
	}
	for _, pi := range srv.Peers() {
		if !pi.Inbound || !strings.HasPrefix(pi.RemoteAddr, "198.51.100.") {
			t.Fatalf("unexpected inbound peer %+v (expected non-exempt public source)", pi)
		}
	}
	// Admitted peers release their pending slot; only the attacker's remain.
	inUse, byIP, _ = srv.pendingSnapshot()
	if inUse != DefaultLegacyMaxPendingPerIP || len(byIP) != 1 {
		t.Fatalf("pending after legit admissions: inUse=%d byIP=%v", inUse, byIP)
	}

	if n := countClosed(held); n != 0 {
		t.Fatalf("%d held attacker sockets closed before the handshake deadline", n)
	}

	// The held idle sockets are closed by the 5s total handshake deadline.
	for _, w := range held {
		d := w.wait()
		if d < 0 {
			t.Fatal("held idle socket was never closed")
		}
		if d < RLPxHandshakeTimeout-100*time.Millisecond || d > RLPxHandshakeTimeout+3*time.Second {
			t.Fatalf("held idle socket closed after %v, want ~%v", d, RLPxHandshakeTimeout)
		}
	}
	waitUntil(t, 2*time.Second, "pending slots released", func() bool {
		inUse, byIP, hs := srv.pendingSnapshot()
		return inUse == 0 && len(byIP) == 0 && hs == 0
	})

	// No leaked per-IP accounting: the same source gets its full share again.
	attackPhase.Store(true)
	before := fl.accepted.Load()
	again := []*closeWatch{
		watchServerClose(dialIdle(t, srv.ListenAddr()), time.Now(), 10*time.Second),
		watchServerClose(dialIdle(t, srv.ListenAddr()), time.Now(), 10*time.Second),
	}
	waitUntil(t, 3*time.Second, "re-dials accepted", func() bool { return fl.accepted.Load() >= before+2 })
	waitUntil(t, 2*time.Second, "attacker re-admitted", func() bool {
		inUse, byIP, _ := srv.pendingSnapshot()
		return inUse == 2 && byIP[attackerIP.String()] == 2
	})
	if countClosed(again) != 0 {
		t.Fatal("re-dialed socket closed although its source was back under the cap")
	}
	if srv.PeerCount() != legit {
		t.Fatalf("legit peers dropped: PeerCount=%d", srv.PeerCount())
	}
}

// (b) Idle, trickling and post-ECIES-stalled clients are all cut at the total
// handshake deadline, release every slot, and leave no goroutines behind.
// Not parallel so the goroutine count is stable.
func TestLegacyInboundHandshakeDeadlineBoundsSlowPeersWithoutLeaks(t *testing.T) {
	baseline := runtime.NumGoroutine()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	const hsTimeout = 600 * time.Millisecond
	srvKey := mustKey(t)
	srv := startAdmissionServer(t, ctx, ServerConfig{
		Key:                  srvKey,
		HandshakeTimeout:     hsTimeout,
		MaxPendingPeers:      10,
		MaxPendingPerIP:      4,
		EnforceLoopbackIPCap: true, // count 127.0.0.1 like a public source
	}, nil)
	addr := srv.ListenAddr()

	// 1. Fully idle socket.
	start := time.Now()
	idle := watchServerClose(dialIdle(t, addr), start, 10*time.Second)

	// 2. Trickler: one byte of a would-be authMsg every 50ms.
	tc := dialIdle(t, addr)
	trickleDone := make(chan struct{})
	go func() {
		defer close(trickleDone)
		for i := 0; i < authWireLen; i++ {
			if _, err := tc.Write([]byte{0x04}); err != nil {
				return
			}
			time.Sleep(50 * time.Millisecond)
		}
	}()
	trickle := watchServerClose(tc, start, 10*time.Second)

	// 3. Completes the ECIES handshake, then never sends the base protocol
	// handshake (previously held for a further 30s read timeout).
	sc := dialIdle(t, addr)
	if _, err := DoEncHandshakeClient(sc, mustKey(t), srvKey.NodeID()); err != nil {
		t.Fatalf("stalled client ECIES handshake: %v", err)
	}
	stalled := watchServerClose(sc, start, 10*time.Second)

	waitUntil(t, time.Second, "slow clients pending", func() bool {
		inUse, _, _ := srv.pendingSnapshot()
		return inUse == 3
	})
	for name, w := range map[string]*closeWatch{"idle": idle, "trickle": trickle, "stalled-proto": stalled} {
		d := w.wait()
		if d < 0 {
			t.Fatalf("%s client never closed by server", name)
		}
		if d < hsTimeout-50*time.Millisecond || d > hsTimeout+2*time.Second {
			t.Fatalf("%s client closed after %v, want ~%v total handshake budget", name, d, hsTimeout)
		}
	}
	<-trickleDone
	waitUntil(t, 2*time.Second, "slots released", func() bool {
		inUse, byIP, hs := srv.pendingSnapshot()
		return inUse == 0 && len(byIP) == 0 && hs == 0
	})

	// A real peer still handshakes in well under the budget and then releases
	// its pending slot even though its session stays open.
	peer := startAdmissionServer(t, ctx, ServerConfig{}, nil)
	if err := peer.AddPeer(srv.SelfEnode()); err != nil {
		t.Fatal(err)
	}
	waitUntil(t, 3*time.Second, "legit peer admitted", func() bool { return srv.PeerCount() == 1 })
	waitUntil(t, time.Second, "legit peer slot released", func() bool {
		inUse, byIP, hs := srv.pendingSnapshot()
		return inUse == 0 && len(byIP) == 0 && hs == 0
	})
	// Session outlives the handshake budget once SetHandshakeComplete lifts it.
	time.Sleep(hsTimeout + 200*time.Millisecond)
	if srv.PeerCount() != 1 || peer.PeerCount() != 1 {
		t.Fatalf("admitted session dropped after handshake budget: (%d, %d)", srv.PeerCount(), peer.PeerCount())
	}

	if err := peer.Stop(); err != nil {
		t.Fatal(err)
	}
	if err := srv.Stop(); err != nil {
		t.Fatal(err)
	}
	cancel()
	deadline := time.Now().Add(3 * time.Second)
	for runtime.NumGoroutine() > baseline && time.Now().Before(deadline) {
		time.Sleep(20 * time.Millisecond)
	}
	if n := runtime.NumGoroutine(); n > baseline {
		var buf bytes.Buffer
		_ = pprof.Lookup("goroutine").WriteTo(&buf, 1)
		t.Fatalf("goroutine leak: %d running after Stop, baseline %d\n%s", n, baseline, buf.String())
	}
}

// Loopback/private sources (single-host devnets) are exempt from the per-IP
// pending cap, and admitted peers never keep holding pending slots.
func TestLegacyInboundLoopbackExemptAndAdmittedPeersReleaseSlots(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	srv := startAdmissionServer(t, ctx, ServerConfig{MaxPendingPeers: 8}, nil)
	if srv.maxPendingPerIP != DefaultLegacyMaxPendingPerIP {
		t.Fatalf("maxPendingPerIP = %d, want %d", srv.maxPendingPerIP, DefaultLegacyMaxPendingPerIP)
	}

	// More idle loopback sockets than the per-IP cap: all admitted (exempt).
	const idleN = 5
	start := time.Now()
	idle := make([]net.Conn, idleN)
	for i := range idle {
		idle[i] = dialIdle(t, srv.ListenAddr())
	}
	waitUntil(t, 2*time.Second, "exempt idle sockets pending", func() bool {
		inUse, _, _ := srv.pendingSnapshot()
		return inUse == idleN
	})
	if _, byIP, _ := srv.pendingSnapshot(); len(byIP) != 0 {
		t.Fatalf("exempt loopback sources were counted: %v", byIP)
	}

	// 6 loopback peers dial concurrently through the 3 remaining slots. Before
	// the fix, admitted peers held their slot for the whole session, so only 3
	// could ever connect.
	const peersN = 6
	for i := 0; i < peersN; i++ {
		p := startAdmissionServer(t, ctx, ServerConfig{}, nil)
		if err := p.AddPeer(srv.SelfEnode()); err != nil {
			t.Fatal(err)
		}
	}
	waitUntil(t, 4*time.Second, "loopback peers admitted", func() bool { return srv.PeerCount() == peersN })
	if time.Since(start) >= RLPxHandshakeTimeout {
		t.Fatalf("loopback peers only connected after the idle sockets expired")
	}
	if inUse, _, _ := srv.pendingSnapshot(); inUse != idleN {
		t.Fatalf("pending in use = %d after admissions, want %d (only idle sockets)", inUse, idleN)
	}

	for _, c := range idle {
		_ = c.Close()
	}
	waitUntil(t, 2*time.Second, "slots released after idle close", func() bool {
		inUse, _, hs := srv.pendingSnapshot()
		return inUse == 0 && hs == 0
	})
	if srv.PeerCount() != peersN {
		t.Fatalf("PeerCount = %d, want %d", srv.PeerCount(), peersN)
	}
}

// When every global slot is busy, a new connection waits for a slot (go-zenon
// listenLoop parity) instead of being dropped, and Stop is not blocked by it.
func TestLegacyInboundWaitsForPendingSlotInsteadOfDropping(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	distinct := func(ln net.Listener) net.Listener {
		return &fakeOriginListener{Listener: ln, assign: func(n int) net.IP {
			return net.IPv4(198, 51, 100, byte(1+n%250)).To4()
		}}
	}

	const hsTimeout = time.Second
	srv := startAdmissionServer(t, ctx, ServerConfig{
		MaxPendingPeers:  2,
		HandshakeTimeout: hsTimeout,
	}, distinct)
	if srv.maxPendingPerIP != 1 {
		t.Fatalf("maxPendingPerIP = %d, want clamp to MaxPendingPeers/2 = 1", srv.maxPendingPerIP)
	}
	dialIdle(t, srv.ListenAddr())
	dialIdle(t, srv.ListenAddr())
	waitUntil(t, 2*time.Second, "global pending pool full", func() bool {
		inUse, _, _ := srv.pendingSnapshot()
		return inUse == 2
	})

	start := time.Now()
	first, conn, err := rawInboundHandshake(t, srv.ListenAddr(), srv.SelfID())
	if conn != nil {
		defer conn.Close()
	}
	if err != nil {
		t.Fatalf("queued inbound handshake failed after %v: %v (connection dropped instead of waiting for a slot)", time.Since(start), err)
	}
	if first.Code != p2p.HandshakeMsgCode {
		t.Fatalf("first frame code 0x%x, want handshake", first.Code)
	}
	if elapsed := time.Since(start); elapsed > hsTimeout+2*time.Second {
		t.Fatalf("queued handshake took %v", elapsed)
	}
	waitUntil(t, 2*time.Second, "queued peer admitted", func() bool { return srv.PeerCount() == 1 })

	// Stop must not hang behind an accept loop that is waiting for a slot.
	srv2 := startAdmissionServer(t, ctx, ServerConfig{MaxPendingPeers: 2}, distinct)
	for i := 0; i < 3; i++ {
		dialIdle(t, srv2.ListenAddr())
	}
	waitUntil(t, 2*time.Second, "srv2 pool full", func() bool {
		inUse, _, _ := srv2.pendingSnapshot()
		return inUse == 2
	})
	stopStart := time.Now()
	if err := srv2.Stop(); err != nil {
		t.Fatal(err)
	}
	if d := time.Since(stopStart); d > time.Second {
		t.Fatalf("Stop took %v with a connection queued for a pending slot", d)
	}
}

func TestLegacyInboundPendingLimitConfigAndOriginKeys(t *testing.T) {
	t.Parallel()

	s, err := NewServer(ServerConfig{Key: mustKey(t)})
	if err != nil {
		t.Fatal(err)
	}
	if cap(s.pendingSem) != DefaultLegacyMaxAcceptConns || s.maxPendingPerIP != DefaultLegacyMaxPendingPerIP || s.cfg.HandshakeTimeout != RLPxHandshakeTimeout {
		t.Fatalf("defaults: pending=%d perIP=%d hs=%v", cap(s.pendingSem), s.maxPendingPerIP, s.cfg.HandshakeTimeout)
	}
	for _, tc := range []struct{ pending, perIP, want int }{
		{10, 0, 2},
		{10, 8, 5},
		{3, 5, 1},
		{1, 0, 1},
	} {
		s, err := NewServer(ServerConfig{Key: mustKey(t), MaxPendingPeers: tc.pending, MaxPendingPerIP: tc.perIP})
		if err != nil {
			t.Fatal(err)
		}
		if s.maxPendingPerIP != tc.want {
			t.Fatalf("MaxPendingPeers=%d MaxPendingPerIP=%d -> %d, want %d", tc.pending, tc.perIP, s.maxPendingPerIP, tc.want)
		}
	}

	tcp := func(ip string) net.Addr { return &net.TCPAddr{IP: net.ParseIP(ip), Port: 30303} }
	for _, tc := range []struct {
		ip      string
		enforce bool
		key     string
		counted bool
	}{
		{"203.0.113.5", false, "203.0.113.5", true},
		{"::ffff:203.0.113.5", false, "203.0.113.5", true},
		{"127.0.0.1", false, "", false},
		{"10.1.2.3", false, "", false},
		{"192.168.1.9", false, "", false},
		{"fe80::1", false, "", false},
		{"127.0.0.1", true, "127.0.0.1", true},
		{"2001:db8:1:2::1", false, "2001:db8:1:2::/64", true},
		{"2001:db8:1:2:ffff:ffff:ffff:9", false, "2001:db8:1:2::/64", true},
		{"2001:db8:1:3::1", false, "2001:db8:1:3::/64", true},
	} {
		s.cfg.EnforceLoopbackIPCap = tc.enforce
		key, counted := s.pendingOriginKey(tcp(tc.ip))
		if key != tc.key || counted != tc.counted {
			t.Fatalf("pendingOriginKey(%s, enforce=%v) = (%q, %v), want (%q, %v)", tc.ip, tc.enforce, key, counted, tc.key, tc.counted)
		}
	}
}

// The base protocol handshake shares the ECIES handshake deadline instead of a
// fresh 30s read timeout; SetHandshakeComplete restores per-frame timeouts.
func TestRLPxHandshakeDeadlineCapsFramesUntilComplete(t *testing.T) {
	t.Parallel()
	clientKey := mustKey(t)
	serverKey := mustKey(t)
	cConn, sConn := net.Pipe()
	defer cConn.Close()
	defer sConn.Close()

	const budget = 300 * time.Millisecond
	start := time.Now()
	deadline := start.Add(budget)
	var (
		srvRC  *RLPxConn
		srvErr error
	)
	done := make(chan struct{})
	go func() {
		defer close(done)
		srvRC, srvErr = doEncHandshakeServer(sConn, serverKey, deadline)
	}()
	cliRC, cliErr := doEncHandshakeClient(cConn, clientKey, serverKey.NodeID(), deadline)
	<-done
	if cliErr != nil || srvErr != nil {
		t.Fatalf("handshake: cli=%v srv=%v", cliErr, srvErr)
	}

	// Client never sends its protocol handshake: the server read must give up
	// at the shared deadline, not after RLPxReadTimeout.
	_, err := srvRC.ReadMsg()
	var ne net.Error
	if !errors.As(err, &ne) || !ne.Timeout() {
		t.Fatalf("pre-handshake ReadMsg err = %v, want timeout", err)
	}
	if elapsed := time.Since(start); elapsed > budget+time.Second {
		t.Fatalf("pre-handshake ReadMsg returned after %v, want ~%v", elapsed, budget)
	}
	if got := srvRC.frameDeadline(RLPxWriteTimeout); got.After(deadline) {
		t.Fatalf("pre-handshake write deadline %v exceeds handshake deadline %v", got, deadline)
	}

	cliRC.SetHandshakeComplete()
	if got := cliRC.frameDeadline(RLPxReadTimeout); time.Until(got) < RLPxReadTimeout-time.Second {
		t.Fatalf("post-handshake read deadline only %v away, want ~%v", time.Until(got), RLPxReadTimeout)
	}
}
