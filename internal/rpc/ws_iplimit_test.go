package rpc

import (
	"bufio"
	"context"
	"crypto/rand"
	"encoding/base64"
	"errors"
	"io"
	"net"
	"net/http"
	"net/netip"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/common"
)

// Regression tests for #70 / LUP-209: MaxWSConnectionsPerIP is enforced on
// accepted TCP connections, before http.Server reads any upgrade header, and
// the WebSocket http.Server closes every non-upgraded connection after one
// reply instead of idling it in keep-alive.

var (
	testIPA = netip.MustParseAddr("198.51.100.7")
	testIPB = netip.MustParseAddr("203.0.113.9")
	loopIP  = netip.MustParseAddr("127.0.0.1")
)

// fakePeerListener rewrites the RemoteAddr of accepted connections to the
// addresses queued with next, in accept order, so loopback tests can model
// distinct peer IPs (macOS has only 127.0.0.1 on lo0). Tests dial
// sequentially after queuing, and the kernel accept queue is FIFO, so the
// n-th queued address labels the n-th dialed connection. A connection
// accepted with nothing queued keeps its real address.
type fakePeerListener struct {
	net.Listener
	mu    sync.Mutex
	queue []net.Addr
}

func (l *fakePeerListener) next(a net.Addr) {
	l.mu.Lock()
	l.queue = append(l.queue, a)
	l.mu.Unlock()
}

func (l *fakePeerListener) Accept() (net.Conn, error) {
	c, err := l.Listener.Accept()
	if err != nil {
		return nil, err
	}
	l.mu.Lock()
	defer l.mu.Unlock()
	if len(l.queue) == 0 {
		return c, nil
	}
	a := l.queue[0]
	l.queue = l.queue[1:]
	return &fakePeerConn{Conn: c, remote: a}, nil
}

type fakePeerConn struct {
	net.Conn
	remote net.Addr
}

func (c *fakePeerConn) RemoteAddr() net.Addr { return c.remote }

// CloseWrite keeps the half-close the per-IP refusal relies on.
func (c *fakePeerConn) CloseWrite() error {
	if cw, ok := c.Conn.(interface{ CloseWrite() error }); ok {
		return cw.CloseWrite()
	}
	return nil
}

func tcpAddrOf(ip string) net.Addr {
	return &net.TCPAddr{IP: net.ParseIP(ip), Port: 40000}
}

// opaqueAddr is a peer address that is not an IP (as a non-TCP transport
// might report).
type opaqueAddr string

func (a opaqueAddr) Network() string { return "opaque" }
func (a opaqueAddr) String() string  { return string(a) }

func startIPLimitWSServer(t *testing.T, mutate func(*Config)) (*WSServer, *fakePeerListener) {
	t.Helper()
	return startIPLimitWSServerWith(t, mutate, nil)
}

func startIPLimitWSServerWith(t *testing.T, mutate func(*Config), ipHook func(*wsIPLimitListener)) (*WSServer, *fakePeerListener) {
	t.Helper()
	disp := NewDispatcher(MaxBatchCalls, MaxBatchResponseBytes)
	cfg := DefaultConfig()
	cfg.EnableHTTP = false
	cfg.WSPort = 0
	if mutate != nil {
		mutate(&cfg)
	}
	s := NewWSServer(cfg, disp, NewSubscriptionManager(DefaultMaxSubsPerConn, DefaultMaxSubsGlobal))
	fake := &fakePeerListener{}
	s.listenerHook = func(ln net.Listener) net.Listener {
		fake.Listener = ln
		return fake
	}
	s.ipLimitHook = ipHook
	if err := s.Start(context.Background()); err != nil {
		t.Fatalf("WSServer.Start: %v", err)
	}
	t.Cleanup(func() { _ = s.Stop() })
	return s, fake
}

func dialRaw(t *testing.T, addr string) net.Conn {
	t.Helper()
	c, err := net.DialTimeout("tcp", addr, 2*time.Second)
	if err != nil {
		t.Fatalf("dial %s: %v", addr, err)
	}
	return c
}

func upgradeRequest(host string) string {
	var key [16]byte
	_, _ = rand.Read(key[:])
	return "GET / HTTP/1.1\r\n" +
		"Host: " + host + "\r\n" +
		"Upgrade: websocket\r\n" +
		"Connection: Upgrade\r\n" +
		"Sec-WebSocket-Version: 13\r\n" +
		"Sec-WebSocket-Key: " + base64.StdEncoding.EncodeToString(key[:]) + "\r\n\r\n"
}

// sendRequest writes raw on c and returns the response, bounded by timeout.
func sendRequest(c net.Conn, raw string, timeout time.Duration) (*http.Response, *bufio.Reader, error) {
	_ = c.SetDeadline(time.Now().Add(timeout))
	if raw != "" {
		if _, err := c.Write([]byte(raw)); err != nil {
			return nil, nil, err
		}
	}
	br := bufio.NewReader(c)
	resp, err := http.ReadResponse(br, &http.Request{Method: http.MethodGet})
	if err != nil {
		return nil, nil, err
	}
	_ = c.SetDeadline(time.Time{})
	return resp, br, nil
}

// expectServerClosed asserts the server closes c (EOF or reset) well before
// any keep-alive IdleTimeout: a read deadline timeout means it kept c open.
func expectServerClosed(t *testing.T, what string, c net.Conn, br *bufio.Reader) {
	t.Helper()
	_ = c.SetReadDeadline(time.Now().Add(3 * time.Second))
	var one [1]byte
	_, err := br.Read(one[:])
	var ne net.Error
	if err == nil || (errors.As(err, &ne) && ne.Timeout()) {
		t.Fatalf("%s: server kept the connection open after its reply (read err=%v), want EOF", what, err)
	}
}

func upgradeAs(t *testing.T, s *WSServer, fake *fakePeerListener, from net.Addr) (net.Conn, int) {
	t.Helper()
	if from != nil {
		fake.next(from)
	}
	c := dialRaw(t, s.Addr())
	resp, _, err := sendRequest(c, upgradeRequest(s.Addr()), 3*time.Second)
	if err != nil {
		_ = c.Close()
		t.Fatalf("upgrade from %v: %v", from, err)
	}
	_ = resp.Body.Close()
	if resp.StatusCode != http.StatusSwitchingProtocols {
		_ = c.Close()
		return nil, resp.StatusCode
	}
	return c, resp.StatusCode
}

func waitFor(t *testing.T, what string, cond func() bool) {
	t.Helper()
	deadline := time.Now().Add(3 * time.Second)
	for !cond() {
		if time.Now().After(deadline) {
			t.Fatalf("timed out waiting for %s", what)
		}
		time.Sleep(5 * time.Millisecond)
	}
}

func ipLimitOf(t *testing.T, s *WSServer) *wsIPLimitListener {
	t.Helper()
	s.mu.Lock()
	l := s.ipLimit
	s.mu.Unlock()
	if l == nil {
		t.Fatal("WSServer has no per-IP listener")
	}
	return l
}

func TestWSPerIPLimitDefaultIsDisabled(t *testing.T) {
	if got := DefaultConfig().MaxWSConnectionsPerIP; got != 0 {
		t.Fatalf("DefaultConfig().MaxWSConnectionsPerIP = %d, want 0 (off, upstream parity)", got)
	}
	if got := (Config{}).withDefaults().MaxWSConnectionsPerIP; got != 0 {
		t.Fatalf("withDefaults() MaxWSConnectionsPerIP = %d, want 0", got)
	}

	s, _ := startIPLimitWSServer(t, nil)
	s.mu.Lock()
	ipLimit := s.ipLimit
	s.mu.Unlock()
	if ipLimit != nil {
		t.Fatal("per-IP listener installed although MaxWSConnectionsPerIP == 0")
	}
	// With the limit off, one IP may hold many WebSockets and idle sockets.
	var held []net.Conn
	defer func() {
		for _, c := range held {
			_ = c.Close()
		}
	}()
	for i := 0; i < 4; i++ {
		held = append(held, dialRaw(t, s.Addr()))
	}
	for i := 0; i < 8; i++ {
		c, status := upgradeAs(t, s, nil, nil)
		if status != http.StatusSwitchingProtocols {
			t.Fatalf("upgrade %d with per-IP limit off = %d, want 101", i, status)
		}
		held = append(held, c)
	}
	waitFor(t, "8 active WebSockets", func() bool { return s.ActiveConnections() == 8 })
}

// The issue's attack: one IP opens sockets and never sends a header. They
// must be capped at MaxWSConnectionsPerIP when accepted, so they can hold
// neither the global MaxWSConnections slots nor block another IP's upgrade.
func TestWSPerIPLimitSlowPreUpgradeSocketsCannotStarveOtherIPs(t *testing.T) {
	const perIP = 2
	s, fake := startIPLimitWSServerWith(t, func(c *Config) {
		c.MaxWSConnectionsPerIP = perIP
		c.MaxWSConnections = 5
	}, func(l *wsIPLimitListener) {
		// Refusals stay in flight until their clients close below, so a
		// refusal that held a MaxWSConnections slot would starve IP B for
		// the whole test instead of for one budget.
		l.refusalBudget = time.Minute
	})
	l := ipLimitOf(t, s)
	addrA := tcpAddrOf(testIPA.String())

	// IP A: 12 idle sockets that never send a byte (more than the global cap).
	var idle []net.Conn
	defer func() {
		for _, c := range idle {
			_ = c.Close()
		}
	}()
	for i := 0; i < 12; i++ {
		fake.next(addrA)
		idle = append(idle, dialRaw(t, s.Addr()))
	}
	// The first perIP are held by http.Server waiting for headers; every
	// other one is refused at Accept with a 429 although it sent nothing,
	// and then closed.
	refused := 0
	for i, c := range idle[perIP:] {
		resp, br, err := sendRequest(c, "", 3*time.Second)
		if err != nil {
			t.Fatalf("idle socket %d over the per-IP cap: %v, want an immediate 429", i+perIP, err)
		}
		body, _ := io.ReadAll(resp.Body)
		if resp.StatusCode != http.StatusTooManyRequests || !resp.Close ||
			string(body) != wsPerIPRefusalBody {
			t.Fatalf("idle socket %d = (%d, close=%v, %q), want 429 Connection: close", i+perIP, resp.StatusCode, resp.Close, body)
		}
		expectServerClosed(t, "per-IP refusal", c, br)
		refused++
	}
	if refused != 12-perIP {
		t.Fatalf("refused %d idle sockets, want %d", refused, 12-perIP)
	}
	if got := l.count(testIPA); got != perIP {
		t.Fatalf("IP A holds %d slots, want %d", got, perIP)
	}
	if n := len(l.refusalSlots); n != 12-perIP {
		t.Fatalf("refusals in flight = %d, want %d (their clients are still open)", n, 12-perIP)
	}

	// IP B still gets both of its WebSockets (global slots in use: 2 + 2 of
	// 5) and they work, while A's idle sockets are still open.
	addrB := tcpAddrOf(testIPB.String())
	var bConns []net.Conn
	for i := 0; i < perIP; i++ {
		c, status := upgradeAs(t, s, fake, addrB)
		if status != http.StatusSwitchingProtocols {
			t.Fatalf("IP B upgrade %d while IP A holds idle sockets = %d, want 101", i, status)
		}
		bConns = append(bConns, c)
	}
	if err := writeWSFrame(bConns[0], wsOpText, []byte(`{"jsonrpc":"2.0","id":1,"method":"nope.nope"}`), true); err != nil {
		t.Fatalf("write RPC over IP B's WebSocket: %v", err)
	}
	_ = bConns[0].SetReadDeadline(time.Now().Add(3 * time.Second))
	if _, msg, err := readWSMessageMode(bufio.NewReader(bConns[0]), MaxWSFrameSize, false, nil, nil, nil); err != nil ||
		!strings.Contains(string(msg), `"id":1`) {
		t.Fatalf("RPC over IP B's WebSocket = (%s, %v)", msg, err)
	}

	// B is capped too, and a refused upgrade is a 429, as before #70.
	if c, status := upgradeAs(t, s, fake, addrB); status != http.StatusTooManyRequests {
		if c != nil {
			_ = c.Close()
		}
		t.Fatalf("IP B upgrade over its cap = %d, want 429", status)
	}
	if got := l.count(testIPB); got != perIP {
		t.Fatalf("IP B holds %d slots, want %d", got, perIP)
	}

	// Closing releases every slot (pre-upgrade sockets and hijacked
	// WebSockets alike) and removes the IPs from the map.
	for _, c := range idle {
		_ = c.Close()
	}
	idle = nil
	for _, c := range bConns {
		_ = c.Close()
	}
	waitFor(t, "all per-IP slots released", func() bool {
		return l.count(testIPA) == 0 && l.count(testIPB) == 0 && l.trackedIPs() == 0
	})
	waitFor(t, "no active WebSockets", func() bool { return s.ActiveConnections() == 0 })
	waitFor(t, "no refusals in flight", func() bool { return len(l.refusalSlots) == 0 })

	// A can connect again once its slots are free.
	c, status := upgradeAs(t, s, fake, addrA)
	if status != http.StatusSwitchingProtocols {
		t.Fatalf("IP A upgrade after its sockets closed = %d, want 101", status)
	}
	_ = c.Close()
}

// Every reply that is not an upgrade closes its TCP connection at once
// (keep-alives disabled), so a refused request never idles for
// HTTPIdleTimeout holding a listener slot or a per-IP slot.
func TestWSRejectedRequestsCloseConnectionPromptly(t *testing.T) {
	cases := []struct {
		name   string
		req    func(host string) string
		status int
	}{
		{"bad upgrade headers", func(h string) string {
			return "GET / HTTP/1.1\r\nHost: " + h + "\r\nConnection: Upgrade\r\nUpgrade: websocket\r\n\r\n"
		}, http.StatusBadRequest},
		{"plain GET", func(h string) string { return "GET / HTTP/1.1\r\nHost: " + h + "\r\n\r\n" }, http.StatusBadRequest},
		{"disallowed origin", func(h string) string {
			return strings.Replace(upgradeRequest(h), "\r\n\r\n", "\r\nOrigin: https://evil.example\r\n\r\n", 1)
		}, http.StatusForbidden},
		{"POST", func(h string) string {
			return "POST / HTTP/1.1\r\nHost: " + h + "\r\nContent-Length: 2\r\n\r\n{}"
		}, http.StatusMethodNotAllowed},
		{"non-root path", func(h string) string {
			return strings.Replace(upgradeRequest(h), "GET / ", "GET /foo ", 1)
		}, http.StatusOK},
		{"keep-alive requested", func(h string) string {
			return "GET / HTTP/1.1\r\nHost: " + h + "\r\nConnection: keep-alive\r\n\r\n"
		}, http.StatusBadRequest},
	}
	for _, perIP := range []int{0, 1} {
		s, _ := startIPLimitWSServer(t, func(c *Config) {
			c.MaxWSConnectionsPerIP = perIP
			c.WSOrigins = []string{"https://wallet.znn"}
		})
		for _, tc := range cases {
			c := dialRaw(t, s.Addr())
			resp, br, err := sendRequest(c, tc.req(s.Addr()), 3*time.Second)
			if err != nil {
				_ = c.Close()
				t.Fatalf("perIP=%d %s: %v", perIP, tc.name, err)
			}
			_, _ = io.Copy(io.Discard, resp.Body)
			_ = resp.Body.Close()
			if resp.StatusCode != tc.status {
				_ = c.Close()
				t.Fatalf("perIP=%d %s = %d, want %d", perIP, tc.name, resp.StatusCode, tc.status)
			}
			if !resp.Close {
				t.Errorf("perIP=%d %s: reply lacks Connection: close", perIP, tc.name)
			}
			// The server closes first; the client still holds its end.
			expectServerClosed(t, tc.name, c, br)
			if perIP > 0 {
				l := ipLimitOf(t, s)
				waitFor(t, tc.name+" per-IP slot release", func() bool { return l.trackedIPs() == 0 })
			}
			_ = c.Close()
		}
		// With MaxWSConnectionsPerIP = 1 this succeeds only because every
		// refused request above gave its slot back.
		c, status := upgradeAs(t, s, nil, nil)
		if status != http.StatusSwitchingProtocols {
			t.Fatalf("perIP=%d upgrade after refused requests = %d, want 101", perIP, status)
		}
		_ = c.Close()
		if perIP > 0 {
			l := ipLimitOf(t, s)
			waitFor(t, "WebSocket slot release", func() bool { return l.trackedIPs() == 0 })
		}
		// Browsers that send "Connection: keep-alive, Upgrade" still upgrade
		// with keep-alives disabled.
		kc := dialRaw(t, s.Addr())
		kreq := strings.Replace(upgradeRequest(s.Addr()), "Connection: Upgrade", "Connection: keep-alive, Upgrade", 1)
		kresp, _, err := sendRequest(kc, kreq, 3*time.Second)
		if err != nil || kresp.StatusCode != http.StatusSwitchingProtocols {
			t.Fatalf("perIP=%d keep-alive, Upgrade = (%v, %v), want 101", perIP, kresp, err)
		}
		_ = kc.Close()
		if err := s.Stop(); err != nil {
			t.Fatalf("Stop: %v", err)
		}
	}
}

// ::ffff:a.b.c.d and a.b.c.d are one peer; addresses that are not IPs share
// one bucket instead of being exempt.
func TestWSPeerIPNormalization(t *testing.T) {
	v4 := netip.MustParseAddr("192.0.2.1")
	cases := []struct {
		name string
		addr net.Addr
		want netip.Addr
	}{
		{"ipv4 4-byte", &net.TCPAddr{IP: net.IPv4(192, 0, 2, 1).To4(), Port: 1}, v4},
		{"ipv4 16-byte", &net.TCPAddr{IP: net.IPv4(192, 0, 2, 1).To16(), Port: 2}, v4},
		{"ipv4-mapped ipv6", &net.TCPAddr{IP: net.ParseIP("::ffff:192.0.2.1"), Port: 3}, v4},
		{"ipv6", &net.TCPAddr{IP: net.ParseIP("2001:db8::1"), Port: 4}, netip.MustParseAddr("2001:db8::1")},
		{"ipv6 zone", &net.TCPAddr{IP: net.ParseIP("fe80::1"), Zone: "en0"}, netip.MustParseAddr("fe80::1%en0")},
		{"string mapped", opaqueAddr("[::ffff:192.0.2.1]:80"), v4},
		{"string bare ip", opaqueAddr("192.0.2.1"), v4},
		{"nil", nil, netip.Addr{}},
		{"typed nil tcp", (*net.TCPAddr)(nil), netip.Addr{}},
		{"tcp without ip", &net.TCPAddr{Port: 5}, netip.Addr{}},
		{"unix", &net.UnixAddr{Name: "/tmp/sock", Net: "unix"}, netip.Addr{}},
		{"opaque", opaqueAddr("pipe"), netip.Addr{}},
	}
	for _, tc := range cases {
		if got := wsPeerIP(tc.addr); got != tc.want {
			t.Errorf("%s: wsPeerIP = %v, want %v", tc.name, got, tc.want)
		}
	}
	if wsPeerIP(&net.TCPAddr{IP: net.ParseIP("::1")}) == wsPeerIP(&net.TCPAddr{IP: net.ParseIP("127.0.0.1")}) {
		t.Fatal("::1 and 127.0.0.1 share a bucket")
	}

	// End to end: an IPv4-mapped peer and a plain IPv4 peer share one slot.
	s, fake := startIPLimitWSServer(t, func(c *Config) { c.MaxWSConnectionsPerIP = 1 })
	l := ipLimitOf(t, s)
	c1, status := upgradeAs(t, s, fake, &net.TCPAddr{IP: net.ParseIP("::ffff:198.51.100.7"), Port: 1000})
	if status != http.StatusSwitchingProtocols {
		t.Fatalf("mapped peer upgrade = %d, want 101", status)
	}
	if got := l.count(testIPA); got != 1 {
		t.Fatalf("mapped peer counted under %v: count=%d, want 1", testIPA, got)
	}
	if _, status := upgradeAs(t, s, fake, &net.TCPAddr{IP: net.IPv4(198, 51, 100, 7).To4(), Port: 1001}); status != http.StatusTooManyRequests {
		t.Fatalf("plain IPv4 peer while its mapped form holds the slot = %d, want 429", status)
	}
	_ = c1.Close()
	waitFor(t, "mapped slot release", func() bool { return l.trackedIPs() == 0 })

	// Unparseable peers are limited together, not exempted.
	c2, status := upgradeAs(t, s, fake, opaqueAddr("pipe-1"))
	if status != http.StatusSwitchingProtocols {
		t.Fatalf("first opaque peer upgrade = %d, want 101", status)
	}
	if _, status := upgradeAs(t, s, fake, opaqueAddr("pipe-2")); status != http.StatusTooManyRequests {
		t.Fatalf("second opaque peer upgrade = %d, want 429 (shared bucket)", status)
	}
	_ = c2.Close()
	waitFor(t, "opaque slot release", func() bool { return l.trackedIPs() == 0 })
}

// Concurrent upgrades and closes, by clients and by the server, never let an
// IP exceed its cap, never leak or double-release a slot, and leave the map
// empty (run under -race).
func TestWSPerIPLimitConcurrentUpgradesAndCloses(t *testing.T) {
	const perIP = 4
	s, _ := startIPLimitWSServer(t, func(c *Config) {
		c.MaxWSConnectionsPerIP = perIP
		c.MaxWSConnections = 64
	})
	l := ipLimitOf(t, s)

	// l.count is the number of open server-side sockets of the IP: taken at
	// Accept, given back when the socket is closed. (ActiveConnections is not
	// sampled: a WebSocket leaves s.conns just after its socket is closed, so
	// it can briefly overlap the upgrade that took the freed slot.)
	var over atomic.Int32
	sampleTG := common.NewTaskGroup(context.Background())
	sampleTG.Go(func(ctx context.Context) {
		for ctx.Err() == nil {
			if n := l.count(loopIP); n > perIP {
				over.Store(int32(n))
			}
			time.Sleep(100 * time.Microsecond)
		}
	})

	var upgraded, refused atomic.Int32
	var failures sync.Map
	tg := common.NewTaskGroup(context.Background())
	for w := 0; w < 16; w++ {
		tg.Go(func(context.Context) {
			for i := 0; i < 12; i++ {
				c, err := net.DialTimeout("tcp", s.Addr(), 2*time.Second)
				if err != nil {
					failures.Store(err.Error(), true)
					return
				}
				resp, br, err := sendRequest(c, upgradeRequest(s.Addr()), 5*time.Second)
				if err != nil {
					_ = c.Close()
					failures.Store("upgrade: "+err.Error(), true)
					continue
				}
				switch resp.StatusCode {
				case http.StatusTooManyRequests:
					refused.Add(1)
					_ = c.Close()
				case http.StatusSwitchingProtocols:
					upgraded.Add(1)
					switch (w + i) % 3 {
					case 0: // client drops the socket
					case 1: // client sends a close frame
						_ = writeWSFrame(c, wsOpClose, []byte{0x03, 0xe8}, true)
					case 2: // invalid JSON: the server closes the WebSocket
						_ = writeWSFrame(c, wsOpText, []byte(`{bad`), true)
						_ = c.SetReadDeadline(time.Now().Add(3 * time.Second))
						_, _ = io.Copy(io.Discard, br)
					}
					_ = c.Close()
				default:
					_ = c.Close()
					failures.Store("unexpected status "+resp.Status, true)
				}
			}
		})
	}
	tg.Stop()
	sampleTG.Stop()

	failures.Range(func(k, _ any) bool {
		t.Errorf("client failure: %v", k)
		return true
	})
	if n := over.Load(); n != 0 {
		t.Fatalf("observed %d connections for one IP, cap is %d", n, perIP)
	}
	if upgraded.Load() == 0 {
		t.Fatal("no upgrade succeeded")
	}
	waitFor(t, "all per-IP slots released", func() bool { return l.trackedIPs() == 0 })
	waitFor(t, "no active WebSockets", func() bool { return s.ActiveConnections() == 0 })
	waitFor(t, "no refusals in flight", func() bool { return len(l.refusalSlots) == 0 })
	t.Logf("upgraded=%d refused=%d", upgraded.Load(), refused.Load())

	// The full cap is available again.
	var conns []net.Conn
	for i := 0; i < perIP; i++ {
		c, status := upgradeAs(t, s, nil, nil)
		if status != http.StatusSwitchingProtocols {
			t.Fatalf("upgrade %d after churn = %d, want 101", i, status)
		}
		conns = append(conns, c)
	}
	// Server shutdown closes the WebSockets and releases their slots.
	if err := s.Stop(); err != nil {
		t.Fatalf("Stop: %v", err)
	}
	for _, c := range conns {
		_ = c.Close()
	}
	if n := l.trackedIPs(); n != 0 {
		t.Fatalf("%d IPs still hold slots after Stop", n)
	}
}

// chanListener feeds the per-IP listener connections built by the test.
type chanListener struct {
	ch     chan net.Conn
	closed chan struct{}
	once   sync.Once
}

func newChanListener() *chanListener {
	return &chanListener{ch: make(chan net.Conn), closed: make(chan struct{})}
}

func (l *chanListener) Accept() (net.Conn, error) {
	select {
	case c := <-l.ch:
		return c, nil
	case <-l.closed:
		return nil, net.ErrClosed
	}
}

func (l *chanListener) Close() error {
	l.once.Do(func() { close(l.closed) })
	return nil
}

func (l *chanListener) Addr() net.Addr { return opaqueAddr("chan") }

// A refused peer that never reads cannot stall Accept, no more than
// maxPendingWSPerIPRefusals refused connections are held at once (past that
// they are closed immediately), and each refusal ends at its budget.
func TestWSPerIPRefusalNeverBlocksAccept(t *testing.T) {
	inner := newChanListener()
	tg := common.NewTaskGroup(context.Background())
	defer tg.Stop()
	l := newWSIPLimitListener(inner, 1, tg.Go)
	// Long enough that no refusal below ends on its own before the test
	// releases it; set before the first Accept.
	l.refusalBudget = time.Minute

	type accepted struct {
		c   net.Conn
		err error
	}
	results := make(chan accepted, 16)
	acceptTG := common.NewTaskGroup(context.Background())
	defer acceptTG.Stop()
	// Runs first: unblocks Accept, and any refusal stuck writing to a peer.
	var clients []net.Conn
	defer func() {
		_ = inner.Close()
		for _, c := range clients {
			_ = c.Close()
		}
	}()
	acceptTG.Go(func(context.Context) {
		for {
			c, err := l.Accept()
			results <- accepted{c, err}
			if err != nil {
				return
			}
		}
	})

	// net.Pipe has no buffer, so a refusal's 429 write blocks for as long as
	// its peer does not read.
	feed := func(ip string) net.Conn {
		t.Helper()
		srvSide, cliSide := net.Pipe()
		select {
		case inner.ch <- &fakePeerConn{Conn: srvSide, remote: tcpAddrOf(ip)}:
		case <-time.After(2 * time.Second):
			t.Fatalf("Accept stalled: connection from %s not taken", ip)
		}
		clients = append(clients, cliSide)
		return cliSide
	}
	expectEOF := func(what string, c net.Conn) {
		t.Helper()
		_ = c.SetReadDeadline(time.Now().Add(2 * time.Second))
		if _, err := c.Read(make([]byte, 1)); !errors.Is(err, io.EOF) {
			t.Fatalf("%s: read err = %v, want immediate EOF (closed without a response)", what, err)
		}
	}

	heldA := feed(testIPA.String())
	first := <-results
	if first.err != nil {
		t.Fatalf("first Accept: %v", first.err)
	}

	var stalled []net.Conn
	for i := 0; i < maxPendingWSPerIPRefusals; i++ {
		stalled = append(stalled, feed(testIPA.String()))
	}
	waitFor(t, "every refusal slot held", func() bool { return len(l.refusalSlots) == maxPendingWSPerIPRefusals })

	// Past the bound, a refused connection is closed at once.
	expectEOF("refusal past the bound", feed(testIPA.String()))

	// Accept is not stalled: another IP is admitted while every refusal
	// slot is held by a peer that does not read.
	feedB := feed(testIPB.String())
	select {
	case r := <-results:
		if r.err != nil || wsPeerIP(r.c.RemoteAddr()) != testIPB {
			t.Fatalf("Accept for IP B = (%v, %v)", r.c, r.err)
		}
		_ = r.c.Close()
	case <-time.After(2 * time.Second):
		t.Fatal("Accept stalled behind refusals that cannot write")
	}
	_ = feedB.Close()

	// A refusal ends when its peer goes away and gives its slot back.
	for _, c := range stalled {
		_ = c.Close()
	}
	waitFor(t, "refusals released after their peers closed", func() bool { return len(l.refusalSlots) == 0 })

	// The admitted connection's slot is released exactly once.
	if got := l.count(testIPA); got != 1 {
		t.Fatalf("IP A count = %d, want 1", got)
	}
	_ = first.c.Close()
	_ = first.c.Close()
	if n := l.trackedIPs(); n != 0 {
		t.Fatalf("%d IPs tracked after close, want 0", n)
	}
	_ = heldA.Close()

	// A server that is stopping closes a refused connection without spawning
	// and without leaking its refusal slot.
	tg.Stop()
	admitted := feed(testIPA.String())
	r := <-results
	if r.err != nil {
		t.Fatalf("Accept after stop: %v", r.err)
	}
	expectEOF("refusal while stopping", feed(testIPA.String()))
	if n := len(l.refusalSlots); n != 0 {
		t.Fatalf("refusal slot leaked when spawn failed: %d", n)
	}
	_ = r.c.Close()
	_ = admitted.Close()
	_ = inner.Close()
	if r := <-results; !errors.Is(r.err, net.ErrClosed) {
		t.Fatalf("Accept after close = %v, want net.ErrClosed", r.err)
	}
}

// A refused peer that neither reads nor closes is dropped at the refusal
// budget.
func TestWSPerIPRefusalEndsAtBudget(t *testing.T) {
	inner := newChanListener()
	tg := common.NewTaskGroup(context.Background())
	defer tg.Stop()
	refusalDone := make(chan time.Time, 1)
	l := newWSIPLimitListener(inner, 1, func(fn func(context.Context)) bool {
		return tg.Go(func(ctx context.Context) {
			fn(ctx)
			refusalDone <- time.Now()
		})
	})
	l.refusalBudget = 50 * time.Millisecond

	acceptTG := common.NewTaskGroup(context.Background())
	defer acceptTG.Stop()
	// Runs before acceptTG.Stop so the blocked Accept returns.
	defer func() { _ = inner.Close() }()
	admitted := make(chan net.Conn, 1)
	acceptTG.Go(func(context.Context) {
		c, err := l.Accept()
		if err == nil {
			admitted <- c
			_, _ = l.Accept()
		}
	})
	srv1, cli1 := net.Pipe()
	inner.ch <- &fakePeerConn{Conn: srv1, remote: tcpAddrOf(testIPA.String())}
	held := <-admitted
	defer func() { _ = held.Close(); _ = cli1.Close() }()

	srv2, cli2 := net.Pipe()
	defer func() { _ = cli2.Close() }()
	start := time.Now()
	inner.ch <- &fakePeerConn{Conn: srv2, remote: tcpAddrOf(testIPA.String())}
	var ended time.Time
	select {
	case ended = <-refusalDone:
	case <-time.After(3 * time.Second):
		t.Fatal("refusal of a peer that neither reads nor closes outlived its budget")
	}
	if d := ended.Sub(start); d < l.refusalBudget {
		t.Fatalf("refusal ended after %v, before its %v budget although its peer was still there", d, l.refusalBudget)
	}
	waitFor(t, "refusal slot released", func() bool { return len(l.refusalSlots) == 0 })
	if _, err := cli2.Read(make([]byte, 1)); err == nil {
		t.Fatal("refused peer still readable after its refusal ended")
	}
}

// Closing a connection any number of times, concurrently, gives its IP's slot
// back exactly once, so repeated closes cannot let the IP past its cap.
func TestWSPerIPSlotReleasedExactlyOnce(t *testing.T) {
	inner := newChanListener()
	tg := common.NewTaskGroup(context.Background())
	defer tg.Stop()
	const perIP = 2
	l := newWSIPLimitListener(inner, perIP, tg.Go)

	results := make(chan net.Conn, 8)
	acceptTG := common.NewTaskGroup(context.Background())
	defer acceptTG.Stop()
	var clients []net.Conn
	defer func() {
		_ = inner.Close()
		for _, c := range clients {
			_ = c.Close()
		}
	}()
	acceptTG.Go(func(context.Context) {
		for {
			c, err := l.Accept()
			if err != nil {
				return
			}
			results <- c
		}
	})
	admit := func() net.Conn {
		t.Helper()
		srvSide, cliSide := net.Pipe()
		clients = append(clients, cliSide)
		inner.ch <- &fakePeerConn{Conn: srvSide, remote: tcpAddrOf(testIPA.String())}
		select {
		case c := <-results:
			return c
		case <-time.After(2 * time.Second):
			t.Fatal("connection under the cap was not admitted")
			return nil
		}
	}

	c1, c2 := admit(), admit()
	if got := l.count(testIPA); got != perIP {
		t.Fatalf("count = %d, want %d", got, perIP)
	}
	closeTG := common.NewTaskGroup(context.Background())
	for i := 0; i < 8; i++ {
		closeTG.Go(func(context.Context) { _ = c1.Close() })
	}
	closeTG.Stop()
	if got := l.count(testIPA); got != perIP-1 {
		t.Fatalf("count after closing one connection 8 times = %d, want %d", got, perIP-1)
	}

	// Exactly one slot is free: one more connection is admitted, the next
	// is refused.
	c3 := admit()
	srvSide, cliSide := net.Pipe()
	clients = append(clients, cliSide)
	inner.ch <- &fakePeerConn{Conn: srvSide, remote: tcpAddrOf(testIPA.String())}
	_ = cliSide.SetReadDeadline(time.Now().Add(2 * time.Second))
	resp, err := http.ReadResponse(bufio.NewReader(cliSide), nil)
	if err != nil || resp.StatusCode != http.StatusTooManyRequests {
		t.Fatalf("connection over the cap after repeated closes = (%v, %v), want 429", resp, err)
	}
	_ = resp.Body.Close()
	if got := l.count(testIPA); got != perIP {
		t.Fatalf("count = %d, want %d", got, perIP)
	}
	_ = c2.Close()
	_ = c3.Close()
	_ = c3.Close()
	if n := l.trackedIPs(); n != 0 {
		t.Fatalf("%d IPs tracked after every connection closed, want 0", n)
	}
}
