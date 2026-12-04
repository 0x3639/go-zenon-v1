package rpc

import (
	"context"
	"io"
	"net"
	"net/netip"
	"strconv"
	"sync"
	"time"
)

// Bounds on the work spent refusing a connection over MaxWSConnectionsPerIP
// (#70, LUP-209).
const (
	// wsPerIPRefusalBudget bounds how long a refused connection is held to
	// write its 429 and read the client's request before it is closed.
	wsPerIPRefusalBudget = 1 * time.Second
	// wsPerIPRefusalDrainBytes bounds how much of a refused client's request
	// is read (and discarded) so closing the socket does not reset it before
	// the client has read the 429.
	wsPerIPRefusalDrainBytes = 64 << 10
	// maxPendingWSPerIPRefusals bounds how many refused connections are held
	// at once. Past it a refused connection is closed without a response, so
	// a flood of refused connections costs neither unbounded goroutines nor
	// file descriptors, and never stalls Accept.
	maxPendingWSPerIPRefusals = 64
)

const wsPerIPRefusalBody = "too many websocket connections from this IP\n"

// wsPerIPRefusalResponse is the complete HTTP/1.1 reply written to a
// connection refused at Accept for exceeding MaxWSConnectionsPerIP. It is the
// response http.Error(w, ..., 429) produces on a server with keep-alives
// disabled.
var wsPerIPRefusalResponse = []byte("HTTP/1.1 429 Too Many Requests\r\n" +
	"Content-Type: text/plain; charset=utf-8\r\n" +
	"X-Content-Type-Options: nosniff\r\n" +
	"Connection: close\r\n" +
	"Content-Length: " + strconv.Itoa(len(wsPerIPRefusalBody)) + "\r\n" +
	"\r\n" +
	wsPerIPRefusalBody)

// wsIPLimitListener enforces MaxWSConnectionsPerIP at the TCP Accept layer
// (#70, LUP-209), before http.Server reads a single byte of the upgrade
// request. Every accepted connection takes one slot of its peer IP for its
// whole lifetime: while http.Server reads headers (up to ReadHeaderTimeout),
// while the handler runs, and, after the upgrade hijacks it, for as long as
// the WebSocket stays open. Closing the connection releases the slot once.
// A connection that would take an IP past the limit is not handed to
// http.Server at all; it receives the 429 in wsPerIPRefusalResponse from a
// bounded, deadline-limited goroutine and is closed.
//
// The listener sits beneath limitListener, so a refused connection never
// holds one of the MaxWSConnections slots, and one IP can never hold more of
// them than MaxWSConnectionsPerIP, however slowly it sends its headers.
type wsIPLimitListener struct {
	net.Listener
	maxPerIP int
	// spawn runs a refusal in a goroutine owned by the WSServer's TaskGroup
	// (so Stop joins it) and reports whether it was started.
	spawn func(fn func(ctx context.Context)) bool
	// refusalBudget is wsPerIPRefusalBudget; internal tests may change it
	// before the first Accept.
	refusalBudget time.Duration

	mu     sync.Mutex
	counts map[netip.Addr]int

	refusalSlots chan struct{}
}

func newWSIPLimitListener(ln net.Listener, maxPerIP int, spawn func(fn func(ctx context.Context)) bool) *wsIPLimitListener {
	return &wsIPLimitListener{
		Listener:      ln,
		maxPerIP:      maxPerIP,
		spawn:         spawn,
		refusalBudget: wsPerIPRefusalBudget,
		counts:        make(map[netip.Addr]int, 32),
		refusalSlots:  make(chan struct{}, maxPendingWSPerIPRefusals),
	}
}

// Accept returns the next connection whose peer IP is under the limit.
// Connections over it are refused without blocking the accept loop.
func (l *wsIPLimitListener) Accept() (net.Conn, error) {
	for {
		c, err := l.Listener.Accept()
		if err != nil {
			return nil, err
		}
		ip := wsPeerIP(c.RemoteAddr())
		if l.acquire(ip) {
			return &wsIPLimitConn{Conn: c, l: l, ip: ip}, nil
		}
		l.refuse(c)
	}
}

func (l *wsIPLimitListener) acquire(ip netip.Addr) bool {
	l.mu.Lock()
	defer l.mu.Unlock()
	if l.counts[ip] >= l.maxPerIP {
		return false
	}
	l.counts[ip]++
	return true
}

func (l *wsIPLimitListener) release(ip netip.Addr) {
	l.mu.Lock()
	if n := l.counts[ip]; n <= 1 {
		delete(l.counts, ip)
	} else {
		l.counts[ip] = n - 1
	}
	l.mu.Unlock()
}

// count returns the slots ip currently holds.
func (l *wsIPLimitListener) count(ip netip.Addr) int {
	l.mu.Lock()
	n := l.counts[ip]
	l.mu.Unlock()
	return n
}

// trackedIPs returns how many distinct IPs currently hold a slot.
func (l *wsIPLimitListener) trackedIPs() int {
	l.mu.Lock()
	n := len(l.counts)
	l.mu.Unlock()
	return n
}

// refuse answers c with a 429 in a bounded goroutine, or closes it at once
// when maxPendingWSPerIPRefusals refusals are already in flight or the
// server is stopping. It never blocks.
func (l *wsIPLimitListener) refuse(c net.Conn) {
	select {
	case l.refusalSlots <- struct{}{}:
	default:
		_ = c.Close()
		return
	}
	started := l.spawn != nil && l.spawn(func(ctx context.Context) {
		defer func() { <-l.refusalSlots }()
		writeWSPerIPRefusal(ctx, c, l.refusalBudget)
	})
	if !started {
		<-l.refusalSlots
		_ = c.Close()
	}
}

// writeWSPerIPRefusal writes the 429, half-closes, and reads the client's
// request until the client closes, wsPerIPRefusalDrainBytes have been read,
// budget elapses, or ctx is canceled, then closes c. Reading before the close
// keeps the kernel from answering unread request bytes with a reset that
// could discard the 429 before the client reads it.
func writeWSPerIPRefusal(ctx context.Context, c net.Conn, budget time.Duration) {
	stop := context.AfterFunc(ctx, func() { _ = c.Close() })
	defer func() {
		stop()
		_ = c.Close()
	}()
	_ = c.SetDeadline(time.Now().Add(budget))
	if _, err := c.Write(wsPerIPRefusalResponse); err != nil {
		return
	}
	if cw, ok := c.(interface{ CloseWrite() error }); ok {
		_ = cw.CloseWrite()
	}
	_, _ = io.Copy(io.Discard, io.LimitReader(c, wsPerIPRefusalDrainBytes))
}

// wsIPLimitConn releases its IP's slot exactly once when closed, whether
// http.Server closes it or the WebSocket that hijacked it does.
type wsIPLimitConn struct {
	net.Conn
	l    *wsIPLimitListener
	ip   netip.Addr
	once sync.Once
}

func (c *wsIPLimitConn) Close() error {
	err := c.Conn.Close()
	c.once.Do(func() { c.l.release(c.ip) })
	return err
}

// wsPeerIP returns the per-IP bucket of a peer address: its IP with any
// IPv4-mapped IPv6 form unmapped, so ::ffff:192.0.2.1 and 192.0.2.1 share
// one bucket. An IPv6 zone is kept, since it names the link the peer is on.
// Every address that cannot be parsed (never the case for the TCP listener
// the WSServer uses) shares the invalid netip.Addr bucket, so such peers are
// limited together rather than exempted.
func wsPeerIP(addr net.Addr) netip.Addr {
	switch a := addr.(type) {
	case nil:
		return netip.Addr{}
	case *net.TCPAddr:
		if a == nil {
			return netip.Addr{}
		}
		return a.AddrPort().Addr().Unmap()
	}
	s := addr.String()
	if ap, err := netip.ParseAddrPort(s); err == nil {
		return ap.Addr().Unmap()
	}
	if ip, err := netip.ParseAddr(s); err == nil {
		return ip.Unmap()
	}
	return netip.Addr{}
}
