package p2p

import (
	"fmt"
	"net"
	"net/url"
	"strconv"
	"strings"
)

// Enode represents a parsed Legacy DevP2P node endpoint ("enode://<hex128>@<ip>:<tcp>[?discport=<udp>]").
type Enode struct {
	ID  NodeID
	IP  net.IP
	TCP uint16
	UDP uint16
}

// ParseEnode strictly parses a Legacy DevP2P enode URL according to PR #353 (spec/08 §1.2):
//   - Checks url.Parse error BEFORE inspecting u.Scheme.
//   - Requires scheme == "enode", no password, no path, no fragment.
//   - Requires 128-hex on-curve secp256k1 NodeID (0 < X, Y < p).
//   - Requires literal IP via net.ParseIP (rejects DNS names and IPv6 %zone IDs).
//   - Requires uint16 TCP port and optional ?discport=<uint16> (defaults UDP = TCP).
func ParseEnode(raw string) (*Enode, error) {
	u, err := url.Parse(raw)
	if err != nil {
		return nil, fmt.Errorf("%w: %v", ErrInvalidEnode, err)
	}
	if u.Scheme != "enode" {
		return nil, fmt.Errorf("%w: invalid scheme %q (want \"enode\")", ErrInvalidEnode, u.Scheme)
	}
	if u.User == nil {
		return nil, fmt.Errorf("%w: missing node ID", ErrInvalidEnode)
	}
	if _, hasPassword := u.User.Password(); hasPassword {
		return nil, fmt.Errorf("%w: unexpected password in userinfo", ErrInvalidEnode)
	}
	if u.Path != "" {
		return nil, fmt.Errorf("%w: unexpected path %q", ErrInvalidEnode, u.Path)
	}
	if u.Fragment != "" {
		return nil, fmt.Errorf("%w: unexpected fragment %q", ErrInvalidEnode, u.Fragment)
	}

	id, err := ParseNodeID(u.User.Username())
	if err != nil {
		return nil, fmt.Errorf("%w: %v", ErrInvalidEnode, err)
	}

	host, portStr, err := net.SplitHostPort(u.Host)
	if err != nil {
		return nil, fmt.Errorf("%w: invalid host:port %q: %v", ErrInvalidEnode, u.Host, err)
	}
	if strings.Contains(host, "%") {
		return nil, fmt.Errorf("%w: IPv6 zone identifier not allowed in %q", ErrInvalidEnode, host)
	}
	ip := net.ParseIP(host)
	if ip == nil {
		return nil, fmt.Errorf("%w: host %q is not a literal IP address", ErrInvalidEnode, host)
	}
	if ip4 := ip.To4(); ip4 != nil {
		ip = ip4
	}

	tcpPort, err := strconv.ParseUint(portStr, 10, 16)
	if err != nil {
		return nil, fmt.Errorf("%w: invalid TCP port %q: %v", ErrInvalidEnode, portStr, err)
	}

	udpPort := tcpPort
	if u.RawQuery != "" {
		qv, err := url.ParseQuery(u.RawQuery)
		if err != nil {
			return nil, fmt.Errorf("%w: invalid query %q: %v", ErrInvalidEnode, u.RawQuery, err)
		}
		for key := range qv {
			if key != "discport" {
				return nil, fmt.Errorf("%w: unknown query parameter %q", ErrInvalidEnode, key)
			}
		}
		vals := qv["discport"]
		if len(vals) != 1 || vals[0] == "" {
			return nil, fmt.Errorf("%w: invalid discport query parameter", ErrInvalidEnode)
		}
		parsedUDP, err := strconv.ParseUint(vals[0], 10, 16)
		if err != nil {
			return nil, fmt.Errorf("%w: invalid discport %q: %v", ErrInvalidEnode, vals[0], err)
		}
		udpPort = parsedUDP
	}

	return &Enode{
		ID:  id,
		IP:  ip,
		TCP: uint16(tcpPort),
		UDP: uint16(udpPort),
	}, nil
}

// String formats e back into canonical enode:// URL form.
func (e *Enode) String() string {
	hostPort := net.JoinHostPort(e.IP.String(), strconv.Itoa(int(e.TCP)))
	if e.UDP != e.TCP {
		return fmt.Sprintf("enode://%s@%s?discport=%d", e.ID.Hex(), hostPort, e.UDP)
	}
	return fmt.Sprintf("enode://%s@%s", e.ID.Hex(), hostPort)
}

// TCPAddr returns the TCP endpoint address of e.
func (e *Enode) TCPAddr() *net.TCPAddr {
	return &net.TCPAddr{IP: e.IP, Port: int(e.TCP)}
}

// UDPAddr returns the UDP discovery endpoint address of e.
func (e *Enode) UDPAddr() *net.UDPAddr {
	return &net.UDPAddr{IP: e.IP, Port: int(e.UDP)}
}
