package legacy

import (
	"context"
	"errors"
	"net"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/codec/rlp"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
)

// LUP-172 (issue #37): sender-aware filtering of node records relayed in PacketNeighbors.

// ip4 returns the 4-byte form of an IPv4 literal; ip16 returns the 16-byte form of any
// literal, so IPv4 literals come back as IPv4-mapped IPv6 (::ffff:a.b.c.d).
func ip4(s string) net.IP { return net.ParseIP(s).To4() }

func ip16(s string) net.IP { return net.ParseIP(s).To16() }

// relaySenders are representative sender addresses for each trust class. Every
// representation of a class must behave identically.
var relaySenders = []struct {
	class string // "public", "lan" or "loopback"
	ip    net.IP
}{
	{"public", ip4("8.8.8.8")},
	{"public", ip16("8.8.8.8")}, // IPv4-mapped public
	{"public", ip16("2606:4700:4700::1111")},
	{"public", ip16("64:ff9b::808:808")}, // NAT64 of a public IPv4
	{"public", ip4("192.0.2.7")},         // special-purpose senders get no extra trust
	{"public", ip16("2001:db8::7")},
	{"public", ip16("2002:a00:1::1")}, // 6to4 tunnels arrive over the internet
	{"public", nil},                   // unknown sender
	{"public", net.IP{}},
	{"public", ip4("224.0.0.1")}, // invalid sender
	{"lan", ip4("10.0.0.1")},
	{"lan", ip16("10.0.0.1")}, // IPv4-mapped private
	{"lan", ip4("172.16.0.1")},
	{"lan", ip4("192.168.1.20")},
	{"lan", ip4("100.64.0.20")}, // CGNAT / overlay VPN
	{"lan", ip4("169.254.10.1")},
	{"lan", ip16("fd00::20")},
	{"lan", ip16("fe80::20")},
	{"lan", ip16("64:ff9b::a00:14")}, // NAT64 of 10.0.0.20
	{"loopback", ip4("127.0.0.1")},
	{"loopback", ip4("127.1.2.3")},
	{"loopback", ip16("127.0.0.1")}, // IPv4-mapped loopback
	{"loopback", ip16("::1")},
}

// relayIPCases lists relayed addresses with the expected checkRelayIP error for each
// sender class.
var relayIPCases = []struct {
	name                          string
	ip                            net.IP
	scope                         ipScope
	fromPublic, fromLAN, fromLoop error
}{
	// Invalid targets: rejected from every sender.
	{"nil", nil, ipScopeInvalid, errRelayInvalidIP, errRelayInvalidIP, errRelayInvalidIP},
	{"empty", net.IP{}, ipScopeInvalid, errRelayInvalidIP, errRelayInvalidIP, errRelayInvalidIP},
	{"3-byte", net.IP{10, 0, 0}, ipScopeInvalid, errRelayInvalidIP, errRelayInvalidIP, errRelayInvalidIP},
	{"5-byte", net.IP{10, 0, 0, 1, 2}, ipScopeInvalid, errRelayInvalidIP, errRelayInvalidIP, errRelayInvalidIP},
	{"v4 unspecified", ip4("0.0.0.0"), ipScopeInvalid, errRelayInvalidIP, errRelayInvalidIP, errRelayInvalidIP},
	{"v4 this-network", ip4("0.1.2.3"), ipScopeInvalid, errRelayInvalidIP, errRelayInvalidIP, errRelayInvalidIP},
	{"v4 limited broadcast", ip4("255.255.255.255"), ipScopeInvalid, errRelayInvalidIP, errRelayInvalidIP, errRelayInvalidIP},
	{"v4 multicast", ip4("224.0.0.1"), ipScopeInvalid, errRelayInvalidIP, errRelayInvalidIP, errRelayInvalidIP},
	{"v4 multicast top", ip4("239.255.255.250"), ipScopeInvalid, errRelayInvalidIP, errRelayInvalidIP, errRelayInvalidIP},
	{"mapped unspecified", ip16("0.0.0.0"), ipScopeInvalid, errRelayInvalidIP, errRelayInvalidIP, errRelayInvalidIP},
	{"mapped broadcast", ip16("255.255.255.255"), ipScopeInvalid, errRelayInvalidIP, errRelayInvalidIP, errRelayInvalidIP},
	{"mapped multicast", ip16("224.0.0.251"), ipScopeInvalid, errRelayInvalidIP, errRelayInvalidIP, errRelayInvalidIP},
	{"v6 unspecified", ip16("::"), ipScopeInvalid, errRelayInvalidIP, errRelayInvalidIP, errRelayInvalidIP},
	{"v6 all-nodes multicast", ip16("ff02::1"), ipScopeInvalid, errRelayInvalidIP, errRelayInvalidIP, errRelayInvalidIP},
	{"v6 site multicast", ip16("ff05::2"), ipScopeInvalid, errRelayInvalidIP, errRelayInvalidIP, errRelayInvalidIP},
	{"v6 global multicast", ip16("ff0e::1"), ipScopeInvalid, errRelayInvalidIP, errRelayInvalidIP, errRelayInvalidIP},
	{"nat64 of multicast", ip16("64:ff9b::e000:1"), ipScopeInvalid, errRelayInvalidIP, errRelayInvalidIP, errRelayInvalidIP},

	// Loopback: only a loopback sender may relay it.
	{"v4 loopback", ip4("127.0.0.1"), ipScopeLoopback, errRelayLoopback, errRelayLoopback, nil},
	{"v4 loopback /8", ip4("127.255.255.254"), ipScopeLoopback, errRelayLoopback, errRelayLoopback, nil},
	{"mapped loopback", ip16("127.0.0.1"), ipScopeLoopback, errRelayLoopback, errRelayLoopback, nil},
	{"v6 loopback", ip16("::1"), ipScopeLoopback, errRelayLoopback, errRelayLoopback, nil},
	{"nat64 of loopback", ip16("64:ff9b::7f00:1"), ipScopeLoopback, errRelayLoopback, errRelayLoopback, nil},

	// LAN: only a LAN or loopback sender may relay it.
	{"v4 10/8", ip4("10.0.0.1"), ipScopeLAN, errRelayLAN, nil, nil},
	{"v4 172.16/12 low", ip4("172.16.0.0"), ipScopeLAN, errRelayLAN, nil, nil},
	{"v4 172.16/12 high", ip4("172.31.255.255"), ipScopeLAN, errRelayLAN, nil, nil},
	{"v4 192.168/16", ip4("192.168.1.1"), ipScopeLAN, errRelayLAN, nil, nil},
	{"v4 CGNAT low", ip4("100.64.0.0"), ipScopeLAN, errRelayLAN, nil, nil},
	{"v4 CGNAT high", ip4("100.127.255.255"), ipScopeLAN, errRelayLAN, nil, nil},
	{"v4 link-local metadata", ip4("169.254.169.254"), ipScopeLAN, errRelayLAN, nil, nil},
	{"mapped 10/8", ip16("10.0.0.1"), ipScopeLAN, errRelayLAN, nil, nil},
	{"mapped link-local", ip16("169.254.169.254"), ipScopeLAN, errRelayLAN, nil, nil},
	{"mapped CGNAT", ip16("100.100.100.100"), ipScopeLAN, errRelayLAN, nil, nil},
	{"v6 ULA fc", ip16("fc00::1"), ipScopeLAN, errRelayLAN, nil, nil},
	{"v6 ULA fd", ip16("fd12:3456:789a::1"), ipScopeLAN, errRelayLAN, nil, nil},
	{"v6 link-local", ip16("fe80::1"), ipScopeLAN, errRelayLAN, nil, nil},
	{"v6 site-local", ip16("fec0::1"), ipScopeLAN, errRelayLAN, nil, nil},
	{"v6 local-use nat64", ip16("64:ff9b:1::a00:1"), ipScopeLAN, errRelayLAN, nil, nil},
	{"nat64 of 10/8", ip16("64:ff9b::a00:1"), ipScopeLAN, errRelayLAN, nil, nil},
	{"nat64 of link-local", ip16("64:ff9b::a9fe:a9fe"), ipScopeLAN, errRelayLAN, nil, nil},

	// Special-purpose: only a LAN or loopback sender may relay it.
	{"v4 TEST-NET-1", ip4("192.0.2.1"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"v4 TEST-NET-2", ip4("198.51.100.1"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"v4 TEST-NET-3", ip4("203.0.113.1"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"v4 benchmarking", ip4("198.19.255.255"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"v4 IETF protocol", ip4("192.0.0.8"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"v4 6to4 relay anycast", ip4("192.88.99.1"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"v4 AS112", ip4("192.175.48.1"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"v4 reserved", ip4("240.0.0.1"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"v4 reserved high", ip4("255.255.255.254"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"mapped TEST-NET-3", ip16("203.0.113.5"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"v6 documentation", ip16("2001:db8::1"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"v6 documentation 3fff", ip16("3fff::1"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"v6 6to4", ip16("2002:a00:1::1"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"v6 teredo", ip16("2001::1"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"v6 ORCHIDv2", ip16("2001:20::1"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"v6 discard", ip16("100::1"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"v6 ipv4-compatible", ip16("::a00:1"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"v6 ipv4-compatible loopback", ip16("::7f00:1"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"v6 SRv6 SID", ip16("5f00::1"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"v6 outside 2000::/3", ip16("4000::1"), ipScopeSpecial, errRelaySpecial, nil, nil},
	{"nat64 of TEST-NET-1", ip16("64:ff9b::c000:201"), ipScopeSpecial, errRelaySpecial, nil, nil},

	// Globally routable: accepted from every sender.
	{"v4 public", ip4("8.8.8.8"), ipScopePublic, nil, nil, nil},
	{"v4 below CGNAT", ip4("100.63.255.255"), ipScopePublic, nil, nil, nil},
	{"v4 above CGNAT", ip4("100.128.0.0"), ipScopePublic, nil, nil, nil},
	{"v4 below 172.16/12", ip4("172.15.255.255"), ipScopePublic, nil, nil, nil},
	{"v4 above 172.16/12", ip4("172.32.0.0"), ipScopePublic, nil, nil, nil},
	{"v4 192.0.1.x", ip4("192.0.1.1"), ipScopePublic, nil, nil, nil},
	{"v4 1.0.0.1", ip4("1.0.0.1"), ipScopePublic, nil, nil, nil},
	{"v4 223.255.255.255", ip4("223.255.255.255"), ipScopePublic, nil, nil, nil},
	{"mapped public", ip16("8.8.8.8"), ipScopePublic, nil, nil, nil},
	{"v6 public", ip16("2606:4700:4700::1111"), ipScopePublic, nil, nil, nil},
	{"v6 public 2a00", ip16("2a00:1450:4001::1"), ipScopePublic, nil, nil, nil},
	{"v6 IANA 2001:200", ip16("2001:200::1"), ipScopePublic, nil, nil, nil},
	{"nat64 of public", ip16("64:ff9b::808:808"), ipScopePublic, nil, nil, nil},
}

func TestClassifyIPScope(t *testing.T) {
	t.Parallel()
	for _, tc := range relayIPCases {
		if got := classifyIPScope(tc.ip); got != tc.scope {
			t.Errorf("classifyIPScope(%s %v) = %s, want %s", tc.name, tc.ip, got, tc.scope)
		}
	}
	// Sender classes must match their label.
	for _, s := range relaySenders {
		got := classifyIPScope(s.ip)
		var ok bool
		switch s.class {
		case "public":
			ok = got != ipScopeLoopback && got != ipScopeLAN
		case "lan":
			ok = got == ipScopeLAN
		case "loopback":
			ok = got == ipScopeLoopback
		}
		if !ok {
			t.Errorf("sender %v classified as %s, inconsistent with class %q", s.ip, got, s.class)
		}
	}
}

func TestCheckRelayIPSenderMatrix(t *testing.T) {
	t.Parallel()
	for _, tc := range relayIPCases {
		for _, s := range relaySenders {
			var want error
			switch s.class {
			case "public":
				want = tc.fromPublic
			case "lan":
				want = tc.fromLAN
			case "loopback":
				want = tc.fromLoop
			}
			if got := checkRelayIP(s.ip, tc.ip); !errors.Is(got, want) {
				t.Errorf("checkRelayIP(sender %s %v, %s %v) = %v, want %v", s.class, s.ip, tc.name, tc.ip, got, want)
			}
		}
	}
}

func TestCheckRelayNode(t *testing.T) {
	t.Parallel()
	id := mustKey(t).NodeID()
	loop := ip4("127.0.0.1")
	cases := []struct {
		name   string
		sender net.IP
		node   *p2p.Enode
		want   error
	}{
		{"nil node", loop, nil, errRelayInvalidIP},
		{"zero UDP port", loop, &p2p.Enode{ID: id, IP: ip4("8.8.8.8"), UDP: 0, TCP: 30303}, errRelayZeroPort},
		{"zero UDP port beats IP check", ip4("8.8.8.8"), &p2p.Enode{ID: id, IP: loop, UDP: 0, TCP: 30303}, errRelayZeroPort},
		{"zero TCP port allowed", loop, &p2p.Enode{ID: id, IP: ip4("8.8.8.8"), UDP: 30303, TCP: 0}, nil},
		{"public relays loopback", ip4("8.8.8.8"), &p2p.Enode{ID: id, IP: loop, UDP: 30303}, errRelayLoopback},
		{"public relays LAN", ip4("8.8.8.8"), &p2p.Enode{ID: id, IP: ip4("10.0.0.1"), UDP: 30303}, errRelayLAN},
		{"loopback relays loopback", loop, &p2p.Enode{ID: id, IP: ip4("127.0.0.2"), UDP: 30303}, nil},
		{"multicast", loop, &p2p.Enode{ID: id, IP: ip4("224.0.0.1"), UDP: 30303}, errRelayInvalidIP},
	}
	for _, tc := range cases {
		if got := checkRelayNode(tc.sender, tc.node); !errors.Is(got, tc.want) {
			t.Errorf("%s: checkRelayNode = %v, want %v", tc.name, got, tc.want)
		}
	}
}

func tableContains(d *DiscoveryV4, id p2p.NodeID) bool {
	d.mu.Lock()
	defer d.mu.Unlock()
	for _, b := range d.buckets {
		for _, n := range b {
			if n.ID == id {
				return true
			}
		}
	}
	return false
}

func TestAddCandidateNodeRelayFilter(t *testing.T) {
	t.Parallel()
	d, err := NewDiscoveryV4(DiscoveryV4Config{Key: mustKey(t), ListenAddr: "127.0.0.1:0"})
	if err != nil {
		t.Fatal(err)
	}
	defer d.Stop()

	cases := []struct {
		sender net.IP
		ip     net.IP
		udp    uint16
		want   bool
	}{
		{ip4("8.8.8.8"), ip4("127.0.0.1"), 30303, false},
		{ip4("8.8.8.8"), ip16("127.0.0.1"), 30303, false},
		{ip4("8.8.8.8"), ip16("::1"), 30303, false},
		{ip4("8.8.8.8"), ip4("10.1.2.3"), 30303, false},
		{ip4("8.8.8.8"), ip16("10.1.2.3"), 30303, false},
		{ip4("8.8.8.8"), ip4("169.254.169.254"), 30303, false},
		{ip4("8.8.8.8"), ip4("100.64.0.1"), 30303, false},
		{ip4("8.8.8.8"), ip16("fd00::1"), 30303, false},
		{ip4("8.8.8.8"), ip16("fe80::1"), 30303, false},
		{ip4("8.8.8.8"), ip4("192.0.2.1"), 30303, false},
		{ip4("8.8.8.8"), ip4("8.8.4.4"), 30303, true},
		{ip4("8.8.8.8"), ip16("2606:4700:4700::1111"), 30303, true},
		{ip4("192.168.1.1"), ip4("192.168.1.2"), 30303, true},
		{ip4("192.168.1.1"), ip4("127.0.0.1"), 30303, false},
		{ip4("127.0.0.1"), ip4("127.0.0.2"), 30303, true},
		{ip4("127.0.0.1"), ip4("192.0.2.2"), 30303, true},
		{ip4("127.0.0.1"), ip4("224.0.0.1"), 30303, false},
		{ip4("127.0.0.1"), ip16("ff02::1"), 30303, false},
		{ip4("127.0.0.1"), ip4("255.255.255.255"), 30303, false},
		{ip4("127.0.0.1"), ip4("9.9.9.9"), 0, false},
		{nil, ip4("10.0.0.1"), 30303, false},
	}
	for i, tc := range cases {
		n := &p2p.Enode{ID: mustKey(t).NodeID(), IP: tc.ip, UDP: tc.udp, TCP: 30303}
		d.addCandidateNode(tc.sender, n)
		if got := tableContains(d, n.ID); got != tc.want {
			t.Errorf("case %d: addCandidateNode(sender %v, %v:%d) in table = %v, want %v", i, tc.sender, tc.ip, tc.udp, got, tc.want)
		}
		if _, persisted := d.db.Node(n.ID); persisted {
			t.Errorf("case %d: relayed candidate %v must not be persisted to NodeDB", i, tc.ip)
		}
	}
}

// relayedRecord is a node record placed in a crafted PacketNeighbors. ip is written to
// the wire verbatim, so 16-byte IPv4-mapped forms reach the decoder unchanged.
type relayedRecord struct {
	name                          string
	ip                            net.IP
	udp                           uint16
	fromPublic, fromLAN, fromLoop bool
	id                            p2p.NodeID
}

func encodeRawNeighborsRLP(nodes []relayedRecord, exp uint64) []byte {
	var nodesBuf []byte
	for _, n := range nodes {
		var body []byte
		body = rlp.AppendBytes(body, n.ip)
		body = rlp.AppendUint64(body, uint64(n.udp))
		body = rlp.AppendUint64(body, uint64(n.udp))
		body = rlp.AppendBytes(body, n.id[:])
		nodesBuf = append(nodesBuf, rlp.AppendList(nil, body)...)
	}
	var body []byte
	body = rlp.AppendList(body, nodesBuf)
	body = rlp.AppendUint64(body, exp)
	return rlp.AppendList(nil, body)
}

// findNodeWithInjectedNeighbors runs FindNode against a bonded fake peer at 127.0.0.1
// and delivers its PacketNeighbors reply through handlePacket with fromIP as the UDP
// source, exercising decode -> dispatch -> FindNode callback -> addCandidateNode.
func findNodeWithInjectedNeighbors(t *testing.T, fromIP net.IP, relays []relayedRecord) (*DiscoveryV4, []*p2p.Enode) {
	t.Helper()
	ctx, cancel := context.WithCancel(context.Background())
	t.Cleanup(cancel)

	d, err := NewDiscoveryV4(DiscoveryV4Config{Key: mustKey(t), ListenAddr: "127.0.0.1:0"})
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = d.Stop() })
	if err := d.Start(ctx); err != nil {
		t.Fatal(err)
	}

	// The sink only absorbs our FINDNODE so no datagram leaves the host.
	sink, err := net.ListenUDP("udp", &net.UDPAddr{IP: ip4("127.0.0.1")})
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = sink.Close() })
	sinkPort := uint16(sink.LocalAddr().(*net.UDPAddr).Port)

	remoteKey := mustKey(t)
	remote := &p2p.Enode{ID: remoteKey.NodeID(), IP: ip4("127.0.0.1"), UDP: sinkPort, TCP: sinkPort}
	if err := d.db.UpdateNode(remote); err != nil {
		t.Fatal(err)
	}
	if err := d.db.UpdateLastPongFromIP(remote.ID, remote.IP, time.Now()); err != nil {
		t.Fatal(err)
	}

	type result struct {
		out []*p2p.Enode
		err error
	}
	resCh := make(chan result, 1)
	go func() {
		out, err := d.FindNode(ctx, remote, remote.ID)
		resCh <- result{out, err}
	}()

	// The pending reply is registered before FINDNODE is sent, so its arrival at the sink
	// means the injected reply below will be matched.
	buf := make([]byte, DiscV4MaxPacketSize)
	if err := sink.SetReadDeadline(time.Now().Add(5 * time.Second)); err != nil {
		t.Fatal(err)
	}
	n, _, err := sink.ReadFromUDP(buf)
	if err != nil {
		t.Fatalf("waiting for FINDNODE: %v", err)
	}
	if _, _, ptype, _, err := DecodeDiscV4Packet(buf[:n]); err != nil || ptype != PacketFindNode {
		t.Fatalf("sink got ptype=%d err=%v, want FINDNODE", ptype, err)
	}

	exp := uint64(time.Now().Add(DiscV4Expiration).Unix())
	from := &net.UDPAddr{IP: fromIP, Port: int(sinkPort)}
	pkt, _, err := EncodeDiscV4Packet(remoteKey, PacketNeighbors, encodeRawNeighborsRLP(relays, exp))
	if err != nil {
		t.Fatal(err)
	}
	d.handlePacket(ctx, from, pkt)
	// An empty NEIGHBORS ends collection without waiting for DiscV4RespTimeout.
	end, _, err := EncodeDiscV4Packet(remoteKey, PacketNeighbors, encodeNeighborsRLP(neighborsPacket{Expiration: exp}))
	if err != nil {
		t.Fatal(err)
	}
	d.handlePacket(ctx, from, end)

	select {
	case r := <-resCh:
		if r.err != nil {
			t.Fatalf("FindNode: %v", r.err)
		}
		return d, r.out
	case <-time.After(5 * time.Second):
		t.Fatal("FindNode did not return")
	}
	return nil, nil
}

// relayGroups are the PacketNeighbors payloads replayed from every sender. Each group
// fits one packet (<= DiscV4MaxNeighbors records).
func relayGroups(t *testing.T) map[string][]relayedRecord {
	groups := map[string][]relayedRecord{
		"ipv4": {
			{name: "loopback", ip: ip4("127.0.0.1"), udp: 30303, fromLoop: true},
			{name: "loopback /8", ip: ip4("127.8.9.10"), udp: 30303, fromLoop: true},
			{name: "10/8", ip: ip4("10.0.0.1"), udp: 30303, fromLAN: true, fromLoop: true},
			{name: "172.16/12", ip: ip4("172.16.5.4"), udp: 30303, fromLAN: true, fromLoop: true},
			{name: "192.168/16", ip: ip4("192.168.1.1"), udp: 30303, fromLAN: true, fromLoop: true},
			{name: "CGNAT", ip: ip4("100.64.1.1"), udp: 30303, fromLAN: true, fromLoop: true},
			{name: "link-local metadata", ip: ip4("169.254.169.254"), udp: 80, fromLAN: true, fromLoop: true},
			{name: "TEST-NET-1", ip: ip4("192.0.2.1"), udp: 30303, fromLAN: true, fromLoop: true},
			{name: "benchmarking", ip: ip4("198.18.0.1"), udp: 30303, fromLAN: true, fromLoop: true},
			{name: "public", ip: ip4("8.8.4.4"), udp: 30303, fromPublic: true, fromLAN: true, fromLoop: true},
			{name: "multicast", ip: ip4("224.0.0.1"), udp: 30303},
			{name: "limited broadcast", ip: ip4("255.255.255.255"), udp: 30303},
		},
		"mapped+invalid": {
			{name: "mapped loopback", ip: ip16("127.0.0.1"), udp: 30303, fromLoop: true},
			{name: "mapped 10/8", ip: ip16("10.0.0.1"), udp: 30303, fromLAN: true, fromLoop: true},
			{name: "mapped link-local", ip: ip16("169.254.169.254"), udp: 30303, fromLAN: true, fromLoop: true},
			{name: "mapped TEST-NET-3", ip: ip16("203.0.113.5"), udp: 30303, fromLAN: true, fromLoop: true},
			{name: "mapped public", ip: ip16("8.8.8.8"), udp: 30303, fromPublic: true, fromLAN: true, fromLoop: true},
			{name: "mapped multicast", ip: ip16("224.0.0.251"), udp: 30303},
			{name: "mapped broadcast", ip: ip16("255.255.255.255"), udp: 30303},
			{name: "unspecified", ip: ip4("0.0.0.0"), udp: 30303},
			{name: "this-network", ip: ip4("0.1.2.3"), udp: 30303},
			{name: "public UDP 0", ip: ip4("9.9.9.9"), udp: 0},
		},
		"ipv6": {
			{name: "v6 loopback", ip: ip16("::1"), udp: 30303, fromLoop: true},
			{name: "ULA", ip: ip16("fd12:3456::1"), udp: 30303, fromLAN: true, fromLoop: true},
			{name: "link-local", ip: ip16("fe80::1"), udp: 30303, fromLAN: true, fromLoop: true},
			{name: "site-local", ip: ip16("fec0::1"), udp: 30303, fromLAN: true, fromLoop: true},
			{name: "nat64 of 10/8", ip: ip16("64:ff9b::a00:1"), udp: 30303, fromLAN: true, fromLoop: true},
			{name: "documentation", ip: ip16("2001:db8::1"), udp: 30303, fromLAN: true, fromLoop: true},
			{name: "6to4", ip: ip16("2002:a00:1::1"), udp: 30303, fromLAN: true, fromLoop: true},
			{name: "public", ip: ip16("2606:4700:4700::1111"), udp: 30303, fromPublic: true, fromLAN: true, fromLoop: true},
			{name: "nat64 of public", ip: ip16("64:ff9b::808:808"), udp: 30303, fromPublic: true, fromLAN: true, fromLoop: true},
			{name: "all-nodes multicast", ip: ip16("ff02::1"), udp: 30303},
			{name: "unspecified", ip: ip16("::"), udp: 30303},
		},
	}
	for name, g := range groups {
		if len(g) > DiscV4MaxNeighbors {
			t.Fatalf("group %s has %d records, max %d per packet", name, len(g), DiscV4MaxNeighbors)
		}
		for i := range g {
			g[i].id = mustKey(t).NodeID()
		}
	}
	return groups
}

func TestDiscoveryV4FindNodeFiltersRelayedNeighborsBySender(t *testing.T) {
	t.Parallel()
	senders := []struct {
		class string
		ip    net.IP
	}{
		{"public", ip4("8.8.8.8")},
		{"public", ip16("8.8.8.8")},
		{"public", ip16("2606:4700:4700::1111")},
		{"lan", ip4("192.168.1.20")},
		{"lan", ip16("10.0.0.20")},
		{"lan", ip16("fd00::20")},
		{"lan", ip4("100.64.0.20")},
		{"loopback", ip4("127.0.0.1")},
		{"loopback", ip16("127.0.0.1")},
		{"loopback", ip16("::1")},
	}
	for _, s := range senders {
		for gname, group := range relayGroups(t) {
			s, gname, group := s, gname, group
			t.Run(s.class+"/"+s.ip.String()+"/"+gname, func(t *testing.T) {
				t.Parallel()
				d, out := findNodeWithInjectedNeighbors(t, s.ip, group)
				returned := make(map[p2p.NodeID]bool, len(out))
				for _, n := range out {
					returned[n.ID] = true
				}
				wantReturned := 0
				for _, r := range group {
					var want bool
					switch s.class {
					case "public":
						want = r.fromPublic
					case "lan":
						want = r.fromLAN
					case "loopback":
						want = r.fromLoop
					}
					if want {
						wantReturned++
					}
					if returned[r.id] != want {
						t.Errorf("%s %v from %s sender %v: returned=%v, want %v", r.name, r.ip, s.class, s.ip, returned[r.id], want)
					}
					if tableContains(d, r.id) != want {
						t.Errorf("%s %v from %s sender %v: in table=%v, want %v", r.name, r.ip, s.class, s.ip, !want, want)
					}
				}
				if len(out) != wantReturned {
					t.Errorf("FindNode returned %d records, want %d", len(out), wantReturned)
				}
			})
		}
	}
}

// TestDiscoveryV4FindNodeLoopbackDevnetRelays runs the full UDP path between two
// loopback peers: a loopback sender may still relay loopback, LAN, special-purpose and
// public endpoints (single-host devnets), but never multicast, broadcast, this-network or
// UDP-port-0 records.
func TestDiscoveryV4FindNodeLoopbackDevnetRelays(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	keyA, keyB := mustKey(t), mustKey(t)
	discA, err := NewDiscoveryV4(DiscoveryV4Config{Key: keyA, ListenAddr: "127.0.0.1:0"})
	if err != nil {
		t.Fatal(err)
	}
	defer discA.Stop()
	discB, err := NewDiscoveryV4(DiscoveryV4Config{Key: keyB, ListenAddr: "127.0.0.1:0"})
	if err != nil {
		t.Fatal(err)
	}
	defer discB.Stop()

	type entry struct {
		ip    net.IP
		udp   uint16
		valid bool
	}
	// At most 15 entries so discB's Closest(16) returns all of them alongside discA.
	entries := []entry{
		{ip4("127.0.0.2"), 30303, true},
		{ip16("::1"), 30303, true},
		{ip4("10.0.0.1"), 30303, true},
		{ip4("100.64.0.1"), 30303, true},
		{ip4("169.254.169.254"), 30303, true},
		{ip16("fd00::1"), 30303, true},
		{ip4("192.0.2.1"), 30303, true},
		{ip16("2001:db8::1"), 30303, true},
		{ip4("8.8.8.8"), 30303, true},
		{ip16("2606:4700:4700::1111"), 30303, true},
		{ip4("224.0.0.1"), 30303, false},
		{ip4("255.255.255.255"), 30303, false},
		{ip4("0.1.2.3"), 30303, false},
		{ip16("ff02::1"), 30303, false},
		{ip4("8.8.4.4"), 0, false},
	}
	ids := make([]p2p.NodeID, len(entries))
	for i, e := range entries {
		ids[i] = mustKey(t).NodeID()
		discB.AddNode(&p2p.Enode{ID: ids[i], IP: e.ip, UDP: e.udp, TCP: 30303})
	}

	if err := discA.Start(ctx); err != nil {
		t.Fatal(err)
	}
	if err := discB.Start(ctx); err != nil {
		t.Fatal(err)
	}
	// Establish the IP-bound bond in both directions before FINDNODE.
	if err := discA.Ping(ctx, discB.SelfEnode()); err != nil {
		t.Fatalf("discA.Ping(B): %v", err)
	}
	deadline := time.Now().Add(5 * time.Second)
	for !discB.db.HasBondWithIP(keyA.NodeID(), ip4("127.0.0.1"), DiscV4BondExpiration) && time.Now().Before(deadline) {
		time.Sleep(10 * time.Millisecond)
	}
	if !discB.db.HasBondWithIP(keyA.NodeID(), ip4("127.0.0.1"), DiscV4BondExpiration) {
		t.Fatal("discB never bonded discA at 127.0.0.1")
	}

	out, err := discA.FindNode(ctx, discB.SelfEnode(), keyA.NodeID())
	if err != nil {
		t.Fatalf("FindNode: %v", err)
	}
	returned := make(map[p2p.NodeID]bool, len(out))
	for _, n := range out {
		returned[n.ID] = true
	}
	wantReturned := 0
	for i, e := range entries {
		if e.valid {
			wantReturned++
		}
		if returned[ids[i]] != e.valid {
			t.Errorf("%v:%d relayed by loopback peer: returned=%v, want %v", e.ip, e.udp, returned[ids[i]], e.valid)
		}
		if tableContains(discA, ids[i]) != e.valid {
			t.Errorf("%v:%d relayed by loopback peer: in table=%v, want %v", e.ip, e.udp, !e.valid, e.valid)
		}
	}
	if len(out) != wantReturned {
		t.Errorf("FindNode returned %d records, want %d", len(out), wantReturned)
	}
}
