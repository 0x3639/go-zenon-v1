package libp2p

import (
	"fmt"
	"net"

	ma "github.com/multiformats/go-multiaddr"
)

// Special origin group labels for non-direct connections (spec/08 §1.3).
const (
	OriginRelayed    = "relayed"
	OriginUnobserved = "unobserved"
)

// ReservedOutbound returns the number of peer slots reserved exclusively for
// outbound connections: min(minConn, maxPeers/2) (spec/08 §1.3).
func ReservedOutbound(minConn, maxPeers int) int {
	if minConn < 0 || maxPeers <= 0 {
		return 0
	}
	half := maxPeers / 2
	if minConn < half {
		return minConn
	}
	return half
}

// MaxInbound returns the maximum number of inbound peers permitted given
// minConnectedPeers and maxPeers (e.g., 60 - 16 = 44).
func MaxInbound(minConn, maxPeers int) int {
	if maxPeers <= 0 {
		return 0
	}
	m := maxPeers - ReservedOutbound(minConn, maxPeers)
	if m < 0 {
		return 0
	}
	return m
}

// MaxInboundPerOrigin returns the per-origin-group inbound cap:
// max(maxInbound/4, 2) (spec/08 §1.3; e.g., max(44/4, 2) = 11).
func MaxInboundPerOrigin(maxInbound int) int {
	q := maxInbound / 4
	if q < 2 {
		return 2
	}
	return q
}

// isExemptIP reports whether ip is private, loopback, link-local, or unspecified.
func isExemptIP(ip net.IP) bool {
	if ip == nil {
		return false
	}
	return ip.IsLoopback() ||
		ip.IsPrivate() ||
		ip.IsLinkLocalUnicast() ||
		ip.IsLinkLocalMulticast() ||
		ip.IsUnspecified()
}

// OriginGroupFromIP classifies a net.IP into a /16 IPv4 or /48 IPv6 origin group
// and reports whether it is exempt (private/loopback/link-local).
func OriginGroupFromIP(ip net.IP) (group string, exempt bool) {
	if ip == nil {
		return OriginUnobserved, false
	}
	exempt = isExemptIP(ip)
	if ip4 := ip.To4(); ip4 != nil {
		return fmt.Sprintf("ipv4:%d.%d.0.0/16", ip4[0], ip4[1]), exempt
	}
	ip16 := ip.To16()
	if ip16 == nil {
		return OriginUnobserved, false
	}
	masked := make(net.IP, net.IPv6len)
	copy(masked[:6], ip16[:6])
	return fmt.Sprintf("ipv6:%s/48", masked.String()), exempt
}

// OriginGroup classifies a libp2p multiaddr into its Eclipse-defense origin group
// (/16 IPv4, /48 IPv6, "relayed", or "unobserved") and reports whether it is exempt
// from per-origin inbound limits (private/loopback).
func OriginGroup(addr ma.Multiaddr) (group string, exempt bool) {
	if addr == nil {
		return OriginUnobserved, false
	}
	if _, err := addr.ValueForProtocol(ma.P_CIRCUIT); err == nil {
		return OriginRelayed, false
	}
	if v4, err := addr.ValueForProtocol(ma.P_IP4); err == nil {
		return OriginGroupFromIP(net.ParseIP(v4))
	}
	if v6, err := addr.ValueForProtocol(ma.P_IP6); err == nil {
		return OriginGroupFromIP(net.ParseIP(v6))
	}
	return OriginUnobserved, false
}

// OriginGroupFromAddrs picks the canonical origin group across a peer's multiaddrs.
// Bootstrap peers are always marked exempt from inbound per-origin caps.
func OriginGroupFromAddrs(addrs []ma.Multiaddr, isBootstrap bool) (group string, exempt bool) {
	group = OriginUnobserved
	seenRelayed := false
	for _, a := range addrs {
		g, ex := OriginGroup(a)
		if g == OriginRelayed {
			seenRelayed = true
			continue
		}
		if g != OriginUnobserved {
			group = g
			exempt = ex
			break
		}
	}
	if group == OriginUnobserved && seenRelayed {
		group = OriginRelayed
	}
	if isBootstrap {
		exempt = true
	}
	return group, exempt
}
