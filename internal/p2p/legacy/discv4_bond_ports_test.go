package legacy

import (
	"context"
	"errors"
	"net"
	"sync"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/p2p"
)

// Regression tests for LUP-175 (#39): a cached discovery bond only vouches for the
// stored (ID, IP, UDP, TCP) endpoint. Relayed or replayed records with other ports
// must be revalidated with a Ping->Pong from the new endpoint before they replace
// the stored endpoint, and must never drive findfail eviction of the honest node.

var loopbackIP = net.IPv4(127, 0, 0, 1)

func startLoopbackDisc(t *testing.T, ctx context.Context, key *p2p.PrivateKey, tcpPort uint16) *DiscoveryV4 {
	t.Helper()
	d, err := NewDiscoveryV4(DiscoveryV4Config{Key: key, ListenAddr: "127.0.0.1:0", TCPPort: tcpPort})
	if err != nil {
		t.Fatalf("NewDiscoveryV4: %v", err)
	}
	t.Cleanup(func() { _ = d.Stop() })
	if err := d.Start(ctx); err != nil {
		t.Fatalf("Start: %v", err)
	}
	return d
}

// blackHoleUDPPort binds a UDP socket that never answers, standing in for a
// spoofed endpoint the honest node does not own.
func blackHoleUDPPort(t *testing.T) uint16 {
	t.Helper()
	c, err := net.ListenUDP("udp", &net.UDPAddr{IP: loopbackIP, Port: 0})
	if err != nil {
		t.Fatalf("ListenUDP black hole: %v", err)
	}
	t.Cleanup(func() { _ = c.Close() })
	return uint16(c.LocalAddr().(*net.UDPAddr).Port)
}

func waitUntil(t *testing.T, timeout time.Duration, what string, cond func() bool) {
	t.Helper()
	deadline := time.Now().Add(timeout)
	for !cond() {
		if time.Now().After(deadline) {
			t.Fatalf("timed out after %v waiting for %s", timeout, what)
		}
		time.Sleep(5 * time.Millisecond)
	}
}

// waitInboundProbesDone waits until every asynchronous inbound re-probe Ping has
// finished (each holds an inboundSem slot for its whole lifetime).
func waitInboundProbesDone(t *testing.T, ds ...*DiscoveryV4) {
	t.Helper()
	waitUntil(t, 3*time.Second, "inbound probes to drain", func() bool {
		for _, d := range ds {
			if len(d.inboundSem) != 0 {
				return false
			}
		}
		return true
	})
}

// bondLoopback bonds a -> b and waits for b's reciprocal bond with a.
func bondLoopback(t *testing.T, ctx context.Context, a, b *DiscoveryV4) {
	t.Helper()
	if err := a.Ping(ctx, b.SelfEnode()); err != nil {
		t.Fatalf("Ping: %v", err)
	}
	waitUntil(t, 2*time.Second, "reciprocal bond", func() bool {
		return b.db.HasBondWithIP(a.selfID, loopbackIP, DiscV4BondExpiration) &&
			a.db.HasBondWithIP(b.selfID, loopbackIP, DiscV4BondExpiration)
	})
	waitInboundProbesDone(t, a, b)
}

func tableEntry(d *DiscoveryV4, id p2p.NodeID) (p2p.Enode, bool) {
	d.mu.Lock()
	defer d.mu.Unlock()
	for _, b := range d.buckets {
		for _, n := range b {
			if n.ID == id {
				return *n, true
			}
		}
	}
	return p2p.Enode{}, false
}

func removeFromTable(d *DiscoveryV4, id p2p.NodeID) {
	d.mu.Lock()
	defer d.mu.Unlock()
	for i, b := range d.buckets {
		kept := b[:0]
		for _, n := range b {
			if n.ID != id {
				kept = append(kept, n)
			}
		}
		d.buckets[i] = kept
	}
}

func samePorts(n p2p.Enode, want *p2p.Enode) bool {
	return n.ID == want.ID && n.IP.Equal(want.IP) && n.UDP == want.UDP && n.TCP == want.TCP
}

// assertHonestEndpoint checks that d still holds want as id's bonded endpoint in
// both NodeDB and the routing table, with no findnode failures recorded.
func assertHonestEndpoint(t *testing.T, d *DiscoveryV4, want *p2p.Enode, step string) {
	t.Helper()
	stored, ok := d.db.Node(want.ID)
	if !ok {
		t.Fatalf("%s: honest node was deleted from NodeDB", step)
	}
	if !samePorts(*stored, want) {
		t.Fatalf("%s: NodeDB endpoint overwritten: got ip=%v udp=%d tcp=%d, want ip=%v udp=%d tcp=%d",
			step, stored.IP, stored.UDP, stored.TCP, want.IP, want.UDP, want.TCP)
	}
	if entry, ok := tableEntry(d, want.ID); ok && !samePorts(entry, want) {
		t.Fatalf("%s: routing-table endpoint overwritten: got udp=%d tcp=%d, want udp=%d tcp=%d",
			step, entry.UDP, entry.TCP, want.UDP, want.TCP)
	}
	if fails := d.db.FindFails(want.ID); fails != 0 {
		t.Fatalf("%s: honest node accrued %d findnode failures, want 0", step, fails)
	}
	if !d.db.HasBondWithIP(want.ID, want.IP, DiscV4BondExpiration) {
		t.Fatalf("%s: honest node lost its bond", step)
	}
}

func signedPing(t *testing.T, key *p2p.PrivateKey, from rpcEndpoint, to rpcEndpoint) []byte {
	t.Helper()
	body := encodePingRLP(pingPacket{
		Version:    DiscV4Version,
		From:       from,
		To:         to,
		Expiration: uint64(time.Now().Add(DiscV4Expiration).Unix()),
	})
	pkt, _, err := EncodeDiscV4Packet(key, PacketPing, body)
	if err != nil {
		t.Fatal(err)
	}
	return pkt
}

// A malicious bonded neighbour M relays honest bonded node X with X's real ID and
// IP but bogus UDP/TCP ports. None of the relayed, Bond, FindNode or Lookup paths
// may overwrite X's stored endpoint, record findnode failures against X or evict it.
func TestDiscV4RelayedPortSpoofDoesNotOverwriteBondedNode(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	discA := startLoopbackDisc(t, ctx, mustKey(t), 0)
	discX := startLoopbackDisc(t, ctx, mustKey(t), 0)
	discM := startLoopbackDisc(t, ctx, mustKey(t), 0)
	bondLoopback(t, ctx, discA, discX)
	bondLoopback(t, ctx, discA, discM)

	realX := discX.SelfEnode()
	assertHonestEndpoint(t, discA, realX, "setup")

	bogusUDP := blackHoleUDPPort(t)
	const bogusTCP uint16 = 9
	forgedBoth := &p2p.Enode{ID: realX.ID, IP: loopbackIP, UDP: bogusUDP, TCP: bogusTCP}
	forgedUDP := &p2p.Enode{ID: realX.ID, IP: loopbackIP, UDP: bogusUDP, TCP: realX.TCP}
	forgedTCP := &p2p.Enode{ID: realX.ID, IP: loopbackIP, UDP: realX.UDP, TCP: bogusTCP}

	// 1. Relayed NEIGHBORS path. X is bonded in NodeDB but absent from A's table
	// (e.g. after a restart or a bucket eviction), so addCandidateNode would admit
	// whatever endpoint M relays for it.
	discM.AddNode(forgedBoth)
	removeFromTable(discA, realX.ID)
	found, err := discA.FindNode(ctx, discM.SelfEnode(), realX.ID)
	if err != nil {
		t.Fatalf("FindNode(M): %v", err)
	}
	relayed := false
	for _, n := range found {
		if n.ID != realX.ID {
			continue
		}
		relayed = true
		if !samePorts(*n, realX) {
			t.Fatalf("FindNode(M) returned relayed X with udp=%d tcp=%d, want stored udp=%d tcp=%d",
				n.UDP, n.TCP, realX.UDP, realX.TCP)
		}
	}
	if !relayed {
		t.Fatal("expected M to relay X")
	}
	entry, ok := tableEntry(discA, realX.ID)
	if !ok || !samePorts(entry, realX) {
		t.Fatalf("relayed X entered A's table as %+v (present=%v), want stored endpoint %+v", entry, ok, *realX)
	}
	assertHonestEndpoint(t, discA, realX, "relayed NEIGHBORS")

	// 2. Bond/FindNode with a forged UDP port. Before the fix the cached bond was
	// reused, FINDNODE went to the bogus port, and NodeDBMaxFails timeouts deleted X.
	for i := 0; i < NodeDBMaxFails; i++ {
		forged := forgedBoth
		if i%2 == 1 {
			forged = forgedUDP
		}
		if _, err := discA.FindNode(ctx, forged, realX.ID); err == nil {
			t.Fatalf("FindNode via forged UDP endpoint #%d unexpectedly succeeded", i)
		}
		assertHonestEndpoint(t, discA, realX, "FindNode(forged UDP)")
	}
	if err := discA.Bond(ctx, forgedBoth); !errors.Is(err, ErrDiscTimeout) {
		t.Fatalf("Bond(forged UDP+TCP) = %v, want ErrDiscTimeout from the revalidation Ping", err)
	}
	assertHonestEndpoint(t, discA, realX, "Bond(forged UDP+TCP)")

	// 3. Forged TCP port only. The UDP endpoint matches the bond, so the cached bond
	// is reused, but with the stored record: the relayed TCP port is ignored.
	if err := discA.Bond(ctx, forgedTCP); err != nil {
		t.Fatalf("Bond(forged TCP): %v", err)
	}
	assertHonestEndpoint(t, discA, realX, "Bond(forged TCP)")
	if _, err := discA.FindNode(ctx, forgedTCP, realX.ID); err != nil {
		t.Fatalf("FindNode(forged TCP) should reach X at its stored UDP endpoint: %v", err)
	}
	assertHonestEndpoint(t, discA, realX, "FindNode(forged TCP)")

	// 4. End-to-end Lookup: results handed to the dialer carry X's stored endpoint.
	for _, n := range discA.Lookup(ctx, realX.ID) {
		if n.ID == realX.ID && !samePorts(*n, realX) {
			t.Fatalf("Lookup returned X with udp=%d tcp=%d, want udp=%d tcp=%d", n.UDP, n.TCP, realX.UDP, realX.TCP)
		}
	}
	assertHonestEndpoint(t, discA, realX, "Lookup")
}

// A PING signed by bonded node X arriving from a different (spoofed) source port,
// e.g. a captured ping replayed with a forged source address, must not refresh X's
// endpoint until the new port answers a reciprocal Ping.
func TestDiscV4InboundPingFromChangedPortRequiresRevalidation(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	keyX := mustKey(t)
	discA := startLoopbackDisc(t, ctx, mustKey(t), 0)
	discX := startLoopbackDisc(t, ctx, keyX, 0)
	bondLoopback(t, ctx, discA, discX)
	realX := discX.SelfEnode()
	assertHonestEndpoint(t, discA, realX, "setup")

	bogusUDP := blackHoleUDPPort(t)
	for _, tcp := range []uint16{realX.TCP, 9} {
		pkt := signedPing(t, keyX, rpcEndpoint{IP: loopbackIP, UDP: bogusUDP, TCP: tcp}, discA.selfEndpoint())
		discA.handlePacket(ctx, &net.UDPAddr{IP: loopbackIP, Port: int(bogusUDP)}, pkt)
		// handlePacket returns before the asynchronous re-probe finishes; nothing may
		// change in the meantime.
		assertHonestEndpoint(t, discA, realX, "inbound spoofed-port PING (immediate)")
		waitInboundProbesDone(t, discA)
		assertHonestEndpoint(t, discA, realX, "inbound spoofed-port PING (after re-probe)")
		// Clear the 500ms per-ID probe dedup so the next spoof is probed as well.
		discA.clearPreBondPing(realX.ID)
	}
}

// A legitimate bonded peer that genuinely moves ports is re-probed at its new
// endpoint and, once it answers, replaces the stored endpoint. This holds both
// when the new endpoint is learned from a relayed record (Bond) and when the peer
// pings from it (inbound).
func TestDiscV4BondedPeerMovingPortsRevalidatesAndUpdates(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	keyX := mustKey(t)
	discA := startLoopbackDisc(t, ctx, mustKey(t), 0)
	discX1 := startLoopbackDisc(t, ctx, keyX, 0)
	bondLoopback(t, ctx, discA, discX1)
	assertHonestEndpoint(t, discA, discX1.SelfEnode(), "setup")

	// (b1) X restarts on new UDP and TCP ports. A learns the new endpoint from a
	// relayed record: Bond re-pings it and only the Pong from there updates it.
	// The new instance binds before the old one closes, so the UDP port differs.
	discX2 := startLoopbackDisc(t, ctx, keyX, 40002)
	_ = discX1.Stop()
	movedX := discX2.SelfEnode()
	if err := discA.Bond(ctx, movedX); err != nil {
		t.Fatalf("Bond(moved X): %v", err)
	}
	assertHonestEndpoint(t, discA, movedX, "relayed port move")
	if _, ok := tableEntry(discA, movedX.ID); !ok {
		t.Fatal("moved X missing from A's table after revalidation")
	}
	// X2 has a fresh NodeDB, so it can only have bonded with A if A really pinged
	// the new endpoint (X2's reciprocal Ping follows A's Ping).
	waitUntil(t, 2*time.Second, "X2 reciprocal bond proving A re-pinged the new endpoint", func() bool {
		return discX2.db.HasBondWithIP(discA.selfID, loopbackIP, DiscV4BondExpiration)
	})
	waitInboundProbesDone(t, discA, discX2)
	if _, err := discA.FindNode(ctx, movedX, discA.selfID); err != nil {
		t.Fatalf("FindNode(moved X): %v", err)
	}
	assertHonestEndpoint(t, discA, movedX, "FindNode(moved X)")

	// (b2) X moves again and this time pings A from the new endpoint. A answers,
	// then revalidates the new endpoint asynchronously and adopts it on Pong.
	discX3 := startLoopbackDisc(t, ctx, keyX, 40003)
	_ = discX2.Stop()
	movedAgain := discX3.SelfEnode()
	if err := discX3.Ping(ctx, discA.SelfEnode()); err != nil {
		t.Fatalf("X3 Ping(A): %v", err)
	}
	waitUntil(t, 2*time.Second, "A to adopt X's new endpoint", func() bool {
		stored, ok := discA.db.Node(movedAgain.ID)
		return ok && samePorts(*stored, movedAgain)
	})
	waitInboundProbesDone(t, discA, discX3)
	assertHonestEndpoint(t, discA, movedAgain, "inbound port move")
	entry, ok := tableEntry(discA, movedAgain.ID)
	if !ok || !samePorts(entry, movedAgain) {
		t.Fatalf("A's table entry for X = %+v (present=%v), want %+v", entry, ok, *movedAgain)
	}
}

// Concurrent forged Bond/FindNode calls, inbound spoofed-port pings and honest
// traffic must leave X's endpoint intact. Run under -race to check the new paths
// for data races.
func TestDiscV4BondPortRevalidationConcurrent(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	keyX := mustKey(t)
	discA := startLoopbackDisc(t, ctx, mustKey(t), 0)
	discX := startLoopbackDisc(t, ctx, keyX, 0)
	bondLoopback(t, ctx, discA, discX)
	realX := discX.SelfEnode()

	bogusUDP := blackHoleUDPPort(t)
	forgedUDP := &p2p.Enode{ID: realX.ID, IP: loopbackIP, UDP: bogusUDP, TCP: realX.TCP}
	forgedTCP := &p2p.Enode{ID: realX.ID, IP: loopbackIP, UDP: realX.UDP, TCP: 9}
	forgedBoth := &p2p.Enode{ID: realX.ID, IP: loopbackIP, UDP: bogusUDP, TCP: 9}
	spoofPkt := signedPing(t, keyX, rpcEndpoint{IP: loopbackIP, UDP: bogusUDP, TCP: 9}, discA.selfEndpoint())
	spoofFrom := &net.UDPAddr{IP: loopbackIP, Port: int(bogusUDP)}

	var (
		wg      sync.WaitGroup
		errMu   sync.Mutex
		errList []string
	)
	fail := func(msg string) {
		errMu.Lock()
		errList = append(errList, msg)
		errMu.Unlock()
	}
	run := func(n int, fn func()) {
		for i := 0; i < n; i++ {
			wg.Add(1)
			go func() {
				defer wg.Done()
				fn()
			}()
		}
	}
	run(6, func() {
		if err := discA.Bond(ctx, forgedTCP); err != nil {
			fail("Bond(forged TCP) failed: " + err.Error())
		}
	})
	run(6, func() {
		if err := discA.Bond(ctx, forgedUDP); err == nil {
			fail("Bond(forged UDP) unexpectedly succeeded")
		}
	})
	run(6, func() {
		if _, err := discA.FindNode(ctx, forgedBoth, realX.ID); err == nil {
			fail("FindNode(forged UDP+TCP) unexpectedly succeeded")
		}
	})
	run(6, func() {
		discA.handlePacket(ctx, spoofFrom, spoofPkt)
	})
	run(4, func() {
		if err := discA.Bond(ctx, realX); err != nil {
			fail("Bond(real X) failed: " + err.Error())
		}
	})
	run(4, func() {
		_ = discA.Closest(realX.ID.KeccakHash(), DiscV4BucketSize)
		_ = discA.TableSize()
	})
	wg.Wait()
	waitInboundProbesDone(t, discA, discX)

	for _, e := range errList {
		t.Error(e)
	}
	assertHonestEndpoint(t, discA, realX, "concurrent forged traffic")
}
