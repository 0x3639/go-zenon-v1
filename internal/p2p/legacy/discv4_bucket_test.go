package legacy

import (
	"bytes"
	"context"
	"errors"
	"net"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/p2p"
)

// LUP-168 / #33: a full Kademlia bucket of bonded peers must keep a live
// least-recently-seen entry. A newcomer waits in a bounded replacement list
// while the tail is pinged off the UDP read loop, and takes a slot only if the
// tail fails to answer.

const bucketTestDist = 256

// grindKeyAtDist returns a fresh key whose NodeID is at log-distance dist from selfHash.
func grindKeyAtDist(t *testing.T, selfHash [32]byte, dist int) *p2p.PrivateKey {
	t.Helper()
	for i := 0; i < 1<<16; i++ {
		k, err := p2p.GeneratePrivateKey()
		if err != nil {
			t.Fatalf("GeneratePrivateKey: %v", err)
		}
		if LogDist(selfHash, k.NodeID().KeccakHash()) == dist {
			t.Cleanup(k.Zeroize)
			return k
		}
		k.Zeroize()
	}
	t.Fatalf("no key found at distance %d", dist)
	return nil
}

func newBucketTestDisc(t *testing.T) *DiscoveryV4 {
	t.Helper()
	d, err := NewDiscoveryV4(DiscoveryV4Config{Key: mustKey(t), ListenAddr: "127.0.0.1:0"})
	if err != nil {
		t.Fatalf("NewDiscoveryV4: %v", err)
	}
	t.Cleanup(func() { _ = d.Stop() })
	return d
}

// seedBond records a valid IP-bound bond for en in d's NodeDB, as a completed
// ping->pong would, so AddNode callers' bonded precondition holds.
func seedBond(t *testing.T, d *DiscoveryV4, en *p2p.Enode) {
	t.Helper()
	if err := d.db.UpdateNode(en); err != nil {
		t.Fatalf("UpdateNode: %v", err)
	}
	if err := d.db.UpdateLastPongFromIP(en.ID, en.IP, d.clock.Now()); err != nil {
		t.Fatalf("UpdateLastPongFromIP: %v", err)
	}
}

// bondedSynthetic returns a bonded, never-contacted node at dist from d.
func bondedSynthetic(t *testing.T, d *DiscoveryV4, dist int, ip net.IP) *p2p.Enode {
	t.Helper()
	k := grindKeyAtDist(t, d.selfHash, dist)
	en := &p2p.Enode{ID: k.NodeID(), IP: ip, UDP: 30303, TCP: 30303}
	seedBond(t, d, en)
	return en
}

type bucketState struct {
	entries      []p2p.NodeID
	replacements []p2p.NodeID
	replacing    bool
}

func snapshotBucket(d *DiscoveryV4, dist int) bucketState {
	d.mu.Lock()
	defer d.mu.Unlock()
	var s bucketState
	for _, n := range d.buckets[dist] {
		s.entries = append(s.entries, n.ID)
	}
	for _, n := range d.replacements[dist] {
		s.replacements = append(s.replacements, n.ID)
	}
	s.replacing = d.replacing[dist]
	return s
}

func containsID(ids []p2p.NodeID, id p2p.NodeID) bool {
	for _, x := range ids {
		if x == id {
			return true
		}
	}
	return false
}

func assertSameMembers(t *testing.T, what string, got, want []p2p.NodeID) {
	t.Helper()
	if len(got) != len(want) {
		t.Fatalf("%s: %d entries, want %d", what, len(got), len(want))
	}
	for _, id := range want {
		if !containsID(got, id) {
			t.Fatalf("%s: %s missing", what, id.ShortHex())
		}
	}
}

// waitTailProbeIdle waits until no tail probe is in flight for bucket dist.
func waitTailProbeIdle(t *testing.T, d *DiscoveryV4, dist int) bucketState {
	t.Helper()
	deadline := time.Now().Add(5 * time.Second)
	for {
		s := snapshotBucket(d, dist)
		if !s.replacing {
			return s
		}
		if time.Now().After(deadline) {
			t.Fatalf("tail probe for bucket %d still in flight after 5s", dist)
		}
		time.Sleep(5 * time.Millisecond)
	}
}

// fillLiveBucket starts DiscoveryV4.BucketSize live loopback discovery nodes at
// dist from d and bonds each through a real d.Ping, filling the bucket.
func fillLiveBucket(t *testing.T, ctx context.Context, d *DiscoveryV4, dist int) []p2p.NodeID {
	t.Helper()
	ids := make([]p2p.NodeID, 0, DiscV4BucketSize)
	for len(ids) < DiscV4BucketSize {
		k := grindKeyAtDist(t, d.selfHash, dist)
		live, err := NewDiscoveryV4(DiscoveryV4Config{Key: k, ListenAddr: "127.0.0.1:0"})
		if err != nil {
			t.Fatalf("NewDiscoveryV4 live: %v", err)
		}
		t.Cleanup(func() { _ = live.Stop() })
		if err := live.Start(ctx); err != nil {
			t.Fatalf("live.Start: %v", err)
		}
		if err := d.Ping(ctx, live.SelfEnode()); err != nil {
			t.Fatalf("Ping live node %d: %v", len(ids), err)
		}
		ids = append(ids, k.NodeID())
	}
	s := snapshotBucket(d, dist)
	assertSameMembers(t, "live bucket after fill", s.entries, ids)
	return ids
}

// addNodeMustNotBlock calls AddNode and fails the test if it waits on the
// tail probe: AddNode runs on the UDP read loop and must never block on it.
func addNodeMustNotBlock(t *testing.T, d *DiscoveryV4, n *p2p.Enode) {
	t.Helper()
	done := make(chan struct{})
	go func() {
		defer close(done)
		d.AddNode(n)
	}()
	select {
	case <-done:
	case <-time.After(2 * time.Second):
		t.Fatal("AddNode blocked on the tail liveness probe")
	}
}

type probeResult struct {
	id  p2p.NodeID
	err error
}

// (a) A full bucket of live bonded peers is not flushed by bonded newcomers:
// each newcomer triggers a real asynchronous ping of the tail, the tail answers
// and is kept, and the newcomer only lands in the bounded replacement list.
func TestDiscoveryV4FullBucketKeepsLiveBondedTail(t *testing.T) {
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	d := newBucketTestDisc(t)
	results := make(chan probeResult, 64)
	d.tailProbe = func(pctx context.Context, n *p2p.Enode) error {
		err := d.Ping(pctx, n)
		results <- probeResult{id: n.ID, err: err}
		return err
	}
	if err := d.Start(ctx); err != nil {
		t.Fatal(err)
	}

	live := fillLiveBucket(t, ctx, d, bucketTestDist)

	var sybils []p2p.NodeID
	for i := 0; i < DiscV4BucketSize; i++ {
		en := bondedSynthetic(t, d, bucketTestDist, net.IPv4(192, 0, 2, byte(i+1)))
		sybils = append(sybils, en.ID)
		d.AddNode(en)

		select {
		case r := <-results:
			if r.err != nil {
				t.Fatalf("sybil %d: probe of live tail %s failed: %v", i, r.id.ShortHex(), r.err)
			}
			if !containsID(live, r.id) {
				t.Fatalf("sybil %d: probed %s, which is not one of the live bucket entries", i, r.id.ShortHex())
			}
		case <-time.After(5 * time.Second):
			t.Fatalf("sybil %d: no tail probe started for a full bonded bucket", i)
		}
		s := waitTailProbeIdle(t, d, bucketTestDist)
		assertSameMembers(t, "bucket after sybil", s.entries, live)
		if containsID(s.entries, en.ID) {
			t.Fatalf("sybil %d admitted to a bucket of live bonded peers", i)
		}
	}

	s := snapshotBucket(d, bucketTestDist)
	assertSameMembers(t, "final bucket", s.entries, live)
	// The replacement list is bounded and keeps the most recent newcomers first.
	if len(s.replacements) != DiscV4MaxReplacements {
		t.Fatalf("replacements = %d, want bound %d", len(s.replacements), DiscV4MaxReplacements)
	}
	for i, id := range s.replacements {
		if want := sybils[len(sybils)-1-i]; id != want {
			t.Fatalf("replacements[%d] = %s, want most-recent-first %s", i, id.ShortHex(), want.ShortHex())
		}
	}
	// The newcomer stays a persisted dial candidate, as before the fix.
	if _, ok := d.db.Node(sybils[0]); !ok {
		t.Fatal("bonded newcomer not persisted to NodeDB")
	}
}

// (b) A dead tail is evicted, but only after its probe fails, and the most
// recent bonded replacement takes its place. While the probe is in flight the
// bucket is unchanged and a second newcomer does not start a second probe.
func TestDiscoveryV4FullBucketEvictsDeadTailAfterFailedProbe(t *testing.T) {
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	d := newBucketTestDisc(t)
	started := make(chan p2p.NodeID, 8)
	release := make(chan struct{})
	results := make(chan probeResult, 8)
	d.tailProbe = func(pctx context.Context, n *p2p.Enode) error {
		started <- n.ID
		select {
		case <-release:
		case <-pctx.Done():
			return pctx.Err()
		}
		err := d.Ping(pctx, n)
		results <- probeResult{id: n.ID, err: err}
		return err
	}
	if err := d.Start(ctx); err != nil {
		t.Fatal(err)
	}

	// The dead tail is a bound loopback socket that never answers.
	deadConn, err := net.ListenUDP("udp", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	if err != nil {
		t.Fatal(err)
	}
	defer deadConn.Close()
	deadKey := grindKeyAtDist(t, d.selfHash, bucketTestDist)
	deadPort := uint16(deadConn.LocalAddr().(*net.UDPAddr).Port)
	dead := &p2p.Enode{ID: deadKey.NodeID(), IP: net.IPv4(127, 0, 0, 1), UDP: deadPort, TCP: deadPort}
	seedBond(t, d, dead)
	d.AddNode(dead) // first in, so it ends up as the least-recently-seen tail

	var fillers []p2p.NodeID
	for i := 0; i < DiscV4BucketSize-1; i++ {
		en := bondedSynthetic(t, d, bucketTestDist, net.IPv4(198, 51, 100, byte(i+1)))
		d.AddNode(en)
		fillers = append(fillers, en.ID)
	}
	s := snapshotBucket(d, bucketTestDist)
	if len(s.entries) != DiscV4BucketSize || s.entries[len(s.entries)-1] != dead.ID {
		t.Fatalf("setup: bucket len=%d, want full with dead node at tail", len(s.entries))
	}

	newcomer1 := bondedSynthetic(t, d, bucketTestDist, net.IPv4(203, 0, 113, 1))
	addNodeMustNotBlock(t, d, newcomer1)
	select {
	case id := <-started:
		if id != dead.ID {
			t.Fatalf("probed %s, want the tail %s", id.ShortHex(), dead.ID.ShortHex())
		}
	case <-time.After(5 * time.Second):
		t.Fatal("no tail probe started")
	}

	// Probe in flight: nothing evicted, newcomer only queued.
	s = snapshotBucket(d, bucketTestDist)
	if !s.replacing {
		t.Fatal("replacing flag not set while probe in flight")
	}
	if s.entries[len(s.entries)-1] != dead.ID || containsID(s.entries, newcomer1.ID) {
		t.Fatal("bucket changed before the tail probe completed")
	}
	if !containsID(s.replacements, newcomer1.ID) {
		t.Fatal("newcomer not queued as replacement")
	}

	// A concurrent newcomer for the same bucket must not start a second probe.
	newcomer2 := bondedSynthetic(t, d, bucketTestDist, net.IPv4(203, 0, 113, 2))
	addNodeMustNotBlock(t, d, newcomer2)
	select {
	case id := <-started:
		t.Fatalf("second probe (%s) started for a bucket with a probe in flight", id.ShortHex())
	default:
	}
	if got := len(d.tailProbeSem); got != 1 {
		t.Fatalf("tail probe permits in use = %d, want 1", got)
	}
	s = snapshotBucket(d, bucketTestDist)
	if len(s.replacements) != 2 || s.replacements[0] != newcomer2.ID || s.replacements[1] != newcomer1.ID {
		t.Fatalf("replacements = %d entries, want [newcomer2 newcomer1]", len(s.replacements))
	}

	close(release)
	select {
	case r := <-results:
		if !errors.Is(r.err, ErrDiscTimeout) {
			t.Fatalf("probe of dead tail: err=%v, want ErrDiscTimeout", r.err)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("dead-tail probe did not finish")
	}
	s = waitTailProbeIdle(t, d, bucketTestDist)

	if containsID(s.entries, dead.ID) {
		t.Fatal("dead tail not evicted after failed probe")
	}
	if len(s.entries) != DiscV4BucketSize || s.entries[0] != newcomer2.ID {
		t.Fatalf("bucket len=%d head=%s, want full with most recent replacement at head", len(s.entries), s.entries[0].ShortHex())
	}
	for _, id := range fillers {
		if !containsID(s.entries, id) {
			t.Fatalf("bonded filler %s evicted", id.ShortHex())
		}
	}
	if containsID(s.entries, newcomer1.ID) || len(s.replacements) != 1 || s.replacements[0] != newcomer1.ID {
		t.Fatal("older replacement should stay queued, not admitted")
	}
	if got := len(d.tailProbeSem); got != 0 {
		t.Fatalf("tail probe permits leaked: %d", got)
	}

	// The probe was a real discv4 PING from d to the dead endpoint.
	_ = deadConn.SetReadDeadline(time.Now().Add(2 * time.Second))
	buf := make([]byte, DiscV4MaxPacketSize)
	n, _, err := deadConn.ReadFromUDP(buf)
	if err != nil {
		t.Fatalf("dead endpoint received no probe: %v", err)
	}
	fromID, _, ptype, _, err := DecodeDiscV4Packet(buf[:n])
	if err != nil || fromID != d.selfID || ptype != PacketPing {
		t.Fatalf("dead endpoint got from=%s type=%d err=%v, want PING from table owner", fromID.ShortHex(), ptype, err)
	}
}

// A tail refreshed while its probe is in flight is a new entry: the probe's
// failure must not evict it.
func TestDiscoveryV4TailRefreshedDuringProbeIsNotEvicted(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	d := newBucketTestDisc(t)
	started := make(chan p2p.NodeID, 4)
	release := make(chan struct{})
	d.tailProbe = func(pctx context.Context, n *p2p.Enode) error {
		started <- n.ID
		select {
		case <-release:
			return ErrDiscTimeout
		case <-pctx.Done():
			return pctx.Err()
		}
	}
	if err := d.Start(ctx); err != nil {
		t.Fatal(err)
	}

	var all []*p2p.Enode
	for i := 0; i < DiscV4BucketSize; i++ {
		en := bondedSynthetic(t, d, bucketTestDist, net.IPv4(198, 51, 100, byte(i+1)))
		d.AddNode(en)
		all = append(all, en)
	}
	tail := all[0]
	newcomer := bondedSynthetic(t, d, bucketTestDist, net.IPv4(203, 0, 113, 9))
	addNodeMustNotBlock(t, d, newcomer)
	select {
	case id := <-started:
		if id != tail.ID {
			t.Fatalf("probed %s, want tail %s", id.ShortHex(), tail.ID.ShortHex())
		}
	case <-time.After(5 * time.Second):
		t.Fatal("no tail probe started")
	}

	// The tail proves itself (e.g. an inbound ping) while the probe is pending,
	// then 15 refreshes push the same ID back to the tail as a new entry.
	d.AddNode(tail)
	for _, en := range all[1:] {
		d.AddNode(en)
	}
	if s := snapshotBucket(d, bucketTestDist); s.entries[len(s.entries)-1] != tail.ID {
		t.Fatal("setup: refreshed tail not back at the tail")
	}

	close(release)
	s := waitTailProbeIdle(t, d, bucketTestDist)
	if !containsID(s.entries, tail.ID) {
		t.Fatal("tail refreshed during its probe was evicted by the stale probe result")
	}
	if containsID(s.entries, newcomer.ID) || !containsID(s.replacements, newcomer.ID) {
		t.Fatal("newcomer admitted without a valid eviction")
	}
}

// (c) The newcomer arrives as an inbound PING, so AddNode runs on the UDP read
// loop. The read loop must keep serving packets while the tail probe is in
// flight, and must read the live tail's pong; a synchronous probe there would
// always time out and evict the live tail.
func TestDiscoveryV4InboundPingAtFullBucketDoesNotBlockReadLoop(t *testing.T) {
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	d := newBucketTestDisc(t)
	started := make(chan p2p.NodeID, 8)
	release := make(chan struct{})
	results := make(chan probeResult, 8)
	d.tailProbe = func(pctx context.Context, n *p2p.Enode) error {
		started <- n.ID
		select {
		case <-release:
		case <-pctx.Done():
			return pctx.Err()
		}
		err := d.Ping(pctx, n)
		results <- probeResult{id: n.ID, err: err}
		return err
	}
	if err := d.Start(ctx); err != nil {
		t.Fatal(err)
	}
	live := fillLiveBucket(t, ctx, d, bucketTestDist)

	// sendBondedPing sends a signed PING from a bonded loopback newcomer and
	// waits for d's PONG, which only the read loop can produce.
	sendBondedPing := func(i int) p2p.NodeID {
		t.Helper()
		k := grindKeyAtDist(t, d.selfHash, bucketTestDist)
		conn, err := net.ListenUDP("udp", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { _ = conn.Close() })
		port := uint16(conn.LocalAddr().(*net.UDPAddr).Port)
		seedBond(t, d, &p2p.Enode{ID: k.NodeID(), IP: net.IPv4(127, 0, 0, 1), UDP: port, TCP: port})

		ping := encodePingRLP(pingPacket{
			Version:    DiscV4Version,
			From:       rpcEndpoint{IP: net.IPv4(127, 0, 0, 1), UDP: port, TCP: port},
			To:         d.selfEndpoint(),
			Expiration: uint64(time.Now().Add(DiscV4Expiration).Unix()),
		})
		pkt, mac, err := EncodeDiscV4Packet(k, PacketPing, ping)
		if err != nil {
			t.Fatal(err)
		}
		if _, err := conn.WriteToUDP(pkt, d.LocalAddr()); err != nil {
			t.Fatal(err)
		}
		_ = conn.SetReadDeadline(time.Now().Add(3 * time.Second))
		buf := make([]byte, DiscV4MaxPacketSize)
		for {
			n, _, err := conn.ReadFromUDP(buf)
			if err != nil {
				t.Fatalf("newcomer %d: no PONG from read loop: %v", i, err)
			}
			fromID, _, ptype, payload, err := DecodeDiscV4Packet(buf[:n])
			if err != nil || fromID != d.selfID || ptype != PacketPong {
				continue
			}
			pong, err := decodePongRLP(payload)
			if err == nil && bytes.Equal(pong.ReplyTok[:], mac[:]) {
				return k.NodeID()
			}
		}
	}

	waitQueued := func(id p2p.NodeID) {
		t.Helper()
		deadline := time.Now().Add(3 * time.Second)
		for !containsID(snapshotBucket(d, bucketTestDist).replacements, id) {
			if time.Now().After(deadline) {
				t.Fatalf("newcomer %s never queued as replacement", id.ShortHex())
			}
			time.Sleep(5 * time.Millisecond)
		}
	}

	newcomer1 := sendBondedPing(1)
	var probed p2p.NodeID
	select {
	case probed = <-started:
	case <-time.After(5 * time.Second):
		t.Fatal("inbound bonded newcomer at a full bucket started no tail probe")
	}
	if !containsID(live, probed) {
		t.Fatalf("probed %s, not a live bucket entry", probed.ShortHex())
	}
	waitQueued(newcomer1)

	// The probe is held in flight. The read loop must still answer a new PING.
	newcomer2 := sendBondedPing(2)
	waitQueued(newcomer2)
	select {
	case id := <-started:
		t.Fatalf("second probe (%s) started while one is in flight", id.ShortHex())
	default:
	}

	// Let the real ping go out. Its pong is read by the same read loop.
	close(release)
	select {
	case r := <-results:
		if r.err != nil {
			t.Fatalf("probe of live tail %s failed: %v (read loop could not deliver the pong)", r.id.ShortHex(), r.err)
		}
	case <-time.After(5 * time.Second):
		t.Fatal("tail probe did not finish")
	}
	s := waitTailProbeIdle(t, d, bucketTestDist)
	assertSameMembers(t, "bucket after inbound newcomers", s.entries, live)
	if !containsID(s.replacements, newcomer1) || !containsID(s.replacements, newcomer2) {
		t.Fatal("inbound newcomers not kept as replacements")
	}
}

// (d) Probes are bounded (one per bucket, and by the global permit pool),
// concurrent AddNode calls are race-free, and Stop cancels in-flight probes
// promptly without evicting anything or leaking goroutines or permits.
func TestDiscoveryV4TailProbeBoundedConcurrencyAndCleanShutdown(t *testing.T) {
	t.Parallel()
	for _, tc := range []struct {
		name         string
		permits      int
		wantInFlight int
	}{
		{name: "one-per-bucket", permits: DiscV4MaxTailProbes, wantInFlight: 2},
		{name: "global-permit-bound", permits: 1, wantInFlight: 1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			ctx, cancel := context.WithCancel(context.Background())
			defer cancel()

			d := newBucketTestDisc(t)
			d.tailProbeSem = make(chan struct{}, tc.permits)
			var inflight, maxInflight, calls atomic.Int32
			started := make(chan p2p.NodeID, 64)
			d.tailProbe = func(pctx context.Context, n *p2p.Enode) error {
				cur := inflight.Add(1)
				for {
					m := maxInflight.Load()
					if cur <= m || maxInflight.CompareAndSwap(m, cur) {
						break
					}
				}
				calls.Add(1)
				started <- n.ID
				// An unresponsive peer: only shutdown ends this probe.
				<-pctx.Done()
				inflight.Add(-1)
				return pctx.Err()
			}

			dists := []int{256, 255}
			originals := make(map[int][]p2p.NodeID)
			for _, dist := range dists {
				for i := 0; i < DiscV4BucketSize; i++ {
					en := bondedSynthetic(t, d, dist, net.IPv4(198, 51, byte(dist-200), byte(i+1)))
					d.AddNode(en)
					originals[dist] = append(originals[dist], en.ID)
				}
			}
			if err := d.Start(ctx); err != nil {
				t.Fatal(err)
			}

			// 32 bonded newcomers, half per bucket, added from 8 goroutines
			// while readers walk the table.
			var newcomers []*p2p.Enode
			for i := 0; i < 32; i++ {
				newcomers = append(newcomers, bondedSynthetic(t, d, dists[i%2], net.IPv4(203, 0, 113, byte(i+1))))
			}
			var wg sync.WaitGroup
			for w := 0; w < 8; w++ {
				wg.Add(1)
				go func(w int) {
					defer wg.Done()
					for i := w; i < len(newcomers); i += 8 {
						d.AddNode(newcomers[i])
						_ = d.Closest(newcomers[i].ID.KeccakHash(), DiscV4BucketSize)
						_ = d.TableSize()
					}
				}(w)
			}
			addsDone := make(chan struct{})
			go func() {
				wg.Wait()
				close(addsDone)
			}()
			select {
			case <-addsDone:
			case <-time.After(5 * time.Second):
				t.Fatal("concurrent AddNode calls blocked on tail liveness probes")
			}

			// Every probe that will start has been reserved synchronously inside AddNode.
			for i := 0; i < tc.wantInFlight; i++ {
				select {
				case <-started:
				case <-time.After(5 * time.Second):
					t.Fatalf("probe %d of %d never started", i+1, tc.wantInFlight)
				}
			}
			replacing := 0
			for _, dist := range dists {
				s := snapshotBucket(d, dist)
				if s.replacing {
					replacing++
				}
				assertSameMembers(t, "bucket during probes", s.entries, originals[dist])
				if len(s.replacements) > DiscV4MaxReplacements {
					t.Fatalf("bucket %d: %d replacements exceed bound %d", dist, len(s.replacements), DiscV4MaxReplacements)
				}
			}
			if replacing != tc.wantInFlight || len(d.tailProbeSem) != tc.wantInFlight {
				t.Fatalf("probes in flight: replacing=%d permits=%d, want %d", replacing, len(d.tailProbeSem), tc.wantInFlight)
			}

			stopped := make(chan struct{})
			go func() {
				_ = d.Stop()
				close(stopped)
			}()
			select {
			case <-stopped:
			case <-time.After(5 * time.Second):
				t.Fatal("Stop blocked behind in-flight tail probes")
			}

			if got := inflight.Load(); got != 0 {
				t.Fatalf("%d probes still running after Stop", got)
			}
			if got, want := calls.Load(), int32(tc.wantInFlight); got != want {
				t.Fatalf("probe calls = %d, want %d", got, want)
			}
			if got := maxInflight.Load(); got != int32(tc.wantInFlight) {
				t.Fatalf("max concurrent probes = %d, want %d", got, tc.wantInFlight)
			}
			if got := d.tg.Active(); got != 0 {
				t.Fatalf("%d discovery goroutines alive after Stop", got)
			}
			if got := len(d.tailProbeSem); got != 0 {
				t.Fatalf("%d probe permits leaked", got)
			}
			for _, dist := range dists {
				s := snapshotBucket(d, dist)
				if s.replacing {
					t.Fatalf("bucket %d still marked replacing after Stop", dist)
				}
				// Shutdown is not a liveness verdict.
				assertSameMembers(t, "bucket after Stop", s.entries, originals[dist])
			}

			// AddNode after Stop must not spawn a probe or panic.
			late := bondedSynthetic(t, d, dists[0], net.IPv4(203, 0, 113, 200))
			d.AddNode(late)
			if s := snapshotBucket(d, dists[0]); s.replacing || containsID(s.entries, late.ID) {
				t.Fatal("AddNode after Stop started a probe or evicted a bonded entry")
			}
			if len(d.tailProbeSem) != 0 || calls.Load() != int32(tc.wantInFlight) {
				t.Fatal("AddNode after Stop reserved or ran a probe")
			}
		})
	}
}

// Existing policy is kept: an unbonded entry in a full bucket is still evicted
// for a bonded newcomer at once, without a probe.
func TestDiscoveryV4FullBucketEvictsUnbondedEntryWithoutProbe(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()

	d := newBucketTestDisc(t)
	var calls atomic.Int32
	d.tailProbe = func(context.Context, *p2p.Enode) error {
		calls.Add(1)
		return nil
	}
	if err := d.Start(ctx); err != nil {
		t.Fatal(err)
	}

	var unbonded p2p.NodeID
	var bonded []p2p.NodeID
	for i := 0; i < DiscV4BucketSize; i++ {
		if i == DiscV4BucketSize/2 {
			k := grindKeyAtDist(t, d.selfHash, bucketTestDist)
			d.AddNode(&p2p.Enode{ID: k.NodeID(), IP: net.IPv4(192, 0, 2, 99), UDP: 30303, TCP: 30303})
			unbonded = k.NodeID()
			continue
		}
		en := bondedSynthetic(t, d, bucketTestDist, net.IPv4(198, 51, 100, byte(i+1)))
		d.AddNode(en)
		bonded = append(bonded, en.ID)
	}
	newcomer := bondedSynthetic(t, d, bucketTestDist, net.IPv4(203, 0, 113, 1))
	addNodeMustNotBlock(t, d, newcomer)

	s := snapshotBucket(d, bucketTestDist)
	if s.replacing || calls.Load() != 0 {
		t.Fatal("unbonded victim available, yet a tail probe was started")
	}
	if containsID(s.entries, unbonded) || len(s.entries) == 0 || s.entries[0] != newcomer.ID {
		t.Fatal("unbonded entry not replaced by the bonded newcomer at head")
	}
	for _, id := range bonded {
		if !containsID(s.entries, id) {
			t.Fatalf("bonded entry %s evicted", id.ShortHex())
		}
	}
	if len(s.replacements) != 0 {
		t.Fatal("admitted newcomer left in replacement list")
	}
}
