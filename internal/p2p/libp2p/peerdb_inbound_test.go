package libp2p

import (
	"context"
	"errors"
	"strings"
	"testing"
	"time"

	"github.com/libp2p/go-libp2p/core/peer"

	"github.com/0x3639/go-zenon-v1/internal/common"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/storage"
)

// LUP-176 (#40): an inbound connection from an already-known peer must refresh
// LastSeen without clearing the outbound dial history (FailCount, Addrs, and the
// server's dial cooldown), and must never insert an addressless record.

const lup176Origin = "ipv4:198.51.0.0/16"

func recordFailures(t *testing.T, db *PeerDB, id peer.ID, n int) {
	t.Helper()
	for i := 0; i < n; i++ {
		if _, err := db.RecordDialFailure(id); err != nil {
			t.Fatalf("RecordDialFailure #%d: %v", i+1, err)
		}
	}
}

func TestPeerDBTouchInboundPreservesFailCountAndAddrs(t *testing.T) {
	t.Parallel()
	t0 := time.Unix(1_700_500_000, 0).UTC()
	clk := common.NewMockClock(t0)
	eng := storage.NewMemEngine()
	db, err := NewPeerDB(PeerDBConfig{Engine: eng, Clock: clk})
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()

	pid := mustPeerID(t)
	listen := "/ip4/198.51.100.7/tcp/35995"
	if _, _, err := db.Upsert(pid, []string{listen}, lup176Origin); err != nil {
		t.Fatal(err)
	}
	recordFailures(t, db, pid, 5)

	t1 := clk.Advance(90 * time.Second)
	refreshed, err := db.TouchInbound(pid, lup176Origin)
	if err != nil || !refreshed {
		t.Fatalf("TouchInbound(known) = (%v, %v), want (true, nil)", refreshed, err)
	}

	want := PeerRecord{
		Version:   PeerDBSchemaVersion,
		Addrs:     []string{listen},
		LastSeen:  t1.Unix(),
		FailCount: 5,
		FirstSeen: t0.Unix(),
		Origin:    lup176Origin,
	}
	assertRecord := func(label string, got PeerRecord, ok bool) {
		t.Helper()
		if !ok {
			t.Fatalf("%s: record missing", label)
		}
		if got.Version != want.Version || got.LastSeen != want.LastSeen || got.FailCount != want.FailCount ||
			got.FirstSeen != want.FirstSeen || got.Origin != want.Origin ||
			len(got.Addrs) != 1 || got.Addrs[0] != listen {
			t.Fatalf("%s: got %+v, want %+v", label, got, want)
		}
	}
	got, ok := db.Get(pid)
	assertRecord("in-memory", got, ok)

	// The refresh is persisted: a PeerDB reopened on the same engine sees it.
	db2, err := NewPeerDB(PeerDBConfig{Engine: eng, Clock: clk})
	if err != nil {
		t.Fatal(err)
	}
	defer db2.Close()
	got, ok = db2.Get(pid)
	assertRecord("reloaded", got, ok)

	// Backoff stays at the level the failures earned.
	if d := DialBackoff(got.FailCount, 0); d != DialBackoff(5, 0) || d == 0 {
		t.Fatalf("DialBackoff after TouchInbound = %v, want %v", d, DialBackoff(5, 0))
	}
}

func TestPeerDBTouchInboundOriginRule(t *testing.T) {
	t.Parallel()
	clk := common.NewMockClock(time.Unix(1_700_500_000, 0).UTC())
	db, err := NewPeerDB(PeerDBConfig{Clock: clk})
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()

	pid := mustPeerID(t)
	if _, _, err := db.Upsert(pid, []string{"/ip4/198.51.100.7/tcp/35995"}, lup176Origin); err != nil {
		t.Fatal(err)
	}

	// Unobserved (or empty, which normalises to unobserved) never overwrites an observed origin.
	for _, o := range []string{OriginUnobserved, ""} {
		if _, err := db.TouchInbound(pid, o); err != nil {
			t.Fatal(err)
		}
		if rec, _ := db.Get(pid); rec.Origin != lup176Origin {
			t.Fatalf("TouchInbound(%q) overwrote observed origin: got %q", o, rec.Origin)
		}
	}

	// An observed origin replaces the stored one, exactly as Upsert does.
	const newer = "ipv4:203.0.0.0/16"
	if _, err := db.TouchInbound(pid, newer); err != nil {
		t.Fatal(err)
	}
	if rec, _ := db.Get(pid); rec.Origin != newer {
		t.Fatalf("TouchInbound(%q) origin = %q, want %q", newer, rec.Origin, newer)
	}
}

func TestPeerDBTouchInboundUnknownPeerDoesNotInsert(t *testing.T) {
	t.Parallel()
	clk := common.NewMockClock(time.Unix(1_700_500_000, 0).UTC())
	eng := storage.NewMemEngine()
	// Capacity 1 and already full: an insert would have to evict the known peer.
	db, err := NewPeerDB(PeerDBConfig{Engine: eng, Clock: clk, MaxRecords: 1})
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()

	known := mustPeerID(t)
	if _, _, err := db.Upsert(known, []string{"/ip4/198.51.100.7/tcp/35995"}, lup176Origin); err != nil {
		t.Fatal(err)
	}

	unknown := mustPeerID(t)
	for _, id := range []peer.ID{unknown, ""} {
		refreshed, err := db.TouchInbound(id, lup176Origin)
		if err != nil || refreshed {
			t.Fatalf("TouchInbound(unknown %q) = (%v, %v), want (false, nil)", id, refreshed, err)
		}
	}
	if _, ok := db.Get(unknown); ok {
		t.Fatal("TouchInbound inserted an unknown peer")
	}
	if db.Len() != 1 {
		t.Fatalf("Len = %d, want 1", db.Len())
	}
	if _, ok := db.Get(known); !ok {
		t.Fatal("TouchInbound on an unknown peer evicted the known peer")
	}

	// Nothing was written to the engine for the unknown peer.
	_, closer, err := eng.Get(peerDBKey(unknown))
	if closer != nil {
		_ = closer.Close()
	}
	if !errors.Is(err, storage.ErrNotFound) {
		t.Fatalf("engine has a record for the unknown peer: err=%v", err)
	}
}

func TestPeerDBTouchInboundClosed(t *testing.T) {
	t.Parallel()
	db, err := NewPeerDB(PeerDBConfig{})
	if err != nil {
		t.Fatal(err)
	}
	pid := mustPeerID(t)
	if _, _, err := db.Upsert(pid, []string{"/ip4/198.51.100.7/tcp/35995"}, lup176Origin); err != nil {
		t.Fatal(err)
	}
	_ = db.Close()
	if refreshed, err := db.TouchInbound(pid, lup176Origin); !errors.Is(err, storage.ErrClosed) || refreshed {
		t.Fatalf("TouchInbound after Close = (%v, %v), want (false, ErrClosed)", refreshed, err)
	}
}

// A failing peer that keeps connecting inbound must not outrank a healthy peer
// in Seeds: FailCount sorts first, and the refresh gives it the newer LastSeen.
func TestPeerDBSeedsRankingAfterTouchInbound(t *testing.T) {
	t.Parallel()
	clk := common.NewMockClock(time.Unix(1_700_500_000, 0).UTC())
	db, err := NewPeerDB(PeerDBConfig{Clock: clk})
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()

	healthy := mustPeerID(t)
	flaky := mustPeerID(t)
	if _, _, err := db.Upsert(healthy, []string{"/ip4/198.51.100.1/tcp/35995"}, lup176Origin); err != nil {
		t.Fatal(err)
	}
	if _, _, err := db.Upsert(flaky, []string{"/ip4/198.51.100.2/tcp/35995"}, lup176Origin); err != nil {
		t.Fatal(err)
	}
	recordFailures(t, db, flaky, 5)

	clk.Advance(time.Minute)
	if _, err := db.TouchInbound(flaky, lup176Origin); err != nil {
		t.Fatal(err)
	}

	seeds := db.Seeds(2)
	if len(seeds) != 2 {
		t.Fatalf("Seeds(2) returned %d entries", len(seeds))
	}
	if seeds[0].ID != healthy || seeds[1].ID != flaky {
		t.Fatalf("Seeds order = [%s %s], want healthy %s first", seeds[0].ID, seeds[1].ID, healthy)
	}
	if seeds[1].Record.FailCount != 5 {
		t.Fatalf("flaky FailCount in Seeds = %d, want 5", seeds[1].Record.FailCount)
	}
}

func TestPeerDBUpsertResetsFailCountOnlyWithAddrs(t *testing.T) {
	t.Parallel()
	clk := common.NewMockClock(time.Unix(1_700_500_000, 0).UTC())
	db, err := NewPeerDB(PeerDBConfig{Clock: clk})
	if err != nil {
		t.Fatal(err)
	}
	defer db.Close()

	pid := mustPeerID(t)
	orig := "/ip4/198.51.100.7/tcp/35995"
	if _, _, err := db.Upsert(pid, []string{orig}, lup176Origin); err != nil {
		t.Fatal(err)
	}
	recordFailures(t, db, pid, 5)

	// No dialable address: not a dial confirmation, FailCount survives.
	for _, addrs := range [][]string{nil, {}, {""}} {
		clk.Advance(time.Second)
		if _, _, err := db.Upsert(pid, addrs, lup176Origin); err != nil {
			t.Fatal(err)
		}
		rec, _ := db.Get(pid)
		if rec.FailCount != 5 || len(rec.Addrs) != 1 || rec.Addrs[0] != orig || rec.LastSeen != clk.Now().Unix() {
			t.Fatalf("Upsert(%q) = %+v, want FailCount 5, addr %q, LastSeen %d", addrs, rec, orig, clk.Now().Unix())
		}
	}

	// Verified outbound address: FailCount resets and Addrs is replaced.
	verified := "/ip4/198.51.100.8/tcp/35995"
	if _, _, err := db.Upsert(pid, []string{verified}, lup176Origin); err != nil {
		t.Fatal(err)
	}
	rec, _ := db.Get(pid)
	if rec.FailCount != 0 || len(rec.Addrs) != 1 || rec.Addrs[0] != verified {
		t.Fatalf("Upsert(verified) = %+v, want FailCount 0 and addr %q", rec, verified)
	}
}

// lup176Servers starts srvB on a frozen MockClock with the background dial loop
// effectively disabled, and srvC on the real clock. Both listen on loopback.
func lup176Servers(t *testing.T, ctx context.Context) (srvB, srvC *Libp2pServer, clkB *common.MockClock) {
	t.Helper()
	holdProto := p2p.Protocol{
		Name:    "eth",
		Version: 61,
		Length:  9,
		Run: func(peer p2p.Peer, rw p2p.MsgReadWriter) error {
			_, err := rw.ReadMsg()
			return err
		},
	}
	clkB = common.NewMockClock(time.Unix(1_700_600_000, 0).UTC())
	var err error
	srvB, err = NewServer(ServerConfig{
		Key:              mustKey(t),
		ListenAddr:       "127.0.0.1:0",
		Protocols:        []p2p.Protocol{holdProto},
		DisableDHT:       true,
		Clock:            clkB,
		DialLoopInterval: time.Hour,
	})
	if err != nil {
		t.Fatal(err)
	}
	srvC, err = NewServer(ServerConfig{
		Key:              mustKey(t),
		ListenAddr:       "127.0.0.1:0",
		Protocols:        []p2p.Protocol{holdProto},
		DisableDHT:       true,
		DialLoopInterval: time.Hour,
	})
	if err != nil {
		t.Fatal(err)
	}
	if err := srvB.Start(ctx); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = srvB.Stop() })
	if err := srvC.Start(ctx); err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { _ = srvC.Stop() })
	return srvB, srvC, clkB
}

func (s *Libp2pServer) dialCooldownFor(id peer.ID) (peerDialState, bool) {
	s.mu.RLock()
	defer s.mu.RUnlock()
	st, ok := s.dialCooldowns[id]
	return st, ok
}

func waitForPeerRecord(t *testing.T, db *PeerDB, id peer.ID, cond func(PeerRecord) bool) PeerRecord {
	t.Helper()
	deadline := time.Now().Add(5 * time.Second)
	for {
		rec, ok := db.Get(id)
		if ok && cond(rec) {
			return rec
		}
		if time.Now().After(deadline) {
			t.Fatalf("timed out waiting for PeerDB record of %s: ok=%v rec=%+v", id, ok, rec)
		}
		time.Sleep(10 * time.Millisecond)
	}
}

func TestLibp2pInboundKnownPeerPreservesDialBackoff(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	srvB, srvC, clkB := lup176Servers(t, ctx)
	dbB := srvB.PeerDB()
	t0 := clkB.Now()

	// B knows C's real listen address but failed to dial it 5 times.
	cListen := strings.Split(srvC.ListenAddr(), "/p2p/")[0]
	const loopOrigin = "ipv4:127.0.0.0/16"
	if _, _, err := dbB.Upsert(srvC.PeerID(), []string{cListen}, loopOrigin); err != nil {
		t.Fatal(err)
	}
	for i := 0; i < 5; i++ {
		srvB.recordPeerDialFailure(srvC.PeerID())
	}
	cooldownBefore, ok := srvB.dialCooldownFor(srvC.PeerID())
	if !ok || cooldownBefore.failCount != 5 {
		t.Fatalf("setup: dial cooldown = (%+v, %v), want failCount 5", cooldownBefore, ok)
	}
	if rec, _ := dbB.Get(srvC.PeerID()); rec.FailCount != 5 {
		t.Fatalf("setup: PeerDB FailCount = %d, want 5", rec.FailCount)
	}

	// A healthy peer in the same origin group with an older LastSeen.
	healthy := mustPeerID(t)
	if _, _, err := dbB.Upsert(healthy, []string{"/ip4/127.0.0.1/tcp/1"}, loopOrigin); err != nil {
		t.Fatal(err)
	}

	// Stay inside the cooldown (DialBackoff(5) is at least 56s) so only C's
	// inbound connection can touch C's state.
	t1 := clkB.Advance(10 * time.Second)
	if !t1.Before(cooldownBefore.nextDialAt) {
		t.Fatalf("setup: clock %v already past cooldown %v", t1, cooldownBefore.nextDialAt)
	}

	if err := srvC.AddPeer(srvB.ListenAddr()); err != nil {
		t.Fatal(err)
	}
	rec := waitForPeerRecord(t, dbB, srvC.PeerID(), func(r PeerRecord) bool { return r.LastSeen == t1.Unix() })

	if srvB.PeerCount() != 1 {
		t.Fatalf("srvB PeerCount = %d, want 1 (C inbound)", srvB.PeerCount())
	}
	if rec.FailCount != 5 {
		t.Fatalf("inbound connection reset FailCount: got %d, want 5", rec.FailCount)
	}
	if len(rec.Addrs) != 1 || rec.Addrs[0] != cListen {
		t.Fatalf("inbound connection changed Addrs: got %q, want [%q]", rec.Addrs, cListen)
	}
	if rec.FirstSeen != t0.Unix() || rec.Origin != loopOrigin {
		t.Fatalf("inbound connection changed FirstSeen/Origin: %+v", rec)
	}

	cooldownAfter, ok := srvB.dialCooldownFor(srvC.PeerID())
	if !ok {
		t.Fatal("inbound admission cleared the outbound dial cooldown")
	}
	if cooldownAfter != cooldownBefore {
		t.Fatalf("inbound admission changed the dial cooldown: before %+v, after %+v", cooldownBefore, cooldownAfter)
	}

	seeds := dbB.Seeds(2)
	if len(seeds) != 2 || seeds[0].ID != healthy || seeds[1].ID != srvC.PeerID() {
		ids := make([]peer.ID, 0, len(seeds))
		for _, s := range seeds {
			ids = append(ids, s.ID)
		}
		t.Fatalf("Seeds order = %v, want healthy %s before failing C %s", ids, healthy, srvC.PeerID())
	}
}

func TestLibp2pInboundUnknownPeerNotInserted(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	srvB, srvC, _ := lup176Servers(t, ctx)

	if err := srvC.AddPeer(srvB.ListenAddr()); err != nil {
		t.Fatal(err)
	}
	deadline := time.Now().Add(5 * time.Second)
	for srvB.PeerCount() < 1 && time.Now().Before(deadline) {
		time.Sleep(10 * time.Millisecond)
	}
	if srvB.PeerCount() != 1 {
		t.Fatalf("srvB PeerCount = %d, want 1", srvB.PeerCount())
	}
	// C's own PeerDB records B (outbound), which also proves C finished its
	// post-admission bookkeeping; B's side runs concurrently, so give it a moment.
	waitForPeerRecord(t, srvC.PeerDB(), srvB.PeerID(), func(PeerRecord) bool { return true })
	time.Sleep(100 * time.Millisecond)

	if _, ok := srvB.PeerDB().Get(srvC.PeerID()); ok {
		t.Fatal("inbound unknown peer C was inserted into B's PeerDB")
	}
	if n := srvB.PeerDB().Len(); n != 0 {
		t.Fatalf("B's PeerDB Len = %d, want 0", n)
	}
}

func TestLibp2pOutboundSuccessResetsFailCountAndCooldown(t *testing.T) {
	t.Parallel()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	srvB, srvC, _ := lup176Servers(t, ctx)
	dbB := srvB.PeerDB()

	cListen := strings.Split(srvC.ListenAddr(), "/p2p/")[0]
	if _, _, err := dbB.Upsert(srvC.PeerID(), []string{cListen}, "ipv4:127.0.0.0/16"); err != nil {
		t.Fatal(err)
	}
	for i := 0; i < 5; i++ {
		srvB.recordPeerDialFailure(srvC.PeerID())
	}
	if _, ok := srvB.dialCooldownFor(srvC.PeerID()); !ok {
		t.Fatal("setup: expected a dial cooldown for C")
	}

	// AddPeer dials immediately (it is not gated by the cooldown): B -> C outbound.
	if err := srvB.AddPeer(srvC.ListenAddr()); err != nil {
		t.Fatal(err)
	}
	rec := waitForPeerRecord(t, dbB, srvC.PeerID(), func(r PeerRecord) bool { return r.FailCount == 0 })
	if len(rec.Addrs) != 1 || rec.Addrs[0] != cListen {
		t.Fatalf("outbound success stored Addrs %q, want [%q]", rec.Addrs, cListen)
	}
	if srvB.PeerCount() != 1 {
		t.Fatalf("srvB PeerCount = %d, want 1 (C outbound)", srvB.PeerCount())
	}
	if st, ok := srvB.dialCooldownFor(srvC.PeerID()); ok {
		t.Fatalf("outbound success left the dial cooldown in place: %+v", st)
	}
}
