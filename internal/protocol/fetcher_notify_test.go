package protocol

import (
	"bytes"
	"encoding/binary"
	"errors"
	"maps"
	"math/rand"
	"slices"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/p2p"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// Tests for LUP-187 (#50): Fetcher.Notify must apply the per-peer cap and the
// in-memory duplicate filters before any HasMomentum (canonical-store) lookup,
// and must never hold f.mu while it performs one.

func notifyTestHash(n uint64) types.Hash {
	var h types.Hash
	h[0] = 0x5e
	binary.BigEndian.PutUint64(h[24:32], n)
	return h
}

func notifyTestPeer(n uint64) p2p.NodeID {
	var id p2p.NodeID
	id[0] = 0x9a
	binary.BigEndian.PutUint64(id[56:64], n)
	return id
}

func notifyTestHashes(from, count uint64) []types.Hash {
	out := make([]types.Hash, count)
	for i := range out {
		out[i] = notifyTestHash(from + uint64(i))
	}
	return out
}

// notifyHarness wires a Fetcher to a counting HasMomentum stub. The stub also
// records every lookup made while f.mu was held. The tests call Notify from a
// single goroutine and never Start the fetcher loop, so a failed TryLock can
// only mean Notify itself holds f.mu across the lookup.
type notifyHarness struct {
	f *Fetcher

	canonical map[types.Hash]bool
	clockNs   atomic.Int64

	lookups       atomic.Int64
	lockedLookups atomic.Int64
	onLookup      func(types.Hash)

	reqMu     sync.Mutex
	requested [][]types.Hash
	reqErr    error
}

func newNotifyHarness(t *testing.T) *notifyHarness {
	t.Helper()
	h := &notifyHarness{canonical: make(map[types.Hash]bool)}
	h.clockNs.Store(time.Date(2026, 1, 1, 0, 0, 0, 0, time.UTC).UnixNano())
	h.f = NewFetcher(FetcherConfig{
		Clock:       notifyTestClock{h},
		IsSynced:    func() bool { return true },
		CurrentHead: func() (types.Hash, uint64) { return notifyTestHash(0), 0 },
		HasMomentum: func(hash types.Hash) bool {
			h.lookups.Add(1)
			if h.f.mu.TryLock() {
				h.f.mu.Unlock()
			} else {
				h.lockedLookups.Add(1)
			}
			if h.onLookup != nil {
				h.onLookup(hash)
			}
			return h.canonical[hash]
		},
		RequestBlocks: func(_ p2p.NodeID, hs []types.Hash) error {
			h.reqMu.Lock()
			defer h.reqMu.Unlock()
			if h.reqErr != nil {
				return h.reqErr
			}
			h.requested = append(h.requested, slices.Clone(hs))
			return nil
		},
	})
	t.Cleanup(func() {
		if n := h.lockedLookups.Load(); n != 0 {
			t.Errorf("HasMomentum ran %d times while f.mu was held", n)
		}
	})
	return h
}

type notifyTestClock struct{ h *notifyHarness }

func (c notifyTestClock) Now() time.Time { return time.Unix(0, c.h.clockNs.Load()).UTC() }

func (h *notifyHarness) advance(d time.Duration) { h.clockNs.Add(int64(d)) }

func (h *notifyHarness) resetLookups() { h.lookups.Store(0) }

func (h *notifyHarness) lastRequest() []types.Hash {
	h.reqMu.Lock()
	defer h.reqMu.Unlock()
	if len(h.requested) == 0 {
		return nil
	}
	return h.requested[len(h.requested)-1]
}

func (h *notifyHarness) requestCalls() int {
	h.reqMu.Lock()
	defer h.reqMu.Unlock()
	return len(h.requested)
}

func (h *notifyHarness) announcedBy(peer p2p.NodeID) int {
	h.f.mu.Lock()
	defer h.f.mu.Unlock()
	return h.f.announcesByPr[peer]
}

func (h *notifyHarness) totalAnnounced() int {
	h.f.mu.Lock()
	defer h.f.mu.Unlock()
	return len(h.f.announces)
}

// fillPeer brings peer to exactly FetcherMaxAnnouncesPerPeer tracked announces.
func (h *notifyHarness) fillPeer(t *testing.T, peer p2p.NodeID, from uint64) {
	t.Helper()
	if n := h.f.Notify(peer, notifyTestHashes(from, FetcherMaxAnnouncesPerPeer)); n != FetcherMaxAnnouncesPerPeer {
		t.Fatalf("fill Notify recorded %d, want %d", n, FetcherMaxAnnouncesPerPeer)
	}
	if got := h.announcedBy(peer); got != FetcherMaxAnnouncesPerPeer {
		t.Fatalf("peer holds %d announces after fill, want %d", got, FetcherMaxAnnouncesPerPeer)
	}
}

// (a) A peer at its cap must not reach the canonical store at all.
func TestFetcherNotifyAtCapPerformsNoStoreLookups(t *testing.T) {
	h := newNotifyHarness(t)
	peer := notifyTestPeer(1)
	h.fillPeer(t, peer, 1_000)
	callsBefore := h.requestCalls()

	t.Run("unknown hashes", func(t *testing.T) {
		h.resetLookups()
		if n := h.f.Notify(peer, notifyTestHashes(10_000, MaxHashFetch)); n != 0 {
			t.Fatalf("Notify at cap recorded %d, want 0", n)
		}
		if got := h.lookups.Load(); got != 0 {
			t.Fatalf("Notify at cap made %d HasMomentum lookups for a %d-hash announcement, want 0", got, MaxHashFetch)
		}
	})

	t.Run("canonical hashes", func(t *testing.T) {
		known := notifyTestHashes(20_000, MaxHashFetch)
		for _, k := range known {
			h.canonical[k] = true
		}
		h.resetLookups()
		if n := h.f.Notify(peer, known); n != 0 {
			t.Fatalf("Notify at cap recorded %d, want 0", n)
		}
		if got := h.lookups.Load(); got != 0 {
			t.Fatalf("Notify at cap made %d HasMomentum lookups for %d canonical hashes, want 0", got, MaxHashFetch)
		}
	})

	if got := h.announcedBy(peer); got != FetcherMaxAnnouncesPerPeer {
		t.Fatalf("peer announces changed to %d, want %d", got, FetcherMaxAnnouncesPerPeer)
	}
	if got := h.requestCalls(); got != callsBefore {
		t.Fatalf("RequestBlocks called %d more times for an at-cap peer", got-callsBefore)
	}

	// Another peer is unaffected by the first peer's cap.
	other := notifyTestPeer(2)
	h.resetLookups()
	if n := h.f.Notify(other, notifyTestHashes(30_000, 3)); n != 3 {
		t.Fatalf("other peer recorded %d, want 3", n)
	}
	if got := h.lookups.Load(); got != 3 {
		t.Fatalf("other peer made %d lookups, want 3", got)
	}
}

// (a') Lookups stop once the peer's remaining slots are filled.
func TestFetcherNotifyLookupsBoundedByRemainingSlots(t *testing.T) {
	h := newNotifyHarness(t)
	peer := notifyTestPeer(1)
	if n := h.f.Notify(peer, notifyTestHashes(1_000, FetcherMaxAnnouncesPerPeer-1)); n != FetcherMaxAnnouncesPerPeer-1 {
		t.Fatalf("setup recorded %d, want %d", n, FetcherMaxAnnouncesPerPeer-1)
	}

	h.resetLookups()
	batch := notifyTestHashes(10_000, MaxHashFetch)
	if n := h.f.Notify(peer, batch); n != 1 {
		t.Fatalf("Notify with one free slot recorded %d, want 1", n)
	}
	if got := h.lookups.Load(); got != 1 {
		t.Fatalf("Notify with one free slot made %d lookups, want 1", got)
	}
	if got := h.lastRequest(); !slices.Equal(got, batch[:1]) {
		t.Fatalf("requested %v, want the first announced hash", got)
	}
	if got := h.announcedBy(peer); got != FetcherMaxAnnouncesPerPeer {
		t.Fatalf("peer holds %d announces, want %d", got, FetcherMaxAnnouncesPerPeer)
	}
}

// (b) Hashes the fetcher already tracks or queues never reach the store.
func TestFetcherNotifyTrackedHashesPerformNoStoreLookups(t *testing.T) {
	h := newNotifyHarness(t)
	announcer := notifyTestPeer(1)
	repeater := notifyTestPeer(2)

	tracked := notifyTestHashes(1_000, 100)
	if n := h.f.Notify(announcer, tracked); n != len(tracked) {
		t.Fatalf("setup Notify recorded %d, want %d", n, len(tracked))
	}

	queued := make([]types.Hash, 0, 4)
	for i := uint64(0); i < 4; i++ {
		qh := notifyTestHash(2_000 + i)
		dm := &nom.DetailedMomentum{Momentum: &nom.Momentum{
			Height:       5,
			PreviousHash: notifyTestHash(3_000 + i),
			Hash:         qh,
		}}
		if ok, err := h.f.Enqueue(announcer, dm); !ok || err != nil {
			t.Fatalf("setup Enqueue: (%v, %v)", ok, err)
		}
		queued = append(queued, qh)
	}
	if got := h.f.QueuedLen(); got != len(queued) {
		t.Fatalf("QueuedLen = %d, want %d", got, len(queued))
	}
	callsBefore := h.requestCalls()

	cases := []struct {
		name   string
		hashes []types.Hash
	}{
		{"already announced", tracked},
		{"already queued", queued},
		{"zero hashes", []types.Hash{types.ZeroHash, types.ZeroHash}},
		{"mixed tracked, queued and zero", append(append(slices.Clone(tracked[:50]), queued...), types.ZeroHash)},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			for _, p := range []p2p.NodeID{announcer, repeater} {
				h.resetLookups()
				if n := h.f.Notify(p, tc.hashes); n != 0 {
					t.Fatalf("Notify recorded %d, want 0", n)
				}
				if got := h.lookups.Load(); got != 0 {
					t.Fatalf("Notify made %d HasMomentum lookups, want 0", got)
				}
			}
		})
	}
	if got := h.requestCalls(); got != callsBefore {
		t.Fatalf("RequestBlocks called %d more times for already-tracked hashes", got-callsBefore)
	}

	// A message that repeats one fresh hash costs a single lookup.
	fresh := notifyTestHash(9_999)
	repeated := []types.Hash{fresh, tracked[0], fresh, queued[0], fresh}
	h.resetLookups()
	if n := h.f.Notify(repeater, repeated); n != 1 {
		t.Fatalf("Notify recorded %d, want 1", n)
	}
	if got := h.lookups.Load(); got != 1 {
		t.Fatalf("Notify made %d lookups for one distinct fresh hash, want 1", got)
	}
	if got := h.lastRequest(); !slices.Equal(got, []types.Hash{fresh}) {
		t.Fatalf("requested %v, want [fresh]", got)
	}
}

// (c) A slow canonical-store lookup must not block other fetcher operations.
func TestFetcherNotifyStoreLookupDoesNotHoldMutex(t *testing.T) {
	h := newNotifyHarness(t)
	peer := notifyTestPeer(1)
	slow := notifyTestHash(42)

	entered := make(chan struct{})
	release := make(chan struct{})
	h.onLookup = func(hash types.Hash) {
		if hash == slow {
			close(entered)
			<-release
		}
	}

	done := make(chan int, 1)
	go func() { done <- h.f.Notify(peer, []types.Hash{slow}) }()

	select {
	case <-entered:
	case <-time.After(10 * time.Second):
		t.Fatal("Notify never reached HasMomentum")
	}

	// While the lookup is blocked, every f.mu user must still make progress.
	progressed := make(chan error, 1)
	go func() {
		other := notifyTestPeer(2)
		if n := h.f.Notify(other, []types.Hash{notifyTestHash(43)}); n != 1 {
			progressed <- errors.New("concurrent Notify did not record its hash")
			return
		}
		dm := &nom.DetailedMomentum{Momentum: &nom.Momentum{
			Height: 1, PreviousHash: notifyTestHash(0), Hash: notifyTestHash(44),
		}}
		if ok, err := h.f.Enqueue(other, dm); !ok || err != nil {
			progressed <- errors.New("concurrent Enqueue was not admitted")
			return
		}
		if h.f.QueuedLen() != 1 {
			progressed <- errors.New("concurrent QueuedLen mismatch")
			return
		}
		h.f.pruneExpiredAnnounces()
		progressed <- nil
	}()

	select {
	case err := <-progressed:
		if err != nil {
			t.Fatal(err)
		}
	case <-time.After(10 * time.Second):
		close(release)
		t.Fatal("fetcher operations blocked while Notify was inside HasMomentum: f.mu is held across the lookup")
	}

	close(release)
	select {
	case n := <-done:
		if n != 1 {
			t.Fatalf("blocked Notify recorded %d, want 1", n)
		}
	case <-time.After(10 * time.Second):
		t.Fatal("blocked Notify did not finish after release")
	}
	if got := h.announcedBy(peer); got != 1 {
		t.Fatalf("peer holds %d announces, want 1", got)
	}
}

// (c') State that changes during the unlocked lookup is re-checked before
// recording: a hash queued meanwhile is not announced, and a hash another peer
// announced meanwhile keeps its first announcer.
func TestFetcherNotifyRechecksStateAfterLookup(t *testing.T) {
	h := newNotifyHarness(t)
	peer := notifyTestPeer(1)
	rival := notifyTestPeer(2)
	queuedMeanwhile := notifyTestHash(100)
	announcedMeanwhile := notifyTestHash(101)
	fresh := notifyTestHash(102)

	// Single goroutine: the nested Enqueue/Notify re-enter this hook through
	// HasMomentum, so a plain flag (not sync.Once) guards the one-shot.
	fired := false
	h.onLookup = func(types.Hash) {
		if fired {
			return
		}
		fired = true
		dm := &nom.DetailedMomentum{Momentum: &nom.Momentum{
			Height: 1, PreviousHash: notifyTestHash(0), Hash: queuedMeanwhile,
		}}
		if ok, err := h.f.Enqueue(rival, dm); !ok || err != nil {
			t.Errorf("Enqueue during lookup: (%v, %v)", ok, err)
		}
		if n := h.f.Notify(rival, []types.Hash{announcedMeanwhile}); n != 1 {
			t.Errorf("rival Notify during lookup recorded %d, want 1", n)
		}
	}

	n := h.f.Notify(peer, []types.Hash{queuedMeanwhile, announcedMeanwhile, fresh})
	if n != 1 {
		t.Fatalf("Notify recorded %d, want 1", n)
	}
	if got := h.lastRequest(); !slices.Equal(got, []types.Hash{fresh}) {
		t.Fatalf("requested %v, want [fresh]", got)
	}
	h.f.mu.Lock()
	ent, ok := h.f.announces[announcedMeanwhile]
	_, queuedAnnounced := h.f.announces[queuedMeanwhile]
	h.f.mu.Unlock()
	if !ok || ent.origin != rival {
		t.Fatalf("announce for rival's hash = (%v, %v), want origin rival", ent.origin, ok)
	}
	if queuedAnnounced {
		t.Fatal("hash queued during the lookup was still announced")
	}
	if got := h.announcedBy(peer); got != 1 {
		t.Fatalf("peer holds %d announces, want 1", got)
	}
}

// (d) Below the cap, Notify picks the same hashes, in the same order, as before.
func TestFetcherNotifyBelowCapBehaviourUnchanged(t *testing.T) {
	t.Run("filters and order", func(t *testing.T) {
		h := newNotifyHarness(t)
		peer := notifyTestPeer(1)
		other := notifyTestPeer(2)

		canon1, canon2 := notifyTestHash(1), notifyTestHash(2)
		h.canonical[canon1], h.canonical[canon2] = true, true
		alreadyAnnounced := notifyTestHash(3)
		if n := h.f.Notify(other, []types.Hash{alreadyAnnounced}); n != 1 {
			t.Fatalf("setup Notify recorded %d", n)
		}
		queued := notifyTestHash(4)
		dm := &nom.DetailedMomentum{Momentum: &nom.Momentum{Height: 1, PreviousHash: notifyTestHash(0), Hash: queued}}
		if ok, err := h.f.Enqueue(other, dm); !ok || err != nil {
			t.Fatalf("setup Enqueue: (%v, %v)", ok, err)
		}
		u1, u2, u3 := notifyTestHash(11), notifyTestHash(12), notifyTestHash(13)

		h.resetLookups()
		n := h.f.Notify(peer, []types.Hash{
			types.ZeroHash, canon1, u1, u1, queued, u2, canon2, alreadyAnnounced, u3,
		})
		if n != 3 {
			t.Fatalf("Notify recorded %d, want 3", n)
		}
		if got := h.lastRequest(); !slices.Equal(got, []types.Hash{u1, u2, u3}) {
			t.Fatalf("requested %v, want [u1 u2 u3]", got)
		}
		if got := h.lookups.Load(); got != 5 {
			t.Fatalf("lookups = %d, want 5 (canon1, u1, u2, canon2, u3)", got)
		}
		if got := h.announcedBy(peer); got != 3 {
			t.Fatalf("peer holds %d announces, want 3", got)
		}
	})

	t.Run("partial room keeps the first unknown hashes", func(t *testing.T) {
		h := newNotifyHarness(t)
		peer := notifyTestPeer(1)
		const held = FetcherMaxAnnouncesPerPeer - 4
		if n := h.f.Notify(peer, notifyTestHashes(1_000, held)); n != held {
			t.Fatalf("setup recorded %d, want %d", n, held)
		}
		var batch, want []types.Hash
		for i := uint64(0); i < 10; i++ {
			c := notifyTestHash(5_000 + i)
			h.canonical[c] = true
			u := notifyTestHash(6_000 + i)
			batch = append(batch, c, u)
			if len(want) < 4 {
				want = append(want, u)
			}
		}
		if n := h.f.Notify(peer, batch); n != 4 {
			t.Fatalf("Notify recorded %d, want 4", n)
		}
		if got := h.lastRequest(); !slices.Equal(got, want) {
			t.Fatalf("requested %v, want %v", got, want)
		}
		if got := h.announcedBy(peer); got != FetcherMaxAnnouncesPerPeer {
			t.Fatalf("peer holds %d announces, want %d", got, FetcherMaxAnnouncesPerPeer)
		}
	})

	t.Run("RequestBlocks failure releases the slots", func(t *testing.T) {
		h := newNotifyHarness(t)
		peer := notifyTestPeer(1)
		h.reqErr = errors.New("send failed")
		if n := h.f.Notify(peer, notifyTestHashes(1, 5)); n != 0 {
			t.Fatalf("failed Notify returned %d, want 0", n)
		}
		if got := h.announcedBy(peer); got != 0 {
			t.Fatalf("peer holds %d announces after failed request, want 0", got)
		}
		if got := h.totalAnnounced(); got != 0 {
			t.Fatalf("%d announces left after failed request, want 0", got)
		}
		h.reqErr = nil
		if n := h.f.Notify(notifyTestPeer(2), notifyTestHashes(1, 5)); n != 5 {
			t.Fatalf("retry by another peer recorded %d, want 5", n)
		}
	})

	t.Run("nil HasMomentum", func(t *testing.T) {
		var requested []types.Hash
		f := NewFetcher(FetcherConfig{
			RequestBlocks: func(_ p2p.NodeID, hs []types.Hash) error {
				requested = append(requested, hs...)
				return nil
			},
		})
		peer := notifyTestPeer(1)
		if n := f.Notify(peer, notifyTestHashes(1, FetcherMaxAnnouncesPerPeer+10)); n != FetcherMaxAnnouncesPerPeer {
			t.Fatalf("Notify recorded %d, want %d", n, FetcherMaxAnnouncesPerPeer)
		}
		if !slices.Equal(requested, notifyTestHashes(1, FetcherMaxAnnouncesPerPeer)) {
			t.Fatal("nil HasMomentum: requested hashes differ from the first cap-many announced")
		}
	})
}

// (d') Seeded differential against a model of the pre-LUP-187 algorithm, which
// looked up every hash under f.mu before checking duplicates and the cap. The
// run also frees slots the two ways production does (a hash being queued by
// Enqueue, and announces expiring) so peers cycle below and at the cap.
func TestFetcherNotifyMatchesLegacyModel(t *testing.T) {
	const (
		rounds   = 2_000
		poolSize = 4_000
		peers    = 4
	)
	rng := rand.New(rand.NewSource(187))
	h := newNotifyHarness(t)

	pool := notifyTestHashes(1, poolSize)
	for i, ph := range pool {
		if i%7 == 0 {
			h.canonical[ph] = true
		}
	}

	announced := map[types.Hash]p2p.NodeID{}
	byPeer := map[p2p.NodeID]int{}
	queued := map[types.Hash]bool{}
	legacyNotify := func(peer p2p.NodeID, hashes []types.Hash) []types.Hash {
		var out []types.Hash
		for _, x := range hashes {
			if x == types.ZeroHash || h.canonical[x] || queued[x] {
				continue
			}
			if _, dup := announced[x]; dup {
				continue
			}
			if byPeer[peer] >= FetcherMaxAnnouncesPerPeer {
				break
			}
			announced[x] = peer
			byPeer[peer]++
			out = append(out, x)
		}
		return out
	}

	var atCapRounds, enqueues, prunes, nonEmpty int
	var parent uint64 = 1 << 40
	for r := 0; r < rounds; r++ {
		switch {
		case r%97 == 96:
			// Import everything queued (it becomes canonical), then expire
			// every outstanding announce.
			for {
				item, ok := h.f.popNext()
				if !ok {
					break
				}
				x := item.dm.Momentum.Hash
				if !queued[x] {
					t.Fatalf("round %d: popped %x, which the model never queued", r, x[:])
				}
				delete(queued, x)
				h.canonical[x] = true
			}
			if len(queued) != 0 {
				t.Fatalf("round %d: %d modelled queued hashes were not popped", r, len(queued))
			}
			h.advance(FetcherAnnounceFetchTimeout)
			h.f.pruneExpiredAnnounces()
			clear(announced)
			clear(byPeer)
			prunes++
			continue
		case r%5 == 4 && len(announced) > 0:
			// Queue some announced hashes, as a delivery would. Sorted so the
			// seeded run is reproducible (map order is randomised).
			keys := slices.SortedFunc(maps.Keys(announced), func(a, b types.Hash) int {
				return bytes.Compare(a[:], b[:])
			})
			for _, x := range keys {
				origin := announced[x]
				parent++
				dm := &nom.DetailedMomentum{Momentum: &nom.Momentum{
					Height: 2, PreviousHash: notifyTestHash(parent), Hash: x,
				}}
				if ok, err := h.f.Enqueue(origin, dm); !ok || err != nil {
					t.Fatalf("round %d: Enqueue announced hash: (%v, %v)", r, ok, err)
				}
				delete(announced, x)
				byPeer[origin]--
				queued[x] = true
				enqueues++
				if rng.Intn(3) == 0 {
					break
				}
			}
			continue
		}

		peer := notifyTestPeer(uint64(rng.Intn(peers)))
		if byPeer[peer] >= FetcherMaxAnnouncesPerPeer {
			atCapRounds++
		}
		n := 1 + rng.Intn(MaxHashFetch)
		if rng.Intn(4) != 0 {
			n = 1 + rng.Intn(8) // honest announcements are short
		}
		batch := make([]types.Hash, n)
		for i := range batch {
			if rng.Intn(50) == 0 {
				batch[i] = types.ZeroHash
			} else {
				batch[i] = pool[rng.Intn(poolSize)]
			}
		}

		want := legacyNotify(peer, batch)
		callsBefore := h.requestCalls()
		got := h.f.Notify(peer, batch)
		if got != len(want) {
			t.Fatalf("round %d: Notify recorded %d, legacy model %d", r, got, len(want))
		}
		if len(want) == 0 {
			if h.requestCalls() != callsBefore {
				t.Fatalf("round %d: RequestBlocks called for an empty selection", r)
			}
		} else {
			nonEmpty++
			if req := h.lastRequest(); !slices.Equal(req, want) {
				t.Fatalf("round %d: requested %v, legacy model %v", r, req, want)
			}
		}
		for i := uint64(0); i < peers; i++ {
			p := notifyTestPeer(i)
			if got := h.announcedBy(p); got != byPeer[p] {
				t.Fatalf("round %d: peer %d announces %d, legacy model %d", r, i, got, byPeer[p])
			}
		}
		if got := h.totalAnnounced(); got != len(announced) {
			t.Fatalf("round %d: total announces %d, legacy model %d", r, got, len(announced))
		}
	}
	if got := h.f.QueuedLen(); got != len(queued) {
		t.Fatalf("QueuedLen %d, legacy model %d", got, len(queued))
	}
	// Guard against a run that never exercises the cap or slot release paths.
	if atCapRounds == 0 || enqueues == 0 || prunes == 0 || nonEmpty == 0 {
		t.Fatalf("weak run: atCapRounds=%d enqueues=%d prunes=%d nonEmpty=%d", atCapRounds, enqueues, prunes, nonEmpty)
	}
	t.Logf("rounds=%d nonEmpty=%d atCapRounds=%d enqueues=%d prunes=%d", rounds, nonEmpty, atCapRounds, enqueues, prunes)
}
