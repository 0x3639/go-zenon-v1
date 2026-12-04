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
// must never hold f.mu while it performs one, and must inspect at most
// MaxHashFetch hashes per call. Hashes claimed by another caller while f.mu
// is released must not cost the peer a free slot, expired announces must not
// cause false rejections, and a failed request's rollback must never remove a
// newer entry.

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
	// onRequest, when set, runs first in RequestBlocks; a non-nil error is
	// returned without recording the request.
	onRequest func(p2p.NodeID, []types.Hash) error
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
		RequestBlocks: func(peer p2p.NodeID, hs []types.Hash) error {
			if h.onRequest != nil {
				if err := h.onRequest(peer, hs); err != nil {
					return err
				}
			}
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

func (h *notifyHarness) announceOf(hash types.Hash) (announceEntry, bool) {
	h.f.mu.Lock()
	defer h.f.mu.Unlock()
	ent, ok := h.f.announces[hash]
	return ent, ok
}

// holdPeer gives peer exactly n tracked announces, hashes from..from+n-1.
func (h *notifyHarness) holdPeer(t *testing.T, peer p2p.NodeID, from uint64, n int) {
	t.Helper()
	if got := h.f.Notify(peer, notifyTestHashes(from, uint64(n))); got != n {
		t.Fatalf("setup Notify recorded %d, want %d", got, n)
	}
}

// (e) A hash another caller claims while Notify is inside HasMomentum must not
// use up the peer's free slot: Notify goes on to the next hash in the message.
func TestFetcherNotifyContinuesPastConcurrentlyClaimedHash(t *testing.T) {
	claims := []struct {
		name  string
		claim func(h *notifyHarness, rival p2p.NodeID, x types.Hash) error
	}{
		{"announced by another peer", func(h *notifyHarness, rival p2p.NodeID, x types.Hash) error {
			if n := h.f.Notify(rival, []types.Hash{x}); n != 1 {
				return errors.New("rival Notify did not record the claimed hash")
			}
			return nil
		}},
		{"queued by Enqueue", func(h *notifyHarness, rival p2p.NodeID, x types.Hash) error {
			dm := &nom.DetailedMomentum{Momentum: &nom.Momentum{
				Height: 1, PreviousHash: notifyTestHash(0), Hash: x,
			}}
			if ok, err := h.f.Enqueue(rival, dm); !ok || err != nil {
				return errors.New("rival Enqueue did not queue the claimed hash")
			}
			return nil
		}},
	}
	for _, tc := range claims {
		t.Run(tc.name, func(t *testing.T) {
			h := newNotifyHarness(t)
			peer := notifyTestPeer(1)
			rival := notifyTestPeer(2)
			h.holdPeer(t, peer, 1_000, FetcherMaxAnnouncesPerPeer-1) // one free slot
			x, y := notifyTestHash(100), notifyTestHash(101)

			// The rival runs on its own goroutine while this Notify is parked
			// inside HasMomentum(x); it can only finish if f.mu is free.
			var claimed atomic.Bool
			h.onLookup = func(hash types.Hash) {
				if hash != x || !claimed.CompareAndSwap(false, true) {
					return
				}
				errc := make(chan error, 1)
				go func() { errc <- tc.claim(h, rival, x) }()
				select {
				case err := <-errc:
					if err != nil {
						t.Error(err)
					}
				case <-time.After(10 * time.Second):
					t.Error("rival claim blocked while Notify was inside HasMomentum")
				}
			}

			h.resetLookups()
			if n := h.f.Notify(peer, []types.Hash{x, y}); n != 1 {
				t.Fatalf("Notify recorded %d, want 1 (y, after x was claimed)", n)
			}
			if !claimed.Load() {
				t.Fatal("the claim never ran")
			}
			if got := h.lastRequest(); !slices.Equal(got, []types.Hash{y}) {
				t.Fatalf("requested %v, want [y]", got)
			}
			if ent, ok := h.announceOf(y); !ok || ent.origin != peer {
				t.Fatalf("announce for y = (%v, %v), want origin peer", ent.origin, ok)
			}
			if ent, ok := h.announceOf(x); ok && ent.origin == peer {
				t.Fatal("x was announced for peer although the rival claimed it")
			}
			if got := h.announcedBy(peer); got != FetcherMaxAnnouncesPerPeer {
				t.Fatalf("peer holds %d announces, want %d", got, FetcherMaxAnnouncesPerPeer)
			}
			// Lookups: x and y for peer, plus at most one by the rival's path.
			if got := h.lookups.Load(); got < 2 || got > 3 {
				t.Fatalf("lookups = %d, want 2 or 3", got)
			}
		})
	}
}

// (f) A direct caller passing more than MaxHashFetch hashes gets at most
// MaxHashFetch inspected; the rest are ignored.
func TestFetcherNotifyInspectsAtMostMaxHashFetch(t *testing.T) {
	const oversized = 5_000

	canonicalBatch := func(h *notifyHarness, from uint64) []types.Hash {
		batch := notifyTestHashes(from, oversized)
		for _, b := range batch {
			h.canonical[b] = true
		}
		return batch
	}

	t.Run("canonical, one free slot", func(t *testing.T) {
		h := newNotifyHarness(t)
		peer := notifyTestPeer(1)
		h.holdPeer(t, peer, 1_000, FetcherMaxAnnouncesPerPeer-1)
		batch := canonicalBatch(h, 100_000)
		callsBefore := h.requestCalls()
		h.resetLookups()
		if n := h.f.Notify(peer, batch); n != 0 {
			t.Fatalf("Notify recorded %d, want 0", n)
		}
		if got := h.lookups.Load(); got != MaxHashFetch {
			t.Fatalf("lookups = %d for a %d-hash slice, want %d", got, oversized, MaxHashFetch)
		}
		if got := h.requestCalls(); got != callsBefore {
			t.Fatalf("RequestBlocks called %d times for canonical hashes", got-callsBefore)
		}
	})

	t.Run("canonical, fresh peer", func(t *testing.T) {
		h := newNotifyHarness(t)
		h.resetLookups()
		if n := h.f.Notify(notifyTestPeer(1), canonicalBatch(h, 100_000)); n != 0 {
			t.Fatalf("Notify recorded %d, want 0", n)
		}
		if got := h.lookups.Load(); got != MaxHashFetch {
			t.Fatalf("lookups = %d for a %d-hash slice, want %d", got, oversized, MaxHashFetch)
		}
	})

	t.Run("at cap", func(t *testing.T) {
		h := newNotifyHarness(t)
		peer := notifyTestPeer(1)
		h.fillPeer(t, peer, 1_000)
		h.resetLookups()
		if n := h.f.Notify(peer, canonicalBatch(h, 100_000)); n != 0 {
			t.Fatalf("Notify recorded %d, want 0", n)
		}
		if got := h.lookups.Load(); got != 0 {
			t.Fatalf("lookups = %d at cap, want 0", got)
		}
	})

	t.Run("hashes past MaxHashFetch are ignored", func(t *testing.T) {
		h := newNotifyHarness(t)
		batch := notifyTestHashes(100_000, oversized)
		for _, b := range batch[:MaxHashFetch] {
			h.canonical[b] = true
		}
		h.resetLookups()
		if n := h.f.Notify(notifyTestPeer(1), batch); n != 0 {
			t.Fatalf("Notify recorded %d hashes from past index %d, want 0", n, MaxHashFetch)
		}
		if got := h.lookups.Load(); got != MaxHashFetch {
			t.Fatalf("lookups = %d, want %d", got, MaxHashFetch)
		}
		if got := h.requestCalls(); got != 0 {
			t.Fatalf("RequestBlocks called %d times", got)
		}
	})

	t.Run("unknown, fresh peer", func(t *testing.T) {
		h := newNotifyHarness(t)
		batch := notifyTestHashes(100_000, oversized)
		h.resetLookups()
		if n := h.f.Notify(notifyTestPeer(1), batch); n != FetcherMaxAnnouncesPerPeer {
			t.Fatalf("Notify recorded %d, want %d", n, FetcherMaxAnnouncesPerPeer)
		}
		if got := h.lookups.Load(); got != FetcherMaxAnnouncesPerPeer {
			t.Fatalf("lookups = %d, want %d", got, FetcherMaxAnnouncesPerPeer)
		}
		if got := h.lastRequest(); !slices.Equal(got, batch[:FetcherMaxAnnouncesPerPeer]) {
			t.Fatal("requested hashes differ from the first cap-many announced")
		}
	})
}

// (g) Announces past FetcherAnnounceFetchTimeout that the 1s ticker has not
// swept yet must neither keep a peer capped nor suppress a fresh announcement.
func TestFetcherNotifyReleasesExpiredAnnounces(t *testing.T) {
	t.Run("all expired at cap", func(t *testing.T) {
		h := newNotifyHarness(t)
		peer := notifyTestPeer(1)
		h.fillPeer(t, peer, 1_000)
		h.advance(FetcherAnnounceFetchTimeout)
		fresh := notifyTestHash(50_000)
		h.resetLookups()
		if n := h.f.Notify(peer, []types.Hash{fresh}); n != 1 {
			t.Fatalf("Notify after expiry recorded %d, want 1", n)
		}
		if got := h.lookups.Load(); got != 1 {
			t.Fatalf("lookups = %d, want 1", got)
		}
		if got := h.lastRequest(); !slices.Equal(got, []types.Hash{fresh}) {
			t.Fatalf("requested %v, want [fresh]", got)
		}
		if got := h.announcedBy(peer); got != 1 {
			t.Fatalf("peer holds %d announces, want 1 (expired ones released)", got)
		}
		if got := h.totalAnnounced(); got != 1 {
			t.Fatalf("%d announces tracked, want 1", got)
		}
	})

	t.Run("only expired entries are released", func(t *testing.T) {
		h := newNotifyHarness(t)
		peer := notifyTestPeer(1)
		const half = FetcherMaxAnnouncesPerPeer / 2
		h.holdPeer(t, peer, 1_000, half)
		h.advance(3 * time.Second)
		h.holdPeer(t, peer, 2_000, half)
		h.advance(FetcherAnnounceFetchTimeout - 3*time.Second) // first half expired
		h.resetLookups()
		if n := h.f.Notify(peer, notifyTestHashes(50_000, 200)); n != half {
			t.Fatalf("Notify recorded %d, want %d", n, half)
		}
		if got := h.lookups.Load(); got != half {
			t.Fatalf("lookups = %d, want %d", got, half)
		}
		if got := h.announcedBy(peer); got != FetcherMaxAnnouncesPerPeer {
			t.Fatalf("peer holds %d announces, want %d", got, FetcherMaxAnnouncesPerPeer)
		}
		if _, ok := h.announceOf(notifyTestHash(2_000)); !ok {
			t.Fatal("a live announce was released")
		}
	})

	t.Run("live entries keep the peer capped", func(t *testing.T) {
		h := newNotifyHarness(t)
		peer := notifyTestPeer(1)
		h.fillPeer(t, peer, 1_000)
		h.advance(FetcherAnnounceFetchTimeout - time.Nanosecond)
		h.resetLookups()
		if n := h.f.Notify(peer, notifyTestHashes(50_000, 10)); n != 0 {
			t.Fatalf("Notify recorded %d before expiry, want 0", n)
		}
		if got := h.lookups.Load(); got != 0 {
			t.Fatalf("lookups = %d at cap, want 0", got)
		}
		if got := h.announcedBy(peer); got != FetcherMaxAnnouncesPerPeer {
			t.Fatalf("peer holds %d announces, want %d", got, FetcherMaxAnnouncesPerPeer)
		}
	})

	t.Run("expired announce by another peer does not suppress the hash", func(t *testing.T) {
		h := newNotifyHarness(t)
		peer := notifyTestPeer(1)
		rival := notifyTestPeer(2)
		x := notifyTestHash(77)
		if n := h.f.Notify(rival, []types.Hash{x}); n != 1 {
			t.Fatalf("rival Notify recorded %d, want 1", n)
		}
		h.advance(FetcherAnnounceFetchTimeout)
		if n := h.f.Notify(peer, []types.Hash{x}); n != 1 {
			t.Fatalf("Notify of a hash whose announce expired recorded %d, want 1", n)
		}
		if ent, ok := h.announceOf(x); !ok || ent.origin != peer {
			t.Fatalf("announce for x = (%v, %v), want origin peer", ent.origin, ok)
		}
		if got := h.announcedBy(rival); got != 0 {
			t.Fatalf("rival holds %d announces, want 0", got)
		}
	})
}

// (h) A failed RequestBlocks rolls back only the entries its own call
// recorded: if the announce expired and was recorded again meanwhile, the
// newer entry survives.
func TestFetcherNotifyRollbackKeepsNewerEntry(t *testing.T) {
	h := newNotifyHarness(t)
	peer := notifyTestPeer(1)
	x := notifyTestHash(88)

	var calls atomic.Int32
	entered := make(chan struct{})
	release := make(chan struct{})
	h.onRequest = func(p2p.NodeID, []types.Hash) error {
		if calls.Add(1) == 1 {
			close(entered)
			<-release
			return errors.New("send failed")
		}
		return nil
	}

	done := make(chan int, 1)
	go func() { done <- h.f.Notify(peer, []types.Hash{x}) }()
	select {
	case <-entered:
	case <-time.After(10 * time.Second):
		t.Fatal("first Notify never reached RequestBlocks")
	}

	// The first request is still in flight when its announce expires, is
	// swept, and the same peer announces x again.
	h.advance(FetcherAnnounceFetchTimeout)
	h.f.pruneExpiredAnnounces()
	reannouncedAt := h.f.clock.Now()
	if n := h.f.Notify(peer, []types.Hash{x}); n != 1 {
		close(release)
		t.Fatalf("second Notify recorded %d, want 1", n)
	}

	close(release)
	select {
	case n := <-done:
		if n != 0 {
			t.Fatalf("failed Notify returned %d, want 0", n)
		}
	case <-time.After(10 * time.Second):
		t.Fatal("first Notify did not finish")
	}

	ent, ok := h.announceOf(x)
	if !ok {
		t.Fatal("the late rollback removed the newer announce")
	}
	if ent.origin != peer || !ent.announcedAt.Equal(reannouncedAt) {
		t.Fatalf("announce = (%v, %v), want the second call's entry", ent.origin, ent.announcedAt)
	}
	if got := h.announcedBy(peer); got != 1 {
		t.Fatalf("peer holds %d announces, want 1", got)
	}
}

// (i) After Stop, Notify records nothing and sends no request, including when
// Stop lands while Notify is between rounds.
func TestFetcherNotifyAfterStop(t *testing.T) {
	t.Run("stopped before the call", func(t *testing.T) {
		h := newNotifyHarness(t)
		h.f.Stop()
		h.resetLookups()
		if n := h.f.Notify(notifyTestPeer(1), notifyTestHashes(1, 5)); n != 0 {
			t.Fatalf("Notify after Stop recorded %d, want 0", n)
		}
		if got := h.lookups.Load(); got != 0 {
			t.Fatalf("lookups = %d after Stop, want 0", got)
		}
		if got := h.requestCalls(); got != 0 {
			t.Fatalf("RequestBlocks called %d times after Stop", got)
		}
		if got := h.totalAnnounced(); got != 0 {
			t.Fatalf("%d announces recorded after Stop, want 0", got)
		}
	})

	t.Run("stop during a later round rolls back earlier rounds", func(t *testing.T) {
		h := newNotifyHarness(t)
		peer := notifyTestPeer(1)
		const held = FetcherMaxAnnouncesPerPeer - 2
		h.holdPeer(t, peer, 1_000, held)
		callsBefore := h.requestCalls()

		u0, c1, u2 := notifyTestHash(10), notifyTestHash(11), notifyTestHash(12)
		h.canonical[c1] = true
		// Round 1 takes u0 and c1 and records u0; round 2 takes u2.
		h.onLookup = func(hash types.Hash) {
			if hash == u2 {
				h.f.Stop()
			}
		}
		if n := h.f.Notify(peer, []types.Hash{u0, c1, u2}); n != 0 {
			t.Fatalf("Notify stopped mid-call recorded %d, want 0", n)
		}
		if got := h.requestCalls(); got != callsBefore {
			t.Fatalf("RequestBlocks called %d times after Stop", got-callsBefore)
		}
		if _, ok := h.announceOf(u0); ok {
			t.Fatal("announce recorded before Stop was not rolled back")
		}
		if got := h.announcedBy(peer); got != held {
			t.Fatalf("peer holds %d announces, want %d", got, held)
		}
	})

	t.Run("Start re-enables Notify", func(t *testing.T) {
		var requests atomic.Int32
		f := NewFetcher(FetcherConfig{
			RequestBlocks: func(p2p.NodeID, []types.Hash) error {
				requests.Add(1)
				return nil
			},
		})
		f.Start(t.Context())
		f.Stop()
		if n := f.Notify(notifyTestPeer(1), notifyTestHashes(1, 2)); n != 0 {
			t.Fatalf("Notify after Stop recorded %d, want 0", n)
		}
		f.Start(t.Context())
		t.Cleanup(f.Stop)
		if n := f.Notify(notifyTestPeer(1), notifyTestHashes(1, 2)); n != 2 {
			t.Fatalf("Notify after restart recorded %d, want 2", n)
		}
		if got := requests.Load(); got != 1 {
			t.Fatalf("RequestBlocks called %d times, want 1", got)
		}
	})
}

// (j) Concurrent Notify calls from several peers over overlapping hashes keep
// the bookkeeping consistent: per-peer counts match the table, no peer exceeds
// its cap, and every tracked announce was requested from its origin.
func TestFetcherNotifyConcurrentInvariants(t *testing.T) {
	const (
		peers      = 6
		callers    = 3 // goroutines per peer
		calls      = 150
		poolSize   = 1_500
		failModulo = 11
	)
	pool := notifyTestHashes(1, poolSize)
	canonical := make(map[types.Hash]bool, poolSize/5)
	for i, ph := range pool {
		if i%5 == 0 {
			canonical[ph] = true
		}
	}

	var clockNs atomic.Int64
	clockNs.Store(time.Date(2026, 1, 1, 0, 0, 0, 0, time.UTC).UnixNano())
	var reqMu sync.Mutex
	requested := make(map[p2p.NodeID]map[types.Hash]int)
	var reqCalls atomic.Int64
	f := NewFetcher(FetcherConfig{
		Clock:       notifyFuncClock(func() time.Time { return time.Unix(0, clockNs.Load()).UTC() }),
		HasMomentum: func(x types.Hash) bool { return canonical[x] },
		RequestBlocks: func(peer p2p.NodeID, hs []types.Hash) error {
			if reqCalls.Add(1)%failModulo == 0 {
				return errors.New("send failed")
			}
			reqMu.Lock()
			defer reqMu.Unlock()
			m := requested[peer]
			if m == nil {
				m = make(map[types.Hash]int)
				requested[peer] = m
			}
			for _, x := range hs {
				m[x]++
			}
			return nil
		},
	})

	var wg sync.WaitGroup
	for p := 0; p < peers; p++ {
		for c := 0; c < callers; c++ {
			wg.Add(1)
			go func(peer p2p.NodeID, seed int64) {
				defer wg.Done()
				rng := rand.New(rand.NewSource(seed))
				for i := 0; i < calls; i++ {
					n := 1 + rng.Intn(16)
					if rng.Intn(10) == 0 {
						n = 1 + rng.Intn(2*MaxHashFetch)
					}
					batch := make([]types.Hash, n)
					for j := range batch {
						batch[j] = pool[rng.Intn(poolSize)]
					}
					f.Notify(peer, batch)
					switch rng.Intn(40) {
					case 0:
						clockNs.Add(int64(FetcherAnnounceFetchTimeout / 2))
					case 1:
						f.pruneExpiredAnnounces()
					}
				}
			}(notifyTestPeer(uint64(p)), int64(1_000*p+c))
		}
	}
	wg.Wait()

	f.mu.Lock()
	defer f.mu.Unlock()
	counts := make(map[p2p.NodeID]int)
	for x, ent := range f.announces {
		if ent.hash != x {
			t.Fatalf("announce keyed %x holds hash %x", x[:], ent.hash[:])
		}
		if canonical[x] {
			t.Fatalf("canonical hash %x was announced", x[:])
		}
		counts[ent.origin]++
		if requested[ent.origin][x] == 0 {
			t.Fatalf("announce %x by its origin was never successfully requested", x[:])
		}
	}
	for peer, n := range f.announcesByPr {
		if n <= 0 {
			t.Fatalf("announcesByPr holds non-positive count %d", n)
		}
		if n > FetcherMaxAnnouncesPerPeer {
			t.Fatalf("peer holds %d announces, cap %d", n, FetcherMaxAnnouncesPerPeer)
		}
		if counts[peer] != n {
			t.Fatalf("announcesByPr = %d, table holds %d for the peer", n, counts[peer])
		}
	}
	if len(counts) != len(f.announcesByPr) {
		t.Fatalf("%d peers in the table, %d in announcesByPr", len(counts), len(f.announcesByPr))
	}
	t.Logf("tracked=%d peers=%d requests=%d", len(f.announces), len(counts), reqCalls.Load())
}

type notifyFuncClock func() time.Time

func (c notifyFuncClock) Now() time.Time { return c() }
