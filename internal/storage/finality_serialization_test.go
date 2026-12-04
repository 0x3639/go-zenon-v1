package storage

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"maps"
	"math/rand"
	"runtime"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/types"
)

// LUP-210 (#83): SetFinalizedHeight must be serialized with rollback commits so
// a FinalityWatermark advance can never land between the watermark check in
// Pop/PopTo/ResetAll and the commit of their rollback batch.

// commitHookEngine wraps a KVEngine so every KVBatch.Commit first runs an
// optional hook. VersionedStore commits its batches while holding commitMu, so
// the hook observes the store from inside a mutation's critical section, after
// the FinalityWatermark check and before the rollback becomes durable.
type commitHookEngine struct {
	KVEngine
	hook atomic.Pointer[func()]
}

type commitHookBatch struct {
	KVBatch
	parent *commitHookEngine
}

func (e *commitHookEngine) NewBatch() KVBatch {
	return &commitHookBatch{KVBatch: e.KVEngine.NewBatch(), parent: e}
}

func (e *commitHookEngine) setHook(fn func()) {
	if fn == nil {
		e.hook.Store(nil)
		return
	}
	e.hook.Store(&fn)
}

func (b *commitHookBatch) Commit(sync bool) error {
	if fn := b.parent.hook.Load(); fn != nil {
		(*fn)()
	}
	return b.KVBatch.Commit(sync)
}

func newFinalityHookStore(t *testing.T) (*VersionedStore, *commitHookEngine) {
	t.Helper()
	mem := NewMemEngine()
	t.Cleanup(func() { _ = mem.Close() })
	eng := &commitHookEngine{KVEngine: mem}
	opts := DefaultVersionedOptions()
	opts.HotCache = NewHotStateCache(64 << 10)
	store, err := NewVersionedStore(eng, opts)
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	t.Cleanup(func() { _ = store.Close() }) // runs before mem.Close (LIFO)
	return store, eng
}

// finalityModel is the single-writer reference for the frontier: the expected
// logical state and hash after every committed height.
type finalityModel struct {
	hashes []types.Hash
	states []map[string][]byte
}

var finalityModelKeys = []string{"k0", "k1", "k2", "k3", "k4", "tip"}

func newFinalityModel() *finalityModel {
	return &finalityModel{
		hashes: []types.Hash{types.ZeroHash},
		states: []map[string][]byte{{}},
	}
}

func (m *finalityModel) height() uint64 { return uint64(len(m.states) - 1) }

func finalityValue(height, gen uint64) []byte {
	var v [16]byte
	binary.BigEndian.PutUint64(v[:8], height)
	binary.BigEndian.PutUint64(v[8:], gen)
	return v[:]
}

// push records height()+1 for fork generation gen, returning its forward patch.
func (m *finalityModel) push(gen uint64, del bool) (uint64, types.Hash, *Patch) {
	h := m.height() + 1
	next := maps.Clone(m.states[h-1])
	p := NewPatch()
	if del {
		victim := fmt.Sprintf("k%d", (h+2)%5)
		p.Delete([]byte(victim))
		delete(next, victim)
	}
	val := finalityValue(h, gen)
	slot := fmt.Sprintf("k%d", h%5)
	p.Put([]byte(slot), val)
	next[slot] = val
	p.Put([]byte("tip"), val)
	next["tip"] = val
	hash := testHash(gen<<32 | h)
	m.states = append(m.states, next)
	m.hashes = append(m.hashes, hash)
	return h, hash, p
}

func (m *finalityModel) truncate(target uint64) {
	m.states = m.states[:target+1]
	m.hashes = m.hashes[:target+1]
}

func (m *finalityModel) verify(store *VersionedStore) error {
	h := m.height()
	if f := store.Frontier(); f.Height != h || f.Hash != m.hashes[h] {
		return fmt.Errorf("frontier = (%d, %s), want (%d, %s)", f.Height, f.Hash, h, m.hashes[h])
	}
	v := store.AcquireView()
	if v == nil {
		return ErrClosed
	}
	defer v.Release()
	if v.Height != h {
		return fmt.Errorf("view height = %d, want %d", v.Height, h)
	}
	want := m.states[h]
	for _, k := range finalityModelKeys {
		got, ok, err := v.GetBytes([]byte(k))
		if err != nil {
			return fmt.Errorf("view.GetBytes(%s): %v", k, err)
		}
		wantVal, wantOK := want[k]
		if ok != wantOK || (ok && !bytes.Equal(got, wantVal)) {
			return fmt.Errorf("height %d key %s = (%x, %v), want (%x, %v)", h, k, got, ok, wantVal, wantOK)
		}
	}
	return nil
}

// TestVersionedStoreFinalityAdvanceCannotInterleaveRollbackCommit pins the
// exact LUP-210 interleaving: a rollback passes its watermark check, then a
// concurrent SetFinalizedHeight above the rollback target fires before the
// rollback batch commits. The advance must wait for the rollback to finish
// (so the watermark checked is the watermark in force at commit) and then
// apply, after which further rollback below it is refused.
func TestVersionedStoreFinalityAdvanceCannotInterleaveRollbackCommit(t *testing.T) {
	t.Parallel()

	cases := []struct {
		name       string
		startFin   uint64
		raceFin    uint64
		rollback   func(*VersionedStore) error
		wantHeight uint64
		recheck    func(*VersionedStore) error
	}{
		{
			name:       "PopTo",
			startFin:   3,
			raceFin:    7, // above the PopTo(5) target, like SetFinalizedHeight(98) vs PopTo(95)
			rollback:   func(s *VersionedStore) error { return s.PopTo(5) },
			wantHeight: 5,
			recheck:    func(s *VersionedStore) error { return s.PopTo(4) },
		},
		{
			name:       "Pop",
			startFin:   3,
			raceFin:    10,
			rollback:   func(s *VersionedStore) error { return s.Pop() },
			wantHeight: 9,
			recheck:    func(s *VersionedStore) error { return s.Pop() },
		},
		{
			name:       "ResetAll",
			startFin:   0,
			raceFin:    1,
			rollback:   func(s *VersionedStore) error { return s.ResetAll() },
			wantHeight: 0,
			recheck:    func(s *VersionedStore) error { return s.ResetAll() },
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()

			store, eng := newFinalityHookStore(t)
			m := newFinalityModel()
			for range 10 {
				h, hash, p := m.push(1, false)
				if err := store.Add(h, hash, p); err != nil {
					t.Fatalf("Add(%d): %v", h, err)
				}
			}
			store.SetFinalizedHeight(tc.startFin)

			var (
				armed             atomic.Bool
				fired             atomic.Bool
				setterWonRace     atomic.Bool
				finAtRollbackSync atomic.Uint64
				setterDone        = make(chan struct{})
			)
			armed.Store(true)
			eng.setHook(func() {
				if !armed.CompareAndSwap(true, false) {
					return
				}
				fired.Store(true)
				// commitMu is held here: the rollback has passed its watermark
				// check but its batch is not yet committed.
				go func() {
					store.SetFinalizedHeight(tc.raceFin)
					close(setterDone)
				}()
				select {
				case <-setterDone:
					setterWonRace.Store(true)
				case <-time.After(50 * time.Millisecond):
				}
				finAtRollbackSync.Store(store.FinalizedHeight())
			})

			err := tc.rollback(store)
			eng.setHook(nil)
			select {
			case <-setterDone:
			case <-time.After(10 * time.Second):
				t.Fatalf("SetFinalizedHeight(%d) never returned after the rollback released commitMu", tc.raceFin)
			}

			if !fired.Load() {
				t.Fatalf("commit hook never ran; rollback err = %v", err)
			}
			if err != nil {
				t.Fatalf("rollback with FinalizedHeight=%d: %v", tc.startFin, err)
			}
			if setterWonRace.Load() {
				t.Errorf("SetFinalizedHeight(%d) completed inside the rollback's commitMu critical section", tc.raceFin)
			}
			if got := finAtRollbackSync.Load(); got != tc.startFin {
				t.Errorf("FinalizedHeight at rollback commit = %d, want %d (checked watermark advanced before commit)", got, tc.startFin)
			}
			if got := store.Height(); got != tc.wantHeight {
				t.Fatalf("Height after rollback = %d, want %d", got, tc.wantHeight)
			}
			m.truncate(tc.wantHeight)
			if err := m.verify(store); err != nil {
				t.Fatalf("rolled-back state: %v", err)
			}
			if got := store.FinalizedHeight(); got != tc.raceFin {
				t.Fatalf("FinalizedHeight after rollback = %d, want %d (advance ordered after rollback)", got, tc.raceFin)
			}

			// The advance now gates any further rollback, without mutation.
			if err := tc.recheck(store); !errors.Is(err, ErrBelowFinalizedHeight) {
				t.Fatalf("rollback below FinalizedHeight=%d = %v, want ErrBelowFinalizedHeight", tc.raceFin, err)
			}
			if err := m.verify(store); err != nil {
				t.Fatalf("refused rollback mutated state: %v", err)
			}
		})
	}
}

// TestVersionedStoreFinalityNoOpNeverBlocksOnCommitMu checks the lock-free
// paths: FinalizedHeight and non-advancing SetFinalizedHeight calls (duplicate
// or stale finality notifications) must not wait for an in-flight commit,
// while a real advance must.
func TestVersionedStoreFinalityNoOpNeverBlocksOnCommitMu(t *testing.T) {
	t.Parallel()

	store, _ := newFinalityHookStore(t)
	m := newFinalityModel()
	for range 3 {
		h, hash, p := m.push(1, false)
		if err := store.Add(h, hash, p); err != nil {
			t.Fatalf("Add(%d): %v", h, err)
		}
	}
	store.SetFinalizedHeight(2)

	store.commitMu.Lock() // stand-in for an in-flight Add/Pop/PopTo/Commit
	locked := true
	defer func() {
		if locked {
			store.commitMu.Unlock()
		}
	}()

	noop := make(chan uint64, 1)
	go func() {
		store.SetFinalizedHeight(2) // equal
		store.SetFinalizedHeight(1) // stale
		store.SetFinalizedHeight(0)
		noop <- store.FinalizedHeight()
	}()
	select {
	case got := <-noop:
		if got != 2 {
			t.Fatalf("FinalizedHeight = %d, want 2", got)
		}
	case <-time.After(10 * time.Second):
		t.Fatal("non-advancing SetFinalizedHeight / FinalizedHeight blocked on commitMu")
	}

	advanced := make(chan struct{})
	go func() {
		store.SetFinalizedHeight(3)
		close(advanced)
	}()
	select {
	case <-advanced:
		t.Fatal("advancing SetFinalizedHeight completed while commitMu was held")
	case <-time.After(20 * time.Millisecond):
	}
	if got := store.FinalizedHeight(); got != 2 {
		t.Fatalf("FinalizedHeight = %d while advance waits on commitMu, want 2", got)
	}

	locked = false
	store.commitMu.Unlock()
	select {
	case <-advanced:
	case <-time.After(10 * time.Second):
		t.Fatal("SetFinalizedHeight(3) never returned after commitMu was released")
	}
	if got := store.FinalizedHeight(); got != 3 {
		t.Fatalf("FinalizedHeight = %d, want 3", got)
	}
}

// TestVersionedStoreFinalityRollbackCommitRace hammers one writer (Pop, PopTo,
// Add, BatchCommitter.Commit, as a single chain-insert owner would) against
// concurrent finality advancers and lock-free readers. Run with -race. It
// checks that no rollback batch ever commits below the watermark in force at
// commit time, that refused rollbacks leave the store untouched, that the
// frontier always matches the single-writer model, and that the watermark
// never regresses for any observer.
func TestVersionedStoreFinalityRollbackCommitRace(t *testing.T) {
	t.Parallel()

	const (
		initialHeight = 32
		chainOps      = 600
		probeEvery    = 75
		finalizers    = 3
		readers       = 2
	)

	store, eng := newFinalityHookStore(t)
	m := newFinalityModel()
	for range initialHeight {
		h, hash, p := m.push(1, false)
		if err := store.Add(h, hash, p); err != nil {
			t.Fatalf("Add(%d): %v", h, err)
		}
	}

	// popTarget is target+1 while the writer's Pop/PopTo is in flight, else 0.
	var (
		popTarget      atomic.Uint64
		violations     atomic.Int64
		violationMu    sync.Mutex
		firstViolation string
	)
	eng.setHook(func() {
		tp := popTarget.Load()
		if tp == 0 {
			return
		}
		target := tp - 1
		// Widen the window between popToLocked's watermark check and this
		// commit so an unserialized advance would land here.
		for range 4 {
			runtime.Gosched()
		}
		if fin := store.FinalizedHeight(); fin > target {
			violations.Add(1)
			violationMu.Lock()
			if firstViolation == "" {
				firstViolation = fmt.Sprintf("rollback to %d committed with FinalizedHeight=%d", target, fin)
			}
			violationMu.Unlock()
		}
	})
	defer eng.setHook(nil)

	var (
		stop atomic.Bool
		wg   sync.WaitGroup
	)
	defer func() {
		stop.Store(true)
		wg.Wait()
	}()

	for i := range finalizers {
		wg.Add(1)
		go func(seed int64) {
			defer wg.Done()
			rng := rand.New(rand.NewSource(seed))
			var last uint64
			for !stop.Load() {
				h := store.Height()
				if lag := uint64(2 + rng.Intn(8)); h > lag {
					store.SetFinalizedHeight(h - lag)
				}
				if rng.Intn(4) == 0 {
					store.SetFinalizedHeight(uint64(rng.Intn(4))) // stale: no-op path
				}
				fin := store.FinalizedHeight()
				if fin < last {
					t.Errorf("finalizer observed FinalizedHeight regress %d -> %d", last, fin)
					return
				}
				last = fin
				runtime.Gosched()
			}
		}(int64(8300 + i))
	}

	for range readers {
		wg.Add(1)
		go func() {
			defer wg.Done()
			var last uint64
			for !stop.Load() {
				v := store.AcquireView()
				if v == nil {
					return
				}
				if v.Height > 0 {
					tip, ok, err := v.GetBytes([]byte("tip"))
					if err != nil || !ok || len(tip) != 16 || binary.BigEndian.Uint64(tip[:8]) != v.Height {
						t.Errorf("view at height %d has tip (%x, %v, %v)", v.Height, tip, ok, err)
						v.Release()
						return
					}
				}
				v.Release()
				fin := store.FinalizedHeight()
				if fin < last {
					t.Errorf("reader observed FinalizedHeight regress %d -> %d", last, fin)
					return
				}
				last = fin
				runtime.Gosched()
			}
		}()
	}

	rng := rand.New(rand.NewSource(83210))
	gen := uint64(1)
	var pops, refused, probes int

	popTo := func(op int, target uint64, single bool) {
		before := store.Height()
		popTarget.Store(target + 1)
		var err error
		if single {
			err = store.Pop()
		} else {
			err = store.PopTo(target)
		}
		popTarget.Store(0)
		switch {
		case err == nil:
			pops++
			m.truncate(target)
		case errors.Is(err, ErrBelowFinalizedHeight):
			refused++
			if fin := store.FinalizedHeight(); fin <= target {
				t.Fatalf("op %d: rollback %d -> %d refused but FinalizedHeight=%d", op, before, target, fin)
			}
		default:
			t.Fatalf("op %d: rollback %d -> %d: %v", op, before, target, err)
		}
	}

	for op := range chainOps {
		h := m.height()
		r := rng.Intn(10)
		switch {
		case op > 0 && op%probeEvery == 0 && h >= 2:
			// Deterministic probe from the writer goroutine (as
			// MomentumPool.advanceFinalityLocked does under opMu).
			probes++
			store.SetFinalizedHeight(h - 1)
			popTo(op, h-2, false)
			if err := m.verify(store); err != nil || store.Height() != h {
				t.Fatalf("op %d: probe rollback below FinalizedHeight=%d mutated store (height %d): %v", op, h-1, store.Height(), err)
			}
		case r < 4 && h > 0:
			k := min(uint64(1+rng.Intn(6)), h)
			popTo(op, h-k, k == 1 && rng.Intn(2) == 0)
		case r < 7:
			gen++
			for range 1 + rng.Intn(3) {
				nh, hash, p := m.push(gen, rng.Intn(4) == 0)
				if err := store.Add(nh, hash, p); err != nil {
					t.Fatalf("op %d: Add(%d): %v", op, nh, err)
				}
			}
		default:
			gen++
			bc, err := store.NewBatchCommitter()
			if err != nil {
				t.Fatalf("op %d: NewBatchCommitter: %v", op, err)
			}
			for range 1 + rng.Intn(4) {
				nh, hash, p := m.push(gen, rng.Intn(4) == 0)
				if err := bc.Stage(nh, hash, p); err != nil {
					bc.Abort()
					t.Fatalf("op %d: Stage(%d): %v", op, nh, err)
				}
			}
			if err := bc.Commit(); err != nil {
				t.Fatalf("op %d: BatchCommitter.Commit: %v", op, err)
			}
		}
		if err := m.verify(store); err != nil {
			t.Fatalf("op %d: %v", op, err)
		}
		if n := violations.Load(); n > 0 {
			violationMu.Lock()
			msg := firstViolation
			violationMu.Unlock()
			t.Fatalf("op %d: %d rollback(s) interleaved with finality advancement; first: %s", op, n, msg)
		}
	}

	if pops == 0 || refused == 0 || probes == 0 {
		t.Fatalf("race not exercised: pops=%d refused=%d probes=%d", pops, refused, probes)
	}
	t.Logf("pops=%d refused=%d probes=%d final height=%d finalized=%d", pops, refused, probes, store.Height(), store.FinalizedHeight())
}
