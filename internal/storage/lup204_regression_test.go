package storage

import (
	"bytes"
	"encoding/binary"
	"sync/atomic"
	"testing"
)

// Regression tests for LUP-204 (#82): the sender-mailbox blockWhichReceives
// key [0x04] || addr[20] || [0x06] || sendHash[32] looks write-once but can be
// overwritten (two receives of one send on mainnet below height 10,109,240).
// Its rollback patch must restore the prior value instead of deleting the key.

// lup204ReceivingBlockKey builds [0x04] || addr[20] || [0x06] || sendHash[32].
func lup204ReceivingBlockKey(addrType, seed byte) []byte {
	k := make([]byte, 54)
	k[0] = 0x04 // PrefixMomentumAccountMailbox
	k[1] = addrType
	for i := 2; i < 21; i++ {
		k[i] = seed
	}
	k[21] = 0x06 // PrefixMailboxReceivingBlock
	for i := 22; i < 54; i++ {
		k[i] = seed ^ byte(i)
	}
	return k
}

// lup204Header returns a distinct, binary-heavy stand-in for a serialized
// AccountHeaderProto (zero bytes, 0xff bytes, varying length).
func lup204Header(tag byte, n int) []byte {
	v := make([]byte, n)
	for i := range v {
		switch i % 3 {
		case 0:
			v[i] = tag
		case 1:
			v[i] = 0x00
		default:
			v[i] = 0xff ^ byte(i)
		}
	}
	return v
}

func lup204ConfHeightKey(seed byte) []byte {
	k := make([]byte, 33)
	k[0] = 0x05 // PrefixMomentumBlockConfHeight
	for i := 1; i < 33; i++ {
		k[i] = seed + byte(i)
	}
	return k
}

func lup204Expect(t *testing.T, store *VersionedStore, stage string, key, want []byte) {
	t.Helper()
	v := store.AcquireView()
	defer v.Release()
	got, ok, err := v.GetBytes(key)
	if err != nil {
		t.Fatalf("%s: GetBytes(%x): %v", stage, key[:2], err)
	}
	if want == nil {
		if ok {
			t.Fatalf("%s: key present with %x, want absent", stage, got)
		}
		return
	}
	if !ok {
		t.Fatalf("%s: key absent, want %x", stage, want)
	}
	if !bytes.Equal(got, want) {
		t.Fatalf("%s: value = %x, want %x", stage, got, want)
	}
}

func lup204NewStore(t *testing.T, eng KVEngine) *VersionedStore {
	t.Helper()
	opts := DefaultVersionedOptions()
	opts.HotCache = NewHotStateCache(256 << 10)
	store, err := NewVersionedStore(eng, opts)
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	return store
}

func lup204Put(key, val []byte) *Patch {
	p := NewPatch()
	p.Put(key, val)
	return p
}

func TestLUP204_KnownNewKeyExcludesOverwritableReceivingBlock(t *testing.T) {
	t.Parallel()

	for _, addrType := range []byte{0x00, 0x01} {
		k := lup204ReceivingBlockKey(addrType, 0x5a)
		if !IsNomWriteOnceKey(k) || IsNomHotKey(k) {
			t.Fatalf("addrType %#x: receiving-block key must stay out of HotStateCache (write-once-shaped)", addrType)
		}
		if IsNomKnownNewKey(k) {
			t.Fatalf("addrType %#x: receiving-block key must not take the KnownNewKey rollback fast path", addrType)
		}
	}

	// Every other write-once class keeps the fast path.
	fastPath := [][]byte{
		append([]byte{0x01}, bytes.Repeat([]byte{0xaa}, 32)...),                                               // momentum heightByHash
		append([]byte{0x02}, make([]byte, 8)...),                                                              // momentum entryByHeight
		append(append([]byte{0x03, 0x00}, make([]byte, 19)...), append([]byte{0x01}, make([]byte, 32)...)...), // acct heightByHash
		append(append([]byte{0x03, 0x01}, make([]byte, 19)...), append([]byte{0x02}, make([]byte, 8)...)...),  // acct entryByHeight
		append(append([]byte{0x03, 0x00}, make([]byte, 19)...), append([]byte{0x06}, make([]byte, 32)...)...), // receivedBlock
		append(append([]byte{0x04, 0x00}, make([]byte, 19)...), append([]byte{0x04}, make([]byte, 32)...)...), // mailbox unreceived
		append([]byte{0x05}, make([]byte, 32)...),                                                             // blockConfirmationHeight
		append([]byte{0x09}, make([]byte, 32)...),                                                             // accountHeaderByHash
	}
	for i, k := range fastPath {
		if !IsNomKnownNewKey(k) {
			t.Fatalf("fast-path case %d (len=%d prefix=%x): IsNomKnownNewKey=false, want true", i, len(k), k[0])
		}
	}

	notNew := [][]byte{
		{0x00}, // momentum frontier
		append(append([]byte{0x03, 0x00}, make([]byte, 19)...), 0x00),                                         // account frontier
		append(append([]byte{0x04, 0x00}, make([]byte, 19)...), append([]byte{0x05}, make([]byte, 32)...)...), // pending mailbox
		append([]byte{0x08}, make([]byte, 20)...),                                                             // ZNN balance
		append(append([]byte{0x04, 0x02}, make([]byte, 19)...), append([]byte{0x04}, make([]byte, 32)...)...), // bad addr type
	}
	for i, k := range notNew {
		if IsNomKnownNewKey(k) {
			t.Fatalf("mutable case %d (len=%d): IsNomKnownNewKey=true, want false", i, len(k))
		}
	}

	opts := DefaultVersionedOptions()
	if opts.KnownNewKey == nil {
		t.Fatalf("DefaultVersionedOptions dropped the KnownNewKey fast path")
	}
	if opts.KnownNewKey(lup204ReceivingBlockKey(0x00, 1)) {
		t.Fatalf("DefaultVersionedOptions.KnownNewKey matches the overwritable receiving-block key")
	}
	if !opts.KnownNewKey(lup204ConfHeightKey(1)) {
		t.Fatalf("DefaultVersionedOptions.KnownNewKey no longer matches write-once keys")
	}
}

func TestLUP204_AddOverwriteThenPopRestoresPriorValue(t *testing.T) {
	t.Parallel()

	rawEng := NewMemEngine()
	defer rawEng.Close()
	var probes atomic.Int64
	store := lup204NewStore(t, &probeCountingEngine{KVEngine: rawEng, gets: &probes})
	defer store.Close()

	k := lup204ReceivingBlockKey(0x00, 0x11)
	first := lup204Header(0xa1, 91)  // receive by mismatched account Y
	second := lup204Header(0xb2, 64) // receive by the real recipient X
	conf := lup204ConfHeightKey(0x40)

	p1 := lup204Put(k, first)
	p1.Put(conf, []byte{0, 0, 0, 0, 0, 0, 0, 1})
	if err := store.Add(1, testHash(1), p1); err != nil {
		t.Fatalf("Add(1): %v", err)
	}

	probes.Store(0)
	if err := store.Add(2, testHash(2), lup204Put(k, second)); err != nil {
		t.Fatalf("Add(2): %v", err)
	}
	// The overwrite must read the committed value to build its rollback.
	if got := probes.Load(); got != 1 {
		t.Fatalf("Add(2) performed %d snapshot probes, want 1 (prior value read)", got)
	}
	lup204Expect(t, store, "after overwrite", k, second)

	if err := store.Pop(); err != nil {
		t.Fatalf("Pop(2->1): %v", err)
	}
	lup204Expect(t, store, "after Pop(2->1)", k, first)
	lup204Expect(t, store, "conf after Pop(2->1)", conf, []byte{0, 0, 0, 0, 0, 0, 0, 1})

	if err := store.Pop(); err != nil {
		t.Fatalf("Pop(1->0): %v", err)
	}
	lup204Expect(t, store, "after Pop(1->0)", k, nil)
	lup204Expect(t, store, "conf after Pop(1->0)", conf, nil)
}

func TestLUP204_RollbackSurvivesReopen(t *testing.T) {
	t.Parallel()

	eng := NewMemEngine()
	defer eng.Close()

	k := lup204ReceivingBlockKey(0x01, 0x22)
	first := lup204Header(0xc3, 77)
	second := lup204Header(0xd4, 77)

	store := lup204NewStore(t, eng)
	if err := store.Add(1, testHash(1), lup204Put(k, first)); err != nil {
		t.Fatalf("Add(1): %v", err)
	}
	if err := store.Add(2, testHash(2), lup204Put(k, second)); err != nil {
		t.Fatalf("Add(2): %v", err)
	}
	if err := store.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}

	// The persisted [0x77] rollback patch, not in-memory state, drives the Pop.
	reopened := lup204NewStore(t, eng)
	defer reopened.Close()
	lup204Expect(t, reopened, "reopened", k, second)
	if err := reopened.Pop(); err != nil {
		t.Fatalf("Pop(2->1): %v", err)
	}
	lup204Expect(t, reopened, "reopened after Pop(2->1)", k, first)
}

func TestLUP204_BatchCommitterOverwriteAcrossCommitsRestoresPriorValue(t *testing.T) {
	t.Parallel()

	for _, owned := range []bool{false, true} {
		name := "Stage"
		if owned {
			name = "StageOwned"
		}
		t.Run(name, func(t *testing.T) {
			t.Parallel()

			eng := NewMemEngine()
			defer eng.Close()
			store := lup204NewStore(t, eng)
			defer store.Close()

			k := lup204ReceivingBlockKey(0x00, 0x33)
			first := lup204Header(0xe5, 50)
			second := lup204Header(0xf6, 120)

			commit := func(height uint64, val []byte) {
				t.Helper()
				bc, err := store.NewBatchCommitter()
				if err != nil {
					t.Fatalf("NewBatchCommitter(%d): %v", height, err)
				}
				stage := bc.Stage
				if owned {
					stage = bc.StageOwned
				}
				if err := stage(height, testHash(height), lup204Put(k, val)); err != nil {
					bc.Abort()
					t.Fatalf("stage(%d): %v", height, err)
				}
				if err := bc.Commit(); err != nil {
					t.Fatalf("Commit(%d): %v", height, err)
				}
			}
			commit(1, first)
			commit(2, second)
			lup204Expect(t, store, "after overwrite", k, second)

			if err := store.Pop(); err != nil {
				t.Fatalf("Pop(2->1): %v", err)
			}
			lup204Expect(t, store, "after Pop(2->1)", k, first)
			if err := store.Pop(); err != nil {
				t.Fatalf("Pop(1->0): %v", err)
			}
			lup204Expect(t, store, "after Pop(1->0)", k, nil)
		})
	}
}

func TestLUP204_BatchCommitterOverwriteOfCommittedAndStagedValues(t *testing.T) {
	t.Parallel()

	eng := NewMemEngine()
	defer eng.Close()
	store := lup204NewStore(t, eng)
	defer store.Close()

	k := lup204ReceivingBlockKey(0x01, 0x44)
	first := lup204Header(0x17, 40)
	second := lup204Header(0x28, 41)
	third := lup204Header(0x39, 42)

	if err := store.Add(1, testHash(1), lup204Put(k, first)); err != nil {
		t.Fatalf("Add(1): %v", err)
	}
	bc, err := store.NewBatchCommitter()
	if err != nil {
		t.Fatalf("NewBatchCommitter: %v", err)
	}
	// Height 2 overwrites the committed value; height 3 overwrites the staged one.
	if err := bc.Stage(2, testHash(2), lup204Put(k, second)); err != nil {
		bc.Abort()
		t.Fatalf("Stage(2): %v", err)
	}
	if err := bc.Stage(3, testHash(3), lup204Put(k, third)); err != nil {
		bc.Abort()
		t.Fatalf("Stage(3): %v", err)
	}
	if err := bc.Commit(); err != nil {
		t.Fatalf("Commit: %v", err)
	}
	lup204Expect(t, store, "after commit", k, third)

	for _, step := range []struct {
		stage string
		want  []byte
	}{
		{"after Pop(3->2)", second},
		{"after Pop(2->1)", first},
		{"after Pop(1->0)", nil},
	} {
		if err := store.Pop(); err != nil {
			t.Fatalf("%s: %v", step.stage, err)
		}
		lup204Expect(t, store, step.stage, k, step.want)
	}
}

func TestLUP204_PopToOverwriteRestoresPriorValue(t *testing.T) {
	t.Parallel()

	eng := NewMemEngine()
	defer eng.Close()
	store := lup204NewStore(t, eng)
	defer store.Close()

	k := lup204ReceivingBlockKey(0x00, 0x55)
	first := lup204Header(0x4a, 66)
	second := lup204Header(0x5b, 66)
	third := lup204Header(0x6c, 33)
	hot := append([]byte{0x08}, bytes.Repeat([]byte{0x77}, 20)...)

	var bal [32]byte
	for h, val := range [][]byte{first, second, third} {
		height := uint64(h + 1)
		p := lup204Put(k, val)
		binary.BigEndian.PutUint64(bal[24:], height)
		p.Put(hot, bal[:])
		if err := store.Add(height, testHash(height), p); err != nil {
			t.Fatalf("Add(%d): %v", height, err)
		}
	}
	if err := store.Add(4, testHash(4), lup204Put(lup204ConfHeightKey(0x01), []byte{4})); err != nil {
		t.Fatalf("Add(4): %v", err)
	}

	// One coalesced PopTo across two overwrites must land on the first value.
	if err := store.PopTo(1); err != nil {
		t.Fatalf("PopTo(1): %v", err)
	}
	lup204Expect(t, store, "after PopTo(1)", k, first)
	binary.BigEndian.PutUint64(bal[24:], 1)
	lup204Expect(t, store, "hot after PopTo(1)", hot, bal[:])

	if err := store.PopTo(0); err != nil {
		t.Fatalf("PopTo(0): %v", err)
	}
	lup204Expect(t, store, "after PopTo(0)", k, nil)
	lup204Expect(t, store, "hot after PopTo(0)", hot, nil)
}

func TestLUP204_SetFilterEvictsEntriesTheNewFilterRejects(t *testing.T) {
	t.Parallel()

	hc := NewHotStateCacheWithFilter(256<<10, nil)
	hot := append([]byte{0x08}, bytes.Repeat([]byte{0x66}, 20)...)
	k := lup204ReceivingBlockKey(0x00, 0x66)
	hc.Put(hot, []byte("hot"))
	hc.Put(k, []byte("stale")) // last Put also owns its shard's fast slot

	hc.SetFilter(IsNomHotKey)
	if st := hc.Stats(); st.Entries != 1 || st.Bytes != hotCacheEntrySize(len(hot), len("hot")) {
		t.Fatalf("after SetFilter(IsNomHotKey): entries=%d bytes=%d, want 1 entry for the hot key", st.Entries, st.Bytes)
	}
	hc.Put(k, []byte("fresh")) // ignored while the filter rejects k

	hc.SetFilter(nil)
	if v, ok := hc.Get(k); ok {
		t.Fatalf("stale value %q served after the filter admitted the key again", v)
	}
	if v, ok := hc.Get(hot); !ok || string(v) != "hot" {
		t.Fatalf("hot key = (%q, %v), want (\"hot\", true)", v, ok)
	}
}
