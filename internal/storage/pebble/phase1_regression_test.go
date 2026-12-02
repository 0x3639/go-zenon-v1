package pebble

import (
	"bytes"
	"encoding/binary"
	"errors"
	"io"
	"path/filepath"
	"testing"

	"github.com/0x3639/go-zenon-v1/internal/storage"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

func TestSnapshotPointPoolEdgeCasesOverflowAndZeroLeaks(t *testing.T) {
	shared := NewSharedCache(8 << 20)
	defer shared.Unref()

	cfg := DefaultConfig(shared)
	cfg.MemTableSize = 4 << 20
	db, err := Open(filepath.Join(t.TempDir(), "pool-edge"), cfg)
	if err != nil {
		t.Fatalf("Open: %v", err)
	}

	b := db.NewBatch()
	_ = b.Set([]byte{}, []byte("empty-key-val"))
	_ = b.Set([]byte("a"), []byte("va"))
	_ = b.Set([]byte("ab"), []byte("vab"))
	_ = b.Set([]byte("empty-val"), []byte{})
	_ = b.Set([]byte("del-point"), []byte("gone"))
	_ = b.Set([]byte("r1"), []byte("vr1"))
	_ = b.Set([]byte("r2"), []byte("vr2"))
	_ = b.Set([]byte("r3"), []byte("vr3"))
	if err := b.Commit(false); err != nil {
		t.Fatalf("Commit 1: %v", err)
	}
	if err := db.Flush(); err != nil {
		t.Fatalf("Flush: %v", err)
	}
	b.Reset()
	_ = b.Delete([]byte("del-point"))
	_ = b.DeleteRange([]byte("r1"), []byte("r3"))
	_ = b.Set([]byte("mem-only"), []byte("in-memtable"))
	if err := b.Commit(false); err != nil {
		t.Fatalf("Commit 2: %v", err)
	}
	_ = b.Close()

	snap := db.NewSnapshot()

	// Empty key, prefix-colliding keys ("a" vs "ab" vs "aa"), empty value,
	// point delete, range delete, and memtable-only key must all behave exactly.
	if val, closer, err := snap.Get([]byte{}); err != nil || string(val) != "empty-key-val" {
		t.Fatalf("Get(empty key) = (%q, %v)", val, err)
	} else {
		_ = closer.Close()
	}
	if val, closer, err := snap.Get([]byte("a")); err != nil || string(val) != "va" {
		t.Fatalf("Get(a) = (%q, %v)", val, err)
	} else {
		_ = closer.Close()
	}
	if _, _, err := snap.Get([]byte("aa")); !errors.Is(err, ErrNotFound) {
		t.Fatalf("Get(aa) = %v, want ErrNotFound", err)
	}
	if val, closer, err := snap.Get([]byte("empty-val")); err != nil || len(val) != 0 {
		t.Fatalf("Get(empty-val) = (%q, %v)", val, err)
	} else {
		_ = closer.Close()
	}
	if _, _, err := snap.Get([]byte("del-point")); !errors.Is(err, ErrNotFound) {
		t.Fatalf("Get(del-point) = %v, want ErrNotFound", err)
	}
	if _, _, err := snap.Get([]byte("r1")); !errors.Is(err, ErrNotFound) {
		t.Fatalf("Get(r1 range-deleted) = %v, want ErrNotFound", err)
	}
	if _, _, err := snap.Get([]byte("r2")); !errors.Is(err, ErrNotFound) {
		t.Fatalf("Get(r2 range-deleted) = %v, want ErrNotFound", err)
	}
	if val, closer, err := snap.Get([]byte("r3")); err != nil || string(val) != "vr3" {
		t.Fatalf("Get(r3) = (%q, %v)", val, err)
	} else {
		_ = closer.Close()
	}
	if val, closer, err := snap.Get([]byte("mem-only")); err != nil || string(val) != "in-memtable" {
		t.Fatalf("Get(mem-only) = (%q, %v)", val, err)
	} else {
		_ = closer.Close()
	}

	// Open > pointIterPoolSize (40 > 32) simultaneous closers to exercise overflow fallback!
	closers := make([]io.Closer, 0, 40)
	for i := 0; i < 40; i++ {
		val, c, err := snap.Get([]byte("ab"))
		if err != nil || string(val) != "vab" {
			t.Fatalf("concurrent closer %d: (%q, %v)", i, val, err)
		}
		closers = append(closers, c)
	}
	for _, c := range closers {
		if err := c.Close(); err != nil {
			t.Fatalf("closer.Close: %v", err)
		}
	}

	if err := snap.Close(); err != nil {
		t.Fatalf("snap.Close: %v", err)
	}
	if snaps := db.Metrics().Snapshots.Count; snaps != 0 {
		t.Fatalf("leaked snapshots after snap.Close: %d", snaps)
	}
	if err := db.Close(); err != nil {
		t.Fatalf("db.Close: %v", err)
	}
}

func TestPebbleFrontierViewAndOverlayZeroAllocReads(t *testing.T) {
	shared := NewSharedCache(8 << 20)
	defer shared.Unref()
	cfg := DefaultConfig(shared)
	cfg.MemTableSize = 4 << 20
	db, err := Open(filepath.Join(t.TempDir(), "zero-alloc"), cfg)
	if err != nil {
		t.Fatalf("Open: %v", err)
	}
	defer db.Close()

	hot := storage.NewHotStateCache(256 << 10)
	opts := storage.DefaultVersionedOptions()
	opts.HotCache = hot
	store, err := storage.NewVersionedStore(db.AsKVEngine(), opts)
	if err != nil {
		t.Fatalf("NewVersionedStore: %v", err)
	}
	defer store.Close()

	key := append([]byte{0x08}, bytes.Repeat([]byte{0x33}, 20)...)
	val := bytes.Repeat([]byte{0x77}, 32)
	p := storage.NewPatch()
	p.Put(key, val)
	if err := store.Add(1, makeIntegrationHash('Z', 1), p); err != nil {
		t.Fatalf("Add: %v", err)
	}
	if err := db.Flush(); err != nil {
		t.Fatalf("Flush: %v", err)
	}

	view := store.AcquireView()
	defer view.Release()
	ov := storage.AcquireOverlay(view, nil, nil) // nil hot to test direct Pebble fallback!
	defer storage.ReleaseOverlay(ov)

	dst := make([]byte, 0, 64)
	// Warm snapshot point-iter slots & block cache (32+ calls also warms every
	// slot when -race randomly drops sync.Pool entries).
	for i := 0; i < 64; i++ {
		if raw, closer, err := view.Get(key); err != nil || len(raw) != 32 {
			t.Fatalf("warm view.Get: %d %v", len(raw), err)
		} else {
			_ = closer.Close()
		}
	}
	_, _, _ = ov.GetInto(key, dst)

	if allocs := testing.AllocsPerRun(200, func() {
		raw, closer, err := view.Get(key)
		if err != nil || len(raw) != 32 {
			t.Fatalf("view.Get: %d %v", len(raw), err)
		}
		_ = closer.Close()
	}); !raceDetectorEnabled && allocs != 0 {
		t.Fatalf("Pebble FrontierView.Get allocated %.2f allocs/run, want 0", allocs)
	}

	if allocs := testing.AllocsPerRun(200, func() {
		out, ok, err := view.GetInto(key, dst)
		if err != nil || !ok || len(out) != 32 {
			t.Fatalf("view.GetInto failed")
		}
	}); !raceDetectorEnabled && allocs != 0 {
		t.Fatalf("Pebble FrontierView.GetInto allocated %.2f allocs/run, want 0", allocs)
	}

	if allocs := testing.AllocsPerRun(200, func() {
		var first byte
		ok, err := ov.ViewValue(key, func(b []byte) error {
			first = b[0]
			return nil
		})
		if err != nil || !ok || first != 0x77 {
			t.Fatalf("ov.ViewValue failed")
		}
	}); !raceDetectorEnabled && allocs != 0 {
		t.Fatalf("Pebble FlatOverlay.ViewValue allocated %.2f allocs/run, want 0", allocs)
	}
}

// BenchmarkHotCacheVsUncachedNomWorkload verifies P1-04: under a realistic
// Zenon nom workload (~95% write-once keys + ~5% hot re-read account/balance
// keys), HotStateCache + KnownNewKey beats uncached VersionedStore on commits.
func BenchmarkHotCacheVsUncachedNomWorkload(b *testing.B) {
	run := func(b *testing.B, withHotAndKnownNew bool) {
		shared := NewSharedCache(32 << 20)
		defer shared.Unref()
		cfg := DefaultConfig(shared)
		cfg.MemTableSize = 8 << 20
		cfg.DisableWAL = true
		db, err := Open(filepath.Join(b.TempDir(), "nom"), cfg)
		if err != nil {
			b.Fatal(err)
		}
		defer db.Close()

		opts := storage.VersionedOptions{
			FullDelete:          true,
			StoreForwardPatches: true,
		}
		if withHotAndKnownNew {
			opts.HotCache = storage.NewHotStateCache(8 << 20)
			opts.KnownNewKey = storage.IsNomWriteOnceKey
		}
		store, err := storage.NewVersionedStore(db.AsKVEngine(), opts)
		if err != nil {
			b.Fatal(err)
		}
		defer store.Close()

		// Pre-build 64 hot mutable keys (ZNN balances [0x08]||addr) and seed DB.
		hotKeys := make([][]byte, 64)
		for i := range hotKeys {
			k := make([]byte, 21)
			k[0] = 0x08
			k[1] = 0x00
			binary.BigEndian.PutUint64(k[13:21], uint64(i))
			hotKeys[i] = k
		}
		seed := storage.NewPatch()
		val32 := bytes.Repeat([]byte{0x11}, 32)
		for _, k := range hotKeys {
			seed.Put(k, val32)
		}
		if err := store.Add(1, makeIntegrationHash('S', 1), seed); err != nil {
			b.Fatal(err)
		}
		if err := db.Flush(); err != nil {
			b.Fatal(err)
		}

		// Each momentum writes 20 write-once keys (95%) + updates 2 hot keys (5%).
		var h uint64 = 1
		var momVal [128]byte
		var blkHashKey [33]byte
		blkHashKey[0] = 0x05
		var momHeightKey [9]byte
		momHeightKey[0] = 0x02

		b.ReportAllocs()
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			h++
			p := storage.NewPatchWithCap(24)
			binary.BigEndian.PutUint64(momHeightKey[1:9], h)
			p.Put(momHeightKey[:], momVal[:])
			for j := 0; j < 19; j++ {
				binary.BigEndian.PutUint64(blkHashKey[1:9], h)
				binary.BigEndian.PutUint64(blkHashKey[9:17], uint64(j))
				p.Put(blkHashKey[:], momHeightKey[1:9])
			}
			p.Put(hotKeys[int(h)&63], val32)
			p.Put(hotKeys[(int(h)+1)&63], val32)
			var hash types.Hash
			binary.BigEndian.PutUint64(hash[:8], h)
			if err := store.Add(h, hash, p); err != nil {
				b.Fatal(err)
			}
		}
		b.StopTimer()
	}

	b.Run("Uncached", func(b *testing.B) { run(b, false) })
	b.Run("HotCacheAndKnownNew", func(b *testing.B) { run(b, true) })
}
