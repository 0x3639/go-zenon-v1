package gorand

import (
	"math"
	mathrand "math/rand"
	"slices"
	"testing"
)

func TestRNGCookedLengthAndSpotChecks(t *testing.T) {
	if len(RNG_COOKED) != 607 {
		t.Fatalf("len(RNG_COOKED) = %d, want 607", len(RNG_COOKED))
	}
	if RNG_COOKED[0] != -4181792142133755926 {
		t.Fatalf("RNG_COOKED[0] = %d, want -4181792142133755926", RNG_COOKED[0])
	}
	if RNG_COOKED[260] != 4654329375432538231 {
		t.Fatalf("RNG_COOKED[260] = %d, want 4654329375432538231", RNG_COOKED[260])
	}
	if RNG_COOKED[303] != -3074039370013608197 {
		t.Fatalf("RNG_COOKED[303] = %d, want -3074039370013608197", RNG_COOKED[303])
	}
	if RNG_COOKED[606] != 4152330101494654406 {
		t.Fatalf("RNG_COOKED[606] = %d, want 4152330101494654406", RNG_COOKED[606])
	}
}

func TestGoRandParityAgainstGo1Oracle(t *testing.T) {
	seeds := []int64{
		0,
		1,
		-1,
		2,
		-2,
		89482311,
		2147483646,
		2147483647,
		-2147483647,
		2147483648,
		1_000_000,
		14_567_887,
		math.MaxInt64,
		math.MinInt64,
	}

	for _, seed := range seeds {
		got := NewGoRand(seed)
		want := mathrand.New(mathrand.NewSource(seed))

		// Verify 10,000 raw Uint64/Int63/Int31 draws (exercising >16 full 607-tap wraps).
		for i := 0; i < 4_000; i++ {
			if g, w := got.Uint64(), want.Uint64(); g != w {
				t.Fatalf("seed=%d Uint64[%d]: got %d, want %d", seed, i, g, w)
			}
		}
		for i := 0; i < 3_000; i++ {
			if g, w := got.Int63(), want.Int63(); g != w {
				t.Fatalf("seed=%d Int63[%d]: got %d, want %d", seed, i, g, w)
			}
		}
		for i := 0; i < 3_000; i++ {
			if g, w := got.Int31(), want.Int31(); g != w {
				t.Fatalf("seed=%d Int31[%d]: got %d, want %d", seed, i, g, w)
			}
		}

		// Verify Int31n across power-of-2 (including 1!) and non-power-of-2 moduli.
		moduli31 := []int32{1, 2, 3, 4, 7, 15, 16, 30, 31, 32, 65, 1000, 1 << 30, Int32Max}
		for _, n := range moduli31 {
			if g, w := got.Int31n(n), want.Int31n(n); g != w {
				t.Fatalf("seed=%d Int31n(%d): got %d, want %d", seed, n, g, w)
			}
		}

		// Verify Int63n across power-of-2 (including 1!) and large 63-bit moduli.
		moduli63 := []int64{1, 2, 3, 15, 30, 1 << 32, (1 << 40) + 12345, RNGMask}
		for _, n := range moduli63 {
			if g, w := got.Int63n(n), want.Int63n(n); g != w {
				t.Fatalf("seed=%d Int63n(%d): got %d, want %d", seed, n, g, w)
			}
		}

		// Verify Perm for key Zenon election sizes (1, 15, 30, 65).
		for _, n := range []int{1, 2, 5, 15, 30, 65, 90} {
			g := got.Perm(n)
			w := want.Perm(n)
			if !slices.Equal(g, w) {
				t.Fatalf("seed=%d Perm(%d): got %v, want %v", seed, n, g, w)
			}
		}
	}
}

func TestInt31nOneAndPermZeroIndexConsumeTap(t *testing.T) {
	// Calling Int31n(1) MUST advance tap/feed once just like Int31(), matching Go 1.
	a := NewGoRand(12345)
	b := NewGoRand(12345)
	if v := a.Int31n(1); v != 0 {
		t.Fatalf("Int31n(1) = %d, want 0", v)
	}
	_ = b.Int31()
	if ga, gb := a.Uint64(), b.Uint64(); ga != gb {
		t.Fatalf("after Int31n(1) vs Int31(): got %d != %d", ga, gb)
	}

	// Calling Perm(1) MUST invoke Intn(1) at i=0, advancing the state by 1 tap.
	c := NewGoRand(999)
	d := NewGoRand(999)
	p := c.Perm(1)
	if !slices.Equal(p, []int{0}) {
		t.Fatalf("Perm(1) = %v, want [0]", p)
	}
	_ = d.Int31()
	if gc, gd := c.Uint64(), d.Uint64(); gc != gd {
		t.Fatalf("Perm(1) did not advance tap once: got %d != %d", gc, gd)
	}

	// Verify seed=0 maps identically to seed=89482311 and seed=Int32Max wraps to 0 -> 89482311.
	r0 := NewGoRand(0)
	rFallback := NewGoRand(seedZeroFallback)
	rWrap := NewGoRand(Int32Max)
	for i := 0; i < 64; i++ {
		v0, vf, vw := r0.Uint64(), rFallback.Uint64(), rWrap.Uint64()
		if v0 != vf || v0 != vw {
			t.Fatalf("seed zero equivalence failed at %d: %d vs %d vs %d", i, v0, vf, vw)
		}
	}

	// Verify non-positive inputs are total (never panic).
	r := NewGoRand(7)
	if r.Int31n(0) != 0 || r.Int31n(-5) != 0 || r.Int63n(0) != 0 || r.Int63n(-1) != 0 || r.Intn(0) != 0 || r.Intn(-3) != 0 {
		t.Fatal("non-positive bound did not return 0")
	}
	if len(r.Perm(0)) != 0 || len(r.Perm(-4)) != 0 {
		t.Fatal("non-positive Perm did not return empty slice")
	}
}
