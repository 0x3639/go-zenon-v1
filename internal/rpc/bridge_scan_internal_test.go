package rpc

import (
	"cmp"
	"math"
	"math/rand/v2"
	"slices"
	"testing"
)

// TestLUP194PageWindowMatchesPaginateSlice checks that selecting the list
// positions pageWindow contains picks exactly the elements paginateSlice
// returns, for every page index/size combination around the list edges.
func TestLUP194PageWindowMatchesPaginateSlice(t *testing.T) {
	sizes := []uint32{0, 1, 2, 3, 5, 7, 8, 9, 16, 1024, math.MaxUint32}
	indexes := []uint32{0, 1, 2, 3, 4, 7, 8, 9, 100, math.MaxUint32}
	for n := 0; n <= 17; n++ {
		all := make([]int, n)
		for i := range all {
			all[i] = i
		}
		for _, s := range sizes {
			for _, idx := range indexes {
				want, _ := paginateSlice(all, idx, s)
				w := newPageWindow(idx, s)
				got := []int{}
				for pos, v := range all {
					if w.contains(pos) {
						got = append(got, v)
					}
				}
				if !slices.Equal(got, want) {
					t.Fatalf("n=%d idx=%d size=%d: window picked %v, paginateSlice %v", n, idx, s, got, want)
				}
				if w.empty() != (s == 0) {
					t.Fatalf("idx=%d size=%d: empty()=%v", idx, s, w.empty())
				}
			}
		}
	}
}

type lup194Item struct {
	key int // duplicates allowed: seq breaks ties, as in the bridge comparators
	seq int
}

func compareLUP194Items(a, b lup194Item) int {
	if c := cmp.Compare(a.key, b.key); c != 0 {
		return c
	}
	return cmp.Compare(a.seq, b.seq)
}

// TestLUP194PageSelectorMatchesSortThenPaginate drives pageSelector with
// random streams (heavy key duplication, random stream order) and checks the
// result equals sorting the whole stream and applying paginateSlice, that
// count is the stream length, and that it never retains more than
// pageIndex*pageSize+pageSize items.
func TestLUP194PageSelectorMatchesSortThenPaginate(t *testing.T) {
	rng := rand.New(rand.NewPCG(194, 57))
	sizes := []uint32{0, 1, 2, 3, 4, 5, 8, 13, 64, 1024}
	for iter := 0; iter < 400; iter++ {
		n := rng.IntN(90)
		keySpace := 1 + rng.IntN(12)
		stream := make([]lup194Item, n)
		for i := range stream {
			stream[i] = lup194Item{key: rng.IntN(keySpace), seq: i}
		}
		sorted := slices.Clone(stream)
		slices.SortFunc(sorted, compareLUP194Items)
		for _, s := range sizes {
			for _, idx := range []uint32{0, 1, 2, 3, 5, 11, uint32(rng.IntN(40)), math.MaxUint32} {
				want, _ := paginateSlice(sorted, idx, s)
				sel := newPageSelector(newPageWindow(idx, s), compareLUP194Items)
				maxHeld := 0
				for _, it := range stream {
					sel.offer(it)
					maxHeld = max(maxHeld, len(sel.heap))
				}
				if sel.count != n {
					t.Fatalf("iter=%d idx=%d size=%d: count=%d, want %d", iter, idx, s, sel.count, n)
				}
				bound := uint64(idx)*uint64(s) + uint64(s)
				if s == 0 {
					bound = 0
				}
				if uint64(maxHeld) > bound {
					t.Fatalf("iter=%d idx=%d size=%d: retained %d items, bound %d", iter, idx, s, maxHeld, bound)
				}
				got := sel.page()
				if got == nil || !slices.Equal(got, want) {
					t.Fatalf("iter=%d n=%d idx=%d size=%d:\n got %v\nwant %v", iter, n, idx, s, got, want)
				}
			}
		}
	}
}
