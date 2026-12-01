package common

import (
	"errors"
	"sync"
	"testing"
	"time"
)

var (
	_ Clock  = RealClock{}
	_ Clock  = (*MockClock)(nil)
	_ Ticker = (*FixedTicker)(nil)
)

func TestRealAndMockClock(t *testing.T) {
	t.Parallel()

	rc := NewRealClock()
	now := rc.Now()
	if now.Location() != time.UTC {
		t.Fatalf("RealClock.Now() not UTC: %v", now.Location())
	}

	loc := time.FixedZone("UTC+2", 2*3600)
	t0 := time.Date(2026, 1, 2, 12, 0, 0, 0, loc)
	mc := NewMockClock(t0)
	if !mc.Now().Equal(t0) || mc.Now().Location() != time.UTC {
		t.Fatalf("MockClock initial = %v", mc.Now())
	}

	t1 := mc.Advance(300 * time.Second)
	if !t1.Equal(t0.Add(300*time.Second)) || !mc.Now().Equal(t1) {
		t.Fatalf("MockClock Advance = %v", t1)
	}

	t2 := mc.SetUnix(1_700_000_000)
	if t2.Unix() != 1_700_000_000 || mc.Now().Unix() != 1_700_000_000 || mc.Now().Location() != time.UTC {
		t.Fatalf("MockClock SetUnix = %v", mc.Now())
	}

	mc.Set(t0)
	if !mc.Now().Equal(t0) || mc.Now().Location() != time.UTC {
		t.Fatalf("MockClock Set = %v", mc.Now())
	}
}

func TestMockClockConcurrentRaceFree(t *testing.T) {
	t.Parallel()

	mc := NewMockClock(time.Unix(1_600_000_000, 0).UTC())
	var wg sync.WaitGroup
	for i := 0; i < 16; i++ {
		wg.Add(1)
		go func(id int) {
			defer wg.Done()
			for j := 0; j < 200; j++ {
				if id%2 == 0 {
					mc.Advance(time.Second)
				} else {
					_ = mc.Now()
				}
			}
		}(i)
	}
	wg.Wait()

	want := int64(1_600_000_000 + 8*200)
	if got := mc.Now().Unix(); got != want {
		t.Fatalf("MockClock final unix = %d, want %d", got, want)
	}
}

func TestFixedTicker(t *testing.T) {
	t.Parallel()

	if _, err := NewFixedTicker(time.Unix(1000, 0), 0); !errors.Is(err, ErrInvalidTickDuration) {
		t.Fatalf("zero duration err = %v, want ErrInvalidTickDuration", err)
	}
	if _, err := NewFixedTicker(time.Unix(1000, 0), -time.Second); !errors.Is(err, ErrInvalidTickDuration) {
		t.Fatalf("negative duration err = %v, want ErrInvalidTickDuration", err)
	}

	genesis := time.Unix(1_637_755_200, 0).UTC()
	ft, err := NewFixedTicker(genesis, 86_400*time.Second)
	if err != nil {
		t.Fatalf("NewFixedTicker: %v", err)
	}
	if !ft.GenesisTime().Equal(genesis) || ft.TickDuration() != 86_400*time.Second {
		t.Fatalf("FixedTicker accessors mismatch")
	}

	// Before and at genesis map to tick 0.
	if got := ft.ToTick(genesis.Add(-time.Hour)); got != 0 {
		t.Fatalf("before genesis tick = %d, want 0", got)
	}
	if got := ft.ToTick(genesis); got != 0 {
		t.Fatalf("at genesis tick = %d, want 0", got)
	}

	for _, tick := range []uint64{0, 1, 30, 288, 1000, 500_000} {
		start, end := ft.ToTime(tick)
		if ft.ToTick(start) != tick {
			t.Fatalf("ToTick(start(%d)) = %d, want %d", tick, ft.ToTick(start), tick)
		}
		if ft.ToTick(end.Add(-time.Nanosecond)) != tick {
			t.Fatalf("ToTick(end(%d)-1ns) = %d, want %d", tick, ft.ToTick(end.Add(-time.Nanosecond)), tick)
		}
		if ft.ToTick(end) != tick+1 {
			t.Fatalf("ToTick(end(%d)) = %d, want %d", tick, ft.ToTick(end), tick+1)
		}
	}

	// Sub-second genesis anchor precision test.
	subGenesis := time.Unix(1000, 500_000_000).UTC()
	ftSub, err := NewFixedTicker(subGenesis, 300*time.Second)
	if err != nil {
		t.Fatalf("NewFixedTicker sub: %v", err)
	}
	_, end1 := ftSub.ToTime(1)
	if got := ftSub.ToTick(end1.Add(-time.Nanosecond)); got != 1 {
		t.Fatalf("sub-second boundary -1ns = %d, want 1", got)
	}
	if got := ftSub.ToTick(end1); got != 2 {
		t.Fatalf("sub-second boundary exact = %d, want 2", got)
	}

	// Sub-second tick duration path.
	ftFast, err := NewFixedTicker(genesis, 250*time.Millisecond)
	if err != nil {
		t.Fatalf("NewFixedTicker fast: %v", err)
	}
	s3, e3 := ftFast.ToTime(3)
	if ftFast.ToTick(s3) != 3 || ftFast.ToTick(e3.Add(-time.Nanosecond)) != 3 || ftFast.ToTick(e3) != 4 {
		t.Fatalf("sub-second duration ticker mismatch")
	}
}
