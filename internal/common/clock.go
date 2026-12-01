package common

import (
	"errors"
	"sync"
	"time"
)

// ErrInvalidTickDuration is returned when constructing a FixedTicker with a
// non-positive tick duration.
var ErrInvalidTickDuration = errors.New("tick duration must be positive")

// Clock abstracts wall-clock time so consensus, verifier, and tests remain
// deterministic without mutating global state.
type Clock interface {
	Now() time.Time
}

// RealClock implements Clock using the operating system wall clock in UTC.
type RealClock struct{}

// NewRealClock returns a RealClock instance.
func NewRealClock() RealClock {
	return RealClock{}
}

// Now returns the current UTC time.
func (RealClock) Now() time.Time {
	return time.Now().UTC()
}

// MockClock is a thread-safe, deterministic Clock for tests and simulations.
type MockClock struct {
	mu  sync.RWMutex
	now time.Time
}

// NewMockClock creates a MockClock initialized to initial (normalized to UTC).
func NewMockClock(initial time.Time) *MockClock {
	return &MockClock{now: initial.UTC()}
}

// Now returns the current mock time.
func (c *MockClock) Now() time.Time {
	c.mu.RLock()
	t := c.now
	c.mu.RUnlock()
	return t
}

// Set updates the mock clock to t (normalized to UTC).
func (c *MockClock) Set(t time.Time) {
	c.mu.Lock()
	c.now = t.UTC()
	c.mu.Unlock()
}

// SetUnix updates the mock clock to Unix timestamp sec in UTC and returns it.
func (c *MockClock) SetUnix(sec int64) time.Time {
	t := time.Unix(sec, 0).UTC()
	c.mu.Lock()
	c.now = t
	c.mu.Unlock()
	return t
}

// Advance moves the mock clock forward (or backward) by d and returns the new time.
func (c *MockClock) Advance(d time.Duration) time.Time {
	c.mu.Lock()
	c.now = c.now.Add(d)
	t := c.now
	c.mu.Unlock()
	return t
}

// Ticker maps UTC timestamps to fixed-duration consensus or epoch ticks anchored
// at a genesis timestamp.
type Ticker interface {
	ToTick(t time.Time) uint64
	ToTime(tick uint64) (start, end time.Time)
	GenesisTime() time.Time
	TickDuration() time.Duration
}

// FixedTicker implements Ticker for a constant positive tick duration.
type FixedTicker struct {
	genesis  time.Time
	duration time.Duration
}

// NewFixedTicker creates a FixedTicker anchored at genesis (normalized to UTC).
func NewFixedTicker(genesis time.Time, duration time.Duration) (*FixedTicker, error) {
	if duration <= 0 {
		return nil, ErrInvalidTickDuration
	}
	return &FixedTicker{
		genesis:  genesis.UTC(),
		duration: duration,
	}, nil
}

// GenesisTime returns the genesis anchor timestamp in UTC.
func (ft *FixedTicker) GenesisTime() time.Time {
	return ft.genesis
}

// TickDuration returns the fixed duration of each tick.
func (ft *FixedTicker) TickDuration() time.Duration {
	return ft.duration
}

// ToTick returns the tick index containing t. For t <= genesis, it returns 0.
func (ft *FixedTicker) ToTick(t time.Time) uint64 {
	tu := t.UTC()
	if !tu.After(ft.genesis) {
		return 0
	}
	if ft.duration%time.Second == 0 {
		durSec := int64(ft.duration / time.Second)
		diffSec := tu.Unix() - ft.genesis.Unix()
		if tu.Nanosecond() < ft.genesis.Nanosecond() {
			diffSec--
		}
		if diffSec <= 0 {
			return 0
		}
		return uint64(diffSec) / uint64(durSec)
	}
	diff := tu.Sub(ft.genesis)
	if diff <= 0 {
		return 0
	}
	return uint64(diff / ft.duration)
}

// ToTime returns the half-open UTC interval [start, end) covered by tick.
func (ft *FixedTicker) ToTime(tick uint64) (start, end time.Time) {
	if ft.duration%time.Second == 0 {
		durSec := int64(ft.duration / time.Second)
		baseSec := ft.genesis.Unix()
		nsec := int64(ft.genesis.Nanosecond())
		start = time.Unix(baseSec+int64(tick)*durSec, nsec).UTC()
		end = time.Unix(baseSec+int64(tick+1)*durSec, nsec).UTC()
		return start, end
	}
	start = ft.genesis.Add(time.Duration(tick) * ft.duration).UTC()
	end = ft.genesis.Add(time.Duration(tick+1) * ft.duration).UTC()
	return start, end
}
