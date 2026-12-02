package common

import (
	"bytes"
	"errors"
	"io"
	"runtime"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"
)

type syncBuffer struct {
	mu     sync.Mutex
	buf    bytes.Buffer
	writes int
}

func (s *syncBuffer) Write(p []byte) (int, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.writes++
	return s.buf.Write(p)
}

func (s *syncBuffer) String() string {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.buf.String()
}

func (s *syncBuffer) Len() int {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.buf.Len()
}

func (s *syncBuffer) Writes() int {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.writes
}

type blockingWriter struct {
	mu      sync.Mutex
	buf     bytes.Buffer
	gate    chan struct{}
	entered chan struct{}
	once    sync.Once
}

func (b *blockingWriter) Write(p []byte) (int, error) {
	b.once.Do(func() { close(b.entered) })
	<-b.gate
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.buf.Write(p)
}

type failingWriter struct {
	err error
}

func (f failingWriter) Write([]byte) (int, error) {
	return 0, f.err
}

func TestParseLogLevel(t *testing.T) {
	t.Parallel()

	cases := []struct {
		in   string
		want LogLevel
	}{
		{"crit", LevelCrit},
		{"CRIT", LevelCrit},
		{"critical", LevelCrit},
		{"error", LevelError},
		{"ERROR", LevelError},
		{"err", LevelError},
		{"warn", LevelWarn},
		{"WARNING", LevelWarn},
		{"info", LevelInfo},
		{"  Info  ", LevelInfo},
		{"debug", LevelDebug},
	}
	for _, tc := range cases {
		got, err := ParseLogLevel(tc.in)
		if err != nil || got != tc.want {
			t.Fatalf("ParseLogLevel(%q) = (%v, %v), want (%v, nil)", tc.in, got, err, tc.want)
		}
	}
	if _, err := ParseLogLevel("trace"); !errors.Is(err, ErrInvalidLogLevel) {
		t.Fatalf("ParseLogLevel(trace) err = %v, want ErrInvalidLogLevel", err)
	}
}

func TestRingLoggerLevelsFilteringAndFormatting(t *testing.T) {
	t.Parallel()

	var out syncBuffer
	clk := NewMockClock(time.Date(2026, 12, 1, 13, 12, 39, 123456000, time.UTC))
	l, err := NewRingLoggerWithConfig(RingLoggerConfig{
		Writer:        &out,
		Level:         LevelInfo,
		Clock:         clk,
		Slots:         DefaultLogRingSlots,
		BufferSize:    DefaultLogBufferSize,
		FlushInterval: DefaultLogFlushInterval,
	})
	if err != nil {
		t.Fatalf("NewRingLoggerWithConfig: %v", err)
	}

	l.Debug("hidden debug", "k", 1)
	l.Info("hello world", "height", uint64(42), "ok", true, "amt", FromUint64(100))
	l.Warn("odd args", "lone_key")
	l.Error("injected\nline", "err", errors.New("disk full"))
	l.Crit("fatal state", "empty", "")

	child := l.With("module", "chain")
	grandchild := child.With("peer", "p1")
	child.Info("from child", "n", 7)
	grandchild.Info("from grandchild", "n", 8)

	// Enable debug dynamically and test all log methods and field types.
	l.SetLevel(LevelDebug)
	if l.Level() != LevelDebug {
		t.Fatalf("Level() = %v, want debug", l.Level())
	}
	l.Debug("visible debug")
	l.Log(LevelInfo, "typed fields",
		"nilv", nil,
		"i8", int8(-1), "i16", int16(-2), "i32", int32(-3), "i64", int64(-4),
		"u", uint(1), "u8", uint8(2), "u16", uint16(3), "u32", uint32(4),
		"f32", float32(1.5), "f64", float64(2.25),
		"dur", 250*time.Millisecond,
		"ts", time.Unix(0, 0).UTC(),
		"slice", []int{1, 2},
		"", "emptyKeyVal",
		123, "intKeyVal",
		"bad key", "quotedKeyVal",
	)
	child.Debug("sub debug")
	child.Warn("sub warn")
	child.Error("sub error")
	child.Crit("sub crit")

	if err := l.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	// Idempotent Close and safe post-Close logging.
	if err := l.Close(); err != nil {
		t.Fatalf("second Close: %v", err)
	}
	l.Info("after close")
	l.Error("error after close")

	text := out.String()
	lines := strings.Split(strings.TrimSuffix(text, "\n"), "\n")
	if len(lines) != 12 {
		t.Fatalf("got %d lines, want 12:\n%s", len(lines), text)
	}
	if strings.Contains(text, "hidden debug") || strings.Contains(text, "after close") {
		t.Fatalf("unexpected filtered or post-close line in output:\n%s", text)
	}
	if !strings.Contains(lines[0], `2026-12-01T13:12:39.123456Z level=info msg="hello world" height=42 ok=true amt=100`) {
		t.Fatalf("line 0 = %q", lines[0])
	}
	if !strings.Contains(lines[1], `level=warn msg="odd args" lone_key=MISSING_VALUE`) {
		t.Fatalf("line 1 = %q", lines[1])
	}
	if !strings.Contains(lines[2], `level=error msg="injected\nline" err="disk full"`) {
		t.Fatalf("line 2 = %q", lines[2])
	}
	if !strings.Contains(lines[3], `level=crit msg="fatal state" empty=""`) {
		t.Fatalf("line 3 = %q", lines[3])
	}
	if !strings.Contains(lines[4], `module=chain n=7`) || strings.Contains(lines[4], `peer=p1`) {
		t.Fatalf("child line = %q", lines[4])
	}
	if !strings.Contains(lines[5], `module=chain peer=p1 n=8`) {
		t.Fatalf("grandchild line = %q", lines[5])
	}
	if !strings.Contains(lines[6], `level=debug msg="visible debug"`) {
		t.Fatalf("line 6 = %q", lines[6])
	}
}

func TestRingLoggerImmediateFlushOnErrorAndCrit(t *testing.T) {
	t.Parallel()

	var out syncBuffer
	// Use a very long flush ticker (10s) to prove ERROR/CRIT flush immediately
	// rather than waiting for the periodic ticker.
	l, err := NewRingLoggerWithConfig(RingLoggerConfig{
		Writer:        &out,
		Level:         LevelInfo,
		Slots:         DefaultLogRingSlots,
		BufferSize:    DefaultLogBufferSize,
		FlushInterval: 10 * time.Second,
	})
	if err != nil {
		t.Fatalf("NewRingLoggerWithConfig: %v", err)
	}
	defer l.Close()

	l.Info("buffered info line")
	time.Sleep(15 * time.Millisecond)
	if out.Len() != 0 {
		t.Fatalf("INFO line unexpectedly flushed before ticker: len=%d", out.Len())
	}

	l.Error("immediate error")
	if !strings.Contains(out.String(), "buffered info line") || !strings.Contains(out.String(), "immediate error") {
		t.Fatalf("ERROR did not immediately flush buffered output: %q", out.String())
	}

	prevLen := out.Len()
	l.Crit("immediate crit")
	if out.Len() <= prevLen || !strings.Contains(out.String(), "immediate crit") {
		t.Fatalf("CRIT did not immediately flush output: %q", out.String())
	}
}

func TestRingLoggerPeriodic250msFlush(t *testing.T) {
	t.Parallel()

	var out syncBuffer
	l := NewRingLogger(&out, LevelInfo)
	defer l.Close()

	l.Info("periodic flush test")
	deadline := time.Now().Add(1500 * time.Millisecond)
	for time.Now().Before(deadline) {
		if strings.Contains(out.String(), "periodic flush test") {
			return
		}
		time.Sleep(25 * time.Millisecond)
	}
	t.Fatalf("INFO line was not flushed by 250ms ticker within deadline")
}

func TestRingLoggerBackpressureDropsWithoutBlocking(t *testing.T) {
	t.Parallel()

	bw := &blockingWriter{
		gate:    make(chan struct{}),
		entered: make(chan struct{}),
	}
	l, err := NewRingLoggerWithConfig(RingLoggerConfig{
		Writer:        bw,
		Level:         LevelInfo,
		Slots:         16,
		BufferSize:    64, // tiny bufio so first write blocks in bw.Write
		FlushInterval: 10 * time.Millisecond,
	})
	if err != nil {
		t.Fatalf("NewRingLoggerWithConfig: %v", err)
	}

	// Push enough payload to exceed 64B bufio buffer and block the flusher on bw.Write.
	payload := strings.Repeat("x", 80)
	l.Info(payload)
	<-bw.entered

	// Now flood more than 16 slots; producers must never block and Dropped() must increase.
	for i := 0; i < 64; i++ {
		l.Info("flood", "i", i)
	}
	if l.Dropped() == 0 {
		close(bw.gate)
		_ = l.Close()
		t.Fatalf("expected non-zero Dropped() when ring is full")
	}

	close(bw.gate)
	if err := l.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
}

func TestRingLoggerErrorAndCritNeverDroppedWhenRingFull(t *testing.T) {
	t.Parallel()

	bw := &blockingWriter{
		gate:    make(chan struct{}),
		entered: make(chan struct{}),
	}
	l, err := NewRingLoggerWithConfig(RingLoggerConfig{
		Writer:        bw,
		Level:         LevelInfo,
		Slots:         16,
		BufferSize:    64,
		FlushInterval: 10 * time.Second,
	})
	if err != nil {
		t.Fatalf("NewRingLoggerWithConfig: %v", err)
	}

	// Block the background flusher in bw.Write so all 16 ring slots stay full.
	l.Info(strings.Repeat("x", 80))
	<-bw.entered

	for i := 0; i < 64; i++ {
		l.Info("saturate", "i", i)
	}
	droppedBefore := l.Dropped()
	if droppedBefore == 0 {
		close(bw.gate)
		_ = l.Close()
		t.Fatalf("expected saturated ring (Dropped() > 0)")
	}

	// Issue Error and Crit while the 16-slot ring is completely full.
	critDone := make(chan struct{})
	go func() {
		defer close(critDone)
		l.Error("emergency error on full ring", "code", 500)
		l.Crit("fatal crit on full ring", "code", 999)
	}()

	// Give the goroutine a moment to hit the full-ring fallback path before unblocking bw.
	time.Sleep(10 * time.Millisecond)
	close(bw.gate)

	select {
	case <-critDone:
	case <-time.After(2 * time.Second):
		t.Fatal("Crit/Error hung after unblocking writer")
	}

	// Verify both Error and Crit were synchronously flushed BEFORE Close()!
	bw.mu.Lock()
	got := bw.buf.String()
	bw.mu.Unlock()
	if !strings.Contains(got, "emergency error on full ring") {
		t.Fatalf("Error record lost or not flushed on full ring:\n%s", got)
	}
	if !strings.Contains(got, "fatal crit on full ring") {
		t.Fatalf("Crit record lost or not flushed on full ring:\n%s", got)
	}
	if l.Dropped() != droppedBefore {
		t.Fatalf("Dropped() incremented for Error/Crit fallback: got %d, want %d", l.Dropped(), droppedBefore)
	}

	if err := l.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
}

func TestRingLoggerConcurrentMPSCAndZeroLeaks(t *testing.T) {
	runtime.GC()
	time.Sleep(10 * time.Millisecond)
	before := runtime.NumGoroutine()

	var out syncBuffer
	l := NewRingLogger(&out, LevelInfo)

	const producers = 8
	const perProducer = 200
	var wg sync.WaitGroup
	var sent atomic.Int64

	for p := 0; p < producers; p++ {
		wg.Add(1)
		sub := l.With("producer", p)
		go func(id int, log Logger) {
			defer wg.Done()
			for i := 0; i < perProducer; i++ {
				log.Info("event", "seq", i)
				sent.Add(1)
			}
		}(p, sub)
	}

	wg.Wait()
	if err := l.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}

	lines := strings.Split(strings.TrimSuffix(out.String(), "\n"), "\n")
	gotLines := uint64(len(lines))
	if out.Len() == 0 {
		gotLines = 0
	}
	if gotLines+l.Dropped() != uint64(sent.Load()) {
		t.Fatalf("lines(%d) + dropped(%d) != sent(%d)", gotLines, l.Dropped(), sent.Load())
	}

	runtime.GC()
	time.Sleep(10 * time.Millisecond)
	after := runtime.NumGoroutine()
	if after > before {
		t.Fatalf("RingLogger goroutine leak: before=%d after=%d", before, after)
	}
}

func TestRingLoggerConfigValidationAndWriterError(t *testing.T) {
	t.Parallel()

	badConfigs := []RingLoggerConfig{
		{Level: LogLevel(-1)},
		{Level: LogLevel(99)},
		{Level: LevelInfo, Slots: 1},
		{Level: LevelInfo, Slots: 3}, // not power of 2
		{Level: LevelInfo, BufferSize: -1},
		{Level: LevelInfo, FlushInterval: -time.Millisecond},
	}
	for idx, cfg := range badConfigs {
		if _, err := NewRingLoggerWithConfig(cfg); err == nil {
			t.Fatalf("badConfigs[%d] unexpectedly succeeded", idx)
		}
	}

	writeErr := errors.New("broken pipe")
	l := NewRingLogger(failingWriter{err: writeErr}, LevelInfo)
	l.Error("trigger flush error")
	if err := l.Close(); !errors.Is(err, writeErr) {
		t.Fatalf("Close() err = %v, want %v", err, writeErr)
	}
}

type panickingStringer struct{}

func (panickingStringer) String() string {
	panic("boom in String()")
}

type typedNilError struct {
	msg string
}

func (e *typedNilError) Error() string {
	return e.msg
}

func TestRingLoggerFormattingPanicDoesNotHangClose(t *testing.T) {
	t.Parallel()

	var out syncBuffer
	l := NewRingLogger(&out, LevelInfo)

	callAndRecover := func(fn func()) {
		t.Helper()
		var recovered any
		func() {
			defer func() { recovered = recover() }()
			fn()
		}()
		if recovered == nil {
			t.Fatalf("expected formatting panic")
		}
	}

	// Panicking fmt.Stringer.
	callAndRecover(func() {
		l.Info("bad stringer", "v", panickingStringer{})
	})
	// Typed-nil error whose Error() dereferences receiver.
	var nilErr *typedNilError
	callAndRecover(func() {
		l.Error("typed nil err", "err", nilErr)
	})

	// Subsequent normal logging must still work and Close() must return promptly.
	l.Info("still alive", "ok", true)

	closed := make(chan error, 1)
	go func() {
		closed <- l.Close()
	}()
	select {
	case err := <-closed:
		if err != nil {
			t.Fatalf("Close() err = %v", err)
		}
	case <-time.After(2 * time.Second):
		t.Fatalf("Close() hung after recovered formatting panic")
	}

	if !strings.Contains(out.String(), "still alive") {
		t.Fatalf("expected subsequent log line in output, got %q", out.String())
	}
}

func BenchmarkRingLoggerFilteredDebug(b *testing.B) {
	l := NewRingLogger(io.Discard, LevelInfo)
	defer l.Close()
	b.ReportAllocs()
	for i := 0; i < b.N; i++ {
		l.Debug("filtered", "i", i)
	}
}

func BenchmarkRingLoggerInfoAsync(b *testing.B) {
	l := NewRingLogger(io.Discard, LevelInfo)
	defer l.Close()
	b.ReportAllocs()
	for i := 0; i < b.N; i++ {
		l.Info("momentum inserted", "height", i)
	}
}
