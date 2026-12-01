package common

import (
	"context"
	"errors"
	"sync"
)

// ErrInvalidWorkerLimit is returned when NewBoundedTaskGroup is called with a
// non-positive worker limit.
var ErrInvalidWorkerLimit = errors.New("task group worker limit must be positive")

// TaskGroup provides structured goroutine ownership over a cancellable context
// and sync.WaitGroup. Stop cancels the group context, prevents further spawns,
// and blocks until every spawned goroutine exits, guaranteeing zero leaked
// goroutines.
type TaskGroup struct {
	mu       sync.Mutex
	ctx      context.Context
	cancel   context.CancelFunc
	wg       sync.WaitGroup
	sem      chan struct{}
	stopped  bool
	active   int
	firstErr error
}

// NewTaskGroup creates an unbounded TaskGroup derived from parent.
// If parent is nil, context.Background() is used.
func NewTaskGroup(parent context.Context) *TaskGroup {
	if parent == nil {
		parent = context.Background()
	}
	ctx, cancel := context.WithCancel(parent)
	return &TaskGroup{
		ctx:    ctx,
		cancel: cancel,
	}
}

// NewBoundedTaskGroup creates a TaskGroup capping concurrent running goroutines
// at maxWorkers.
func NewBoundedTaskGroup(parent context.Context, maxWorkers int) (*TaskGroup, error) {
	if maxWorkers <= 0 {
		return nil, ErrInvalidWorkerLimit
	}
	tg := NewTaskGroup(parent)
	tg.sem = make(chan struct{}, maxWorkers)
	return tg, nil
}

// Context returns the TaskGroup's context, which is cancelled when Stop, Cancel,
// the parent context, or a failing GoErr task triggers cancellation.
func (tg *TaskGroup) Context() context.Context {
	return tg.ctx
}

// Cancel cancels the group context without blocking on running goroutines.
// Safe to call from inside a task belonging to this TaskGroup.
func (tg *TaskGroup) Cancel() {
	tg.cancel()
}

// Err returns the first non-nil error returned by any task spawned via GoErr.
func (tg *TaskGroup) Err() error {
	tg.mu.Lock()
	err := tg.firstErr
	tg.mu.Unlock()
	return err
}

// Active returns the number of currently running goroutines owned by tg.
func (tg *TaskGroup) Active() int {
	tg.mu.Lock()
	n := tg.active
	tg.mu.Unlock()
	return n
}

// Go spawns fn in a managed goroutine. It returns false without spawning if
// fn is nil, Stop has been called, or the group context is already cancelled.
func (tg *TaskGroup) Go(fn func(ctx context.Context)) bool {
	if fn == nil {
		return false
	}
	if !tg.acquire() {
		return false
	}
	go func() {
		defer tg.release()
		fn(tg.ctx)
	}()
	return true
}

// GoErr spawns fn in a managed goroutine. If fn returns a non-nil error, the
// first such error is recorded (retrievable via Err) and the group context is
// cancelled. Returns false without spawning if fn is nil, Stop has been called,
// or the group context is already cancelled.
func (tg *TaskGroup) GoErr(fn func(ctx context.Context) error) bool {
	if fn == nil {
		return false
	}
	if !tg.acquire() {
		return false
	}
	go func() {
		defer tg.release()
		if err := fn(tg.ctx); err != nil {
			tg.recordErr(err)
		}
	}()
	return true
}

// Stop cancels the group context, rejects any subsequent Go/GoErr calls, and
// blocks until every spawned goroutine has exited. Stop is idempotent and safe
// for concurrent callers.
func (tg *TaskGroup) Stop() {
	tg.mu.Lock()
	tg.stopped = true
	tg.cancel()
	tg.mu.Unlock()
	tg.wg.Wait()
}

func (tg *TaskGroup) acquire() bool {
	if tg.ctx.Err() != nil {
		return false
	}
	if tg.sem != nil {
		select {
		case <-tg.ctx.Done():
			return false
		case tg.sem <- struct{}{}:
		}
	}

	tg.mu.Lock()
	if tg.stopped || tg.ctx.Err() != nil {
		tg.mu.Unlock()
		if tg.sem != nil {
			<-tg.sem
		}
		return false
	}
	tg.wg.Add(1)
	tg.active++
	tg.mu.Unlock()
	return true
}

func (tg *TaskGroup) release() {
	tg.mu.Lock()
	tg.active--
	tg.mu.Unlock()
	if tg.sem != nil {
		<-tg.sem
	}
	tg.wg.Done()
}

func (tg *TaskGroup) recordErr(err error) {
	tg.mu.Lock()
	if tg.firstErr == nil {
		tg.firstErr = err
	}
	tg.cancel()
	tg.mu.Unlock()
}
