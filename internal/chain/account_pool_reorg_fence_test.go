package chain

import (
	"context"
	"errors"
	"fmt"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/nom"
	"github.com/0x3639/go-zenon-v1/internal/types"
)

// LUP-196 (#59): AccountPool momentum-reorg admission fence.

func fenceTestTx(from types.Address, height uint64, prev types.Hash, salt uint64) *AccountBlockTransaction {
	to := indexedUserAddr(0xfff0)
	return &AccountBlockTransaction{
		Block: makePricedSendBlock(from, to, height, prev, types.ZeroHashHeight, 21_000, 0, 21_000, 21_000, salt),
	}
}

// awaitFenceWaiters polls until at least want admitters are parked on ap's
// reorg fence. Safe to call from any goroutine.
func awaitFenceWaiters(ap *AccountPool, want int) error {
	deadline := time.Now().Add(10 * time.Second)
	for ap.AdmissionsWaitingOnReorg() < want {
		if time.Now().After(deadline) {
			return fmt.Errorf("timed out waiting for %d admitters parked on reorg fence (have %d)", want, ap.AdmissionsWaitingOnReorg())
		}
		time.Sleep(time.Millisecond)
	}
	return nil
}

func waitForFenceWaiters(t *testing.T, ap *AccountPool, want int) {
	t.Helper()
	if err := awaitFenceWaiters(ap, want); err != nil {
		t.Fatal(err)
	}
}

func uncommittedHashes(ap *AccountPool, addr types.Address) []types.Hash {
	blocks := ap.GetUncommittedAccountBlocksByAddress(addr)
	out := make([]types.Hash, len(blocks))
	for i, b := range blocks {
		out[i] = b.Hash
	}
	return out
}

func TestAccountPoolReorgFenceRefusesAdmissionsAndRestoresAtomically(t *testing.T) {
	ap := NewAccountPool(nil)
	alice := indexedUserAddr(1)
	bob := indexedUserAddr(2)
	carol := indexedUserAddr(3)

	a1 := fenceTestTx(alice, 1, types.ZeroHash, 1)
	if err := ap.AddAccountBlockTransaction(a1, false, 0, 0); err != nil {
		t.Fatalf("pre-window add: %v", err)
	}
	preTicket, err := ap.AwaitAdmissionTicket(context.Background())
	if err != nil {
		t.Fatalf("AwaitAdmissionTicket (idle): %v", err)
	}
	if ap.ReorgWindowOpen() {
		t.Fatalf("fence must be closed at rest")
	}

	snap := ap.BeginReorgWindow()
	if !ap.ReorgWindowOpen() {
		t.Fatalf("fence must be open inside reorg window")
	}

	b1 := fenceTestTx(bob, 1, types.ZeroHash, 2)
	c1 := fenceTestTx(carol, 1, types.ZeroHash, 3)
	if err := ap.AddAccountBlockTransaction(b1, false, 0, 0); !errors.Is(err, ErrAccountPoolReorgInProgress) {
		t.Fatalf("unticketed add inside window err = %v, want ErrAccountPoolReorgInProgress", err)
	}
	if err := ap.ForceAddAccountBlockTransaction(c1); !errors.Is(err, ErrAccountPoolReorgInProgress) {
		t.Fatalf("force-add inside window err = %v, want ErrAccountPoolReorgInProgress", err)
	}
	if err := ap.AddAccountBlockTransactionWithTicket(preTicket, b1, false, 0, 0); !errors.Is(err, ErrAccountPoolReorgInProgress) {
		t.Fatalf("ticketed add inside window err = %v, want ErrAccountPoolReorgInProgress", err)
	}

	// The reorg itself still mutates the pool internally (side-chain commit
	// reconciliation is NOT fenced): simulate the side chain confirming a1.
	if batches := ap.reconcileMomentumCommitted([]*nom.AccountBlock{a1.Block}); len(batches) != 1 {
		t.Fatalf("internal side-chain reconcile must still run inside the window, batches=%d", len(batches))
	}
	if ap.HasUncommittedBlocks(alice) {
		t.Fatalf("side-chain reconcile should have removed alice transiently")
	}

	// Failed reorg: restore + fence close in one critical section.
	ap.EndReorgWindow(snap)
	if ap.ReorgWindowOpen() {
		t.Fatalf("fence must close after EndReorgWindow")
	}
	if got := uncommittedHashes(ap, alice); len(got) != 1 || got[0] != a1.Block.Hash {
		t.Fatalf("pre-window admission not restored bit-for-bit: %v", got)
	}
	if ap.HasUncommittedBlocks(bob) || ap.HasUncommittedBlocks(carol) {
		t.Fatalf("refused in-window admissions must never appear in the pool")
	}

	// A ticket issued before the window stays stale forever: its validation
	// reads may have overlapped transient reorg state.
	if err := ap.AddAccountBlockTransactionWithTicket(preTicket, b1, false, 0, 0); !errors.Is(err, ErrAccountPoolReorgInProgress) {
		t.Fatalf("stale ticket add after window err = %v, want ErrAccountPoolReorgInProgress", err)
	}
	fresh, err := ap.AwaitAdmissionTicket(context.Background())
	if err != nil {
		t.Fatalf("AwaitAdmissionTicket (after window): %v", err)
	}
	if fresh == preTicket {
		t.Fatalf("reorg window must advance the admission epoch")
	}
	if err := ap.AddAccountBlockTransactionWithTicket(fresh, b1, false, 0, 0); err != nil {
		t.Fatalf("fresh ticket add: %v", err)
	}
	if err := ap.AddAccountBlockTransaction(c1, false, 0, 0); err != nil {
		t.Fatalf("unticketed add after window: %v", err)
	}

	// Nested windows: the fence only closes when the outermost window ends.
	s1 := ap.BeginReorgWindow()
	_ = ap.BeginReorgWindow()
	ap.EndReorgWindow(nil)
	if !ap.ReorgWindowOpen() {
		t.Fatalf("inner EndReorgWindow must not close an outer window")
	}
	ap.EndReorgWindow(s1)
	if ap.ReorgWindowOpen() {
		t.Fatalf("outer EndReorgWindow must close the fence")
	}
	ap.EndReorgWindow(nil) // unbalanced End is a harmless no-op
	if ap.ReorgWindowOpen() || ap.UncommittedBlockCount() != 3 {
		t.Fatalf("unexpected state after nested windows: open=%v blocks=%d", ap.ReorgWindowOpen(), ap.UncommittedBlockCount())
	}
}

func TestAccountPoolAwaitAdmissionTicketParksUntilWindowEnds(t *testing.T) {
	ap := NewAccountPool(nil)

	snap := ap.BeginReorgWindow()
	type res struct {
		ticket AdmissionTicket
		err    error
	}
	got := make(chan res, 1)
	go func() {
		tk, err := ap.AwaitAdmissionTicket(context.Background())
		got <- res{tk, err}
	}()
	waitForFenceWaiters(t, ap, 1)
	select {
	case r := <-got:
		t.Fatalf("AwaitAdmissionTicket returned while window open: %+v", r)
	default:
	}
	ap.EndReorgWindow(snap)
	select {
	case r := <-got:
		if r.err != nil {
			t.Fatalf("AwaitAdmissionTicket after window: %v", r.err)
		}
		if err := ap.AddAccountBlockTransactionWithTicket(r.ticket, fenceTestTx(indexedUserAddr(9), 1, types.ZeroHash, 9), false, 0, 0); err != nil {
			t.Fatalf("ticket from parked waiter must be current: %v", err)
		}
	case <-time.After(10 * time.Second):
		t.Fatalf("parked admitter was not woken by EndReorgWindow")
	}
	if n := ap.AdmissionsWaitingOnReorg(); n != 0 {
		t.Fatalf("waiters after wake = %d, want 0", n)
	}

	// Context cancellation releases a parked admitter with a retryable error.
	_ = ap.BeginReorgWindow()
	ctx, cancel := context.WithCancel(context.Background())
	errCh := make(chan error, 1)
	go func() {
		_, err := ap.AwaitAdmissionTicket(ctx)
		errCh <- err
	}()
	waitForFenceWaiters(t, ap, 1)
	cancel()
	select {
	case err := <-errCh:
		if !errors.Is(err, ErrAccountPoolReorgInProgress) || !errors.Is(err, context.Canceled) {
			t.Fatalf("cancelled wait err = %v, want ErrAccountPoolReorgInProgress+context.Canceled", err)
		}
	case <-time.After(10 * time.Second):
		t.Fatalf("cancelled admitter did not return")
	}
	ap.EndReorgWindow(nil)
	if n := ap.AdmissionsWaitingOnReorg(); n != 0 {
		t.Fatalf("waiters after cancel = %d, want 0", n)
	}
}

func TestAccountPoolAdmitRevalidatesWhenReorgWindowOverlapsBuild(t *testing.T) {
	ap := NewAccountPool(nil)
	alice := indexedUserAddr(1)
	tx := fenceTestTx(alice, 1, types.ZeroHash, 1)

	// Attempt 1 validates, then a reorg window opens before the insert: the
	// insert is refused, the verdict discarded, and build re-runs only after
	// the window ends.
	var attempts int
	var firstAdmitErr error
	var windowEnded atomic.Bool
	ender := make(chan struct{})
	err := ap.AdmitAccountBlockTransaction(context.Background(), func(admit AdmitFunc) error {
		attempts++
		if attempts == 1 {
			snap := ap.BeginReorgWindow()
			go func() {
				defer close(ender)
				if err := awaitFenceWaiters(ap, 1); err != nil {
					t.Error(err)
				}
				windowEnded.Store(true)
				ap.EndReorgWindow(snap)
			}()
			firstAdmitErr = admit(tx, false, 0, 0)
			return firstAdmitErr
		}
		if !windowEnded.Load() || ap.ReorgWindowOpen() {
			t.Errorf("re-validation attempt %d ran while the reorg window was still open", attempts)
		}
		return admit(tx, false, 0, 0)
	})
	<-ender
	if err != nil {
		t.Fatalf("AdmitAccountBlockTransaction: %v", err)
	}
	if attempts != 2 || !errors.Is(firstAdmitErr, ErrAccountPoolReorgInProgress) {
		t.Fatalf("attempts=%d firstAdmitErr=%v, want 2 attempts with fenced first insert", attempts, firstAdmitErr)
	}
	if got := uncommittedHashes(ap, alice); len(got) != 1 || got[0] != tx.Block.Hash {
		t.Fatalf("admitted block missing from pool: %v", got)
	}

	// A rejection verdict reached against a stable epoch is final.
	errBad := errors.New("validation verdict")
	attempts = 0
	err = ap.AdmitAccountBlockTransaction(context.Background(), func(AdmitFunc) error {
		attempts++
		return errBad
	})
	if !errors.Is(err, errBad) || attempts != 1 {
		t.Fatalf("stable rejection: err=%v attempts=%d, want errBad after 1 attempt", err, attempts)
	}

	// A rejection (or no-op) verdict reached while a window opened is NOT
	// trusted: build re-runs until a stable verdict, bounded by
	// MaxAdmissionReorgAttempts.
	attempts = 0
	err = ap.AdmitAccountBlockTransaction(context.Background(), func(AdmitFunc) error {
		attempts++
		ap.EndReorgWindow(ap.BeginReorgWindow())
		return errBad
	})
	if !errors.Is(err, ErrAccountPoolReorgInProgress) || errors.Is(err, errBad) || attempts != MaxAdmissionReorgAttempts {
		t.Fatalf("unstable verdicts: err=%v attempts=%d, want ErrAccountPoolReorgInProgress after %d attempts",
			err, attempts, MaxAdmissionReorgAttempts)
	}

	// admit is single-shot per attempt.
	bobTx := fenceTestTx(indexedUserAddr(2), 1, types.ZeroHash, 2)
	err = ap.AdmitAccountBlockTransaction(context.Background(), func(admit AdmitFunc) error {
		if err := admit(bobTx, false, 0, 0); err != nil {
			return err
		}
		if err := admit(bobTx, false, 0, 0); !errors.Is(err, ErrBlockAlreadyInPool) {
			t.Errorf("second admit in one attempt err = %v, want ErrBlockAlreadyInPool", err)
		}
		return nil
	})
	if err != nil {
		t.Fatalf("single-shot admit: %v", err)
	}
}

// TestAccountPoolReorgFenceConcurrentAdmissionsNeverLost hammers ticketed
// admissions from many goroutines while failed reorg windows repeatedly
// snapshot, transiently mutate, and restore the pool. Every admission that
// reported success MUST be present afterwards, in order (run with -race).
func TestAccountPoolReorgFenceConcurrentAdmissionsNeverLost(t *testing.T) {
	ap := NewAccountPool(nil)
	const (
		admitters   = 8
		maxPerAddr  = 40
		reorgRounds = 60
	)

	var stop atomic.Bool
	var parkedSeen atomic.Int64
	admitted := make([][]types.Hash, admitters)
	var wg sync.WaitGroup
	for i := 0; i < admitters; i++ {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			addr := indexedUserAddr(uint32(100 + i))
			prev := types.ZeroHash
			for h := uint64(1); h <= maxPerAddr && !stop.Load(); {
				tx := fenceTestTx(addr, h, prev, uint64(i)<<32|h)
				err := ap.AdmitAccountBlockTransaction(context.Background(), func(admit AdmitFunc) error {
					// "Validation read" of pool state, then insert. A read that
					// observed the transient (side-chain wiped) pool MUST never
					// lead to a successful insert.
					transient := uint64(len(ap.GetUncommittedAccountBlocksByAddress(addr))) != h-1
					admitErr := admit(tx, false, 0, 0)
					if transient && admitErr == nil {
						t.Errorf("admitter %d height %d: admitted after validating against transient reorg state", i, h)
					}
					return admitErr
				})
				switch {
				case err == nil:
					admitted[i] = append(admitted[i], tx.Block.Hash)
					prev = tx.Block.Hash
					h++
					time.Sleep(300 * time.Microsecond) // keep admitters alive across many windows
				case errors.Is(err, ErrAccountPoolReorgInProgress):
					// Not admitted; retry the same block.
				default:
					t.Errorf("admitter %d height %d: %v", i, h, err)
					return
				}
			}
		}(i)
	}

	for r := 0; r < reorgRounds && !t.Failed(); r++ {
		snap := ap.BeginReorgWindow()
		if r%2 == 0 {
			// Transient side-chain effect: wipe everything the "side chain"
			// confirmed. Odd rounds leave the pool untouched, so any insert
			// slipping into the window is lost purely by the restore.
			var all []*nom.AccountBlock
			for _, a := range ap.GetAllUncommittedAddresses() {
				all = append(all, ap.GetUncommittedAccountBlocksByAddress(a)...)
			}
			_ = ap.reconcileMomentumCommitted(all)
		}
		deadline := time.Now().Add(20 * time.Millisecond)
		for ap.AdmissionsWaitingOnReorg() == 0 && time.Now().Before(deadline) {
			time.Sleep(100 * time.Microsecond)
		}
		parkedSeen.Add(int64(ap.AdmissionsWaitingOnReorg()))
		ap.EndReorgWindow(snap) // failed reorg: restore
		time.Sleep(200 * time.Microsecond)
	}
	stop.Store(true)
	wg.Wait()

	for i := 0; i < admitters; i++ {
		addr := indexedUserAddr(uint32(100 + i))
		got := uncommittedHashes(ap, addr)
		if len(got) != len(admitted[i]) {
			t.Fatalf("admitter %d: pool has %d blocks, %d admissions reported success", i, len(got), len(admitted[i]))
		}
		for j := range got {
			if got[j] != admitted[i][j] {
				t.Fatalf("admitter %d: pool block %d = %s, admitted %s", i, j, got[j], admitted[i][j])
			}
		}
	}
	if parkedSeen.Load() == 0 {
		t.Fatalf("no admission ever overlapped a reorg window; test did not exercise the fence")
	}
}
