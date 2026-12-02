//go:build unix

package node

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"sync"
	"syscall"
)

// LockFilename is the per-DataPath singleton lock file name (spec/08 §4.1, OWNERSHIP.tsv).
const LockFilename = ".lock"

// ErrDataDirLocked is returned when another znnd instance holds the DataPath flock.
var ErrDataDirLocked = errors.New("node: data directory is already locked by another process")

// dirLock holds an exclusive non-blocking OS flock on <DataPath>/.lock.
type dirLock struct {
	mu   sync.Mutex
	file *os.File
	path string
}

// acquireDirLock creates dir if needed and acquires an exclusive non-blocking
// flock on <dir>/.lock.
func acquireDirLock(dir string) (*dirLock, error) {
	if dir == "" {
		return nil, fmt.Errorf("%w: empty data path", ErrInvalidConfig)
	}
	if err := os.MkdirAll(dir, 0o700); err != nil {
		return nil, fmt.Errorf("node: create data dir %q: %w", dir, err)
	}
	lockPath := filepath.Join(dir, LockFilename)
	f, err := os.OpenFile(lockPath, os.O_CREATE|os.O_RDWR, 0o600)
	if err != nil {
		return nil, fmt.Errorf("node: open lock file %q: %w", lockPath, err)
	}

	if err := syscall.Flock(int(f.Fd()), syscall.LOCK_EX|syscall.LOCK_NB); err != nil {
		_ = f.Close()
		if errors.Is(err, syscall.EWOULDBLOCK) || errors.Is(err, syscall.EAGAIN) {
			return nil, fmt.Errorf("%w: %s", ErrDataDirLocked, lockPath)
		}
		return nil, fmt.Errorf("node: flock %q: %w", lockPath, err)
	}
	_ = os.Chmod(dir, 0o700)

	return &dirLock{file: f, path: lockPath}, nil
}

// Release unlocks and closes the underlying lock file. Idempotent.
func (l *dirLock) Release() error {
	if l == nil {
		return nil
	}
	l.mu.Lock()
	defer l.mu.Unlock()
	if l.file == nil {
		return nil
	}
	f := l.file
	l.file = nil
	unlockErr := syscall.Flock(int(f.Fd()), syscall.LOCK_UN)
	closeErr := f.Close()
	if unlockErr != nil {
		return unlockErr
	}
	return closeErr
}
