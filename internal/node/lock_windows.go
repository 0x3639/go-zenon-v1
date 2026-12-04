//go:build windows

package node

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"sync"
	"syscall"
	"unsafe"
)

// LockFilename is the per-DataPath singleton lock file name (spec/08 §4.1, OWNERSHIP.tsv).
const LockFilename = ".lock"

// ErrDataDirLocked is returned when another znnd instance holds the DataPath lock.
var ErrDataDirLocked = errors.New("node: data directory is already locked by another process")

// Win32 values from minwinbase.h / winerror.h. The standard library binds
// LockFileEx/UnlockFileEx only in internal/syscall/windows, and go.mod carries
// no direct golang.org/x/sys dependency (spec/02 §3.2), so the two kernel32
// entry points are bound here the same way the standard library binds them.
const (
	lockfileFailImmediately = 0x00000001 // LOCKFILE_FAIL_IMMEDIATELY
	lockfileExclusiveLock   = 0x00000002 // LOCKFILE_EXCLUSIVE_LOCK

	errorSharingViolation syscall.Errno = 32 // ERROR_SHARING_VIOLATION
	errorLockViolation    syscall.Errno = 33 // ERROR_LOCK_VIOLATION

	// The lock covers the maximal byte range starting at offset 0, matching
	// cmd/go's filelock_windows.go. Nothing reads or writes .lock contents.
	lockRangeLow  = ^uint32(0)
	lockRangeHigh = ^uint32(0)
)

var (
	// The syscall package registers kernel32.dll as a system DLL, so
	// NewLazyDLL resolves it from System32 only, never via the DLL search path.
	modkernel32      = syscall.NewLazyDLL("kernel32.dll")
	procLockFileEx   = modkernel32.NewProc("LockFileEx")
	procUnlockFileEx = modkernel32.NewProc("UnlockFileEx")
)

func lockFileEx(h syscall.Handle, flags, reserved, bytesLow, bytesHigh uint32, ol *syscall.Overlapped) error {
	r1, _, e1 := syscall.SyscallN(procLockFileEx.Addr(), uintptr(h), uintptr(flags), uintptr(reserved),
		uintptr(bytesLow), uintptr(bytesHigh), uintptr(unsafe.Pointer(ol)))
	if r1 == 0 {
		return winErrno(e1)
	}
	return nil
}

func unlockFileEx(h syscall.Handle, reserved, bytesLow, bytesHigh uint32, ol *syscall.Overlapped) error {
	r1, _, e1 := syscall.SyscallN(procUnlockFileEx.Addr(), uintptr(h), uintptr(reserved),
		uintptr(bytesLow), uintptr(bytesHigh), uintptr(unsafe.Pointer(ol)))
	if r1 == 0 {
		return winErrno(e1)
	}
	return nil
}

// winErrno never returns a nil error for a failed call, even if GetLastError
// was not set.
func winErrno(e syscall.Errno) error {
	if e == 0 {
		return syscall.EINVAL
	}
	return e
}

// dirLock holds an exclusive non-blocking LockFileEx lock on <DataPath>/.lock.
//
// The lock belongs to the open file handle, so Windows drops it when the handle
// is closed, including when the process exits, crashes or is killed with
// TerminateProcess. A .lock file left behind by an unclean exit is therefore
// reopened and relocked on the next start instead of blocking it (LUP-161).
// Windows may release the lock of a terminated process with a short delay, so
// an immediate automatic restart can briefly still see ErrDataDirLocked.
//
// Unlike lock_unix.go, this does not restrict the directory's permissions:
// os.Chmod cannot express owner-only access on Windows, and rewriting the
// directory DACL would propagate to every file under it on each start. The
// DataPath keeps the ACL it inherits from its parent; under the default
// %LOCALAPPDATA% that grants only the user, SYSTEM and Administrators.
type dirLock struct {
	mu   sync.Mutex
	file *os.File
	path string
}

// acquireDirLock creates dir if needed and acquires an exclusive non-blocking
// LockFileEx lock on <dir>/.lock.
func acquireDirLock(dir string) (*dirLock, error) {
	if dir == "" {
		return nil, fmt.Errorf("%w: empty data path", ErrInvalidConfig)
	}
	if err := os.MkdirAll(dir, 0o700); err != nil {
		return nil, fmt.Errorf("node: create data dir %q: %w", dir, err)
	}
	lockPath := filepath.Join(dir, LockFilename)
	// No O_EXCL or O_TRUNC: an existing unlocked .lock is reused, and only a
	// live lock holder excludes this process.
	f, err := os.OpenFile(lockPath, os.O_CREATE|os.O_RDWR, 0o600)
	if err != nil {
		// A process holding .lock open without sharing (go-zenon's
		// tsdb/fileutil.Flock opens it with share mode 0) is also a live holder.
		if errors.Is(err, errorSharingViolation) {
			return nil, fmt.Errorf("%w: %s", ErrDataDirLocked, lockPath)
		}
		return nil, fmt.Errorf("node: open lock file %q: %w", lockPath, err)
	}

	// os.OpenFile returns a synchronous handle, so LockFileEx completes before
	// returning and the OVERLAPPED value only carries the range offset (0).
	err = lockFileEx(syscall.Handle(f.Fd()), lockfileExclusiveLock|lockfileFailImmediately, 0,
		lockRangeLow, lockRangeHigh, new(syscall.Overlapped))
	if err != nil {
		_ = f.Close()
		if errors.Is(err, errorLockViolation) {
			return nil, fmt.Errorf("%w: %s", ErrDataDirLocked, lockPath)
		}
		return nil, fmt.Errorf("node: LockFileEx %q: %w", lockPath, err)
	}

	return &dirLock{file: f, path: lockPath}, nil
}

// Release unlocks and closes the underlying lock file. Idempotent. The file is
// left in place, as on Unix.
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
	unlockErr := unlockFileEx(syscall.Handle(f.Fd()), 0, lockRangeLow, lockRangeHigh, new(syscall.Overlapped))
	closeErr := f.Close()
	if unlockErr != nil {
		return fmt.Errorf("node: UnlockFileEx %q: %w", l.path, unlockErr)
	}
	return closeErr
}
