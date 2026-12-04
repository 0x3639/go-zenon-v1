//go:build windows

package node

import (
	"errors"
	"os"
	"path/filepath"
	"syscall"
	"testing"
)

// TestDirLockExcludesPreviousReleaseMarkerHolder covers a running node from
// the release before LUP-161. Its Windows lock was an O_EXCL marker: it created
// .lock with os.OpenFile(O_CREATE|O_EXCL|O_RDWR), kept that handle open (read
// and write access, read and write sharing) and took no byte-range lock. The
// new lock must still refuse to start beside it, and must reuse the .lock it
// leaves behind once it exits or crashes.
func TestDirLockExcludesPreviousReleaseMarkerHolder(t *testing.T) {
	dir := t.TempDir()
	lockPath := filepath.Join(dir, LockFilename)

	old, err := os.OpenFile(lockPath, os.O_CREATE|os.O_EXCL|os.O_RDWR, 0o600)
	if err != nil {
		t.Fatalf("open marker like the previous release: %v", err)
	}
	oldClosed := false
	t.Cleanup(func() {
		if !oldClosed {
			_ = old.Close()
		}
	})

	if l, err := acquireDirLock(dir); !errors.Is(err, ErrDataDirLocked) {
		if l != nil {
			_ = l.Release()
		}
		t.Fatalf("acquire while a previous-release node holds .lock = %v, want ErrDataDirLocked", err)
	}

	// The previous-release node exits or is killed: the OS closes its handle
	// and the marker stays on disk.
	oldClosed = true
	if err := old.Close(); err != nil {
		t.Fatalf("close marker handle: %v", err)
	}
	if _, err := os.Stat(lockPath); err != nil {
		t.Fatalf("marker should still exist: %v", err)
	}

	l, err := acquireDirLock(dir)
	if err != nil {
		t.Fatalf("acquire over the previous release's leftover marker: %v", err)
	}
	defer func() {
		if err := l.Release(); err != nil {
			t.Errorf("Release: %v", err)
		}
	}()

	// While held, the previous release cannot start (its O_EXCL create sees an
	// existing file), no other process can open .lock for writing, and a
	// reader that shares write access still can.
	if f, err := os.OpenFile(lockPath, os.O_CREATE|os.O_EXCL|os.O_RDWR, 0o600); err == nil {
		_ = f.Close()
		t.Fatal("previous-release O_EXCL create succeeded while the lock is held")
	} else if !errors.Is(err, os.ErrExist) && !errors.Is(err, errorSharingViolation) {
		t.Fatalf("previous-release O_EXCL create while held = %v, want ErrExist or ERROR_SHARING_VIOLATION", err)
	}
	if f, err := os.OpenFile(lockPath, os.O_RDWR, 0); !errors.Is(err, errorSharingViolation) {
		if f != nil {
			_ = f.Close()
		}
		t.Fatalf("open for writing while held = %v, want ERROR_SHARING_VIOLATION", err)
	}
	f, err := os.Open(lockPath)
	if err != nil {
		t.Fatalf("read-only open while held: %v", err)
	}
	_ = f.Close()
	if err := os.Remove(lockPath); err == nil {
		t.Fatal(".lock was deleted while the lock is held")
	}
}

// TestDirLockRefusesSymlinkedLockFile checks that a .lock that is a symbolic
// link is refused instead of locking its target.
func TestDirLockRefusesSymlinkedLockFile(t *testing.T) {
	dir := t.TempDir()
	targetDir := t.TempDir()

	// Hold the target's lock first. If acquireDirLock followed the link it
	// would report ErrDataDirLocked; refusing the link itself must not.
	target, err := acquireDirLock(targetDir)
	if err != nil {
		t.Fatalf("lock target dir: %v", err)
	}
	defer func() {
		if err := target.Release(); err != nil {
			t.Errorf("Release target: %v", err)
		}
	}()

	if err := os.Symlink(filepath.Join(targetDir, LockFilename), filepath.Join(dir, LockFilename)); err != nil {
		if errors.Is(err, syscall.ERROR_PRIVILEGE_NOT_HELD) {
			t.Skipf("creating symbolic links needs Developer Mode or SeCreateSymbolicLinkPrivilege: %v", err)
		}
		t.Fatalf("Symlink: %v", err)
	}

	l, err := acquireDirLock(dir)
	if err == nil {
		_ = l.Release()
		t.Fatal("acquired the DataPath lock through a symlinked .lock")
	}
	if errors.Is(err, ErrDataDirLocked) || !errors.Is(err, errLockFileNotRegular) {
		t.Fatalf("acquire through a symlinked .lock = %v, want errLockFileNotRegular", err)
	}

	// The refusal does not depend on the target being locked.
	if err := target.Release(); err != nil {
		t.Fatalf("Release target: %v", err)
	}
	if l, err := acquireDirLock(dir); !errors.Is(err, errLockFileNotRegular) {
		if l != nil {
			_ = l.Release()
		}
		t.Fatalf("acquire through a symlinked .lock with an unlocked target = %v, want errLockFileNotRegular", err)
	}
}

func TestDirLockIsPlainLockFile(t *testing.T) {
	const (
		ioReparseTagSymlink    = 0xA000000C // IO_REPARSE_TAG_SYMLINK
		ioReparseTagMountPoint = 0xA0000003 // IO_REPARSE_TAG_MOUNT_POINT (junction)
		ioReparseTagCloud      = 0x9000001A // IO_REPARSE_TAG_CLOUD (OneDrive placeholder)
	)
	for _, tc := range []struct {
		name string
		info fileAttributeTagInfo
		want bool
	}{
		{"regular", fileAttributeTagInfo{FileAttributes: syscall.FILE_ATTRIBUTE_ARCHIVE}, true},
		{"directory", fileAttributeTagInfo{FileAttributes: syscall.FILE_ATTRIBUTE_DIRECTORY}, false},
		{"symlink", fileAttributeTagInfo{FileAttributes: syscall.FILE_ATTRIBUTE_REPARSE_POINT, ReparseTag: ioReparseTagSymlink}, false},
		{"junction", fileAttributeTagInfo{FileAttributes: syscall.FILE_ATTRIBUTE_REPARSE_POINT | syscall.FILE_ATTRIBUTE_DIRECTORY, ReparseTag: ioReparseTagMountPoint}, false},
		{"cloud placeholder", fileAttributeTagInfo{FileAttributes: syscall.FILE_ATTRIBUTE_REPARSE_POINT, ReparseTag: ioReparseTagCloud}, true},
	} {
		if got := isPlainLockFile(tc.info); got != tc.want {
			t.Errorf("%s: isPlainLockFile(%+v) = %v, want %v", tc.name, tc.info, got, tc.want)
		}
	}
}
