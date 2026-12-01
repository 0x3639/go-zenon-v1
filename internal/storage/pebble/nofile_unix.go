//go:build unix

package pebble

import "syscall"

// RaiseNoFileLimit raises the process RLIMIT_NOFILE soft limit up toward min(target, hard).
// Returns the resulting active soft limit.
func RaiseNoFileLimit(target uint64) (uint64, error) {
	var rl syscall.Rlimit
	if err := syscall.Getrlimit(syscall.RLIMIT_NOFILE, &rl); err != nil {
		return 0, err
	}
	if target == 0 {
		return rl.Cur, nil
	}
	desired := target
	if desired > rl.Max {
		desired = rl.Max
	}
	if rl.Cur >= desired {
		return rl.Cur, nil
	}
	rl.Cur = desired
	if err := syscall.Setrlimit(syscall.RLIMIT_NOFILE, &rl); err != nil {
		return 0, err
	}
	if err := syscall.Getrlimit(syscall.RLIMIT_NOFILE, &rl); err != nil {
		return desired, nil
	}
	return rl.Cur, nil
}
