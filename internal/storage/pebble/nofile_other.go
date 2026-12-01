//go:build !unix

package pebble

// RaiseNoFileLimit is a no-op on non-Unix platforms that do not expose RLIMIT_NOFILE.
func RaiseNoFileLimit(target uint64) (uint64, error) {
	return target, nil
}
