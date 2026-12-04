package protocol

// SetBeforeReorgPruneHook installs fn on rm to run under L1 immediately before
// the post-reorg AccountPool prune pass, so tests can stage pool state that
// only that pass can observe. Not safe to call while rm is in use.
func SetBeforeReorgPruneHook(rm *ReorgManager, fn func()) {
	rm.beforeReorgPrune = fn
}
