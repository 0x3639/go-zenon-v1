package protocol

// Test-only accessors for the external protocol_test package.

// SetTestHookBeforeInsertLock installs fn to run after ApplyBatch's pre-L1
// cooldown scan and Stage-2/3 work, immediately before L1 AcquireInsert(), so
// tests can interleave concurrent importers deterministically. Install it
// before any concurrent ApplyBatch call.
func (rm *ReorgManager) SetTestHookBeforeInsertLock(fn func()) {
	rm.testHookBeforeInsertLock = fn
}

// InFlightImportCount reports how many momentums the active sync session has
// handed to its importer and not yet drained.
func (d *Downloader) InFlightImportCount() int {
	d.mu.Lock()
	defer d.mu.Unlock()
	return len(d.inFlightImportSet)
}
