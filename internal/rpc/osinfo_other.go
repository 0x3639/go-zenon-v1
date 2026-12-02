//go:build !darwin && !linux

package rpc

import "runtime"

func readOSHostInfo() osHostInfo {
	return osHostInfo{
		OS:              runtime.GOOS,
		Platform:        runtime.GOOS,
		PlatformFamily:  runtime.GOARCH,
		PlatformVersion: runtime.Version(),
		KernelVersion:   runtime.GOARCH,
	}
}

func defaultReadSystemMemory() (total, free uint64) {
	return readGoRuntimeMemory()
}
