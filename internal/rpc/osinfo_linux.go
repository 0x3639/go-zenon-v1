//go:build linux

package rpc

import (
	"os"
	"runtime"
	"strings"
)

func readOSHostInfo() osHostInfo {
	info := osHostInfo{
		OS:       runtime.GOOS,
		Platform: runtime.GOOS,
	}
	if data, err := os.ReadFile("/etc/os-release"); err == nil {
		info.Platform, info.PlatformFamily, info.PlatformVersion = parseOSRelease(string(data))
	} else if data, err := os.ReadFile("/usr/lib/os-release"); err == nil {
		info.Platform, info.PlatformFamily, info.PlatformVersion = parseOSRelease(string(data))
	}
	if info.Platform == "" {
		info.Platform = runtime.GOOS
	}
	if info.PlatformFamily == "" {
		info.PlatformFamily = info.Platform
	}
	if data, err := os.ReadFile("/proc/sys/kernel/osrelease"); err == nil {
		info.KernelVersion = strings.TrimSpace(string(data))
	}
	return info
}

func defaultReadSystemMemory() (total, free uint64) {
	data, err := os.ReadFile("/proc/meminfo")
	if err != nil {
		return readGoRuntimeMemory()
	}
	total, free = parseProcMeminfo(string(data))
	if total == 0 {
		return readGoRuntimeMemory()
	}
	if free > total {
		free = total
	}
	return total, free
}
