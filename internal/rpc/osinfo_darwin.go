//go:build darwin

package rpc

import (
	"encoding/binary"
	"runtime"
	"strings"
	"syscall"
)

func sysctlUint64(name string) (uint64, bool) {
	raw, err := syscall.Sysctl(name)
	if err != nil {
		return 0, false
	}
	// syscall.Sysctl strips at most one trailing NUL byte from the kernel
	// buffer, so an 8-byte little-endian uint64 with high byte 0x00 returns 7 bytes.
	if len(raw) != 7 && len(raw) != 8 {
		return 0, false
	}
	var buf [8]byte
	copy(buf[:], raw)
	return binary.LittleEndian.Uint64(buf[:]), true
}

func readOSHostInfo() osHostInfo {
	platformVersion, _ := syscall.Sysctl("kern.osproductversion")
	kernelVersion, _ := syscall.Sysctl("kern.osrelease")
	return osHostInfo{
		OS:              runtime.GOOS,
		Platform:        "darwin",
		PlatformFamily:  "Standalone Workstation",
		PlatformVersion: strings.TrimSpace(platformVersion),
		KernelVersion:   strings.TrimSpace(kernelVersion),
	}
}

func defaultReadSystemMemory() (total, free uint64) {
	total, ok := sysctlUint64("hw.memsize")
	if !ok || total == 0 {
		return readGoRuntimeMemory()
	}
	pageSize, errPage := syscall.SysctlUint32("hw.pagesize")
	freePages, errFree := syscall.SysctlUint32("vm.page_free_count")
	if errPage == nil && errFree == nil && pageSize > 0 {
		free = uint64(freePages) * uint64(pageSize)
		if specPages, errSpec := syscall.SysctlUint32("vm.page_speculative_count"); errSpec == nil {
			specBytes := uint64(specPages) * uint64(pageSize)
			if free <= total && specBytes <= total-free {
				free += specBytes
			}
		}
		if free > total {
			free = total
		}
	}
	return total, free
}
