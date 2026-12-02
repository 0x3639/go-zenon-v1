//go:build darwin

package rpc

import (
	"context"
	"encoding/binary"
	"os/exec"
	"runtime"
	"strings"
	"syscall"
	"time"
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

func readDarwinVMStatAvailable(fallbackPageSize uint64) (uint64, bool) {
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Second)
	defer cancel()

	out, err := exec.CommandContext(ctx, "/usr/bin/vm_stat").Output()
	if err != nil {
		out, err = exec.CommandContext(ctx, "vm_stat").Output()
		if err != nil {
			return 0, false
		}
	}
	return parseDarwinVMStat(string(out), fallbackPageSize)
}

func defaultReadSystemMemory() (total, free uint64) {
	total, ok := sysctlUint64("hw.memsize")
	if !ok || total == 0 {
		return readGoRuntimeMemory()
	}
	pageSize, errPage := syscall.SysctlUint32("hw.pagesize")
	var ps uint64
	if errPage == nil && pageSize > 0 {
		ps = uint64(pageSize)
	}

	// P7-33: report real macOS available memory (free + inactive + speculative
	// pages via stdlib vm_stat) instead of vm.page_free_count alone, falling
	// back to sysctl page counters if vm_stat is unavailable.
	if avail, ok := readDarwinVMStatAvailable(ps); ok {
		if avail > total {
			avail = total
		}
		return total, avail
	}

	freePages, errFree := syscall.SysctlUint32("vm.page_free_count")
	if ps > 0 && errFree == nil {
		free = uint64(freePages) * ps
		if specPages, errSpec := syscall.SysctlUint32("vm.page_speculative_count"); errSpec == nil {
			specBytes := uint64(specPages) * ps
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
