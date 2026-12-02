package rpc

import (
	"context"
	"encoding/json"
	"runtime"
	"sync"
	"time"

	"github.com/0x3639/go-zenon-v1/internal/protocol"
)

const osMemStatsCacheTTL = time.Second

// readMemStats is overridable in package-internal tests to assert exact STW call counts.
var readMemStats = runtime.ReadMemStats

// OSInfoResponse matches stats.osInfo (spec/08 §3.2).
type OSInfoResponse struct {
	OS              string `json:"os"`
	Platform        string `json:"platform"`
	PlatformFamily  string `json:"platformFamily"`
	PlatformVersion string `json:"platformVersion"`
	KernelVersion   string `json:"kernelVersion"`
	MemoryTotal     uint64 `json:"memoryTotal"`
	MemoryFree      uint64 `json:"memoryFree"`
	NumCPU          int    `json:"numCPU"`
	NumGoroutine    int    `json:"numGoroutine"`
}

// SyncInfoResponse matches stats.syncInfo (spec/08 §3.2):
// state: 1=Syncing, 2=SyncDone, 3=NotEnoughPeers.
type SyncInfoResponse struct {
	State         int    `json:"state"`
	CurrentHeight uint64 `json:"currentHeight"`
	TargetHeight  uint64 `json:"targetHeight"`
}

func registerStatsAPI(d *Dispatcher, b *Backend) {
	d.RegisterModule("stats")

	var (
		memMu        sync.Mutex
		cachedTotal  uint64
		cachedFree   uint64
		cachedAt     time.Time
		hasCachedMem bool
	)

	d.RegisterMethod("stats.osInfo", func(_ context.Context, raw json.RawMessage) (any, error) {
		if _, err := decodeParams(raw, 0, 0); err != nil {
			return nil, err
		}
		now := b.clock().Now()
		memMu.Lock()
		if !hasCachedMem || now.Before(cachedAt) || now.Sub(cachedAt) >= osMemStatsCacheTTL {
			var ms runtime.MemStats
			readMemStats(&ms)
			cachedTotal = ms.Sys
			if ms.Sys > ms.Alloc {
				cachedFree = ms.Sys - ms.Alloc
			} else {
				cachedFree = 0
			}
			cachedAt = now
			hasCachedMem = true
		}
		memTotal := cachedTotal
		memFree := cachedFree
		memMu.Unlock()

		return OSInfoResponse{
			OS:              runtime.GOOS,
			Platform:        runtime.GOOS,
			PlatformFamily:  runtime.GOARCH,
			PlatformVersion: runtime.Version(),
			KernelVersion:   runtime.GOARCH,
			MemoryTotal:     memTotal,
			MemoryFree:      memFree,
			NumCPU:          runtime.NumCPU(),
			NumGoroutine:    runtime.NumGoroutine(),
		}, nil
	})

	d.RegisterMethod("stats.processInfo", func(_ context.Context, raw json.RawMessage) (any, error) {
		if _, err := decodeParams(raw, 0, 0); err != nil {
			return nil, err
		}
		info := b.Process
		if info.Version == "" {
			info.Version = "v1.0.0"
		}
		return info, nil
	})

	d.RegisterMethod("stats.networkInfo", func(_ context.Context, raw json.RawMessage) (any, error) {
		if _, err := decodeParams(raw, 0, 0); err != nil {
			return nil, err
		}
		if b.Network != nil {
			info := b.Network.NetworkInfo()
			if info.Peers == nil {
				info.Peers = []PeerNetworkInfo{}
			}
			return info, nil
		}
		return NetworkInfoResponse{
			NumPeers: 0,
			Peers:    []PeerNetworkInfo{},
			Self: PeerNetworkInfo{
				PublicKey: "",
				IP:        "127.0.0.1",
				Name:      "*self*",
			},
		}, nil
	})

	d.RegisterMethod("stats.syncInfo", func(_ context.Context, raw json.RawMessage) (any, error) {
		if _, err := decodeParams(raw, 0, 0); err != nil {
			return nil, err
		}
		if b.Sync != nil {
			si := b.Sync.SyncInfo()
			return SyncInfoResponse{
				State:         si.State,
				CurrentHeight: si.CurrentHeight,
				TargetHeight:  si.TargetHeight,
			}, nil
		}
		var curH uint64
		if b.MomentumPool != nil {
			curH = b.MomentumPool.Height()
		}
		return SyncInfoResponse{
			State:         protocol.SyncStateNotEnoughPeers,
			CurrentHeight: curH,
			TargetHeight:  curH,
		}, nil
	})
}
