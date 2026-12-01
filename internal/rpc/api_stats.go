package rpc

import (
	"context"
	"encoding/json"
	"runtime"

	"github.com/0x3639/go-zenon-v1/internal/protocol"
)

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

	d.RegisterMethod("stats.osInfo", func(_ context.Context, raw json.RawMessage) (any, error) {
		if _, err := decodeParams(raw, 0, 0); err != nil {
			return nil, err
		}
		var ms runtime.MemStats
		runtime.ReadMemStats(&ms)
		memFree := uint64(0)
		if ms.Sys > ms.Alloc {
			memFree = ms.Sys - ms.Alloc
		}
		return OSInfoResponse{
			OS:              runtime.GOOS,
			Platform:        runtime.GOOS,
			PlatformFamily:  runtime.GOARCH,
			PlatformVersion: runtime.Version(),
			KernelVersion:   runtime.GOARCH,
			MemoryTotal:     ms.Sys,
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
