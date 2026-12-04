---
id: running-a-node
title: Running a Node
description: Run a go-zenon-v1 Alphanet full node in an isolated Pebble v2 data directory, verify JSON-RPC and WebSocket sync status, and manage graceful SIGINT/SIGTERM shutdown.
sidebar_position: 2
---

# Running a Full Node

`znnd` syncs the Zenon Network of Momentum (`Alphanet`, `chainId = 1`, genesis hash `9e204601...`) from genesis to live tip while verifying every momentum, account block, PoW/plasma proof, embedded contract transition, and `ChangesHash` independently.

:::warning Separate Data Directory Required
`go-zenon-v1` uses **CockroachDB `pebble/v2`** instead of `goleveldb` or `fjall`. **Never** point `znnd` at an existing `go-zenon` or `zenon-rs` data directory — always pass a dedicated `--data` path such as `~/.znn-v1`.
:::

## Quick Launch

```bash
./bin/znnd --data ~/.znn-v1
```

On first start, `znnd`:
1. Acquires an exclusive OS lock on `<DataPath>/.lock` (`flock` on Unix, `LockFileEx` on Windows). The OS releases it when the process exits, even after a crash or kill, so a leftover `.lock` file does not block the next start.
2. Opens the Pebble v2 databases (`nom`, `cache`, `consensus`, `network`, and `libp2p-peerstore`) with `SyncWrites: true` on `nom`.
3. Initializes Alphanet genesis (height `1`) and begins syncing over P2P (`0.0.0.0:35995`).
4. Exposes HTTP JSON-RPC on `127.0.0.1:35997` and WebSocket JSON-RPC on `127.0.0.1:35998`.

## Default Platform Paths & Ports

| Setting | Default |
|---|---|
| Data directory (Linux / Unix) | `$HOME/.znn` |
| Data directory (macOS) | `$HOME/Library/znn` |
| Data directory (Windows) | `%APPDATA%\znn` (fallback `%LOCALAPPDATA%\znn`) |
| P2P listen address | `0.0.0.0:35995` |
| HTTP JSON-RPC | `127.0.0.1:35997` |
| WebSocket JSON-RPC | `127.0.0.1:35998` |

## Checking Sync Progress & Health

Query sync progress and the frontier momentum over HTTP JSON-RPC:

```bash
# Sync state and current vs target height
curl -s http://127.0.0.1:35997 \
  -H 'Content-Type: application/json' \
  -d '{"jsonrpc":"2.0","id":1,"method":"stats.syncInfo","params":[]}'

# Current frontier momentum
curl -s http://127.0.0.1:35997 \
  -H 'Content-Type: application/json' \
  -d '{"jsonrpc":"2.0","id":2,"method":"ledger.getFrontierMomentum","params":[]}'

# Connected peers
curl -s http://127.0.0.1:35997 \
  -H 'Content-Type: application/json' \
  -d '{"jsonrpc":"2.0","id":3,"method":"stats.networkInfo","params":[]}'
```

## Live Profiling & Graceful Shutdown

- Pass `--pprof` (default `127.0.0.1:6060`) to inspect goroutines, heap profiles, or CPU flamegraphs without recompiling.
- Send a single `SIGINT` or `SIGTERM` for ordered reverse-topological shutdown (`Pillar → RPC (5s drain) → Protocol/P2P → Consensus → Wallet → Chain/Pebble → SharedCache → RingLogger → flock`).
- Sending a second `SIGINT`/`SIGTERM` forces immediate exit (`os.Exit(1)`). Because canonical `nom` commits run with `SyncWrites: true`, committed momentums remain intact across forced exits and `SIGKILL`.
