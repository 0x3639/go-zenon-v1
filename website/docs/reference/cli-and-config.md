---
id: cli-and-config
title: CLI, Config & libznn FFI
description: Complete znnd CLI flags, config.json schema, environment isolation rules, and libznn C-ABI shared library functions for Dart and Syrius integration.
sidebar_position: 3
---

# CLI, Configuration & `libznn` C-ABI

## `znnd` Command-Line Interface

```bash
znnd [FLAGS] [version | license | help [topic]]
```

| Flag | Default | Description |
|---|---|---|
| `--config <FILE>` | `<DataPath>/config.json` | Explicit path to `config.json` |
| `--data <DIR>` | Platform default (`~/.znn`, `~/Library/znn`, `%APPDATA%\znn`) | Node data directory (Pebble v2 DBs) |
| `--wallet <DIR>` | `<DataPath>/wallet` | Wallet keyfiles directory |
| `--genesis <FILE>` | Embedded Alphanet genesis | Override genesis with a custom `genesis.json` |
| `--name <NAME>` | `"zenon"` | Advertised node name |
| `--host <ADDR>` | `0.0.0.0` | P2P listen address |
| `--port <PORT>` | `35995` | P2P listen port |
| `--max-peers <N>` | `60` | Maximum connected P2P peers (`0` disables P2P) |
| `--max-pending-peers <N>` | `20` | Maximum pending inbound P2P handshakes |
| `--http` | `true` | Enable HTTP JSON-RPC server |
| `--http-addr <ADDR>` | `127.0.0.1` | HTTP JSON-RPC listen host |
| `--http-port <PORT>` | `35997` | HTTP JSON-RPC listen port |
| `--ws` | `true` | Enable WebSocket JSON-RPC server |
| `--ws-addr <ADDR>` | `127.0.0.1` | WebSocket JSON-RPC listen host |
| `--ws-port <PORT>` | `35998` | WebSocket JSON-RPC listen port |
| `--loglevel <LVL>` | `info` | Log level (`crit`, `error`, `warn`, `info`, `debug`, `trace`) |
| `--pprof` | `false` | Enable `net/http/pprof` diagnostics server |
| `--pprof.addr <ADDR>` | `127.0.0.1` | `pprof` bind host |
| `--pprof.port <PORT>` | `6060` | `pprof` bind port |
| `--version`, `-v` | — | Print `znnd version <Version> (commit <Commit>)` and exit |
| `--help`, `-h` | — | Print CLI usage help and exit |

Explicit CLI flags override only the fields passed on the command line (`IsSet` discipline), preserving all other settings from `config.json`.

## Helper Binaries

| Binary | Package | Purpose |
|---|---|---|
| `devnet-keygen` | `cmd/devnet-keygen` | Generates deterministic Argon2id keyfiles and Pillar keys for local devnets |
| `genesishash` | `cmd/genesishash` | Computes the canonical height-1 genesis momentum hash for any `genesis.json` |
| `mixed-testnet-fuzzer` | `cmd/mixed-testnet-fuzzer` | Runs the 10-phase 6-node mixed-validator adversarial fuzzing suite |

## `libznn` C-ABI Shared Library (`cmd/libznn`)

Built with `CGO_ENABLED=1 go build -buildmode=c-shared ./cmd/libznn`, `libznn` exports three non-blocking C functions for embedded wallet/desktop integration (such as Syrius) without ever calling `os.Exit`:

```c
// Start a Zenon full node using the platform default configuration.
void RunNode(void);

// Overlay configJSON onto defaults and start non-blockingly.
// Returns 0 on success, 1 on NULL/empty/invalid JSON, already-running, or startup error.
int RunNodeWithConfig(const char* configJSON);

// Gracefully stop the active node, blocking until full teardown completes
// and printing "znnd successfully stopped\n". Safe idempotent no-op if stopped.
void StopNode(void);
```
