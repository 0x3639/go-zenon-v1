---
id: bend-formal-verification
title: Bend 2.0.40 Formal Verification
description: Six-step Bend 2.0.40 and Lean 4.34.0 formal verification pipeline covering 11 protocol suites, 300 universal laws, 1,662 proofs/lemmas, 195 witnessed mutants, and 48 Go overlay fault checks.
sidebar_position: 1
---

# Bend 2.0.40 + Lean 4.34.0 Formal Verification

`go-zenon-v1` integrates an end-to-end **6-step formal verification pipeline** in [`test/bend/`](https://github.com/0x3639/go-zenon-v1/tree/main/test/bend) covering **11 protocol rule suites**, **300 universal laws**, **1,662 constructive Bend 2 proofs/lemmas**, **195 witnessed model mutants**, and **48 compile-time Go `-overlay` fault-injection checks**.

## The 6-Step Verification Pipeline (`test/bend/run.sh`)

| Step | Mechanism | What It Proves |
|---:|---|---|
| **0** | Version Pin & Escape-Hatch Audit | Verifies exact `bend 2.0.40` in runtime & verdict images; forbids any `@unsafe` or `?TODO` across all `.bend` files |
| **1** | Bend Typechecker (`--check-only`) | Checks all `PROOF.bend` files across all 11 suites + `common/arith.bend` (`ALL PROOFS CHECK`) |
| **2** | Offline Lean 4.34.0 Kernel (`--verdict`) | Independently re-verifies every proof inside `go-zenon-bend:2.0.40-verdict` with `--network none` and `:ro` bind mount |
| **3** | Witnessed Model Mutants (`mutants.py`) | Applies **195** semantic mutations to `model.bend` and confirms every mutant breaks `PROOF.bend` AND flips `witness.bend` (`195/195` caught) |
| **4** | Go Differential Traces (`-tags bendrules`) | Executes Bend-generated deterministic & randomized traces directly against `go-zenon-v1`'s real Go packages (`580` scenarios, `10,793` steps, `0` diffs) |
| **5** | Compile-Time Fault Injection (`node_faults.py`) | Uses `go test -overlay` to inject **48** real bugs into `go-zenon-v1` without shipping a single line of fault-injection code in production binaries (`48/48` caught) |
| **6** | Optional Sharded Exhaustive BFS (`DEPTH=1..4`) | Exhaustively enumerates bounded state-machine traces across `SHARDS` workers |

## All 11 Formal Suites

| Suite | Laws | Focus Area | Go Differential Driver |
|---|---:|---|---|
| `arith_abi` | 18 | `Uint256` limb arithmetic, `TruncDiv` vs `FloorDiv`, canonical Zenon ABI re-pack | `arith_abi_test.go` |
| `storage_overlay` | 24 | `FlatOverlay` checkpoint/undo, `VersionedStore` MVCC & `PopTo`, `HotStateCache` rewind | `storage_overlay_test.go` |
| `plasma` | 54 | Dynamic Plasma pricing, Euclidean step-down, fusion attribution, PoW legacy boundary | `plasma_test.go` |
| `pool_recency` | 20 | `AccountPool` S-7/S-7b acknowledgment recency, auto-pruning on commit | `pool_recency_test.go` |
| `elections_index` | 22 | `DelegationIndex` incremental equivalence to full scan, election weights | `elections_index_test.go` |
| `ledger` | 20 | Account-chain conservation, send/receive linking, double-receive prevention | `ledger_test.go` |
| `rewards` | 53 | Epoch emissions, Pillar two-pool split, `EpochRewardTermsSpork`, Sentinel/Stake rewards | `rewards_test.go` |
| `escrow` | 33 | HTLC & PTLC create/unlock/reclaim state machines, expiry & `ReclaimLock` | `escrow_test.go` |
| `bridge_swap` | 22 | Bridge wrap/unwrap/redeem/halt invariants & Swap decay/claim conservation | `bridge_swap_test.go` |
| `sync_reorg` | 18 | 30-block competing-fork selection, rollback atomicity, peer quarantine rules | `sync_reorg_test.go` |
| `selector_rpc` | 16 | Pillar `ContentSelector` deadline/ordering invariants & RPC paging boundaries | `selector_rpc_test.go` |
| **Total** | **300** | **1,662 `PROOF.bend` defs · 195 witnessed mutants · 48 Go `-overlay` faults** | **11 Go drivers** |

## Running Locally

```bash
# Fast Go differential trace gate (~6 seconds, no Docker required)
go test -tags bendrules -count=1 ./test/bend/...

# Build pinned Docker images and run the complete 6-step pipeline
docker build -t go-zenon-bend:2.0.40 -f test/bend/Dockerfile test/bend
docker build -t go-zenon-bend:2.0.40-verdict -f test/bend/Dockerfile.verdict test/bend
BEND_MODE=docker VERDICT=1 test/bend/run.sh
```
