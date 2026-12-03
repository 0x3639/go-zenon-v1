---
id: embedded-contracts
title: Embedded Contracts
description: Complete reference for all 12 embedded Network of Momentum smart contracts, deterministic VM execution, and consensus quirks.
sidebar_position: 2
---

# Embedded Contracts (`12 / 12`)

All **12 Zenon Network of Momentum embedded contracts** live under `internal/vm/contracts/` and are dispatched by `internal/vm/supervisor` with strict ABI canonical re-pack validation (PR #339), deterministic `FlatOverlay` rollback on failure, and `EmbeddedRefundSpork` refunds.

## Contract Matrix

| # | Contract | Address | Key Methods |
|---:|---|---|---|
| 1 | **Plasma** | `z1qxemdeddedxplasmaxxxxxxxxxxxxxxxxsctrp` | `Fuse`, `CancelFuse`, `SetVariables` (PR #174 `SporkAddress`-governed) |
| 2 | **Pillar** | `z1qxemdeddedxpyllarxxxxxxxxxxxxxxxsy3fmg` | `Register`, `RegisterLegacy`, `Revoke`, `UpdatePillar` (PR #288), `Delegate`, `Undelegate`, `DepositQsr`, `WithdrawQsr`, `CollectReward`, `UpdateEmbeddedPillar` |
| 3 | **Token** | `z1qxemdeddedxt0kenxxxxxxxxxxxxxxxxh9amk0` | `IssueToken`, `Mint`, `Burn`, `UpdateToken` |
| 4 | **Sentinel** | `z1qxemdeddedxsentinelxxxxxxxxxxxxxwy0r2r` | `Register`, `Revoke`, `DepositQsr`, `WithdrawQsr`, `CollectReward` |
| 5 | **Swap** | `z1qxemdeddedxswapxxxxxxxxxxxxxxxxx6g0c8u` | `RetrieveAssets` (`"Zenon secp256k1 signature:"`, double-SHA256, epoch decay) |
| 6 | **Stake** | `z1qxemdeddedxstakexxxxxxxxxxxxxxxxjv8v62` | `Stake` (1–12 months), `Cancel`, `CollectReward` |
| 7 | **Spork** | `z1qxemdeddedxsp0rkxxxxxxxxxxxxxxxx956u48` | `CreateSpork`, `ActivateSpork` (`SporkAddress`-gated) |
| 8 | **Accelerator** | `z1qxemdeddedxaccelerat0rxxxxxxxxxxp4xv22` | `CreateProject`, `AddPhase`, `UpdatePhase`, `Donate`, `VoteByName`, `VoteByProdAddress` |
| 9 | **HTLC** | `z1qxemdeddedxhtlcxxxxxxxxxxxxxxxxxaklxu8` | `Create`, `Unlock` (SHA3-256 & SHA-256), `Reclaim`, `DenyProxyUnlock`, `AllowProxyUnlock` |
| 10 | **PTLC** | `z1qxemdeddedxptlcxxxxxxxxxxxxxxxxx7874p2` | `Create`, `Unlock`, `Reclaim`, `ReclaimWithSignature` (Ed25519, BIP-340 Schnorr, secp256k1, PR #162, PR #216) |
| 11 | **Bridge** | `z1qxemdeddedxbridge///////////////...` (`BridgeContract`) | All **20** active methods: `WrapToken`, `UpdateWrapRequest`, `SetNetwork`, `RemoveNetwork`, `SetTokenPair`, `SetNetworkMetadata`, `RemoveTokenPair`, `Halt`, `Unhalt`, `Emergency`, `ChangeTssECDSAPubKey` (PR #347), `ChangeAdministrator`, `ProposeAdministrator`, `SetAllowKeyGen`, `SetBridgeMetadata`, `UnwrapToken`, `RevokeUnwrapRequest`, `Redeem`, `NominateGuardians`, `SetOrchestratorInfo` |
| 12 | **Liquidity** | `z1qxemdeddedxliquidyxxxxxxxxxxxxxx...` (`LiquidityContract`) | All **15** methods: `Update`, `Donate`, `Fund`, `BurnZnn`, `SetTokenTuple` (PR #210), `LiquidityStake`, `CancelLiquidityStake`, `UnlockLiquidityStakeEntries`, `SetAdditionalReward`, `CollectReward`, `SetIsHalted`, `ChangeAdministrator`, `ProposeAdministrator`, `NominateGuardians`, `Emergency` |

## Shared Security & Determinism Guarantees

- **Strict Canonical ABI Re-Packing (PR #339):** After `DynamicPlasmaSpork`, embedded call payloads with non-canonical padding, aliased dynamic slice offsets (Issue #269), or trailing garbage are rejected deterministically identically to `go-zenon` and `zenon-rs`.
- **Verifier Error Parity:** All **148 canonical sentinel errors** (`74` VM + `74` Verifier) preserve exact validation ordering across all 5 spork-mask combinations.
- **Exhaustive Fuzz & Multi-Node Testing:** Every single contract method above is covered by both native Go coverage-guided fuzzing (`FuzzAll12EmbeddedContractsValidateSend`, 3.81M+ execs) and live Phase 3 brute-force execution in `cmd/mixed-testnet-fuzzer`.
