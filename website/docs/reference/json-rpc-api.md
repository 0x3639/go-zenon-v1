---
id: json-rpc-api
title: JSON-RPC & WebSocket API
description: Complete HTTP (35997) and WebSocket (35998) JSON-RPC 2.0 API reference across all 15 namespaces, 78 methods, subscriptions, and DoS limits.
sidebar_position: 1
---

# JSON-RPC & WebSocket API

`znnd` exposes the full Zenon Network of Momentum **JSON-RPC 2.0** API across **15 namespaces and 78 methods** over HTTP (`127.0.0.1:35997`) and WebSocket (`127.0.0.1:35998`).

## Quick Examples

```bash
# Frontier momentum
curl -s http://127.0.0.1:35997 \
  -H 'Content-Type: application/json' \
  -d '{"jsonrpc":"2.0","id":1,"method":"ledger.getFrontierMomentum","params":[]}'

# Account balances & frontier height
curl -s http://127.0.0.1:35997 \
  -H 'Content-Type: application/json' \
  -d '{"jsonrpc":"2.0","id":2,"method":"ledger.getAccountInfoByAddress","params":["z1qqjnwjjpnue8xmmpanz6csze6tcmtzzdtfsww7"]}'

# All active Pillars
curl -s http://127.0.0.1:35997 \
  -H 'Content-Type: application/json' \
  -d '{"jsonrpc":"2.0","id":3,"method":"embedded.pillar.getAll","params":[0,50]}'
```

## Namespace Reference

| Namespace | Representative Methods |
|---|---|
| `ledger` | `publishRawTransaction`, `getUnconfirmedBlocksByAddress`, `getUnreceivedBlocksByAddress`, `getFrontierAccountBlock`, `getAccountBlockByHash`, `getAccountBlocksByHeight`, `getAccountBlocksByPage`, `getAccountInfoByAddress`, `getFrontierMomentum`, `getMomentumBeforeTime`, `getMomentumByHash`, `getMomentumsByHeight`, `getMomentumsByPage`, `getDetailedMomentumsByHeight`, `subscribe` / `unsubscribe` (WS) |
| `stats` | `syncInfo`, `networkInfo`, `osInfo`, `processInfo`, `runtimeInfo`, `extraData` |
| `embedded.plasma` | `get`, `getEntriesByAddress`, `getRequiredPoWForAccountBlock` |
| `embedded.pillar` | `getQsrRegistrationCost`, `getAll`, `getByOwner`, `getByName`, `checkNameAvailability`, `getDelegatedPillar`, `getDepositedQsr`, `getUncollectedReward`, `getFrontierRewardByPage` |
| `embedded.token` | `getAll`, `getByOwner`, `getByZts` |
| `embedded.sentinel` | `getAllActive`, `getByOwner`, `getDepositedQsr`, `getUncollectedReward`, `getFrontierRewardByPage` |
| `embedded.stake` | `getEntriesByAddress`, `getUncollectedReward`, `getFrontierRewardByPage` |
| `embedded.swap` | `getAssetsByKeyIdHash`, `getAssets` (with live epoch decay), `getLegacyPillars` |
| `embedded.spork` | `getAll` |
| `embedded.accelerator` | `getAll`, `getProjectById`, `getPhaseById`, `getPillarVotes`, `getVoteBreakdown` |
| `embedded.htlc` | `getById`, `getProxyUnlockStatus` |
| `embedded.ptlc` | `getById` |
| `embedded.bridge` | `getBridgeInfo`, `getOrchestratorInfo`, `getNetworkInfo`, `getAllNetworks`, `getWrapTokenRequestById`, `getAllWrapTokenRequests`, `getAllWrapTokenRequestsByToAddress`, `getAllWrapTokenRequestsByToAddressNetworkClassAndChainId`, `getAllUnsignedWrapTokenRequests`, `getUnwrapTokenRequestByHashAndLog`, `getAllUnwrapTokenRequests`, `getAllUnwrapTokenRequestsByToAddress`, `getSecurityInfo`, `getTimeChallengesInfo`, `getFeeTokenPair` |
| `embedded.liquidity` | `getLiquidityInfo`, `getLiquidityStakeEntriesByAddress`, `getUncollectedReward`, `getFrontierRewardByPage`, `getSecurityInfo`, `getTimeChallengesInfo` |

## WebSocket Subscriptions (`ledger.subscribe`)

Connect to `ws://127.0.0.1:35998` and subscribe to real-time streams:

```json
{"jsonrpc":"2.0","id":1,"method":"ledger.subscribe","params":["momentums"]}
```

Supported topics:
- `["momentums"]`
- `["allAccountBlocks"]`
- `["accountBlocksByAddress", "<z1...>"]`
- `["unreceivedAccountBlocksByAddress", "<z1...>"]`

## Hardened Server Limits

| Limit | Default |
|---|---|
| Max concurrent HTTP requests | `256` |
| Max HTTP / WS connections | `1,024` each |
| Max batch response size | `25 MiB` |
| Max concurrent calls per WS conn | `64` |
| Max subscriptions per WS conn / global | `64` / `4,096` |
| Graceful shutdown drain window | `5s` |
