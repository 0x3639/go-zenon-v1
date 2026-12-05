# 08 — P2P Transports, Sync Pipeline, Pillar Producer, Complete JSON-RPC 2.0 Surface, `config.json`, CLI & `libznn`

This document specifies Layers 2, 7, 8, and 9 (`internal/p2p`, `internal/protocol`, `internal/pillar`, `internal/rpc`, `internal/node`, and `cmd/*`): Legacy DevP2P + Modern `libp2p` + Live `Libp2pSpork` Switcher, all 12 Mainnet `DefaultSeeders`, `"eth"/61` wire messages (`0x10..0x18`), Downloader/Fetcher/Quarantine/Reorg rules, Pillar `ContentSelector` & auto-updater, **all 15 JSON-RPC namespaces & all 78 methods with exact parameters and JSON schemas**, `config.json`, CLI binaries (`znnd`, `devnet-keygen`, `genesishash`), and `libznn` C-ABI FFI.

---

## 1. P2P Networking Layer (`internal/p2p`)

### 1.1 Shared Node Identity, Disconnect Reasons & All 12 Mainnet `DefaultSeeders`
- **Defaults**: `DefaultNodeName = "znn-node"`, `ListenHost = "0.0.0.0"`, `ListenPort = 35995`, `HTTPPort = 35997`, `WSPort = 35998`, `MinPeers = 8`, `MinConnectedPeers = 16`, `MaxPeers = 60`, `MaxPendingPeers = 10`, `DefaultBootstrapPeers = []`.
- **Node Identity (`<DataPath>/network-private-key`)**: 64-char ASCII hex 32-byte `secp256k1` scalar (`0600`). Shared across Legacy DevP2P (`NodeID = uncompressed_XY[64]`) and Modern `libp2p` (`Secp256k1PrivateKey` $\to$ identity multihash `peer.ID`).
- **Base Disconnect Codes (`discMsg = 0x01`, RLP `[reason]`)**: `0x00` `DiscRequested`, `0x01` `DiscNetworkError`, `0x02` `DiscProtocolError`, `0x03` `DiscUselessPeer`, `0x04` `DiscTooManyPeers`, `0x05` `DiscAlreadyConnected`, `0x06` `DiscIncompatibleVersion`, `0x07` `DiscInvalidIdentity`, `0x08` `DiscQuitting`, `0x09` `DiscUnexpectedIdentity`, `0x0a` `DiscSelf`, `0x0b` `DiscReadTimeout`, **`0x0c` (`12`) `DiscSubprotocolError`** *(NOT `0x10`!)*.
- **All 12 Mainnet `DefaultSeeders`**:
  1. `enode://142031953ebc6209604418654b3bd0c7ba61ffb588eba6ab717bc4f3234b9c05846126310afaa6ac1633b076e76cd160106f23e5200597cee2cabfb93068c709@178.18.250.224:35995`
  2. `enode://895a7ad858af86a0f85578d549a41b35b8565da2833a3731e6605f2efbc90c08d7a12d44f808729d703ef14f99034e57c7261d1808a021810316ecd5b9153410@135.148.121.53:35995`
  3. `enode://11c31b91530e839225803adf857a027edb9dd9f61217e58231335bb0d4d6c2dcdc0e03f8d60017ac19493b8aae2cefcc430c26a463142d372df9cb45f22461a2@161.97.106.183:35995`
  4. `enode://0c5213f89c748aab5c39e63bdc65bd97bf446a5229e640086e2784217d24731d78ab53ee5316619dc4299ab759304c5859272d35cfab74fd9106753e0db3d14e@135.148.32.194:35995`
  5. `enode://8da3624a825e9cc3536c6065f06f0dd38c4703bf32299f171a1d0e69d249c887220b875e1a82a38f8ecb37971d6c6d7741889abe942a1ddef75ac9dce3aa0575@62.171.148.56:35995`
  6. `enode://db3de09472c37eb7ce6a73e161705534719cc59e589873950d187b301ed66232a47508167a97e2ea938c64a36b15ff6465ac912f84a8f817e69da975dd927100@167.99.45.34:35995`
  7. `enode://916aa48165071bf1e86bc4bca272c86e092e981d210b3d7a29b099bdbda1aec362f7e085e603c3ae6a25833b44000519658e8aaa72c9ad13477a2a548ebb62ad@167.99.47.146:35995`
  8. `enode://e65a83e5c4b3976f80b60ce39cb461fbfffa00b3d7390c654e30816713e6567e907aeb75c59130fb4369879ad6e072ff507cd7fe4a020c8ac6732ed61024915c@178.18.250.182:35995`
  9. `enode://2155ec9ee05593174451fa0109224f590b039811748274ea754eff2d541c6831cec4c4ab33184e0482e249c245707f88c2588722ca329556f19bfbaf8560be72@5.9.153.75:35995`
  10. `enode://0316e6152bed5773850c72a79a8eed9c4dd72966d6f5101e860fa73da6c9a064701964cf3e0a09420a60c38000497af4c43c0e1374bfe5120dee0180f7bc30ed@51.81.209.53:35995`
  11. `enode://a0cd4a6f5dc207a00e04ab115f2c76aeb7a09059a4b0a25906734e5f094d847436fc500f809ccf32df471a2cfed62e9be7b446b21abd971312bb9e176c548dd8@135.148.149.29:35995`
  12. `enode://58fd515a50e3b9b68322a87ad3b262ca74441e1dd41012aa851f82d76159fab1d071c78c993e2be9d50f86bd4dd951e779df58d5b19d3631c75087bf1fba475e@178.18.251.111:35995`

### 1.2 Legacy DevP2P (`Discovery v4` UDP + Pre-EIP-8 `RLPx` TCP)
- **`enode://` Parsing (PR #353)**: Check `url.Parse` error **before** `u.Scheme != "enode"`; require 128-hex on-curve `NodeID` ($0 < X, Y < p$), literal IP via `net.ParseIP` (no DNS, no IPv6 `%zone`), `uint16` `tcp_port`, optional `?discport=<uint16>`.
- **Discovery v4 UDP (`98..1280` B, Legacy `Keccak-256`)**: `mac[32] = Keccak256(sig || ptype || RLP(req))` || `sig[65]` || `ptype[1]` || `RLP(req)`. Packets (`Version = 4`, `expiration = 20s`, `respTimeout = 500ms`): `0x01` `ping [Version, From, To, Exp]`, `0x02` `pong [To, ReplyTok, Exp]`, `0x03` `findnode [Target[64], Exp]` (**requires prior `ping->pong` bond in `nodeDB`**!), `0x04` `neighbors [Nodes, Exp]` (`<= 12`/datagram, `16`/bucket, `alpha = 3`, `Keccak256(NodeID)` XOR distance, `maxInboundBonds = 64`, `maxBondingPingPongs = 16`). `nodeDB` (`<DataPath>/network`): `"version" -> ZigZagVarint(4)`, `"n:" || id[64] || ":discover"`, `:lastping`, `:lastpong`, `:findfail` (`>= 5` evicts; `24h` expiry except unbonded seeds).
- **RLPx TCP (`ECIES_AES128_SHA256`, Fixed Pre-EIP-8 Handshake)**:
  - `ECIES`: `0x04 || R_pub[64] || iv[16] || AES128_CTR(Ke, iv, pt) || HMAC_SHA256(Km, iv || C)` (`K = SHA256(0x00000001 || ECDH_X)`, `Ke = K[0:16]`, `Km = SHA256(K[16:32])`).
  - `authMsg` (`194B` pt $\to$ `307B` wire): `sig[65] (over ECDH_static XOR initNonce) || Keccak256(init_rand_pub[64])[32] || init_static_pub[64] || initNonce[32] || 0x00`.
  - `authResp` (`97B` pt $\to$ `210B` wire): `resp_rand_pub[64] || respNonce[32] || 0x00`.
  - **Hybrid KDF + MAC**: Secrets via **Legacy `Keccak-256`** (`shared = Keccak256(ecdhe || Keccak256(respNonce || initNonce))`, `aesSecret = Keccak256(ecdhe || shared)`, `macSecret = Keccak256(ecdhe || aesSecret)`); running `egressMAC`/`ingressMAC` via **FIPS-202 `SHA3-256`** (`mac1` seeded with `(macSecret XOR respNonce) || encAuthMsg`, `mac2` with `(macSecret XOR initNonce) || encAuthResp`).
  - Frame: `encHeader[16] (be_u24(fsize) || 0xc2 0x80 0x80 || 0x00*10) || headerMAC[16] || encBody[rsize] || frameMAC[16]` (**uncompressed raw RLP**, `handshakeFrameSize = 2,057`, post-handshake `maxFrameSize = 10,485,769`, `readTimeout = 30s`, `writeTimeout = 20s`, `pingInterval = 15s`). Base `handshakeMsg` (`0x00`): `[4, Name, [["eth", 61]], ListenPort, ID[64]]`.
  - **Handshake budget & inbound admission (LUP-177)**: one total `handshakeTimeout = 5s` deadline covers `authMsg`/`authResp` **and** the base `handshakeMsg` exchange, inbound and outbound (go-zenon parity); the per-frame `readTimeout`/`writeTimeout` apply only after `checkPeer` admits the peer. Inbound handshakes are capped globally at `MaxPendingPeers` (`50`, go-zenon `maxAcceptConns`, when `0`). The accept loop never blocks on that cap: when every slot is busy, up to `MaxPendingPeers` more accepted connections wait in a bounded queue (closed at once when it is full too, and closed by `Stop`), and the `5s` budget is measured from `Accept`, so time spent queued counts against it. Each source IPv4 address or IPv6 `/64` may hold at most `2` pending handshakes, running or queued (clamped to `MaxPendingPeers/2`, minimum `1`); only loopback (`127.0.0.0/8`, `::1`) is exempt, unless `EnforceLoopbackIPCap`, while private (RFC 1918, `fc00::/7`) and link-local sources are counted like public ones. Connections over that cap are closed at once, even while the pool is saturated. Reserving capacity across origins requires `MaxPendingPeers >= 2`: with `1`, a single source may hold the only slot. A peer releases its pending slot as soon as it is admitted.

### 1.3 Modern `libp2p` & Live `Libp2pSpork` Switcher
- **Stack**: TCP + Noise XX (`/noise`) + Yamux (`/yamux/1.0.0`) + Kademlia Server DHT (`/znn/kad/1.0.0`, `BucketSize = 16`, providers/values disabled). Legacy `"enode://..."` entries in `BootstrapPeers` warn and skip without aborting boot.
- **Stream `/znn/eth/1`**: `be_u32(msgCode) || be_u32(payloadLen <= 10,485,760) || raw_RLP`, running the identical base `handshakeMsg` (`0x00`, verifying `phs.ID == nodeIDFromPeerID(remotePeer) != selfID`), `discMsg` (`0x01`), `ping`/`pong` (`0x02`/`0x03`), and `"eth"/61` (`0x10..0x18`).
- **Inbound Origin Diversity & `peerDB`**: `reservedOutbound = min(MinConnectedPeers, MaxPeers/2)` (`16`), `maxInbound = 44`, `maxInboundPerOrigin = max(maxInbound/4, 2)` (`11`) across `/16` IPv4, `/48` IPv6, `"relayed"`, `"unobserved"` (bootstrap/private/loopback exempt). 6to4 (`2002::/16`, IPv4 in bytes `2..5`) and Teredo (`2001:0::/32`, client IPv4 = bytes `12..15` XOR `0xff`) sources are grouped into the `/16` of that tunneled IPv4, not a `/48`, so one IPv4 `/16` cannot fan out into `65,536` IPv6 groups. Address-based exemption is decided only by the outer IPv6 address, so the embedded IPv4 never grants an address-based exemption; configured bootstrap identities are still exempt by identity. `peerDB` (`<DataPath>/network/libp2p-peerstore`): `peer.ID` $\to$ `{v:1, addrs, lastSeen, failCount<=16, firstSeen, origin}`, `<= 2,000` records, round-robin origin `seeds(n)`, two-tier eviction (youngest newcomers `< 24h` first, then largest origin group oldest-seen). Exponential dial backoff `5s..5m` with `±30%` jitter.
- **Live Switcher (`"auto" | "libp2p" | "legacy"`)**: Polls `IsSporkActive(Libp2pSpork)` every `1s`; stops `legacy.Server` outside `mu` and starts `libp2p.Server` with `1s..60s` retry backoff without interrupting JSON-RPC.

---

## 2. `"eth"/61` Subprotocol, Sync, Reorg & Pillar Producer (`internal/protocol`, `internal/pillar`)

### 2.1 `"eth"/61` Wire Messages (`0x10..0x18`, Max `10 MiB`)
- `0x10` `StatusMsg`: `[61, ChainId: u32, TD: u64(Height), CurrentBlock: Hash, GenesisBlock: Hash]` (`5s` simultaneous exchange).
- `0x11` `NewBlockHashesMsg`: `[Hash, ...]`.
- `0x12` `TxMsg`: `[AccountBlock, ...]` (skips committed, skips `ContractSend (4)`, skips contract blocks with `frontier.Height - MA.Height >= 360`).
- `0x13` `GetBlockHashesMsg`: `[Hash, Amount: u64]` (`<= 512`, walks canonical chain backwards ending at and **including** `Origin`, returning hashes in **oldest-first ascending** height order `[..., prev, Origin]`; charges `1 + Amount` lookups + `len*33` bytes).
- `0x14` `BlockHashesMsg`: `[Hash, ...]`.
- `0x15` `GetBlocksMsg`: `[Hash, ...]` (reads `<= 256` hashes, `1` base + `1`/unique + `7`/miss; replies up to `128` blocks or `> 2,097,152` B `SoftResponseLimit` checked *after* append, stopping immediately after emitting genesis height-1).
- `0x16` `BlocksMsg`: `[DetailedMomentum, ...]` (**Genesis Height-1 strips `Content = []` and `AccountBlocks = []` on wire!**).
- `0x17` `NewBlockMsg`: `[Momentum, [AccountBlock, ...]]` (admitted when `SyncDone` or direct child of head, max `1` child/peer/head, cap `1024`).
- `0x18` `GetBlockHashesFromNumberMsg`: `[Number: u64, Amount: u64]` (`<= 512`, returns existing canonical hashes in `[Number, Number+Amount-1]` without coercing `0 -> 1` in canonical **newest-first descending** height order `[top, ..., bottom]`, except `(Number == 0, Amount == 1)` which returns the newest `min(frontierHeight, 512)` hashes newest-first, identical to `(max(1, F-511), 512)`).

### 2.2 Budgets, Downloader, Quarantine & 30-Block Reorg Rules
- **`requestBudget`**: Lookup (`8,192/s`, burst `32,768`, miss cost `8`) + Reply bytes (`16 MiB/s`, burst `64 MiB`).
- **`broadcastQueue`**: `1,024` msgs / `16 MiB` (`TxMsg` overflow disconnects `DiscUselessPeer`; momentum overflow drops without marking hash known). `BroadcastMomentum(propagate=true)` sends `NewBlockMsg` to $\min(N, 10 + \lfloor\sqrt{N-10}\rfloor)$ peers and `NewBlockHashesMsg` to the rest.
- **`Downloader` & `ReadyToProduce`**: `maxQueuedHashes = 262,144`, `blockCacheLimit = 4,096` (throttles at `2,048`), `maxBlockProcess = 256`, `hashTTL = 5s`, `blockSoftTTL = 3s`, `blockHardTTL = 9s`, `stallTimeout = 36s`, `unproductivePeerBackoff = 1m` + fair `turn` rotation. `ReadyToProduce()` turns `true` after `producerStallWindow = 60s` of zero canonical import progress even if peers advertise higher `TD`.
- **Reorg & Quarantine**: **`maxSideChainRollback = 30`** (`> 30` $\implies$ `ErrBatchMisplaced`); **strict longest-chain `batchTail.Height > ourFrontier.Height`** (`<=` $\implies$ `ErrBatchInconclusive`). Pre-validates contiguity, `rejectedCandidates` (`4,096` cap, `1h` TTL), `verifier.Momentum`, and `VerifyMomentumProducerAt(forkTarget, sideHead)` (`*SideChainRejected` quarantines `OriginPeer` for `1h`, cap `1,024`). Restores canonical chain + `AccountPool` snapshot if mid-batch import fails before surpassing old height. Far-embedded-ack (`>= 360`) triggers `30s` `ImportDeferredError` cooldown (`embeddedReceiveCache = 128` entries, `<= 64 KiB`).

### 2.3 Pillar Producer & `ContentSelector`
- **Slot Worker**: `EndTime - 250ms` hard stop; a built momentum is **committed locally only if `now <= StartTime + 3s`** (and `now < EndTime - 250ms`). Slot eligibility is checked against `now` before acquiring the chain-insert lock (`L1`), again after acquiring it, and re-read under `L1` immediately before the commit; `L1` covers the build, the eligibility checks, and the commit. A build that finishes later is dropped **without** being inserted into the local chain (never commit-then-suppress, which would self-fork the producer onto an unbroadcast block). Chain-event notification and the P2P broadcast follow after `L1` is released, and every committed own momentum is handed to the broadcaster even if the cutoff passes during notification (`ProduceResult.Broadcasted` records that broadcast attempt when a broadcaster is configured; the protocol manager may have zero eligible peers). Loops auto-receives over all 12 contracts, then schedules `Update()` on `[Pillar, Stake, Sentinel, Liquidity, Accelerator]` (`floor = ceil(base * NextFusionPrice / 1000)`, `desired = 2 * floor`, replacing lowest underpriced uncommitted coinbase update).
- **`ContentSelector`**: Budgets: wire `8,384,512` B (`289` B base + `len(RLP(b)) + 67`), Protobuf `8,388,608` B, `MaxUserPlasma`, `MaxContractBlocks = MaxBase / 52,500`, `MaxAccountBlocks = MaxBase / 21,000` (`100` pre-DP). Phase 1 packs embedded contracts (atomic `[ContractSend..., ContractReceive]` batches); Phase 2 runs max-heap K-way merge over user addresses (`HigherPrice` $\to$ **larger `Hash`** $\to$ group index). Any failed block sets `skippedAddresses[addr] = true` (skipping higher heights of `addr` while continuing other addresses).

---

## 3. Complete JSON-RPC 2.0 Surface: All 15 Namespaces & All 78 Methods (`internal/rpc`)

### 3.1 Server Limits & JSON Serialization Quirks
- **HTTP (`127.0.0.1:35997`)**: Read/Write `30s`, Idle `120s`, Max body `5 MiB` (`413`), `256` max concurrent requests (`503` + `-32005`), `1,024` TCP conns, `Vhosts = ["localhost"]` (IPs & empty `Host` pass), `gzip`, empty `GET /` $\to$ `200 OK`.
- **WebSocket (`127.0.0.1:35998`)**: Max frame `15 MiB`, `60s` ping, `64` calls/conn, `256` max concurrent calls across all WS conns (`MaxConcurrentWSRequests`), `64` subs/conn, `4,096` subs global, `1,024` TCP conns, `MaxWSConnectionsPerIP` (`429`).
  - **Call admission**: the read loop first reserves one of the conn's `256` reply-queue slots, then takes a per-conn slot and a global slot within one shared `500ms` backpressure window (`-32005` on timeout). A client that stops reading stalls only its own read loop, holding no call slot or goroutine (and is dropped by the `10s` write timeout). Each call goroutine holds both slots until it returns and hands its reply to the reserved slot without blocking, so live call goroutines across all conns never exceed `MaxConcurrentWSRequests`.
  - **Overload replies**: a refused payload is answered exactly as normal dispatch classifies it, with `-32005` (caller's id) for every call that would have run: notifications and incoming response envelopes stay silent, `"id":null` is answered with `id: null`, empty or over-limit batches get `-32600`, and batch replies honour the response cap.
- **Handler panics (HTTP & WS, go-zenon `callback.call` parity)**: a panic in a method handler is recovered **per call**, logged at `error` level with the method name and stack, and answered for **that call only** with `-32000` `"method handler crashed"` (a notification gets no reply). The other calls of the same batch still run and keep their own replies: `[before, panic, after]` $\to$ `result`, `-32000`, `result`. Over WS, a panic outside any handler (e.g. a result whose JSON encoding panics) is logged and answered with `-32603` `"internal error"` for every call of that payload that expects a reply; the call's slots and reply reservation are always returned.
- **Batch Caps**: `1..1,000` calls (`-32600` on `0` or `>1000`; the syntax check of the whole payload comes first, so `-32700` wins, and the element scan stops at element `1,001` without materialising more than `1,000`); **`25,000,000` B** response cap (`-32003` on remaining items).
- **Mandatory JSON Casing & Nullability Rules**:
  - Every `Uint256`/`*big.Int` is a **base-10 string**; every `int*/uint*` is a **JSON number**; `nonce` is **16-hex**; `data`/`publicKey`/`signature`/`hashLock`/`pointLock` are **Base64** (`publicKey`/`signature` are `null` when empty on blocks).
  - Casing overrides: `TotalPlasma` $\to$ **`"usedPlasma"`**; `TimestampUnix` $\to$ **`"timestamp"`**; `DetailedMomentum` $\to$ **`{"blocks": [...], "momentum": {...}}`**; `Phase.ProjectId` $\to$ **`"projectID"`**; **`PlasmaVariables`** & **`TimeChallengeInfo`** use **PascalCase** keys! `DetailedMomentumList.more` has `omitempty` (omitted when `false`); `AccountBlockList.more` is always present.

### 3.2 All 78 JSON-RPC Methods Across All 15 Namespaces

#### 1. `rpc` (1 Method)
| Method | Params | Response Schema |
|---|---|---|
| `rpc.modules` | `[]` | `{"ledger":"1.0","embedded.token":"1.0","embedded.sentinel":"1.0","embedded.pillar":"1.0","embedded.plasma":"1.0","embedded.stake":"1.0","embedded.swap":"1.0","embedded.spork":"1.0","embedded.accelerator":"1.0","embedded.htlc":"1.0","embedded.ptlc":"1.0","embedded.bridge":"1.0","embedded.liquidity":"1.0","stats":"1.0","rpc":"1.0"}` |

#### 2. `ledger` (16 Methods + 4 WS Subscription Streams)
| Method | Positional Params | Caps & Rules | Response Schema |
|---|---|---|---|
| `ledger.string` | `[]` | — | `"LedgerApi"` |
| `ledger.publishRawTransaction` | `[block: AccountBlock]` | Non-null, `!IsEmbeddedAddress`, known ZTS, `<=77` digits, `<=10,000` depth, `<=10,000` blocks per tree (root + all `descendantBlocks`; else `-32602`) | `null` |
| `ledger.getUnconfirmedBlocksByAddress` | `[address, pageIndex, pageSize]` | `pageSize <= 1024`; ascending | `{"list":[AccountBlock,...],"count":int,"more":false}` |
| `ledger.getFrontierAccountBlock` | `[address]` | Includes uncommitted | `AccountBlock \| null` |
| `ledger.getAccountBlockByHash` | `[blockHash]` | Committed only | `AccountBlock \| null` |
| `ledger.getAccountBlocksByHeight` | `[address, height, count]` | `height >= 1`, `count <= 1024`; ascending | `{"list":[AccountBlock,...],"count":int,"more":false}` |
| `ledger.getAccountBlocksByPage` | `[address, pageIndex, pageSize]` | `pageSize <= 1024`; newest-first | `{"list":[AccountBlock,...],"count":int,"more":bool}` |
| `ledger.getAccountInfoByAddress` | `[address]` | Confirmed + uncommitted frontier | `{"address":Address,"accountHeight":uint64,"balanceInfoMap":{"<zts>":{"token":Token,"balance":string}}}` |
| `ledger.getUnreceivedBlocksByAddress` | `[address, pageIndex, pageSize]` | **`pageSize <= 50`, `pageIndex*pageSize < 10000`** | `{"list":[AccountBlock,...],"count":int,"more":bool}` |
| `ledger.getFrontierMomentum` | `[]` | Canonical head | `Momentum` |
| `ledger.getMomentumBeforeTime` | `[timestamp: int64]` | Strictly `< timestamp` | `Momentum \| null` |
| `ledger.getMomentumByHash` | `[hash]` | Canonical only | `Momentum \| null` |
| `ledger.getMomentumsByHeight` | `[height, count]` | `height >= 1`, `count <= 1024`; ascending | `{"list":[Momentum,...],"count":int}` |
| `ledger.getMomentumsByPage` | `[pageIndex, pageSize]` | `pageSize <= 1024`; newest-first | `{"list":[Momentum,...],"count":int}` |
| `ledger.getDetailedMomentumsByHeight` | `[height, count]` | `height >= 1`, `count <= 1024`, **`10,000,000` B** cap | `{"list":[{"blocks":[AccountBlock,...],"momentum":Momentum},...],"count":int,"more"?:true}` |
| `ledger.subscribe` | `["momentums"]` \| `["allAccountBlocks"]` \| `["accountBlocksByAddress", addr]` \| `["unreceivedAccountBlocksByAddress", addr]` | WS only (`-32000` on HTTP) | `"0x<32-hex>"`; pushes `{"hash", "height"}` or `{"blockType", "hash", "height", "address", "toAddress", "fromHash"}` |
| `ledger.unsubscribe` | `[id]` | WS only | `true` (or `-32000`) |

#### 3. `stats` (4 Methods)
| Method | Params | Response Schema |
|---|---|---|
| `stats.osInfo` | `[]` | `{"os":string,"platform":string,"platformFamily":string,"platformVersion":string,"kernelVersion":string,"memoryTotal":uint64,"memoryFree":uint64,"numCPU":int,"numGoroutine":int}` |
| `stats.processInfo` | `[]` | `{"version":string,"commit":string}` |
| `stats.networkInfo` | `[]` | `{"numPeers":int,"peers":[{"publicKey":hex128,"ip":string,"name":string},...],"self":{"publicKey":hex128,"ip":"127.0.0.1","name":"*self*"}}` |
| `stats.syncInfo` | `[]` | `{"state":int,"currentHeight":uint64,"targetHeight":uint64}` (`1` Syncing, `2` SyncDone, `3` NotEnoughPeers) |

#### 4. `embedded.pillar` (11 Methods)
- `getDepositedQsr([addr]) -> string`, `getUncollectedReward([addr]) -> {"address","znnAmount","qsrAmount"}`, `getFrontierRewardByPage([addr, pIdx, pSize<=1024]) -> {"count":int64,"list":[{"epoch","znnAmount","qsrAmount"}]}`, `getQsrRegistrationCost([]) -> string`.
- `getAll([pIdx, pSize<=1024]) -> {"count":uint32,"list":[PillarInfo]}` where `PillarInfo = {"name","rank":int,"type":uint8,"ownerAddress","producerAddress","withdrawAddress","isRevocable":bool,"revokeCooldown":int64,"revokeTimestamp":int64,"giveMomentumRewardPercentage":uint8,"giveDelegateRewardPercentage":uint8,"currentStats":{"producedMomentums":uint64,"expectedMomentums":uint64},"weight":string}`.
- `getByOwner([stakeAddr]) -> [PillarInfo]`, `getByName([name]) -> PillarInfo | null`, `checkNameAvailability([name]) -> bool`, `getDelegatedPillar([addr]) -> {"name","status":uint8,"weight":string} | null`.
- `getPillarEpochHistory([name<=40B, pIdx, pSize<=1024])` & `getPillarsHistoryByEpoch([epoch, pIdx, pSize<=1024]) -> {"count":int64,"list":[{"name","epoch":uint64,"giveBlockRewardPercentage":uint8,"giveDelegateRewardPercentage":uint8,"producedBlockNum":int32,"expectedBlockNum":int32,"weight":string}]}`.
  - `getPillarEpochHistory` follows go-zenon: `count` is the number of epochs the pillar contract has processed (`lastEpochUpdate + 1`, `0` before the first epoch), not the number of stored records. The page starts at epoch `lastEpoch - pIdx*pSize` (computed in int64, so a large `pIdx` returns an empty list instead of wrapping) and has one entry per epoch, newest first, down to epoch 0. An epoch with no record for `name` gives a zero entry (`0` percentages and block counts, `"weight":"0"`). A request reads the `lastEpochUpdate` marker once, then does at most `pSize` exact-key reads of `[0x05] || le_u64(epoch) || name`, one per epoch on the page, and never a prefix scan. On well-formed chain state this returns the same record as go-zenon's scan of every pillar in the epoch. A request whose context is already canceled or expired fails with the context error before any read, even when the page would be empty (`pSize` 0, a page past epoch 0, or no `lastEpochUpdate`). The walk also checks the context before each epoch read. For `lastEpoch = 2^63-1` the first row is epoch `2^63-1` and `count` wraps to `-2^63`, as in go-zenon. The contract never stores a negative marker; a missing one reads as `-1`. A malformed negative marker gives `count = lastEpoch + 1` and an empty list without epoch reads. `pSize` is checked before the name length.
  - `getPillarsHistoryByEpoch` and every namespace's `getFrontierRewardByPage` still scan all matching records, but check the request context before acquiring the state view and before each record.

#### 5–15. Remaining 11 Embedded Contract Namespaces (46 Methods)
- **`embedded.plasma` (4)**: `get([addr]) -> {"currentPlasma":uint64,"maxPlasma":uint64,"qsrAmount":string}`; `getEntriesByAddress([addr, pIdx, pSize<=1024]) -> {"qsrAmount":string,"count":int,"list":[{"qsrAmount","beneficiary","expirationHeight","id","isRevocable"}]}`; `getRequiredPoWForAccountBlock([{"address","blockType","toAddress","data"}]) -> {"availablePlasma","basePlasma","requiredDifficulty","requiredFusedPlasma"}`; `getVariables([]) -> {"MaxBasePlasmaInMomentum","FusedPlasmaTarget","PowPlasmaTarget","MaxPriceChangePercent","PriceChangeDenominator"}` (**PascalCase!**).
- **`embedded.sentinel` (5)**: `getByOwner([owner]) -> {"owner","registrationTimestamp","isRevocable","revokeCooldown","active"} | null`; `getAllActive([pIdx, pSize<=1024])`; `getDepositedQsr([addr])`; `getUncollectedReward([addr])`; `getFrontierRewardByPage([addr, pIdx, pSize<=1024])`.
- **`embedded.stake` (3)**: `getUncollectedReward([addr])`; `getFrontierRewardByPage([addr, pIdx, pSize<=1024])`; `getEntriesByAddress([addr, pIdx, pSize<=1024]) -> {"totalAmount","totalWeightedAmount","count","list":[{"amount","weightedAmount","startTimestamp","expirationTimestamp","address","id"}]}`.
- **`embedded.token` (3)**: `getAll([pIdx, pSize<=1024])`; `getByOwner([owner, pIdx, pSize<=1024])`; `getByZts([zts]) -> Token | null`.
- **`embedded.spork` (1)**: `getAll([pIdx, pSize<=1024]) -> {"count":uint32,"list":[{"id","name","description","activated","enforcementHeight"}]}`.
- **`embedded.swap` (3)**: `getAssetsByKeyIdHash([hash]) -> {"keyIdHash","znn","qsr"}` (decayed!); `getAssets([]) -> {"<hex64>":{"znn","qsr"}}`; `getLegacyPillars([]) -> [{"keyIdHash","numPillars":int}]`.
- **`embedded.accelerator` (5)**: `getAll([pIdx, pSize<=1024])`; `getProjectById([id])` (`-32000` if absent); `getPhaseById([id])` (`"projectID"` casing, `-32000` if absent); `getVoteBreakdown([id]) -> {"id","total","yes","no"}`; `getPillarVotes([name<=40B, hashes<=1024]) -> [{"id","name","vote"} | null]`.
- **`embedded.htlc` (2)**: `getById([id]) -> {"id","timeLocked","hashLocked","tokenStandard","amount","expirationTime","hashType","keyMaxSize","hashLock":b64}` (`-32000` if absent); `getProxyUnlockStatus([addr]) -> bool` (default `true`).
- **`embedded.ptlc` (2)**: `getById([id]) -> {"id","timeLocked","tokenStandard","amount","expirationTime","pointType","pointLock":b64,"destination"}` (`-32000` if absent); `getReclaimLockById([id]) -> {"id","pointType","pointLock":b64}` (`-32000` if absent).
- **`embedded.bridge` (15)**: `getBridgeInfo([])`, `getSecurityInfo([])`, `getOrchestratorInfo([])`, `getTimeChallengesInfo([])` (**PascalCase items** `{"MethodName","ParamsHash","ChallengeStartHeight"}`), `getNetworkInfo([class, chainId])` (`tokenPairs: null` if unknown), `getAllNetworks([pIdx, pSize<=1024])`, `getWrapTokenRequestById([id])`, `getAllWrapTokenRequests([pIdx, pSize])`, `getAllWrapTokenRequestsByToAddress([toAddr, pIdx, pSize])`, `getAllWrapTokenRequestsByToAddressNetworkClassAndChainId([toAddr, class, chainId, pIdx, pSize])`, `getAllUnsignedWrapTokenRequests([pIdx, pSize])` (**oldest-first!**), `getUnwrapTokenRequestByHashAndLog([txHash, logIdx])`, `getAllUnwrapTokenRequests([pIdx, pSize])`, `getAllUnwrapTokenRequestsByToAddress([toAddr, pIdx, pSize])`, `getFeeTokenPair([zts]) -> {"tokenStandard","accumulatedFee"}`.
- **`embedded.liquidity` (6)**: `getLiquidityInfo([])` (`tokenTuples: null` before first `SetTokenTuple`), `getSecurityInfo([])`, `getLiquidityStakeEntriesByAddress([addr, pIdx, pSize<=1024])`, `getUncollectedReward([addr])`, `getFrontierRewardByPage([addr, pIdx, pSize<=1024])`, `getTimeChallengesInfo([])` (**PascalCase items!**).

---

## 4. `config.json`, CLI (`znnd`, `devnet-keygen`, `genesishash`) & `libznn` FFI

### 4.1 `config.json` Schema & Overlay Rules
- Loaded from `--config` or `<DataPath>/config.json` (`~/Library/znn` macOS, `~/.znn` Linux, `%LOCALAPPDATA%\znn` Windows; locked via `.lock` `flock`). Case-insensitive key overlay (`Producer.Password` redacts as `"[redacted]"` when formatted/logged):
  - Top-level: `DataPath`, `WalletPath` (`~` expanded), `GenesisFile` (`~` expanded), `Name` (`"znn-node"`), `LogLevel` (`"info"`), `Producer` (`{Address, Index, KeyFilePath, Password}` or `null`).
  - `RPC`: `EnableHTTP` (`true`), `EnableWS` (`true`), `HTTPHost` (`"127.0.0.1"`), `HTTPPort` (`35997`), `WSHost` (`"127.0.0.1"`), `WSPort` (`35998`), `Endpoints`, `HTTPVirtualHosts` (`["localhost"]`), `HTTPCors`, `WSOrigins`, `MaxSubscriptionsPerConn` (`64`), `MaxSubscriptions` (`4096`), `MaxWSConnectionsPerIP` (`0`), `MaxConcurrentHTTPRequests` (`256`), `MaxConcurrentWSRequests` (`256`), `MaxHTTPConnections` (`1024`), `MaxWSConnections` (`1024`).
  - `Net`: `ListenHost` (`"0.0.0.0"`), `ListenPort` (`35995`), `P2PBackend` (`""`/`"auto"`/`"libp2p"`/`"legacy"`), `MinPeers` (`8`), `MinConnectedPeers` (`16`), `MaxPeers` (`60`), `MaxPendingPeers` (`10`), `Seeders` (`DefaultSeeders`), `BootstrapPeers` (`[]`), `NATPortMap` (`false`), `PeerstoreDir` (`*string`, `""` disables persistence).

### 4.2 CLI Binaries & `libznn` Shared Library
1. **`znnd`**: Subcommands `version`, `license`, `help`. Global flags (applied only when explicitly set via `IsSet`): `--config`, `--pprof`, `--pprof.port` (`6060`), `--pprof.addr` (`127.0.0.1`), `--data`, `--wallet`, `--genesis`, `--name`, `--host`, `--port`, `--max-peers`, `--max-pending-peers`, `--http`, `--http-addr`, `--http-port`, `--ws`, `--ws-addr`, `--ws-port`, `--loglevel`.
2. **`devnet-keygen`**: Flags `-force`, `-verify-genesis <path>`. Derives 10 accounts (`m/44'/73404'/0'..9'`) from mnemonic `"abstract affair idle position alien fluid board ordinary exist afraid chapter wood wood guide sun walnut crew perfect place firm poverty model side million"` (password `"devnet"`): `0/1` `pillar` (`172.30.0.10`), `2` spork, `3,8,9` funded dev, `4/5` `pillar2` (`172.30.0.12`), `6/7` `pillar3` (`172.30.0.13`), plus relays `rpc` (`172.30.0.11`), `observer` (`172.30.0.14`), and cold-join `syncnode`.
3. **`genesishash <genesis.json>`**: Prints 64-hex height-1 genesis hash (`exit 0`; bad args `exit 2`; invalid genesis `exit 1`).
4. **`libznn` (`-buildmode=c-shared`)**: Exports `void RunNode(void)`, `int RunNodeWithConfig(const char* configJSON)` (`0` on non-blocking start, `1` on NULL/empty/bad JSON/already-running/failure without exiting host process), and `void StopNode(void)` (idempotent safe no-op if stopped; blocks until full teardown and prints `"znnd successfully stopped\n"`).
