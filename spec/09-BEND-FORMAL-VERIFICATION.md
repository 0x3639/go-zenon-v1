# 09 — Formal Verification in Bend 2.0.40 & Phase-by-Phase Bend Law Gates

`go-zenon-v1` elevates formal verification from an end-of-project check into a **first-class per-phase exit gate**. Every build phase (`Phase 0` through `Phase 7`) ships with its own pure **Bend 2.0.40** model, machine-checked universal `law` theorems (`--check-only` + Lean 4.34.0 `--verdict`), witnessed model mutants (`witness.bend`), Go differential trace comparisons (`//go:build bendrules`), `go test -overlay` fault-injection checks, and bounded exhaustive sequence checks—preserving 100% of the 160 laws / 101 mutants / 21 VM faults of `go-zenon` and `zenon-rs` while adding formal laws for **every single subsystem and new architectural speedup** (`FlatOverlay`, `DelegationIndex`, `SyncReorg`, `ContentSelector`, `Bridge/Swap`, and `Arith/ABI`).

Nothing under `test/bend/` or behind `//go:build bendrules` is ever compiled into production `znnd` or `libznn` binaries.

---

## 1. Bend 2.0.40 + Lean 4.34.0 Verification Architecture

### 1.1 Why Two Halves Are Mandatory
Bend proves mathematical theorems universally ($\forall$ Peano `Nat` inputs, unbounded) about a pure Bend model, while `znnd` executes Go code. Therefore every rule suite consists of **six mandatory verification steps** (`test/bend/run.sh`):

| Step | Command / Mechanism | Pass Criterion | What It Guarantees |
|---|---|---|---|
| **0. Version Pin** | `bend version` (native `~/.bend/bin/bend` or SHA-256-pinned Docker `go-zenon-bend:2.0.40`) | Exact match `bend 2.0.40` (both in Step 1/3 env and Step 2 `$VIMAGE`) | Eliminates silent prover drift. |
| **1. Proofs** | `bend <suite>/PROOF.bend --check-only` (`--network none`, `:ro` mount) | Exit `0` and stdout matches `^ALL PROOFS CHECK` | Every `law` in `LAWS.bend` is proven constructively with terminating structural recursion (zero `@unsafe`, zero `?TODO`). |
| **2. Verdict** | `bend <suite>/PROOF.bend --verdict` inside `go-zenon-bend:2.0.40-verdict` (Lean `4.34.0`) | Exit `0` and stdout matches `^ALL PROOFS CHECK` | Re-verifies every proof term inside Bend's minimal `BendTT` kernel whose soundness is formally proven in Lean 4.34.0. |
| **3. Witnessed Mutants** | `mutants.py --apply` + `--check-only` + `witness.bend` + `mutants.py --judge` | **100% of listed mutants `caught`**: proofs fail (`SOME PROOFS FAIL`) **AND** `witness.bend` flips from `True` on the model to `False` on the mutant | Proves laws are not vacuous and proofs didn't merely break syntactically on a text diff. |
| **4. Go Differential Trace** | `go test -tags bendrules` (phase-scoped package test + top-level `./test/bend/`) | Exact `NODE_TESTS` set listed and passed; every written + `BEND_RANDOM` (`40` default, `300` CI nightly) scenario prints `same` against `trace.bend` | Verifies the real Go implementation matches the proven Bend model trace-for-trace. |
| **5. Node Fault Injection** | `node_faults.py` generating transient mutated Go files in `.scratch/` via `go test -overlay` (`BEND_RANDOM=0`, production files untouched) | **100% of node faults `caught`** with exact expected `(scenario, node_line, model_line)` `bend-diff:` + `bend-check:` lines (`?` unreadable lines = `ERROR`) | Proves Step 4 actually detects real Go bugs in the verifier, VM, storage, consensus, and sync layers. |
| **6. Sharded Exhaustive** | `DEPTH=2..4 SHARDS=N` enumerating **every** sequence of length `1..D` over each rule's step alphabet | `different=0` and deterministic per-shard SHA-256 sequence-name digest matches `summary.py` | Zero sampling blind spots up to length `DEPTH` (`+1` on lock suites). |

### 1.2 Bend 2.0.40 Language & Proof Discipline
1. **Strict Structural Termination**: Put the shrinking `Nat` / `List` parameter **first** in recursive definitions; never use `@unsafe`, mutual recursion, or `?TODO`.
2. **Affine & `+` Quantities**: Types used in state/laws are `is Data`; mark multi-use bindings `+x` (or run `test/bend/plus.py`).
3. **Computed Scrutinees**: Bend `match` inspects parameters/pattern variables only—pass computed expressions (`f(x)`) into a helper `def go(res: ...)` to pattern-match.
4. **Arithmetic & Division**: Build all division, floor/ceiling (`FloorDiv` vs `TruncDiv`), and modular remainder proofs on top of a shared proven Peano arithmetic library (`test/bend/common/arith.bend`), never assuming unproved arithmetic axioms.
5. **Executable Bound vs. Universal Proof**: `trace.bend` and `witness.bend` run on concrete numbers $< 2^{48}$ (Bend runtime `U48`/Peano evaluator limit), whereas `PROOF.bend` proves every `law` universally over unbounded `Nat` (`0 .. ∞`, covering Zenon's full $2^{255}-1$ range).

---

## 2. Phase-by-Phase Bend Law Suites (Enabling Modular Work-Package Execution!)

In legacy `go-zenon`, `test/bend/` could only run Steps 4–6 after the *entire* node (`zenon/mock`) existed. In `go-zenon-v1`, **each of the 8 Build Phases has its own self-contained Bend suite whose Step 4–6 differential harness runs directly against that Phase's Go layer (`L0`..`L9`)**, so every work package is formally verified **before** moving up the stack!

| Build Phase | Bend Suite Directory | Laws | Witnessed Mutants | Node Faults (`-overlay`) | Layer Tested in Steps 4–6 |
|---|---|---|---|---|---|
| **Phase 0**: Foundation, `Uint256` & Hand-Rolled Crypto/Codecs | `test/bend/arith_abi/` | **18** | **12** | **4** | `L0`–`L2` (`common`, `crypto`, `codec`) |
| **Phase 1**: Multi-Threaded Pebble Storage, `FlatOverlay` & Cache | `test/bend/storage_overlay/` | **24** | **16** | **5** | `L1`, `L4` (`storage`, `chain/cache`) |
| **Phase 2**: PoW, Dynamic Plasma, Chain, Mailbox, Pools & Genesis | `test/bend/plasma/` (**54**) + `test/bend/pool_recency/` (**20**) | **74** | **51** (`37 + 14`) | **7** | `L3`–`L4`, `L7` (`pow`, `chain`, `genesis`) |
| **Phase 3**: Consensus, `GoRandV1`, `DelegationIndex` & Narwhal Seam | `test/bend/elections_index/` | **22** | **15** | **4** | `L5` (`consensus`, `chain/delegation_index`) |
| **Phase 4**: Verifier, VM Lifecycle & Core Embedded Contracts | `test/bend/ledger/` (**20**) + `test/bend/rewards/` (**53**) | **73** | **47** (`16 + 31`) | **10** | `L6` (`vm`, `verifier`, Core Contracts) |
| **Phase 5**: Extended Contracts (`Accelerator`, `Swap`, `HTLC`, `PTLC`, `Bridge`, `Liquidity`) | `test/bend/escrow/` (**33**) + `test/bend/bridge_swap/` (**22**) | **55** | **32** (`17 + 15`) | **11** | `L6` (`vm`, Extended Contracts) |
| **Phase 6**: P2P Transports, Switcher & 4-Stage Sync/Reorg Pipeline | `test/bend/sync_reorg/` | **18** | **12** | **4** | `L2`, `L7` (`p2p`, `protocol`) |
| **Phase 7**: Pillar `ContentSelector`, JSON-RPC, CLI/FFI & Full Node | `test/bend/selector_rpc/` + full `./test/bend/` | **16** | **10** | **3** | `L8`–`L9` (`pillar`, `rpc`, `node`) |
| **Grand Total Across All 8 Phases** | **11 Suites (`WITNESSED`)** | **300 Laws** | **195 Mutants** | **48 Faults** | **Layers `L0` $\to$ `L9` End-to-End** |

---

## 3. Detailed Specification of Every Phase's Bend Laws, Mutants & Faults

### 3.1 Phase 0 Suite — `test/bend/arith_abi/` (18 Laws, 12 Mutants, 4 Go Faults)
Formally verifies the arithmetic, bit-conversion, and ABI invariants that underpin every higher layer:
- **Core Laws (`LAWS.bend`)**:
  1. `divmod_euclid_exact`, `trunc_vs_floor_negative_exact`: Proves $\forall a > 0, b > 0$: when $b \nmid a$, $\operatorname{FloorDiv}(-a, b) = \operatorname{TruncDiv}(-a, b) - 1$, and when $b \mid a$, $\operatorname{FloorDiv}(-a, b) == \operatorname{TruncDiv}(-a, b)$.
  2. `u256_add_sub_cancel`, `u256_overflow_detected`, `u256_underflow_detected`: Proves multi-limb carry/borrow exactness and overflow/underflow rejection.
  3. `bytes32_roundtrip_canonical`, `minimal_bytes_zero_is_empty`, `minimal_bytes_no_leading_zero`: Proves `ToBytes32` vs `ToMinimalBytes` round-trip and canonical uniqueness.
  4. `bech32_convert_bits_5_8_roundtrip`, `bech32_pad_true_extra_group_lengthens`: Proves 20-byte (`32×5b`) and 10-byte (`16×5b`) payloads round-trip losslessly and any extra 5-bit group changes output byte length under `pad=true`.
  5. `abi_aliased_dynamic_elements_refused`, `abi_disjoint_dynamic_elements_accepted`, `abi_repack_idempotent`, `abi_trailing_bytes_detected`, `abi_strict_bool_refuses_dirty_pad`, `abi_array_dynamic_no_outer_offset`: Proves Issue #269 dynamic byte-budget guard (`decoded + length <= len(buf)`), PL-8 canonical repack idempotence (`Pack(Unpack(Pack(x))) == Pack(x)`), trailing-byte detection, strict boolean padding, and Zenon's inline `T[N]` dynamic offset rule.
- **Witnessed Mutants (12)**: `floor-uses-trunc`, `limb-carry-dropped`, `sub-borrow-dropped`, `zero-minimal-writes-0x00`, `bech32-pad-false`, `abi-aliasing-budget-skipped`, `abi-aliasing-resets-decoded`, `abi-bool-ignores-high-bytes`, `abi-trailing-bytes-ignored`, `abi-dynamic-array-adds-head-offset`, `u256-mul-high-limb-dropped`, `amount-78-digits-accepted`.
- **Go `-overlay` Faults (4)**: Drop carry in `Uint256.Add`; replace `FloorDiv` with `TruncDiv`; disable `forEachUnpack` `decoded` budget check; skip `readBool` upper-31-byte zero check.

---

### 3.2 Phase 1 Suite — `test/bend/storage_overlay/` (24 Laws, 16 Mutants, 5 Go Faults)
Formally proves that `go-zenon-v1`'s high-speed **`FlatOverlay` + Undo Log + Native Frontier `Delete` + `ChainCache` Pruning** is 100% observationally and hash-equivalent to `go-zenon`'s 5-layer `MemDB` reference model:
- **Core Laws (`LAWS.bend`)**:
  1. `overlay_get_put_same_key`, `overlay_get_put_other_key`, `overlay_delete_hides_base`, `overlay_put_after_delete_restores`: Exact single-pass lookup semantics over `(Overlay, HotCache, BaseSnapshot)`.
  2. `save_reset_restores_exact_state`, `save_done_commits_exact_writes`, `reset_without_save_is_noop`: Proves the $O(1)$/`O(Δ)` append-only `[]UndoEntry` checkpointing matches full map cloning—including the critical VM rule that `SequencerPopFront` before `Save()` survives `Reset()`!
  3. `changes_dump_sorted_canonical`, `changes_excludes_own_set_frontier`, `momentum_changes_includes_account_set_frontier`: Proves `FlatOverlay.Changes()` produces the **exact same sorted `Patch`** as a skip-list `MemDB` regardless of insertion/deletion order.
  4. `rollback_patch_left_inverse`, `pop_n_restores_ancestor_exact`, `native_delete_matches_empty_tombstone`: Proves $\forall S, P$: $\operatorname{Apply}(\operatorname{Rollback}(S, P), \operatorname{Apply}(P, S)) \equiv S$ even when physical frontier keys use native `pebbleBatch.Delete([0x55]||k)` instead of `Put([0x55]||k, [])`!
  5. `cache_find_value_at_height_exact`, `cache_delete_writes_zero_marker_not_tombstone`, `cache_prune_preserves_ack_baseline`, `cache_prune_never_affects_older_unpruned_beneficiary`: Proves `ChainCache` height-versioned reads and `pruneAccountCache` baseline preservation (`keys[:len-1]`).
- **Witnessed Mutants (16)**: `delete-falls-through-to-base`, `reset-wipes-pre-save-writes`, `done-discards-writes`, `changes-unsorted`, `rollback-restores-post-value`, `rollback-misses-prior-value-on-overwrite`, `native-delete-skips-rollback-entry`, `cache-delete-removes-height-marker`, `cache-prune-deletes-baseline`, `cache-find-returns-higher-height`, `set-frontier-included-in-block-hash`, `account-set-frontier-dropped-in-mom`, `overwrite-same-key-duplicates-patch`, `delete-nonexistent-corrupts-base`, `pop-leaves-patch-entry`, `hot-cache-serves-stale-after-pop`.
- **Go `-overlay` Faults (5)**: Skip `Deleted` tombstone flag in `FlatOverlay.Get`; off-by-one `keys[:len]` in `pruneAccountCache`; omit `0x00`-marker in `cacheExtractor.Delete`; rewind `undoLog` to `0` instead of `checkpoint` on `Reset()`; omit sorting in `FlatOverlay.Changes()`.

---

### 3.3 Phase 2 Suites — `test/bend/plasma/` (54 Laws, 37 Mutants) + `test/bend/pool_recency/` (20 Laws, 14 Mutants)
1. **`test/bend/plasma/` (54 Laws, 37 Mutants)**: Full verification of QSR fusion conservation, `FuseMinAmount`/`CostPerFusionUnit`/`MaxFusionPlasmaForAccount` caps, `Submit -> pending -> Tick` vs stateless `Confirm` separation, per-address `ContentSelector` skip rule releasing `used` only for confirmed blocks, PR #346 unsigned PoW monotonicity + pre-spork legacy signed target replay, `ComputeBasePlasma` conservation, Euclidean `NextResourcePrice` step-down (`dp-step-down-uses-quo` caught!), and `DynamicPlasmaSpork` height-1/delay/irreversibility gates.
2. **`test/bend/pool_recency/` (20 Laws, 14 Mutants)**:
   - **Mailbox & FIFO Sequencer Laws**: `sequencer_fifo_strict_order`, `sequencer_pop_advances_cursor_by_one`, `receive_deletes_pending_keeps_unreceived`, `sender_mailbox_records_receiving_header`.
   - **Acknowledgement Recency Laws (Issue #227)**: `recency_inactive_before_dp_spork`, `recency_exempts_embedded_blocks`, `recency_parent_always_passes`, `recency_rejects_noncanonical_ack`, `recency_rejects_ack_predating_enforced_spork`, `recency_evicts_failing_block_and_descendants`.
   - **`AccountPool` & Genesis Laws**: `pool_depth_500_cap_user_only`, `pool_priority_strict_total_order` (smaller hash wins uncommitted fork tie!), `force_add_replaces_unequal_bytes_and_replays_higher`, `genesis_supply_equals_distributed_balances`.

---

### 3.4 Phase 3 Suite — `test/bend/elections_index/` (22 Laws, 15 Mutants, 4 Go Faults)
Formally proves both Legacy DPoS v1 elections/points **and** `go-zenon-v1`'s $O(1)$ incremental `DelegationIndex` + Narwhal/Tusk finality seam:
- **Core Laws (`LAWS.bend`)**:
  1. `delegation_index_matches_full_scan`: **Master Equivalence Theorem**: For **every** sequence of ZNN transfers, `Register`, `Revoke`, `Delegate` (including re-delegation), `Undelegate`, momentum commits, and chain rollbacks, the incrementally maintained `DelegationIndex` pillar weights equal the full-scan `ComputePillarDelegations` **identically**!
  2. `sort_pd_by_weight_strict_total_order`: Antireflexive, asymmetric, transitive ordering `(Weight DESC, Name ASC)`.
  3. `select_producers_exact_node_count`, `select_producers_partition_conservation` (`P >= 30 => 15 from top-30 + 15 from remaining (P-30)+15`), `select_producers_small_set_repeats_cleanly` (`P < 30`), `select_producers_empty_refused`.
  4. `proof_time_tick_0_1_uses_genesis_plus_1`, `momentum_before_time_strictly_less` ($M.\text{Timestamp} < t$, rejecting $== t$!).
  5. `period_point_hash_chain_contiguous`, `compound_point_left_append_associative`, `compound_point_unfinished_not_cached_to_db`, `compound_point_trunc_averages_weights`, `reorg_invalidates_mismatched_end_hash`.
  6. `finality_watermark_clamps_reorg_depth`: Proves `effectiveMaxReorg(frontier, finalized) = min(30, frontier - finalized)` prevents rolling back across finalized BFT checkpoints once a `ConsensusV2Spork` activates.
- **Witnessed Mutants (15)**: `index-forgets-old-pillar-on-redelegate`, `index-keeps-revoked-pillar-weight`, `index-misses-receiver-znn-credit`, `index-drifts-on-rollback`, `momentum-before-time-allows-equal`, `tick-1-uses-tick-formula`, `unselected-top15-dropped-from-groupB`, `groupB-resorted-after-append`, `compound-caches-unfinished-epoch`, `compound-divides-by-288-when-partial`, `reorg-keeps-stale-period-point`, `sort-pd-tiebreak-descending-name`, `pillar-own-stake-counted-without-delegation`, `finality-watermark-ignored`, `off-grid-timestamp-accepted`.

---

### 3.5 Phase 4 Suites — `test/bend/ledger/` (20 Laws, 16 Mutants) + `test/bend/rewards/` (53 Laws, 31 Mutants)
- **`ledger` (20 Laws, 16 Mutants)**: Proves `no_value_created`, `overspend_refused`, `receive_once`, `receive_only_by_the_addressee` (including Mainnet `10,109,240` height gate modeled via `strict` parameter!), `receive_only_when_confirmed`, `momentum_only_confirms`, and strict account-height contiguity (`1 + height`), plus `EmbeddedRefundSpork` contract-to-contract empty-data refund deposit & `Token.Burn()` recovery height binary search!
- **`rewards` (53 Laws, 31 Mutants)**: Proves ZNN conservation, zero-lock delegation weight `<= total ZNN`, per-epoch `288`-tick snapshot isolation across `Undelegate`, `EpochRewardTermsSpork` protection of unsettled epochs, Pillar `produced / expected` two-pool split + zero-backer fallback to `RewardWithdrawAddress`, Sentinel strict `> 90%` (`77,761s`) uptime, `MaxRewardEpochsPerCall = 50` post-DP cap, and isolated per-contract `CollectReward` claim-once semantics.

---

### 3.6 Phase 5 Suites — `test/bend/escrow/` (33 Laws, 17 Mutants) + `test/bend/bridge_swap/` (22 Laws, 15 Mutants)
1. **`escrow` (33 Laws, 17 Mutants)**: Proves `vault_keeps_value`, `windows_do_not_overlap` (`now < expiry` vs `now >= expiry`), `unlock_pays_once`, `claim_pays_once`, `reclaim_pays_once`, `only_the_maker_reclaims`, `failed_call_changes_nothing` (exact VM rollback + refund), and pre-DP (`Cancel` zeroes amount) vs post-DP (`ErrStakeAlreadyRevoked`) stake cancellation across `HTLC`, `PTLC` (including `ProxyUnlock` & `ReclaimWithSignature`), `Stake`, and `Plasma.Fuse`.
2. **`bridge_swap` (22 Laws, 15 Mutants)**:
   - **Swap Decay & Claim-Once Laws**: `swap_claim_once`, `swap_decay_100_through_epoch_118`, `swap_decay_monotone_10pct_per_30_epochs`, `swap_decay_zero_from_epoch_389`.
   - **Bridge & Liquidity Laws**: `wrap_fee_plus_net_equals_amount`, `owned_wrap_burns_net_keeps_fee`, `unowned_wrap_locks_full_amount`, `unwrap_txhash_logindex_unique`, `redeem_requires_delay_and_unrevoked`, `redeem_once_only`, `halt_blocks_actions_including_unhalt_cooldown`, `time_challenge_starts_then_executes_strictly_after_delay` (`start + delay < height`), `guardian_emergency_strict_majority`, `liquidity_tuple_10000_bps_exact_post_dp`, `legacy_liquidity_11th_epoch_skip_preserved`.

---

### 3.7 Phase 6 Suite — `test/bend/sync_reorg/` (18 Laws, 12 Mutants, 4 Go Faults)
Formally proves P2P rate-limiting, peer eviction, parallel pre-verification equivalence, and reorg safety:
- **Core Laws (`LAWS.bend`)**:
  1. `parallel_preverify_matches_serial`: Proves Stage-2 parallel worker verdicts + Stage-4 sequential state verification accept/reject the **exact same `DetailedMomentum` batches** with identical error precedence as serial verification.
  2. `reorg_above_30_refused`, `reorg_equal_or_shorter_refused` (strict `>` longest-chain tie-breaker!), `reorg_failed_side_batch_restores_canonical_and_mempool`: Proves failed side-chain imports before surpassing old height restore both canonical momentums and `AccountPool` uncommitted state bit-for-bit.
  3. `side_chain_invalid_quarantines_origin_peer_only`, `batch_rejected_drops_session_origin`: Proves exact peer attribution rules.
  4. `request_budget_bounded_debt_and_burst_disconnect`, `peerdb_evicts_youngest_newcomer_before_established`, `peerdb_established_evicts_largest_origin_group`.

---

### 3.8 Phase 7 Suite — `test/bend/selector_rpc/` (16 Laws, 10 Mutants, 3 Go Faults) + Full-Node Exhaustive Suite
Formally proves Pillar momentum construction and RPC admission invariants, and runs the full-node `test/bend/` suite:
- **Core Laws (`LAWS.bend`)**:
  1. `selector_contracts_precede_users`, `selector_contract_batch_all_or_nothing`: Proves `ContractSend` descendants and their parent `ContractReceive` are never split across momentums.
  2. `selector_skipped_address_preserves_height_contiguity`: Proves once height $h$ of address $A$ is skipped (recency, underpriced, or budget), **no height $> h$ of $A$ is ever selected**, while other addresses continue filling capacity.
  3. `selector_respects_all_five_budgets`: Never exceeds `MaxDetailedMomentumWireSize` (`8,384,512`), `MaxMomentumContentBytes` (`8,388,608`), `MaxUserPlasma`, `MaxContractBlocks`, or `MaxAccountBlocks`.
  4. `selector_tiebreak_prefers_larger_hash_vs_pool_smaller_hash`: Explicitly proves and witnesses the intentional protocol distinction (`ContentSelector` `>` vs `AccountPool` `<`).
  5. `rpc_batch_response_cap_truncates_tail_with_32003`, `rpc_concurrency_gate_rejects_above_256`.

---

## 4. Harness Protocol & Container Specification (`test/bend/`)

### 4.1 Directory Structure
```text
test/bend/
├── Dockerfile                  # SHA-256 pinned Bend 2.0.40 release container (--network none)
├── Dockerfile.verdict          # Adds Lean 4.34.0 for `bend <rule>/PROOF.bend --verdict`
├── run.sh                      # 6-step orchestrator (PHASE=0..7 or PHASE=all)
├── mutants.py                  # Applies model mutants & judges `caught` vs `MISSED` byte-for-byte
├── node_faults.py              # Generates `go test -overlay` Go fault mutations & judges `bend-diff:`
├── summary.py                  # Verifies Step 6 sharded exhaustive counts & SHA-256 sequence digests
├── plus.py                     # Bend `+` affine multiplicity helper
├── common/arith.bend           # Shared proven Peano division/floor/mod lemmas
├── arith_abi/                  # Phase 0 suite
├── storage_overlay/            # Phase 1 suite
├── plasma/                     # Phase 2 suite A (54 laws, 37 mutants)
├── pool_recency/               # Phase 2 suite B
├── elections_index/            # Phase 3 suite
├── ledger/                     # Phase 4 suite A (20 laws, 16 mutants)
├── rewards/                    # Phase 4 suite B (53 laws, 31 mutants)
├── escrow/                     # Phase 5 suite A (33 laws, 17 mutants)
├── bridge_swap/                # Phase 5 suite B
├── sync_reorg/                 # Phase 6 suite
├── selector_rpc/               # Phase 7 suite
└── *_test.go                   # //go:build bendrules full-stack node differential & exhaustive tests
```

### 4.2 Exact Stdout Protocol Required from Go `bendrules` Tests
- **Mismatch**:
  ```text
  bend-diff: <scenario-name>: the node and the model disagree
    node:  <node trace line>
    model: <model trace line>
  ```
- **Direct post-state invariant failure**: `bend-check: <scenario-name> step <idx>: <details>`
- **Unreadable state (`ERROR`, never `caught`)**: `bend-unreadable: <scenario-name>: the call could not be read back: <reason>`
- **Step 6 Exhaustive Shard Summary**:
  `exhaustive: test=<TestName> shard=<i>/<n> depth=<d> steps=<k> compared=<c> names=<sha256_hex> different=<diff>`
