import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Phase 7 (`selector_rpc` — spec/09 §3.8, spec/08 §2.3 & §3.1) open universal formal laws.
# 16 non-vacuous universal `law` theorems proved constructively in PROOF.bend
# (zero @unsafe, zero ?TODO, passing both --check-only and Lean 4.34.0 --verdict).

# =============================================================================
# Group 1: ContentSelector Ordering, Atomicity, Contiguity, Budgets & Polarity (1-9)
# =============================================================================

# Law 1: Phase 1 embedded contract blocks strictly precede Phase 2 user blocks
law selector_contracts_precede_users:
  for +contracts: List<&2, M.ContractBatch>
  for +users: List<&2, M.UserCand>
  for +base_u: M.Usage
  for +b: M.Budgets
  {M.contracts_precede_users(M.sel_entries(M.select_momentum(contracts, users, base_u, b))) == True{} : Bool}

# Law 2: Embedded `[ContractSend..., ContractReceive]` batches are strictly atomic (0 or full 1+len(descs))
law selector_contract_batch_all_or_nothing:
  for +cb: M.ContractBatch
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  {Bool.or(
     Nat.is_eq(List.length(&2, M.SelectedEntry, M.sel_entries(M.apply_one_contract_batch(cb, u, b, sk))), 0n),
     Nat.is_eq(
       List.length(&2, M.SelectedEntry, M.sel_entries(M.apply_one_contract_batch(cb, u, b, sk))),
       1n+List.length(&2, M.DescSpec, M.cb_descs(cb)))) == True{} : Bool}
  & {M.entries_all_batch_id(M.sel_entries(M.apply_one_contract_batch(cb, u, b, sk)), M.cb_id(cb)) == True{} : Bool}

# Law 3: Once an address is skipped (or fails), no subsequent height of that address is ever selected
law selector_skipped_address_preserves_height_contiguity:
  for +uc: M.UserCand
  for +rest: List<&2, M.UserCand>
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  for +target: Nat
  ({M.nat_list_mem(sk, target) == True{} : Bool}
   -> {M.entries_has_addr(M.sel_entries(M.select_users(rest, u, b, sk)), target) == False{} : Bool})
  & ({M.sel_entries(M.apply_one_user(uc, u, b, sk)) == Nil{} : List<&2, M.SelectedEntry>}
     -> {M.entries_has_addr(M.sel_entries(M.select_users(uc <> rest, u, b, sk)), M.uc_addr(uc)) == False{} : Bool})

# Law 4: Skipping address A never blocks valid fitting candidates from any other address B != A
law selector_skipped_address_continues_other_addresses:
  for +a1: Nat
  for +h1: Nat
  for +p1: Nat
  for +hs1: Nat
  for +w1: Nat
  for +pr1: Nat
  for +pl1: Nat
  for +a2: Nat
  for +h2: Nat
  for +p2: Nat
  for +hs2: Nat
  for +w2: Nat
  for +pr2: Nat
  for +pl2: Nat
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  for h_neq: {Nat.is_eq(a1, a2) == False{} : Bool}
  for h_not_sk: {M.nat_list_mem(sk, a2) == False{} : Bool}
  for h_fits2: {M.usage_fits(M.usage_add(u, M.Use{w2, pr2, pl2, 0n, 1n}), b) == True{} : Bool}
  {M.entries_has_addr(
     M.sel_entries(M.select_users(
       [M.UCand{a1, h1, p1, hs1, w1, pr1, pl1, False{}}, M.UCand{a2, h2, p2, hs2, w2, pr2, pl2, True{}}],
       u, b, sk)),
     a2) == True{} : Bool}
  & {M.entries_has_addr(
       M.sel_entries(M.select_users(
         [M.UCand{a1, h1, p1, hs1, w1, pr1, pl1, False{}}, M.UCand{a2, h2, p2, hs2, w2, pr2, pl2, True{}}],
         u, b, sk)),
       a1) == False{} : Bool}

# Law 5: ContentSelector never exceeds ANY of the 5 momentum budgets (wire, proto, userPlasma, contractBlocks, accountBlocks)
law selector_respects_all_five_budgets:
  for +contracts: List<&2, M.ContractBatch>
  for +users: List<&2, M.UserCand>
  for +base_u: M.Usage
  for +b: M.Budgets
  for h_w: {M.usage_within_wire(base_u, b) == True{} : Bool}
  for h_p: {M.usage_within_proto(base_u, b) == True{} : Bool}
  for h_pl: {M.usage_within_plasma(base_u, b) == True{} : Bool}
  for h_cb: {M.usage_within_contract_cnt(base_u, b) == True{} : Bool}
  for h_ab: {M.usage_within_account_cnt(base_u, b) == True{} : Bool}
  {M.usage_within_wire(M.sel_usage(M.select_momentum(contracts, users, base_u, b)), b) == True{} : Bool}
  & {M.usage_within_proto(M.sel_usage(M.select_momentum(contracts, users, base_u, b)), b) == True{} : Bool}
  & {M.usage_within_plasma(M.sel_usage(M.select_momentum(contracts, users, base_u, b)), b) == True{} : Bool}
  & {M.usage_within_contract_cnt(M.sel_usage(M.select_momentum(contracts, users, base_u, b)), b) == True{} : Bool}
  & {M.usage_within_account_cnt(M.sel_usage(M.select_momentum(contracts, users, base_u, b)), b) == True{} : Bool}

# Law 6: Accumulated ContentSelector usage equals base_u + sum(selected entries) on all 5 resource dimensions
law selector_usage_accounting_exact:
  for +contracts: List<&2, M.ContractBatch>
  for +users: List<&2, M.UserCand>
  for +base_u: M.Usage
  for +b: M.Budgets
  {M.sel_usage(M.select_momentum(contracts, users, base_u, b))
   == M.usage_add(base_u, M.entries_usage(M.sel_entries(M.select_momentum(contracts, users, base_u, b)))) : M.Usage}

# Law 7: Intentional protocol polarity: ContentSelector prefers LARGER hash (>), AccountPool prefers SMALLER hash (<)
law selector_tiebreak_prefers_larger_hash_vs_pool_smaller_hash:
  for +a1: Nat
  for +h1: Nat
  for +a2: Nat
  for +h2: Nat
  for +price: Nat
  for +hash1: Nat
  for +hash2: Nat
  for +w1: Nat
  for +p1: Nat
  for +pl1: Nat
  for +v1: Bool
  for +w2: Nat
  for +p2: Nat
  for +pl2: Nat
  for +v2: Bool
  for h_lt: {Nat.is_lt(hash1, hash2) == True{} : Bool}
  {M.selector_higher_priority(
     M.UCand{a2, h2, price, hash2, w2, p2, pl2, v2},
     M.UCand{a1, h1, price, hash1, w1, p1, pl1, v1}) == True{} : Bool}
  & {M.selector_higher_priority(
       M.UCand{a1, h1, price, hash1, w1, p1, pl1, v1},
       M.UCand{a2, h2, price, hash2, w2, p2, pl2, v2}) == False{} : Bool}
  & {M.pool_higher_priority(
       M.UCand{a1, h1, price, hash1, w1, p1, pl1, v1},
       M.UCand{a2, h2, price, hash2, w2, p2, pl2, v2}) == True{} : Bool}
  & {M.pool_higher_priority(
       M.UCand{a2, h2, price, hash2, w2, p2, pl2, v2},
       M.UCand{a1, h1, price, hash1, w1, p1, pl1, v1}) == False{} : Bool}

# Law 8: ContentSelector user priority is a strict partial order (irreflexive, asymmetric, transitive)
law selector_priority_strict_order:
  for +a: M.UserCand
  for +b: M.UserCand
  for +c: M.UserCand
  {M.selector_higher_priority(a, a) == False{} : Bool}
  & ({M.selector_higher_priority(a, b) == True{} : Bool}
     -> {M.selector_higher_priority(b, a) == False{} : Bool})
  & ({M.selector_higher_priority(a, b) == True{} : Bool}
     -> {M.selector_higher_priority(b, c) == True{} : Bool}
     -> {M.selector_higher_priority(a, c) == True{} : Bool})

# Law 9: A valid unskipped user block fitting all 5 budgets is accepted with exact usage delta and unchanged skipped set
law selector_valid_fitting_user_accepted:
  for +addr: Nat
  for +height: Nat
  for +price: Nat
  for +hash: Nat
  for +wire: Nat
  for +proto: Nat
  for +plasma: Nat
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  for h_not_sk: {M.nat_list_mem(sk, addr) == False{} : Bool}
  for h_fits: {M.usage_fits(M.usage_add(u, M.Use{wire, proto, plasma, 0n, 1n}), b) == True{} : Bool}
  {M.apply_one_user(M.UCand{addr, height, price, hash, wire, proto, plasma, True{}}, u, b, sk)
   == M.SRes{[M.SEntry{M.KindUser{}, addr, height, 0n, wire, proto, plasma}], M.usage_add(u, M.Use{wire, proto, plasma, 0n, 1n}), sk} : M.SelectRes}

# =============================================================================
# Group 2: JSON-RPC 2.0 Admission, Batch Caps, HTTP Concurrency & WS Caps (10-16)
# =============================================================================

# Law 10: Batch response cap preserves 1:1 count, bounds accepted bytes <= max_bytes, and sticky-truncates tail with -32003
law rpc_batch_response_cap_truncates_tail_with_32003:
  for +sizes: List<&2, Nat>
  for +max_bytes: Nat
  {List.length(&2, M.BatchItemRes, M.rpc_pack_batch(sizes, max_bytes)) == List.length(&2, Nat, sizes) : Nat}
  & {Nat.is_le(M.batch_ok_bytes(M.rpc_pack_batch(sizes, max_bytes)), max_bytes) == True{} : Bool}
  & {M.batch_is_ok_then_32003_tail(M.rpc_pack_batch(sizes, max_bytes)) == True{} : Bool}

# Law 11: When total batch response size <= max_bytes, every item succeeds with zero -32003 truncation
law rpc_batch_all_fitting_no_truncation:
  for +sizes: List<&2, Nat>
  for +max_bytes: Nat
  for h_fit: {Nat.is_le(M.sum_nat_list(sizes), max_bytes) == True{} : Bool}
  {M.batch_all_ok(M.rpc_pack_batch(sizes, max_bytes)) == True{} : Bool}
  & {M.batch_ok_bytes(M.rpc_pack_batch(sizes, max_bytes)) == M.sum_nat_list(sizes) : Nat}

# Law 12: Batch call count cap enforces 1 <= count <= max_calls (-32600 on 0 or > max_calls)
law rpc_batch_call_count_cap_enforced:
  for +count: Nat
  for +max_calls: Nat
  {M.rpc_batch_count_check(0n, max_calls) == M.RpcErr32600{} : M.RpcAdmStatus}
  & ({Nat.is_lt(max_calls, count) == True{} : Bool}
     -> {M.rpc_batch_count_check(count, max_calls) == M.RpcErr32600{} : M.RpcAdmStatus})
  & ({Nat.is_lt(0n, count) == True{} : Bool}
     -> {Nat.is_le(count, max_calls) == True{} : Bool}
     -> {M.rpc_batch_count_check(count, max_calls) == M.RpcOk{} : M.RpcAdmStatus})

# Law 13: HTTP concurrency gate rejects at/above cap (503 + -32005) and admits strictly below cap (default 256)
law rpc_concurrency_gate_rejects_above_256:
  for +in_flight: Nat
  for +cap: Nat
  ({Nat.is_le(cap, in_flight) == True{} : Bool}
   -> {M.http_gate_admit(in_flight, cap) == M.GateBusy{M.Http503{}, M.RpcErr32005{}, in_flight} : M.GateRes})
  & ({Nat.is_lt(in_flight, cap) == True{} : Bool}
     -> {M.http_gate_admit(in_flight, cap) == M.GateAdmit{1n+in_flight} : M.GateRes})
  & {M.http_gate_default(256n) == M.GateBusy{M.Http503{}, M.RpcErr32005{}, 256n} : M.GateRes}

# Law 14: HTTP concurrency gate keeps in-flight <= cap and release cancels admit exactly
law rpc_concurrency_gate_bounded_and_release_recovers:
  for +in_flight: Nat
  for +cap: Nat
  ({Nat.is_le(in_flight, cap) == True{} : Bool}
   -> {Nat.is_le(M.gate_in_flight(M.http_gate_admit(in_flight, cap)), cap) == True{} : Bool})
  & ({Nat.is_lt(in_flight, cap) == True{} : Bool}
     -> {M.http_gate_release(M.gate_in_flight(M.http_gate_admit(in_flight, cap))) == in_flight : Nat})

# Law 15: WebSocket subscription caps enforce both per-connection (64) and global (4,096) limits
law rpc_ws_subscription_caps_enforced:
  for +conn_subs: Nat
  for +global_subs: Nat
  for +conn_cap: Nat
  for +global_cap: Nat
  ({Nat.is_le(conn_cap, conn_subs) == True{} : Bool}
   -> {M.ws_sub_admit(conn_subs, global_subs, conn_cap, global_cap) == M.WsSubReject{conn_subs, global_subs} : M.WsSubRes})
  & ({Nat.is_le(global_cap, global_subs) == True{} : Bool}
     -> {M.ws_sub_admit(conn_subs, global_subs, conn_cap, global_cap) == M.WsSubReject{conn_subs, global_subs} : M.WsSubRes})
  & ({Nat.is_lt(conn_subs, conn_cap) == True{} : Bool}
     -> {Nat.is_lt(global_subs, global_cap) == True{} : Bool}
     -> {M.ws_sub_admit(conn_subs, global_subs, conn_cap, global_cap) == M.WsSubOk{1n+conn_subs, 1n+global_subs} : M.WsSubRes})

# Law 16: End-to-end concrete verification story and canonical RPC concurrency/WS cap constants
law selector_rpc_end_to_end_story_and_invariants:
  {M.story_selector_rpc() == True{} : Bool}
  & {M.http_max_concurrent() == 256n : Nat}
  & {M.ws_max_subs_per_conn() == 64n : Nat}
