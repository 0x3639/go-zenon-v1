import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Phase 3 Universal Laws (`test/bend/elections_index/LAWS.bend`)
#
# All 13 open universal non-vacuous law theorems specified in spec/09 §3.4,
# spec/04 §2.1-§2.4, and spec/02 §4 & §5.3.
# Proven constructively in PROOF.bend with strict structural termination.

# =============================================================================
# Section 1: Incremental DelegationIndex Equivalence, Spec Sanity & Rollback (Laws 1-3)
# =============================================================================

# Law 1: Master Equivalence Theorem — for EVERY arbitrary sequence of ZNN
# credits/transfers, Register, Revoke, Delegate/re-delegate, Undelegate,
# Commit, and Rollback, incremental DelegationIndex matches full scan identically.
law delegation_index_matches_full_scan:
  for +ops: List<&2, M.ChainOp>
  for +p: Nat
  {M.idx_get_weight(M.sys_idx(M.run_ops(ops, M.empty_sys())), p) ==
   M.full_scan_weight(M.sys_cs(M.run_ops(ops, M.empty_sys())), p) : Nat}

# Law 2: Reference specification (`full_scan_weight`) sanity —
#   1. Registering a pillar with arbitrary own stake and no delegations gives
#      full_scan_weight == 0 (own stake is never counted without explicit delegation).
#   2. Revoking pillar p1 zeroes p1's full_scan_weight and leaves distinct pillars p2 != p1 unchanged.
#   3. Freshly delegating an undelegated backer bk to active p1 adds bal(bk) to p1.
#   4. Re-delegating bk from active p1 to distinct active p2 subtracts bal(bk) from p1
#      and adds bal(bk) to p2.
law full_scan_delegation_spec_sanity:
  for +ps: List<&2, M.PillarRec>
  for +ds: List<&2, M.DelegRec>
  for +bs: List<&2, M.BalRec>
  for +bk: Nat
  for +p1: Nat
  for +p2: Nat
  for +stake: Nat
  {M.full_scan_weight(M.CState{M.pillars_set(ps, p1, stake, True{}), Nil{}, bs}, p1) == 0n : Nat}
  & {M.full_scan_weight(M.CState{M.pillars_set(ps, p1, 0n, False{}), ds, bs}, p1) == 0n : Nat}
  & ({Nat.is_eq(p1, p2) == False{} : Bool} ->
     {M.full_scan_weight(M.CState{M.pillars_set(ps, p1, 0n, False{}), ds, bs}, p2) ==
      M.full_scan_weight(M.CState{ps, ds, bs}, p2) : Nat})
  & ({M.delegs_no_dups(ds) == True{} : Bool} ->
     {M.pillar_is_active(ps, p1) == True{} : Bool} ->
     {M.deleg_get(ds, bk) == None{} : Maybe<&2, Nat>} ->
     {M.full_scan_weight(M.CState{ps, M.delegs_set(ds, bk, p1), bs}, p1) ==
      Nat.add(M.full_scan_weight(M.CState{ps, ds, bs}, p1), M.bal_get(bs, bk)) : Nat})
  & ({M.delegs_no_dups(ds) == True{} : Bool} ->
     {Nat.is_eq(p1, p2) == False{} : Bool} ->
     {M.pillar_is_active(ps, p1) == True{} : Bool} ->
     {M.pillar_is_active(ps, p2) == True{} : Bool} ->
     {M.deleg_get(ds, bk) == Some{p1} : Maybe<&2, Nat>} ->
     ({M.full_scan_weight(M.CState{ps, M.delegs_set(ds, bk, p2), bs}, p1) ==
       Nat.sub(M.full_scan_weight(M.CState{ps, ds, bs}, p1), M.bal_get(bs, bk)) : Nat}
      & {M.full_scan_weight(M.CState{ps, M.delegs_set(ds, bk, p2), bs}, p2) ==
         Nat.add(M.full_scan_weight(M.CState{ps, ds, bs}, p2), M.bal_get(bs, bk)) : Nat}))

# Law 3: OpCommit followed by ANY arbitrary sequence of flat mutations
# (Register, Revoke, Delegate, Undelegate, CreditZnn, TransferZnn) and OpRollback
# restores exact ChainState, DelegationIndex weights, and commit history identically.
law delegation_index_rollback_restores_exact_weights:
  for +s: M.IdxSys
  for +muts: List<&2, M.ChainOp>
  for +p: Nat
  for hflat: {M.is_flat_muts(muts) == True{} : Bool}
  {M.sys_cs(M.apply_op(M.OpRollback{}, M.run_ops(muts, M.apply_op(M.OpCommit{}, s)))) == M.sys_cs(s) : M.ChainState}
  & {M.idx_get_weight(M.sys_idx(M.apply_op(M.OpRollback{}, M.run_ops(muts, M.apply_op(M.OpCommit{}, s)))), p) ==
     M.idx_get_weight(M.sys_idx(s), p) : Nat}
  & {M.sys_hist(M.apply_op(M.OpRollback{}, M.run_ops(muts, M.apply_op(M.OpCommit{}, s)))) == M.sys_hist(s) : List<&2, M.IdxSnap>}

# =============================================================================
# Section 2: SortPDByWeight Strict Total Order & Sorting (Law 4)
# =============================================================================

# Law 4: pd_before is a strict total order (Weight DESC, Name ASC: irreflexive,
# asymmetric, transitive, equal-weight ties break ascending by name), and
# sort_pd_by_weight preserves exact list length and yields a sorted list.
law sort_pd_by_weight_spec:
  for +a: M.PillarDeleg
  for +b: M.PillarDeleg
  for +c: M.PillarDeleg
  for +w: Nat
  for +na: Nat
  for +nb: Nat
  for +xs: List<&2, M.PillarDeleg>
  {M.pd_before(a, a) == False{} : Bool}
  & ({M.pd_before(a, b) == True{} : Bool} -> {M.pd_before(b, a) == False{} : Bool})
  & ({M.pd_before(a, b) == True{} : Bool} -> {M.pd_before(b, c) == True{} : Bool} -> {M.pd_before(a, c) == True{} : Bool})
  & ({Nat.is_lt(na, nb) == True{} : Bool} -> {M.pd_before(M.PD{na, w}, M.PD{nb, w}) == True{} : Bool})
  & {List.length(&2, M.PillarDeleg, M.sort_pd_by_weight(xs)) == List.length(&2, M.PillarDeleg, xs) : Nat}
  & {M.pd_is_sorted(M.sort_pd_by_weight(xs)) == True{} : Bool}

# =============================================================================
# Section 3: SelectProducers Partitioning & GroupB Preservation (Law 5)
# =============================================================================

# Law 5: Complete SelectProducers specification —
#   1. Empty active pillar set (P == 0) is strictly refused with SelErrEmpty.
#   2. Non-empty pillar set with shuffle of length top_k + rand_k succeeds with exact length top_k + rand_k.
#   3. When P >= top_k + rand_k, top_k elements come from permuted groupA and groupB receives ALL rand_k
#      unselected groupA elements so len(groupB) == (P - n_total) + rand_k.
#   4. Unselected top-groupA pillars are appended to the TAIL of groupB WITHOUT re-sorting groupB.
#   5. When 0 < P < node_count, repeat_fill_pd repeats cleanly to exact length target with all entries from unit.
law select_producers_spec:
  for +top_k: Nat
  for +rand_k: Nat
  for +d: M.PillarDeleg
  for +rest: List<&2, M.PillarDeleg>
  for +sorted: List<&2, M.PillarDeleg>
  for +fb: M.PillarDeleg
  for +perm_a: List<&2, Nat>
  for +perm_b: List<&2, Nat>
  for +perm_shuf: List<&2, Nat>
  for +groupB0: List<&2, M.PillarDeleg>
  for +unselected: List<&2, M.PillarDeleg>
  for +target: Nat
  {M.select_producers(top_k, rand_k, Nil{}, perm_a, perm_b, perm_shuf) == M.SelErrEmpty{} : M.SelectRes}
  & ({List.length(&2, Nat, perm_shuf) == Nat.add(top_k, rand_k) : Nat} ->
     ({M.sres_is_empty_err(M.select_producers(top_k, rand_k, d <> rest, perm_a, perm_b, perm_shuf)) == False{} : Bool}
      & {List.length(&2, M.PillarDeleg, M.sres_producers(M.select_producers(top_k, rand_k, d <> rest, perm_a, perm_b, perm_shuf))) ==
         Nat.add(top_k, rand_k) : Nat}))
  & ({Nat.is_le(Nat.add(top_k, rand_k), List.length(&2, M.PillarDeleg, sorted)) == True{} : Bool} ->
     {List.length(&2, Nat, perm_a) == Nat.add(top_k, rand_k) : Nat} ->
     ({List.length(&2, M.PillarDeleg, M.list_take_pd(top_k, M.apply_perm_pd(perm_a, M.list_take_pd(Nat.add(top_k, rand_k), sorted), fb))) == top_k : Nat}
      & {List.length(&2, M.PillarDeleg,
           M.select_build_groupB(
             M.list_drop_pd(Nat.add(top_k, rand_k), sorted),
             M.list_drop_pd(top_k, M.apply_perm_pd(perm_a, M.list_take_pd(Nat.add(top_k, rand_k), sorted), fb)))) ==
         Nat.add(Nat.sub(List.length(&2, M.PillarDeleg, sorted), Nat.add(top_k, rand_k)), rand_k) : Nat}))
  & {M.select_build_groupB(groupB0, unselected) == List.append(&2, M.PillarDeleg, groupB0, unselected) : List<&2, M.PillarDeleg>}
  & ({List.length(&2, M.PillarDeleg, M.repeat_fill_pd(target, d <> rest, fb)) == target : Nat}
     & {M.all_in_pd(M.repeat_fill_pd(target, d <> rest, fb), d <> rest) == True{} : Bool})

# =============================================================================
# Section 4: ProofTime, GetMomentumBeforeTime & On-Grid Slots (Laws 6-8)
# =============================================================================

# Law 6: genProofTime maps tick 0 and tick 1 to T0 + 1, and tick 2+k to T0 + (1+k)*dur.
law proof_time_tick_0_1_uses_genesis_plus_1:
  for +t0: Nat
  for +dur: Nat
  for +tp: Nat
  {M.gen_proof_time(t0, dur, 0n) == Nat.add(t0, 1n) : Nat}
  & {M.gen_proof_time(t0, dur, 1n) == Nat.add(t0, 1n) : Nat}
  & {M.gen_proof_time(t0, dur, 2n+tp) == Nat.add(t0, Nat.mul(1n+tp, dur)) : Nat}

# Law 7: GetMomentumBeforeTime returns strictly < t (never == t), and returns
# None whenever every momentum has timestamp >= t.
law momentum_before_time_strictly_less:
  for +ms: List<&2, M.MomStamp>
  for +t: Nat
  for +m: M.MomStamp
  ({M.get_momentum_before_time(ms, t) == Some{m} : Maybe<&2, M.MomStamp>} ->
     {Nat.is_lt(M.ms_ts(m), t) == True{} : Bool})
  & ({M.all_ge_time(ms, t) == True{} : Bool} ->
     {M.get_momentum_before_time(ms, t) == None{} : Maybe<&2, M.MomStamp>})

# Law 8: Verified slot timestamps MUST satisfy t0 <= ts AND (ts - t0) % slot_dur == 0
# (any off-grid timestamp with nonzero remainder is strictly refused).
law slot_timestamp_must_be_on_grid:
  for +t0: Nat
  for +sdp: Nat
  for +node_count: Nat
  for +producers: List<&2, Nat>
  for +ts: Nat
  for +producer: Nat
  for hok: {M.verify_slot_timestamp(t0, 1n+sdp, node_count, producers, ts, producer) == True{} : Bool}
  {Nat.is_le(t0, ts) == True{} : Bool}
  & {Nat.mod(Nat.sub(ts, t0), 1n+sdp) == 0n : Nat}

# =============================================================================
# Section 5: PeriodPoints, CompoundPoints & Reorg Invalidation (Laws 9-13)
# =============================================================================

# Law 9: Building a PeriodPoint from a contiguous momentum slice produces exact
# prev_hash, end_hash, fact_num == len(bs), and num_present == 1.
law period_point_hash_chain_contiguous:
  for +end_h: Nat
  for +bs: List<&2, M.MomStamp>
  for +exp_n: Nat
  for +w: Nat
  for +h1: Nat
  for +ts1: Nat
  for +hash1: Nat
  for +ph1: Nat
  for +rest: List<&2, M.MomStamp>
  {M.pt_fact(M.build_period_point(end_h, bs, exp_n, w)) == List.length(&2, M.MomStamp, bs) : Nat}
  & {M.pt_num_present(M.build_period_point(end_h, bs, exp_n, w)) == 1n : Nat}
  & {M.pt_prev(M.build_period_point(end_h, M.MStamp{h1, ts1, hash1, ph1} <> rest, exp_n, w)) == ph1 : Nat}
  & {M.pt_end(M.build_period_point(end_h, M.MStamp{h1, ts1, hash1, ph1} <> rest, exp_n, w)) == M.last_mom_hash(rest, hash1) : Nat}

# Law 10: CompoundPoint LeftAppend combination is strictly associative across
# contiguous hash-linked points (preserving prev_hash, end_hash, and exact sums).
law compound_point_left_append_associative:
  for +a: M.Point
  for +b: M.Point
  for +c: M.Point
  for hab: {Nat.is_eq(M.pt_end(a), M.pt_prev(b)) == True{} : Bool}
  for hbc: {Nat.is_eq(M.pt_end(b), M.pt_prev(c)) == True{} : Bool}
  {M.compound_bind_r(M.compound_combine(a, b), c) ==
   M.compound_bind_l(a, M.compound_combine(b, c)) : Maybe<&2, M.Point>}

# Law 11: An unfinished period or epoch (frontier_ts < end_ts) is NEVER cached to DB.
law compound_point_unfinished_not_cached_to_db:
  for +frontier_ts: Nat
  for +end_ts: Nat
  for +cache: List<&2, M.PointCacheEntry>
  for k: Nat
  for pt: M.Point
  for hlt: {Nat.is_lt(frontier_ts, end_ts) == True{} : Bool}
  {M.should_cache_point(frontier_ts, end_ts) == False{} : Bool}
  & {M.maybe_cache_point(frontier_ts, end_ts, cache, k, pt) == cache : List<&2, M.PointCacheEntry>}

# Law 12: CompoundPoint weight averaging uses exact TruncDiv over numPresent (1+np),
# NOT hardcoded 288, satisfying avg * numPresent <= weight_sum < (1 + avg) * numPresent.
law compound_point_trunc_averages_weights:
  for +w_sum: Nat
  for +npp: Nat
  for +max_ticks: Nat
  {M.compound_avg_weight(w_sum, 1n+npp, max_ticks) == Nat.div(w_sum, 1n+npp) : Nat}
  & {Nat.is_le(Nat.mul(M.compound_avg_weight(w_sum, 1n+npp, max_ticks), 1n+npp), w_sum) == True{} : Bool}
  & {Nat.is_lt(w_sum, Nat.mul(1n+M.compound_avg_weight(w_sum, 1n+npp, max_ticks), 1n+npp)) == True{} : Bool}

# Law 13: A reorg producing a canonical end_hash different from db_pt.end_hash
# strictly invalidates the cached DB point and resolves to the freshly recomputed point.
law reorg_invalidates_mismatched_end_hash:
  for +finished: Bool
  for +db_pt: M.Point
  for +canon_end: Nat
  for +fresh_pt: M.Point
  for hne: {Nat.is_eq(M.pt_end(db_pt), canon_end) == False{} : Bool}
  {M.db_point_valid(finished, M.pt_end(db_pt), canon_end) == False{} : Bool}
  & {M.resolve_cached_point(finished, db_pt, canon_end, fresh_pt) == fresh_pt : M.Point}
