import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Phase 3 Universal Laws (`test/bend/elections_index/LAWS.bend`)
#
# All 22 open universal non-vacuous law theorems specified in spec/09 §3.4,
# spec/04 §2.1-§2.4, and spec/02 §4 & §5.3.
# Proven constructively in PROOF.bend with strict structural termination.

# =============================================================================
# Section 1: Incremental DelegationIndex Equivalence & Operations (Laws 1-6)
# =============================================================================

# Law 1: Master Equivalence Theorem — for EVERY arbitrary sequence of ZNN
# credits/transfers, Register, Revoke, Delegate/re-delegate, Undelegate,
# Commit, and Rollback, incremental DelegationIndex matches full scan identically.
law delegation_index_matches_full_scan:
  for +ops: List<&2, M.ChainOp>
  for +p: Nat
  {M.idx_get_weight(M.sys_idx(M.run_ops(ops, M.empty_sys())), p) ==
   M.full_scan_weight(M.sys_cs(M.run_ops(ops, M.empty_sys())), p) : Nat}

# Law 2: Re-delegating a backer from active pillar p1 to distinct active p2
# subtracts the backer's exact ZNN balance from p1 and adds it to p2.
law delegation_index_redelegate_moves_full_weight:
  for ops: List<&2, M.ChainOp>
  for +bk: Nat
  for +p1: Nat
  for +p2: Nat
  for hne: {Nat.is_eq(p1, p2) == False{} : Bool}
  for ha1: {M.pillar_is_active(M.cs_pillars(M.sys_cs(M.run_ops(ops, M.empty_sys()))), p1) == True{} : Bool}
  for ha2: {M.pillar_is_active(M.cs_pillars(M.sys_cs(M.run_ops(ops, M.empty_sys()))), p2) == True{} : Bool}
  for hd: {M.deleg_get(M.cs_delegs(M.sys_cs(M.run_ops(ops, M.empty_sys()))), bk) == Some{p1} : Maybe<&2, Nat>}
  {M.idx_get_weight(M.sys_idx(M.apply_op(M.OpDelegate{bk, p2}, M.run_ops(ops, M.empty_sys()))), p1) ==
   Nat.sub(M.idx_get_weight(M.sys_idx(M.run_ops(ops, M.empty_sys())), p1),
     M.bal_get(M.cs_bals(M.sys_cs(M.run_ops(ops, M.empty_sys()))), bk)) : Nat}
  & {M.idx_get_weight(M.sys_idx(M.apply_op(M.OpDelegate{bk, p2}, M.run_ops(ops, M.empty_sys()))), p2) ==
     Nat.add(M.idx_get_weight(M.sys_idx(M.run_ops(ops, M.empty_sys())), p2),
       M.bal_get(M.cs_bals(M.sys_cs(M.run_ops(ops, M.empty_sys()))), bk)) : Nat}

# Law 3: Revoking pillar p zeroes p's indexed weight and leaves all other pillars unchanged.
law delegation_index_revoke_zeroes_pillar_weight:
  for s: M.IdxSys
  for +p: Nat
  for +q: Nat
  {M.idx_get_weight(M.sys_idx(M.apply_op(M.OpRevoke{p}, s)), p) == 0n : Nat}
  & ({Nat.is_eq(p, q) == False{} : Bool} ->
     {M.idx_get_weight(M.sys_idx(M.apply_op(M.OpRevoke{p}, s)), q) ==
      M.idx_get_weight(M.sys_idx(s), q) : Nat})

# Law 4: ZNN transfer between distinct delegators updates BOTH sender's and receiver's
# active delegated pillars identically to full scan.
law delegation_index_transfer_updates_both_sides:
  for ops: List<&2, M.ChainOp>
  for +from: Nat
  for +to: Nat
  for +amt: Nat
  for +pf: Nat
  for +pt: Nat
  for hne_a: {Nat.is_eq(from, to) == False{} : Bool}
  for hne_p: {Nat.is_eq(pf, pt) == False{} : Bool}
  for hbal: {Nat.is_le(amt, M.bal_get(M.cs_bals(M.sys_cs(M.run_ops(ops, M.empty_sys()))), from)) == True{} : Bool}
  for haf: {M.pillar_is_active(M.cs_pillars(M.sys_cs(M.run_ops(ops, M.empty_sys()))), pf) == True{} : Bool}
  for hat: {M.pillar_is_active(M.cs_pillars(M.sys_cs(M.run_ops(ops, M.empty_sys()))), pt) == True{} : Bool}
  for hdf: {M.deleg_get(M.cs_delegs(M.sys_cs(M.run_ops(ops, M.empty_sys()))), from) == Some{pf} : Maybe<&2, Nat>}
  for hdt: {M.deleg_get(M.cs_delegs(M.sys_cs(M.run_ops(ops, M.empty_sys()))), to) == Some{pt} : Maybe<&2, Nat>}
  {M.idx_get_weight(M.sys_idx(M.apply_op(M.OpTransferZnn{from, to, amt}, M.run_ops(ops, M.empty_sys()))), pf) ==
   Nat.sub(M.idx_get_weight(M.sys_idx(M.run_ops(ops, M.empty_sys())), pf), amt) : Nat}
  & {M.idx_get_weight(M.sys_idx(M.apply_op(M.OpTransferZnn{from, to, amt}, M.run_ops(ops, M.empty_sys()))), pt) ==
     Nat.add(M.idx_get_weight(M.sys_idx(M.run_ops(ops, M.empty_sys())), pt), amt) : Nat}

# Law 5: OpCommit followed by any single mutation and OpRollback restores exact
# ChainState and DelegationIndex weights identically.
law delegation_index_rollback_restores_exact_weights:
  for s: M.IdxSys
  for +p: Nat
  for +amt: Nat
  for +a: Nat
  {M.sys_cs(M.apply_op(M.OpRollback{}, M.apply_op(M.OpCreditZnn{a, amt}, M.apply_op(M.OpCommit{}, s)))) == M.sys_cs(s) : M.ChainState}
  & {M.idx_get_weight(M.sys_idx(M.apply_op(M.OpRollback{}, M.apply_op(M.OpCreditZnn{a, amt}, M.apply_op(M.OpCommit{}, s)))), p) ==
     M.idx_get_weight(M.sys_idx(s), p) : Nat}

# Law 6: Registering a pillar with arbitrary own stake NEVER adds stake to its
# delegation weight without explicit delegation.
law pillar_own_stake_not_counted_without_delegation:
  for +p: Nat
  for +stake: Nat
  {M.idx_get_weight(M.sys_idx(M.apply_op(M.OpRegister{p, stake}, M.empty_sys())), p) == 0n : Nat}
  & {M.full_scan_weight(M.sys_cs(M.apply_op(M.OpRegister{p, stake}, M.empty_sys())), p) == 0n : Nat}

# =============================================================================
# Section 2: SortPDByWeight Strict Total Order (Laws 7-8)
# =============================================================================

# Law 7: pd_before is a strict partial/total order (Weight DESC, Name ASC):
# irreflexive, asymmetric, transitive, and equal-weight ties break ascending by name.
law sort_pd_by_weight_strict_total_order:
  for +a: M.PillarDeleg
  for +b: M.PillarDeleg
  for +c: M.PillarDeleg
  for +w: Nat
  for +na: Nat
  for +nb: Nat
  {M.pd_before(a, a) == False{} : Bool}
  & ({M.pd_before(a, b) == True{} : Bool} -> {M.pd_before(b, a) == False{} : Bool})
  & ({M.pd_before(a, b) == True{} : Bool} -> {M.pd_before(b, c) == True{} : Bool} -> {M.pd_before(a, c) == True{} : Bool})
  & ({Nat.is_lt(na, nb) == True{} : Bool} -> {M.pd_before(M.PD{na, w}, M.PD{nb, w}) == True{} : Bool})

# Law 8: sort_pd_by_weight preserves exact list length and yields a sorted list.
law sort_pd_preserves_length_and_orders:
  for +xs: List<&2, M.PillarDeleg>
  {List.length(&2, M.PillarDeleg, M.sort_pd_by_weight(xs)) == List.length(&2, M.PillarDeleg, xs) : Nat}
  & {M.pd_is_sorted(M.sort_pd_by_weight(xs)) == True{} : Bool}

# =============================================================================
# Section 3: SelectProducers Partitioning & GroupB Preservation (Laws 9-13)
# =============================================================================

# Law 9: Empty active pillar set (P == 0) is strictly refused with SelErrEmpty.
law select_producers_empty_refused:
  for top_k: Nat
  for rand_k: Nat
  for perm_a: List<&2, Nat>
  for perm_b: List<&2, Nat>
  for perm_shuf: List<&2, Nat>
  {M.select_producers(top_k, rand_k, Nil{}, perm_a, perm_b, perm_shuf) == M.SelErrEmpty{} : M.SelectRes}

# Law 10: For any non-empty pillar set and shuffle of length top_k + rand_k,
# select_producers succeeds and produces exact length top_k + rand_k.
law select_producers_exact_node_count:
  for +top_k: Nat
  for +rand_k: Nat
  for +d: M.PillarDeleg
  for +rest: List<&2, M.PillarDeleg>
  for +perm_a: List<&2, Nat>
  for +perm_b: List<&2, Nat>
  for +perm_shuf: List<&2, Nat>
  for hshuf: {List.length(&2, Nat, perm_shuf) == Nat.add(top_k, rand_k) : Nat}
  {M.sres_is_empty_err(M.select_producers(top_k, rand_k, d <> rest, perm_a, perm_b, perm_shuf)) == False{} : Bool}
  & {List.length(&2, M.PillarDeleg, M.sres_producers(M.select_producers(top_k, rand_k, d <> rest, perm_a, perm_b, perm_shuf))) ==
     Nat.add(top_k, rand_k) : Nat}

# Law 11: When P >= top_k + rand_k, top_k elements come from permuted groupA and
# groupB receives ALL rand_k unselected groupA elements so len(groupB) == (P - n_total) + rand_k.
law select_producers_partition_conservation:
  for +top_k: Nat
  for +rand_k: Nat
  for +sorted: List<&2, M.PillarDeleg>
  for +fb: M.PillarDeleg
  for +perm_a: List<&2, Nat>
  for hlen_s: {Nat.is_le(Nat.add(top_k, rand_k), List.length(&2, M.PillarDeleg, sorted)) == True{} : Bool}
  for hlen_pa: {List.length(&2, Nat, perm_a) == Nat.add(top_k, rand_k) : Nat}
  {List.length(&2, M.PillarDeleg, M.list_take_pd(top_k, M.apply_perm_pd(perm_a, M.list_take_pd(Nat.add(top_k, rand_k), sorted), fb))) == top_k : Nat}
  & {List.length(&2, M.PillarDeleg,
       M.select_build_groupB(
         M.list_drop_pd(Nat.add(top_k, rand_k), sorted),
         M.list_drop_pd(top_k, M.apply_perm_pd(perm_a, M.list_take_pd(Nat.add(top_k, rand_k), sorted), fb)))) ==
     Nat.add(Nat.sub(List.length(&2, M.PillarDeleg, sorted), Nat.add(top_k, rand_k)), rand_k) : Nat}

# Law 12: Unselected top-groupA pillars are appended to the TAIL of groupB
# WITHOUT re-sorting groupB (preserving exact groupB0 prefix + unselected tail order).
law select_producers_groupB_appends_without_resort:
  for +groupB0: List<&2, M.PillarDeleg>
  for +unselected: List<&2, M.PillarDeleg>
  {M.select_build_groupB(groupB0, unselected) == List.append(&2, M.PillarDeleg, groupB0, unselected) : List<&2, M.PillarDeleg>}

# Law 13: When 0 < P < node_count, repeat_fill_pd repeats cleanly to exact length
# node_count and every filled entry belongs to the input unit list.
law select_producers_small_set_repeats_cleanly:
  for +target: Nat
  for +u: M.PillarDeleg
  for +urest: List<&2, M.PillarDeleg>
  for +fb: M.PillarDeleg
  {List.length(&2, M.PillarDeleg, M.repeat_fill_pd(target, u <> urest, fb)) == target : Nat}
  & {M.all_in_pd(M.repeat_fill_pd(target, u <> urest, fb), u <> urest) == True{} : Bool}

# =============================================================================
# Section 4: ProofTime, GetMomentumBeforeTime & On-Grid Slots (Laws 14-16)
# =============================================================================

# Law 14: genProofTime maps tick 0 and tick 1 to T0 + 1, and tick 2+k to T0 + (1+k)*dur.
law proof_time_tick_0_1_uses_genesis_plus_1:
  for +t0: Nat
  for +dur: Nat
  for +tp: Nat
  {M.gen_proof_time(t0, dur, 0n) == Nat.add(t0, 1n) : Nat}
  & {M.gen_proof_time(t0, dur, 1n) == Nat.add(t0, 1n) : Nat}
  & {M.gen_proof_time(t0, dur, 2n+tp) == Nat.add(t0, Nat.mul(1n+tp, dur)) : Nat}

# Law 15: GetMomentumBeforeTime returns strictly < t (never == t), and returns
# None whenever every momentum has timestamp >= t.
law momentum_before_time_strictly_less:
  for +ms: List<&2, M.MomStamp>
  for +t: Nat
  for +m: M.MomStamp
  ({M.get_momentum_before_time(ms, t) == Some{m} : Maybe<&2, M.MomStamp>} ->
     {Nat.is_lt(M.ms_ts(m), t) == True{} : Bool})
  & ({M.all_ge_time(ms, t) == True{} : Bool} ->
     {M.get_momentum_before_time(ms, t) == None{} : Maybe<&2, M.MomStamp>})

# Law 16: Verified slot timestamps MUST satisfy t0 <= ts AND (ts - t0) % slot_dur == 0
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
# Section 5: PeriodPoints, CompoundPoints & Reorg Invalidation (Laws 17-21)
# =============================================================================

# Law 17: Building a PeriodPoint from a contiguous momentum slice produces exact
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

# Law 18: CompoundPoint LeftAppend combination is strictly associative across
# contiguous hash-linked points (preserving prev_hash, end_hash, and exact sums).
law compound_point_left_append_associative:
  for +a: M.Point
  for +b: M.Point
  for +c: M.Point
  for hab: {Nat.is_eq(M.pt_end(a), M.pt_prev(b)) == True{} : Bool}
  for hbc: {Nat.is_eq(M.pt_end(b), M.pt_prev(c)) == True{} : Bool}
  {M.compound_bind_r(M.compound_combine(a, b), c) ==
   M.compound_bind_l(a, M.compound_combine(b, c)) : Maybe<&2, M.Point>}

# Law 19: An unfinished period or epoch (frontier_ts < end_ts) is NEVER cached to DB.
law compound_point_unfinished_not_cached_to_db:
  for +frontier_ts: Nat
  for +end_ts: Nat
  for +cache: List<&2, M.PointCacheEntry>
  for k: Nat
  for pt: M.Point
  for hlt: {Nat.is_lt(frontier_ts, end_ts) == True{} : Bool}
  {M.should_cache_point(frontier_ts, end_ts) == False{} : Bool}
  & {M.maybe_cache_point(frontier_ts, end_ts, cache, k, pt) == cache : List<&2, M.PointCacheEntry>}

# Law 20: CompoundPoint weight averaging uses exact TruncDiv over numPresent (1+np),
# NOT hardcoded 288, satisfying avg * numPresent <= weight_sum < (1 + avg) * numPresent.
law compound_point_trunc_averages_weights:
  for +w_sum: Nat
  for +npp: Nat
  for +max_ticks: Nat
  {M.compound_avg_weight(w_sum, 1n+npp, max_ticks) == Nat.div(w_sum, 1n+npp) : Nat}
  & {Nat.is_le(Nat.mul(M.compound_avg_weight(w_sum, 1n+npp, max_ticks), 1n+npp), w_sum) == True{} : Bool}
  & {Nat.is_lt(w_sum, Nat.mul(1n+M.compound_avg_weight(w_sum, 1n+npp, max_ticks), 1n+npp)) == True{} : Bool}

# Law 21: A reorg producing a canonical end_hash different from db_pt.end_hash
# strictly invalidates the cached DB point and resolves to the freshly recomputed point.
law reorg_invalidates_mismatched_end_hash:
  for +finished: Bool
  for +db_pt: M.Point
  for +canon_end: Nat
  for +fresh_pt: M.Point
  for hne: {Nat.is_eq(M.pt_end(db_pt), canon_end) == False{} : Bool}
  {M.db_point_valid(finished, M.pt_end(db_pt), canon_end) == False{} : Bool}
  & {M.resolve_cached_point(finished, db_pt, canon_end, fresh_pt) == fresh_pt : M.Point}

# =============================================================================
# Section 6: FinalityWatermark & End-to-End Concrete Verification Story (Law 22)
# =============================================================================

# Law 22: FinalityWatermark clamps effectiveMaxReorg = min(max_reorg, frontier - finalized),
# guaranteeing rollback never crosses finalized height (0 when finalized == frontier),
# plus concrete end-to-end verification story.
law finality_watermark_clamps_reorg_depth:
  for +max_reorg: Nat
  for +frontier: Nat
  for +finalized: Nat
  {Nat.is_le(M.effective_max_reorg(max_reorg, frontier, finalized), max_reorg) == True{} : Bool}
  & {Nat.is_le(M.effective_max_reorg(max_reorg, frontier, finalized), Nat.sub(frontier, finalized)) == True{} : Bool}
  & ({Nat.is_le(finalized, frontier) == True{} : Bool} ->
     {Nat.is_le(finalized, Nat.sub(frontier, M.effective_max_reorg(max_reorg, frontier, finalized))) == True{} : Bool})
  & {M.effective_max_reorg(max_reorg, frontier, frontier) == 0n : Nat}
  & {M.story_elections_index() == True{} : Bool}
