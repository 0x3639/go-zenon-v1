import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Phase 6 (`sync_reorg` — spec/09 §3.7, spec/02 §4.2, spec/08 §1.3 & §2.2) open universal formal laws.
# 18 non-vacuous universal `law` theorems proved constructively in PROOF.bend
# (zero @unsafe, zero ?TODO, passing both --check-only and Lean 4.34.0 --verdict).

# =============================================================================
# Group 1: Stage-2 Parallel Pre-Verification vs Serial Equivalence (1-3)
# =============================================================================

# Law 1: Stage-2 parallel pre-verification + Stage-4 commit is bit-for-bit identical to serial verification
law parallel_preverify_matches_serial:
  for +xs: List<&2, M.MomItem>
  {M.verify_batch_parallel(xs) == M.verify_batch_serial(xs) : M.VerifyRes}

# Law 2: Exact consensus error precedence: Stage-4 context check fires before Stage-2 hash/sig/pow errors
law parallel_error_precedence_context_before_crypto:
  for h_ok: Bool
  for s_ok: Bool
  for p_ok: Bool
  for st_ok: Bool
  for rest: List<&2, M.MomItem>
  {M.verify_batch_parallel(M.MItem{False{}, h_ok, s_ok, p_ok, st_ok} <> rest)
   == M.VRes{0n, M.VErrContext{}} : M.VerifyRes}

# Law 3: An all-valid batch is accepted in full at index == length(batch)
law parallel_batch_all_valid_accepts:
  for +xs: List<&2, M.MomItem>
  for hv: {M.all_items_valid(xs) == True{} : Bool}
  {M.verify_batch_parallel(xs)
   == M.VRes{List.length(&2, M.MomItem, xs), M.VOk{}} : M.VerifyRes}

# =============================================================================
# Group 2: 30-Block Strict `>` Longest-Chain Reorg & Atomic Rollback (4-8)
# =============================================================================

# Law 4: Rollback deeper than 30 blocks is unconditionally refused as misplaced without mutating state
law reorg_above_30_refused:
  for +ch: List<&2, Nat>
  for +mp: List<&2, Nat>
  for +fin: Nat
  for +fork_h: Nat
  for +side: List<&2, M.SideBlock>
  for +origin_peer: Nat
  for h_deep: {Nat.is_lt(30n, Nat.sub(List.length(&2, Nat, ch), fork_h)) == True{} : Bool}
  {M.reorg_import(M.SChain{ch, mp, fin}, fork_h, side, origin_peer)
   == M.RRes{M.ReorgErrMisplaced{}, M.SChain{ch, mp, fin}} : M.ReorgRes}

# Law 5: Side chain of equal or shorter height is refused as inconclusive without mutating state (strict `>`)
law reorg_equal_or_shorter_refused:
  for +ch: List<&2, Nat>
  for +mp: List<&2, Nat>
  for +fin: Nat
  for +fork_h: Nat
  for +side: List<&2, M.SideBlock>
  for +origin_peer: Nat
  for h_fork: {Nat.is_le(fork_h, List.length(&2, Nat, ch)) == True{} : Bool}
  for h_depth: {Nat.is_le(Nat.sub(List.length(&2, Nat, ch), fork_h), M.effective_reorg_cap(List.length(&2, Nat, ch), fin)) == True{} : Bool}
  for h_short: {Nat.is_le(Nat.add(fork_h, List.length(&2, M.SideBlock, side)), List.length(&2, Nat, ch)) == True{} : Bool}
  {M.reorg_import(M.SChain{ch, mp, fin}, fork_h, side, origin_peer)
   == M.RRes{M.ReorgErrInconclusive{}, M.SChain{ch, mp, fin}} : M.ReorgRes}

# Law 6: A failing side-chain batch atomically restores BOTH canonical chain and AccountPool mempool
law reorg_failed_side_batch_restores_canonical_and_mempool:
  for +ch: List<&2, Nat>
  for +mp: List<&2, Nat>
  for +fin: Nat
  for +fork_h: Nat
  for +side: List<&2, M.SideBlock>
  for +origin_peer: Nat
  for h_fork: {Nat.is_le(fork_h, List.length(&2, Nat, ch)) == True{} : Bool}
  for h_depth: {Nat.is_le(Nat.sub(List.length(&2, Nat, ch), fork_h), M.effective_reorg_cap(List.length(&2, Nat, ch), fin)) == True{} : Bool}
  for h_long: {Nat.is_lt(List.length(&2, Nat, ch), Nat.add(fork_h, List.length(&2, M.SideBlock, side))) == True{} : Bool}
  for h_bad: {M.side_batch_all_valid(side) == False{} : Bool}
  {M.reorg_import(M.SChain{ch, mp, fin}, fork_h, side, origin_peer)
   == M.RRes{M.ReorgErrSideInvalid{origin_peer}, M.SChain{ch, mp, fin}} : M.ReorgRes}

# Law 7: Reorg never crosses FinalityWatermark (fork_h < finalized <= frontier is always refused)
law reorg_respects_finality_watermark:
  for +ch: List<&2, Nat>
  for +mp: List<&2, Nat>
  for +fin: Nat
  for +fork_h: Nat
  for +side: List<&2, M.SideBlock>
  for +origin_peer: Nat
  for h_fin: {Nat.is_le(fin, List.length(&2, Nat, ch)) == True{} : Bool}
  for h_below: {Nat.is_lt(fork_h, fin) == True{} : Bool}
  {M.reorg_import(M.SChain{ch, mp, fin}, fork_h, side, origin_peer)
   == M.RRes{M.ReorgErrMisplaced{}, M.SChain{ch, mp, fin}} : M.ReorgRes}

# Law 8: Valid strictly-longer side chain within effective reorg cap commits and advances tip height
law reorg_valid_longer_side_commits_and_advances_height:
  for +ch: List<&2, Nat>
  for +mp: List<&2, Nat>
  for +fin: Nat
  for +fork_h: Nat
  for +side: List<&2, M.SideBlock>
  for +origin_peer: Nat
  for h_fork: {Nat.is_le(fork_h, List.length(&2, Nat, ch)) == True{} : Bool}
  for h_depth: {Nat.is_le(Nat.sub(List.length(&2, Nat, ch), fork_h), M.effective_reorg_cap(List.length(&2, Nat, ch), fin)) == True{} : Bool}
  for h_long: {Nat.is_lt(List.length(&2, Nat, ch), Nat.add(fork_h, List.length(&2, M.SideBlock, side))) == True{} : Bool}
  for h_good: {M.side_batch_all_valid(side) == True{} : Bool}
  {M.rres_status(M.reorg_import(M.SChain{ch, mp, fin}, fork_h, side, origin_peer)) == M.ReorgOk{} : M.ReorgStatus}
  & {M.schain_height(M.rres_chain(M.reorg_import(M.SChain{ch, mp, fin}, fork_h, side, origin_peer)))
     == Nat.add(fork_h, List.length(&2, M.SideBlock, side)) : Nat}
  & {M.schain_finalized(M.rres_chain(M.reorg_import(M.SChain{ch, mp, fin}, fork_h, side, origin_peer))) == fin : Nat}

# =============================================================================
# Group 3: Peer Quarantine & Session Attribution (9-11)
# =============================================================================

# Law 9: Failed side-chain import quarantines origin_peer ONLY and never affects any other peer
law side_chain_invalid_quarantines_origin_peer_only:
  for +qs: List<&2, Nat>
  for +origin_peer: Nat
  for +other: Nat
  for +sc: M.SyncChain
  for h_neq: {Nat.is_eq(origin_peer, other) == False{} : Bool}
  {M.nat_list_mem(M.quarantine_on_reorg_res(qs, M.RRes{M.ReorgErrSideInvalid{origin_peer}, sc}), origin_peer) == True{} : Bool}
  & {M.nat_list_mem(M.quarantine_on_reorg_res(qs, M.RRes{M.ReorgErrSideInvalid{origin_peer}, sc}), other)
     == M.nat_list_mem(qs, other) : Bool}

# Law 10: Rejected sync batch drops session_origin ONLY and preserves every other connected peer
law batch_rejected_drops_session_origin:
  for +cs: List<&2, Nat>
  for +idx: Nat
  for +err: M.VerifyErr
  for +session_origin: Nat
  for +other: Nat
  for h_fail: {M.verify_err_eq(err, M.VOk{}) == False{} : Bool}
  for h_neq: {Nat.is_eq(session_origin, other) == False{} : Bool}
  {M.nat_list_mem(M.drop_on_batch_rejected(cs, M.VRes{idx, err}, session_origin), session_origin) == False{} : Bool}
  & {M.nat_list_mem(M.drop_on_batch_rejected(cs, M.VRes{idx, err}, session_origin), other)
     == M.nat_list_mem(cs, other) : Bool}

# Law 11: Successful results leave quarantine/session sets untouched, and quarantine/drop are idempotent
law quarantine_and_drop_idempotent:
  for +qs: List<&2, Nat>
  for +cs: List<&2, Nat>
  for +p: Nat
  for +q: Nat
  for +sc: M.SyncChain
  for +idx: Nat
  {M.quarantine_on_reorg_res(qs, M.RRes{M.ReorgOk{}, sc}) == qs : List<&2, Nat>}
  & {M.drop_on_batch_rejected(cs, M.VRes{idx, M.VOk{}}, p) == cs : List<&2, Nat>}
  & {M.nat_list_mem(M.quarantine_add_origin(M.quarantine_add_origin(qs, p), p), q)
     == M.nat_list_mem(M.quarantine_add_origin(qs, p), q) : Bool}
  & {M.drop_session_origin(M.drop_session_origin(cs, p), p) == M.drop_session_origin(cs, p) : List<&2, Nat>}

# =============================================================================
# Group 4: RequestBudget, PeerDB Two-Tier Eviction, Fanout & E2E Story (12-18)
# =============================================================================

# Law 12: RequestBudget caps accepted debt at burst and disconnects iff debt + base + 8*misses > burst
law request_budget_bounded_debt_and_burst_disconnect:
  for +debt: Nat
  for +base_cost: Nat
  for +misses: Nat
  for +burst: Nat
  {Nat.is_le(M.bres_debt(M.budget_charge(debt, base_cost, misses, burst)), burst) == True{} : Bool}
  & {M.bres_allowed(M.budget_charge(debt, base_cost, misses, burst))
     == Nat.is_le(Nat.add(debt, Nat.add(base_cost, Nat.mul(8n, misses))), burst) : Bool}

# Law 13: Each miss adds exactly 8x penalty and refill is bounded and monotonically non-increasing in elapsed time
law request_budget_miss_penalty_8x_and_refill_monotone:
  for +base_cost: Nat
  for +misses: Nat
  for +debt: Nat
  for +elapsed: Nat
  for +rate: Nat
  {M.budget_cost(base_cost, 1n+misses) == Nat.add(8n, M.budget_cost(base_cost, misses)) : Nat}
  & {Nat.is_le(M.budget_refill(debt, elapsed, rate), debt) == True{} : Bool}
  & {Nat.is_le(M.budget_refill(debt, 1n+elapsed, rate), M.budget_refill(debt, elapsed, rate)) == True{} : Bool}

# Law 14: PeerDB Tier-1 eviction always picks the youngest newcomer before any established peer
law peerdb_evicts_youngest_newcomer_before_established:
  for +head: M.PeerRec
  for +tail: List<&2, M.PeerRec>
  for +now: Nat
  for +est_age: Nat
  for +p: M.PeerRec
  for h_mem: {M.peer_mem(head <> tail, p) == True{} : Bool}
  for h_new: {M.peer_is_newcomer(now, est_age, p) == True{} : Bool}
  {M.peer_is_newcomer(now, est_age, M.peerdb_select_victim(head, tail, now, est_age)) == True{} : Bool}
  & {Nat.is_le(M.prec_first(p), M.prec_first(M.peerdb_select_victim(head, tail, now, est_age))) == True{} : Bool}

# Law 15: PeerDB Tier-2 eviction (all established) picks from the largest origin group, breaking ties by oldest last_seen
law peerdb_established_evicts_largest_origin_group:
  for +head: M.PeerRec
  for +tail: List<&2, M.PeerRec>
  for +now: Nat
  for +est_age: Nat
  for +p: M.PeerRec
  for h_est: {M.all_established(head <> tail, now, est_age) == True{} : Bool}
  for h_mem: {M.peer_mem(head <> tail, p) == True{} : Bool}
  {Nat.is_le(
     M.origin_count(head <> tail, M.prec_origin(p)),
     M.origin_count(head <> tail, M.prec_origin(M.peerdb_select_victim(head, tail, now, est_age)))) == True{} : Bool}
  & ({M.origin_count(head <> tail, M.prec_origin(p))
      == M.origin_count(head <> tail, M.prec_origin(M.peerdb_select_victim(head, tail, now, est_age))) : Nat}
     -> {Nat.is_le(M.prec_last(M.peerdb_select_victim(head, tail, now, est_age)), M.prec_last(p)) == True{} : Bool})

# Law 16: Evicting the selected PeerDB victim removes its ID, strictly shrinks table size, and preserves all other IDs
law peerdb_eviction_reduces_size_and_preserves_others:
  for +head: M.PeerRec
  for +tail: List<&2, M.PeerRec>
  for +now: Nat
  for +est_age: Nat
  for +other_id: Nat
  for h_neq: {Nat.is_eq(other_id, M.prec_id(M.peerdb_select_victim(head, tail, now, est_age))) == False{} : Bool}
  {M.peer_id_mem(
     M.peer_remove_id(head <> tail, M.prec_id(M.peerdb_select_victim(head, tail, now, est_age))),
     M.prec_id(M.peerdb_select_victim(head, tail, now, est_age))) == False{} : Bool}
  & {Nat.is_lt(
       List.length(&2, M.PeerRec, M.peer_remove_id(head <> tail, M.prec_id(M.peerdb_select_victim(head, tail, now, est_age)))),
       List.length(&2, M.PeerRec, head <> tail)) == True{} : Bool}
  & {M.peer_id_mem(
       M.peer_remove_id(head <> tail, M.prec_id(M.peerdb_select_victim(head, tail, now, est_age))),
       other_id) == M.peer_id_mem(head <> tail, other_id) : Bool}

# Law 17: Momentum broadcast fanout is bounded by N, exact N for N <= 10, and isqrt satisfies exact floor-sqrt bounds
law broadcast_fanout_sqrt_bounded_by_peers:
  for +n: Nat
  {Nat.is_le(M.broadcast_full_count(n), n) == True{} : Bool}
  & ({Nat.is_le(n, 10n) == True{} : Bool} -> {M.broadcast_full_count(n) == n : Nat})
  & {Nat.is_le(Nat.mul(M.isqrt(n), M.isqrt(n)), n) == True{} : Bool}
  & {Nat.is_lt(n, Nat.mul(1n+M.isqrt(n), 1n+M.isqrt(n))) == True{} : Bool}

# Law 18: End-to-end concrete sync/reorg verification story and universal effective reorg cap bounds
law sync_reorg_end_to_end_story_and_invariants:
  for +frontier: Nat
  for +finalized: Nat
  {M.story_sync_reorg() == True{} : Bool}
  & {Nat.is_le(M.effective_reorg_cap(frontier, finalized), 30n) == True{} : Bool}
  & {Nat.is_le(M.effective_reorg_cap(frontier, finalized), Nat.sub(frontier, finalized)) == True{} : Bool}
