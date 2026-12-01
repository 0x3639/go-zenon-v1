import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Phase 4B Universal Laws (`test/bend/rewards/LAWS.bend`)
#
# Exactly 53 open universal non-vacuous `law` theorems covering every subsystem
# of spec/09 §3.5 (`rewards`) and spec/06 (§1 ABICommon, §3 Pillar, §5 Sentinel, §6 Stake).
# Proven constructively in PROOF.bend with strict structural termination.

# =============================================================================
# Section 1: ZNN & QSR Emission Schedules & Pool Share Conservation (Laws 1-7)
# =============================================================================

# Law 1: NetworkZnnRewardConfig bounds (3 <= units <= 10 for all epochs),
# tick 0 (e < 30) emits 10 units (14,400 ZNN), and e >= 300 clamps to 3 units (4,320 ZNN).
law znn_emission_schedule_bounds:
  for +e: Nat
  for +k: Nat
  {Nat.is_le(3n, M.znn_epoch_units(e)) == True{} : Bool}
  & {Nat.is_le(M.znn_epoch_units(e), 10n) == True{} : Bool}
  & {M.znn_epoch_units(300n+k) == 3n : Nat}
  & ({Nat.is_lt(e, 30n) == True{} : Bool} -> {M.znn_epoch_units(e) == 10n : Nat})

# Law 2: NetworkQsrRewardConfig bounds (1 <= units <= 4 for all epochs),
# ticks 0..3 (e < 120) emit 4 units (20,000 QSR), and e >= 210 clamps to 1 unit (5,000 QSR).
law qsr_emission_schedule_bounds:
  for +e: Nat
  for +k: Nat
  {Nat.is_le(1n, M.qsr_epoch_units(e)) == True{} : Bool}
  & {Nat.is_le(M.qsr_epoch_units(e), 4n) == True{} : Bool}
  & {M.qsr_epoch_units(210n+k) == 1n : Nat}
  & ({Nat.is_lt(e, 120n) == True{} : Bool} -> {M.qsr_epoch_units(e) == 4n : Nat})

# Law 3: Per-contract ZNN pools (50% + 24% + 13% + 13% = 100%) NEVER exceed epoch ZNN budget.
law znn_pool_shares_conserve_budget:
  for +z: Nat
  {Nat.is_le(
     Nat.add(M.znn_pillar_prod_pool(z),
       Nat.add(M.znn_pillar_deleg_pool(z),
         Nat.add(M.znn_sentinel_pool(z), M.znn_liquidity_pool(z)))),
     z) == True{} : Bool}

# Law 4: On any exact multiple of 100, ZNN pools equal exact (50k, 24k, 13k, 13k) summing to 100k.
law znn_pool_shares_exact_on_hundreds:
  for +k: Nat
  {M.znn_pillar_prod_pool(Nat.mul(100n, k)) == Nat.mul(50n, k) : Nat}
  & {M.znn_pillar_deleg_pool(Nat.mul(100n, k)) == Nat.mul(24n, k) : Nat}
  & {M.znn_sentinel_pool(Nat.mul(100n, k)) == Nat.mul(13n, k) : Nat}
  & {M.znn_liquidity_pool(Nat.mul(100n, k)) == Nat.mul(13n, k) : Nat}

# Law 5: Per-contract QSR pools (25% + 25% + 50% = 100%) NEVER exceed epoch QSR budget.
law qsr_pool_shares_conserve_budget:
  for +q: Nat
  {Nat.is_le(
     Nat.add(M.qsr_sentinel_pool(q),
       Nat.add(M.qsr_liquidity_pool(q), M.qsr_stake_pool(q))),
     q) == True{} : Bool}

# Law 6: On any exact multiple of 100, QSR pools equal exact (25k, 25k, 50k) summing to 100k.
law qsr_pool_shares_exact_on_hundreds:
  for +k: Nat
  {M.qsr_sentinel_pool(Nat.mul(100n, k)) == Nat.mul(25n, k) : Nat}
  & {M.qsr_liquidity_pool(Nat.mul(100n, k)) == Nat.mul(25n, k) : Nat}
  & {M.qsr_stake_pool(Nat.mul(100n, k)) == Nat.mul(50n, k) : Nat}

# Law 7: Pillar per-momentum reward uses floor division so (1+mp) momentums never over-emit.
law pillar_per_momentum_pool_bounded:
  for +z: Nat
  for +mp: Nat
  {Nat.is_le(Nat.mul(M.pillar_prod_per_mom(z, 1n+mp), 1n+mp), M.znn_pillar_prod_pool(z)) == True{} : Bool}
  & {Nat.is_le(Nat.mul(M.pillar_deleg_per_mom(z, 1n+mp), 1n+mp), M.znn_pillar_deleg_pool(z)) == True{} : Bool}

# =============================================================================
# Section 2: Zero-Lock Delegation & 288-Tick Epoch Snapshot Isolation (Laws 8-14)
# =============================================================================

# Law 8: Delegation & Undelegation are strictly zero-lock: every account balance and
# total ZNN supply remain identically unchanged.
law delegation_zero_lock_preserves_balance:
  for +accts: List<&2, M.DelegAcct>
  for +a: Nat
  for +p: Nat
  for +q: Nat
  {M.acct_bal(M.delegate_acct(accts, a, p), q) == M.acct_bal(accts, q) : Nat}
  & {M.acct_bal(M.undelegate_acct(accts, a), q) == M.acct_bal(accts, q) : Nat}
  & {M.total_znn_supply(M.delegate_acct(accts, a, p)) == M.total_znn_supply(accts) : Nat}
  & {M.total_znn_supply(M.undelegate_acct(accts, a)) == M.total_znn_supply(accts) : Nat}

# Law 9: Total delegated weight across all accounts NEVER exceeds total ZNN supply.
law delegation_total_weight_le_total_znn:
  for +accts: List<&2, M.DelegAcct>
  {Nat.is_le(M.total_delegated_weight(accts), M.total_znn_supply(accts)) == True{} : Bool}

# Law 10: Every single pillar's delegated weight is <= total delegated weight (and <= total ZNN).
law delegation_single_pillar_weight_le_total_delegated:
  for +accts: List<&2, M.DelegAcct>
  for +p: Nat
  {Nat.is_le(M.pillar_deleg_weight(accts, p), M.total_delegated_weight(accts)) == True{} : Bool}
  & {Nat.is_le(M.pillar_deleg_weight(accts, p), M.total_znn_supply(accts)) == True{} : Bool}

# Law 11: Any two distinct pillars have disjoint backer weights summing to <= total delegated ZNN.
law delegation_disjoint_pillars_sum_le_total_znn:
  for +accts: List<&2, M.DelegAcct>
  for +p1: Nat
  for +p2: Nat
  for hne: {Nat.is_eq(p1, p2) == False{} : Bool}
  {Nat.is_le(Nat.add(M.pillar_deleg_weight(accts, p1), M.pillar_deleg_weight(accts, p2)),
     M.total_delegated_weight(accts)) == True{} : Bool}

# Law 12: Calling Undelegate on live state NEVER alters any captured epoch 288-tick snapshot weight.
law epoch_snapshot_isolated_across_undelegate:
  for +ds: M.DelegState
  for +a: Nat
  for +bk: Nat
  for +nt: Nat
  {M.ds_snap(M.ds_undelegate(ds, a)) == M.ds_snap(ds) : List<&2, M.BackerEpochRow>}
  & {M.snap_backer_avg(M.ds_snap(M.ds_undelegate(ds, a)), bk, nt) ==
     M.snap_backer_avg(M.ds_snap(ds), bk, nt) : Nat}

# Law 13: A backer's averaged epoch weight over (1+ntp) ticks never exceeds its per-tick balance cap.
law epoch_backer_avg_bounded_by_max_tick:
  for +ws: List<&2, Nat>
  for +cap: Nat
  for +ntp: Nat
  for hall: {M.all_le_nat(ws, cap) == True{} : Bool}
  for hlen: {Nat.is_le(List.length(&2, Nat, ws), 1n+ntp) == True{} : Bool}
  {Nat.is_le(M.epoch_backer_avg_weight(ws, 1n+ntp), cap) == True{} : Bool}

# Law 14: Sum of floored per-backer epoch averages never exceeds floored total epoch tick sum.
law epoch_backer_avg_sum_conserves_tick_total:
  for +rows: List<&2, List<&2, Nat>>
  for +ntp: Nat
  {Nat.is_le(M.sum_backer_avgs(rows, 1n+ntp), Nat.div(M.sum_all_rows(rows), 1n+ntp)) == True{} : Bool}

# =============================================================================
# Section 3: EpochRewardTermsSpork — Unsettled Protection & Pruning (Laws 15-21)
# =============================================================================

# Law 15: When EpochRewardTermsSpork is inactive, resolve_terms always returns live cur_terms.
law terms_spork_inactive_uses_live_terms:
  for +recs: List<&2, M.TermRec>
  for +cur: M.TermsPair
  for +e: Nat
  {M.resolve_terms(False{}, recs, cur, e) == cur : M.TermsPair}

# Law 16: Updating terms under EpochRewardTermsSpork takes effect at exact epoch (1 + cur_e).
law terms_update_sets_effective_next_epoch:
  for +recs: List<&2, M.TermRec>
  for +old_t: M.TermsPair
  for +new_t: M.TermsPair
  for +cur_e: Nat
  for +u: Nat
  for hs: {M.terms_strictly_sorted(recs) == True{} : Bool}
  for hle_all: {M.terms_head_le(recs, cur_e) == True{} : Bool}
  {M.resolve_terms(True{}, M.update_pillar_terms(True{}, Nil{}, old_t, new_t, cur_e, u), old_t, 1n+cur_e) == new_t : M.TermsPair}
  & {M.terms_strictly_sorted(M.update_pillar_terms(True{}, recs, old_t, new_t, cur_e, u)) == True{} : Bool}

# Law 17: First terms update at cur_e seeds baseline old_t at epoch 0, so EVERY unsettled
# epoch e <= cur_e still resolves to old_t (even when live pillarInfo already holds new_t).
law terms_update_first_change_protects_unsettled_epochs:
  for +old_t: M.TermsPair
  for +new_t: M.TermsPair
  for +cur_e: Nat
  for +u: Nat
  for +e: Nat
  for hle: {Nat.is_le(e, cur_e) == True{} : Bool}
  {M.resolve_terms(True{}, M.update_pillar_terms(True{}, Nil{}, old_t, new_t, cur_e, u), new_t, e) == old_t : M.TermsPair}

# Law 18: Updating terms at cur_e preserves resolve_terms for EVERY unsettled epoch e in [u .. cur_e].
law terms_update_preserves_existing_unsettled_epoch:
  for +recs: List<&2, M.TermRec>
  for +old_t: M.TermsPair
  for +new_t: M.TermsPair
  for +cur_e: Nat
  for +u: Nat
  for +e: Nat
  for hs: {M.terms_strictly_sorted(recs) == True{} : Bool}
  for hcov: {M.terms_head_le(recs, u) == True{} : Bool}
  for hue: {Nat.is_le(u, e) == True{} : Bool}
  for hec: {Nat.is_le(e, cur_e) == True{} : Bool}
  {M.resolve_terms(True{}, M.update_pillar_terms(True{}, recs, old_t, new_t, cur_e, u), new_t, e) ==
   M.resolve_terms(True{}, recs, old_t, e) : M.TermsPair}

# Law 19: Pruning strictly below governing record of target preserves resolve_terms at target
# and every future epoch e >= target, while keeping the list strictly sorted.
law terms_prune_preserves_governing_and_future:
  for +recs: List<&2, M.TermRec>
  for +cur: M.TermsPair
  for +target: Nat
  for +e: Nat
  for hs: {M.terms_strictly_sorted(recs) == True{} : Bool}
  for hge: {Nat.is_le(target, e) == True{} : Bool}
  {M.resolve_terms(True{}, M.prune_terms_for_epoch(recs, target), cur, e) ==
   M.resolve_terms(True{}, recs, cur, e) : M.TermsPair}
  & {M.terms_strictly_sorted(M.prune_terms_for_epoch(recs, target)) == True{} : Bool}

# Law 20: Two consecutive updates within the same cur_e cleanly overwrite (1 + cur_e) without duplicates.
law terms_update_same_epoch_overwrites_next:
  for +old_t: M.TermsPair
  for +mid_t: M.TermsPair
  for +fin_t: M.TermsPair
  for +cur_e: Nat
  for +u: Nat
  for hu: {Nat.is_le(u, cur_e) == True{} : Bool}
  {M.resolve_terms(True{},
     M.update_pillar_terms(True{},
       M.update_pillar_terms(True{}, Nil{}, old_t, mid_t, cur_e, u),
       mid_t, fin_t, cur_e, u),
     fin_t, 1n+cur_e) == fin_t : M.TermsPair}
  & {M.resolve_terms(True{},
       M.update_pillar_terms(True{},
         M.update_pillar_terms(True{}, Nil{}, old_t, mid_t, cur_e, u),
         mid_t, fin_t, cur_e, u),
       fin_t, cur_e) == old_t : M.TermsPair}

# Law 21: Valid pillar terms enforce both giveBlock <= 100 and giveDelegate <= 100.
law terms_percentages_bounded_by_100:
  for +gb: Nat
  for +gd: Nat
  for hv: {M.valid_terms(M.TPair{gb, gd}) == True{} : Bool}
  {Nat.is_le(gb, 100n) == True{} : Bool}
  & {Nat.is_le(gd, 100n) == True{} : Bool}

# =============================================================================
# Section 4: Pillar Two-Pool Split & Zero-Backer Fallback (Laws 22-31)
# =============================================================================

# Law 22: Expected blocks == 0 yields strictly 0 for BOTH BlockReward and DelegationReward.
law pillar_zero_expected_earns_zero:
  for +p_mom: Nat
  for +d_mom: Nat
  for +prod: Nat
  for +w_p: Nat
  for +b_exp: Nat
  for +w_tot: Nat
  {M.pillar_block_reward(p_mom, prod, 0n) == 0n : Nat}
  & {M.pillar_deleg_reward(d_mom, prod, 0n, w_p, b_exp, w_tot) == 0n : Nat}

# Law 23: Total epoch delegation weight == 0 yields strictly 0 DelegationReward.
law pillar_zero_total_weight_deleg_reward_zero:
  for +d_mom: Nat
  for +prod: Nat
  for +exp_n: Nat
  for +w_p: Nat
  for +b_exp: Nat
  {M.pillar_deleg_reward(d_mom, prod, exp_n, w_p, b_exp, 0n) == 0n : Nat}

# Law 24: Whenever giveBlock <= 100 and giveDelegate <= 100, toGive <= BlockReward + DelegationReward.
law pillar_to_give_le_total_reward:
  for +br: Nat
  for +dr: Nat
  for +gb: Nat
  for +gd: Nat
  for hgb: {Nat.is_le(gb, 100n) == True{} : Bool}
  for hgd: {Nat.is_le(gd, 100n) == True{} : Bool}
  {Nat.is_le(M.pillar_to_give(br, dr, gb, gd), Nat.add(br, dr)) == True{} : Bool}

# Law 25: owner_base + toGive == BlockReward + DelegationReward identically for valid percentages.
law pillar_owner_plus_to_give_equals_total:
  for +br: Nat
  for +dr: Nat
  for +gb: Nat
  for +gd: Nat
  for hgb: {Nat.is_le(gb, 100n) == True{} : Bool}
  for hgd: {Nat.is_le(gd, 100n) == True{} : Bool}
  {Nat.add(Nat.sub(Nat.add(br, dr), M.pillar_to_give(br, dr, gb, gd)),
     M.pillar_to_give(br, dr, gb, gd)) == Nat.add(br, dr) : Nat}

# Law 26: Exact boundary splits: (0,0) -> 0; (100,0) -> BlockReward; (0,100) -> DelegationReward.
law pillar_give_boundary_splits_exact:
  for +br: Nat
  for +dr: Nat
  {M.pillar_to_give(br, dr, 0n, 0n) == 0n : Nat}
  & {M.pillar_to_give(br, dr, 100n, 0n) == br : Nat}
  & {M.pillar_to_give(br, dr, 0n, 100n) == dr : Nat}

# Law 27: (100, 100) routes the entire BlockReward + DelegationReward to toGive (owner_base == 0).
law pillar_give_100_gives_all_to_delegators:
  for +br: Nat
  for +dr: Nat
  {M.pillar_to_give(br, dr, 100n, 100n) == Nat.add(br, dr) : Nat}
  & {Nat.sub(Nat.add(br, dr), M.pillar_to_give(br, dr, 100n, 100n)) == 0n : Nat}

# Law 28: Zero-backer fallback: when total_backer_w == 0, RewardWithdrawAddress receives the
# ENTIRE (BlockReward + DelegationReward) including toGive (never burned!).
law pillar_zero_backer_fallback_pays_withdraw_addr:
  for +br: Nat
  for +dr: Nat
  for +gb: Nat
  for +gd: Nat
  for +ws: List<&2, Nat>
  for hgb: {Nat.is_le(gb, 100n) == True{} : Bool}
  for hgd: {Nat.is_le(gd, 100n) == True{} : Bool}
  {M.psplit_owner(M.pillar_split(br, dr, gb, gd, 0n, ws)) == Nat.add(br, dr) : Nat}
  & {M.sum_nats(M.psplit_backers(M.pillar_split(br, dr, gb, gd, 0n, ws))) == 0n : Nat}

# Law 29: Backer distribution conserves toGive and total pillar payout never exceeds BlockReward + DelegationReward.
law pillar_backer_distribution_conserves_to_give:
  for +br: Nat
  for +dr: Nat
  for +gb: Nat
  for +gd: Nat
  for +total_w: Nat
  for +ws: List<&2, Nat>
  for hgb: {Nat.is_le(gb, 100n) == True{} : Bool}
  for hgd: {Nat.is_le(gd, 100n) == True{} : Bool}
  for hws: {Nat.is_le(M.sum_nats(ws), total_w) == True{} : Bool}
  {Nat.is_le(
     Nat.add(M.psplit_owner(M.pillar_split(br, dr, gb, gd, total_w, ws)),
       M.sum_nats(M.psplit_backers(M.pillar_split(br, dr, gb, gd, total_w, ws)))),
     Nat.add(br, dr)) == True{} : Bool}

# Law 30: Pillar DelegationReward is monotone non-decreasing in produced blocks.
law pillar_deleg_reward_monotone_in_produced:
  for +d_mom: Nat
  for +p1: Nat
  for +p2: Nat
  for +exp_n: Nat
  for +w_p: Nat
  for +b_exp: Nat
  for +w_tot: Nat
  for hle: {Nat.is_le(p1, p2) == True{} : Bool}
  {Nat.is_le(M.pillar_deleg_reward(d_mom, p1, exp_n, w_p, b_exp, w_tot),
     M.pillar_deleg_reward(d_mom, p2, exp_n, w_p, b_exp, w_tot)) == True{} : Bool}

# Law 31: When prod <= exp and w_p <= w_tot, a pillar's DelegationReward NEVER exceeds d_mom * b_exp_tot.
law pillar_full_production_bounded_by_epoch_deleg_pool:
  for +d_mom: Nat
  for +prod: Nat
  for +ep: Nat
  for +w_p: Nat
  for +b_exp: Nat
  for +wp: Nat
  for hpe: {Nat.is_le(prod, 1n+ep) == True{} : Bool}
  for hww: {Nat.is_le(w_p, 1n+wp) == True{} : Bool}
  {Nat.is_le(M.pillar_deleg_reward(d_mom, prod, 1n+ep, w_p, b_exp, 1n+wp),
     Nat.mul(d_mom, b_exp)) == True{} : Bool}

# =============================================================================
# Section 5: Sentinel Strict `> 90%` Uptime & Equal Distribution (Laws 32-37)
# =============================================================================

# Law 32: Exact 90% uptime (9k of 10k, including 77,760s of 86,400s) is strictly NOT eligible.
law sentinel_exact_90pct_not_eligible:
  for +k: Nat
  for +start_t: Nat
  {M.sentinel_uptime_eligible(Nat.mul(10n, k), start_t, Nat.add(start_t, Nat.mul(9n, k))) == False{} : Bool}

# Law 33: Any uptime strictly above 90% (9k + 1 + extra of 10k, e.g. 77,761s of 86,400s) IS eligible.
law sentinel_above_90pct_is_eligible:
  for +k: Nat
  for +start_t: Nat
  for +extra: Nat
  {M.sentinel_uptime_eligible(Nat.mul(10n, k), start_t, Nat.add(start_t, Nat.add(Nat.mul(9n, k), 1n+extra))) == True{} : Bool}

# Law 34: Non-positive interval (end_t <= start_t) is strictly NOT eligible (even if day_secs == 0).
law sentinel_nonpositive_interval_not_eligible:
  for +day_secs: Nat
  for +start_t: Nat
  for +end_t: Nat
  for hle: {Nat.is_le(end_t, start_t) == True{} : Bool}
  {M.sentinel_uptime_eligible(day_secs, start_t, end_t) == False{} : Bool}

# Law 35: Sentinel uptime eligibility is monotone non-decreasing in end_t.
law sentinel_uptime_monotone_in_end:
  for +day_secs: Nat
  for +start_t: Nat
  for +e1: Nat
  for +e2: Nat
  for hle: {Nat.is_le(e1, e2) == True{} : Bool}
  for helig: {M.sentinel_uptime_eligible(day_secs, start_t, e1) == True{} : Bool}
  {M.sentinel_uptime_eligible(day_secs, start_t, e2) == True{} : Bool}

# Law 36: Equal-share sentinel distribution conserves BOTH ZNN and QSR pools (and pays 0 when count == 0).
law sentinel_equal_distribution_conserves_pools:
  for +z_tot: Nat
  for +q_tot: Nat
  for +c: Nat
  {Nat.is_le(Nat.mul(M.sshare_znn(M.sentinel_distribute(z_tot, q_tot, c)), c), z_tot) == True{} : Bool}
  & {Nat.is_le(Nat.mul(M.sshare_qsr(M.sentinel_distribute(z_tot, q_tot, c)), c), q_tot) == True{} : Bool}
  & {M.sshare_znn(M.sentinel_distribute(z_tot, q_tot, 0n)) == 0n : Nat}
  & {M.sshare_qsr(M.sentinel_distribute(z_tot, q_tot, 0n)) == 0n : Nat}

# Law 37: An address with an existing Sentinel record (even revoked) can NEVER re-register.
law sentinel_revoked_address_cannot_reregister:
  for +znn_amt: Nat
  for +req_znn: Nat
  {M.sentinel_register_allowed(True{}, znn_amt, req_znn) == False{} : Bool}

# =============================================================================
# Section 6: Stake Duration Weighting & Epoch Share Distribution (Laws 38-43)
# =============================================================================

# Law 38: 1-month stake weightedAmount == exact Amount (((9 + 1) * amt) / 10 == amt).
law stake_1_month_weight_equals_amount:
  for +amt: Nat
  {M.stake_weighted_amount(amt, 1n) == amt : Nat}

# Law 39: 12-month stake weightedAmount == (21 * amt) / 10 (exact 21*k on amt = 10*k).
law stake_12_month_weight_21_tenths:
  for +amt: Nat
  for +k: Nat
  {M.stake_weighted_amount(amt, 12n) == Nat.div(Nat.mul(21n, amt), 10n) : Nat}
  & {M.stake_weighted_amount(Nat.mul(10n, k), 12n) == Nat.mul(21n, k) : Nat}

# Law 40: Stake weightedAmount is monotone non-decreasing in both amount and duration months.
law stake_weight_monotone_in_months_and_amount:
  for +a1: Nat
  for +a2: Nat
  for +m1: Nat
  for +m2: Nat
  for ha: {Nat.is_le(a1, a2) == True{} : Bool}
  for hm: {Nat.is_le(m1, m2) == True{} : Bool}
  {Nat.is_le(M.stake_weighted_amount(a1, m1), M.stake_weighted_amount(a2, m2)) == True{} : Bool}

# Law 41: Stake QSR epoch share distribution conserves QSR pool (and pays 0 when sum_w == 0).
law stake_distribution_conserves_qsr_pool:
  for +q_tot: Nat
  for +ws: List<&2, Nat>
  for +sum_w: Nat
  for hws: {Nat.is_le(M.sum_nats(ws), sum_w) == True{} : Bool}
  {Nat.is_le(M.sum_nats(M.stake_distribute(q_tot, ws, sum_w)), q_tot) == True{} : Bool}
  & {M.sum_nats(M.stake_distribute(q_tot, ws, 0n)) == 0n : Nat}

# Law 42: A stake entry revoked at or before epoch start earns strictly 0 epoch weight.
law stake_revoked_before_epoch_earns_zero:
  for +w: Nat
  for +st: Nat
  for +rp: Nat
  for +s_ep: Nat
  for +e_ep: Nat
  for hle: {Nat.is_le(1n+rp, s_ep) == True{} : Bool}
  {M.stake_entry_epoch_weight(w, st, 1n+rp, s_ep, e_ep) == 0n : Nat}

# Law 43: When sum_w == 0, revoked entries with rev_t < e_epoch are pruned post-DP but NOT pre-DP.
law stake_prune_post_dp_vs_pre_dp_when_zero_sum:
  for +rp: Nat
  for +e_ep: Nat
  for hlt: {Nat.is_lt(1n+rp, e_ep) == True{} : Bool}
  {M.stake_should_prune_rev(1n+rp, e_ep, True{}, True{}) == True{} : Bool}
  & {M.stake_should_prune_rev(1n+rp, e_ep, False{}, True{}) == False{} : Bool}
  & {M.stake_should_prune_rev(0n, e_ep, True{}, True{}) == False{} : Bool}

# =============================================================================
# Section 7: MaxRewardEpochsPerCall = 50 Cap & Update Delays (Laws 44-47)
# =============================================================================

# Law 44: checkAndPerformUpdate rejects frontier_h < last_h + min_gap and accepts >=.
law update_height_gap_enforced:
  for +lh: Nat
  for +fh: Nat
  for +gap: Nat
  ({Nat.is_lt(fh, Nat.add(lh, gap)) == True{} : Bool} ->
     {M.update_height_due(lh, fh, gap) == False{} : Bool})
  & ({Nat.is_le(Nat.add(lh, gap), fh) == True{} : Bool} ->
       {M.update_height_due(lh, fh, gap) == True{} : Bool})

# Law 45: checkAndPerformUpdateEpoch enforces frontier_ts >= epoch_end_ts + settle_delay (3600s).
law update_epoch_settle_delay_enforced:
  for +fts: Nat
  for +ets: Nat
  for +delay: Nat
  ({Nat.is_lt(fts, Nat.add(ets, delay)) == True{} : Bool} ->
     {M.epoch_due(fts, ets, delay) == False{} : Bool})
  & ({Nat.is_le(Nat.add(ets, delay), fts) == True{} : Bool} ->
       {M.epoch_due(fts, ets, delay) == True{} : Bool})

# Law 46: Post-DP Update() settles at most MaxRewardEpochsPerCall = 50 epochs per call
# (exact 50 whenever due >= 50, never exceeding due).
law update_post_dp_capped_at_50_epochs:
  for +pre_lim: Nat
  for +due: Nat
  {Nat.is_le(M.epochs_settled_in_call(True{}, pre_lim, due), 50n) == True{} : Bool}
  & {Nat.is_le(M.epochs_settled_in_call(True{}, pre_lim, due), due) == True{} : Bool}
  & ({Nat.is_le(50n, due) == True{} : Bool} ->
       {M.epochs_settled_in_call(True{}, pre_lim, due) == 50n : Nat})

# Law 47: Update() advances lastEpoch monotonically without overshooting due epochs.
law update_progresses_monotonically_without_overshoot:
  for +lp1: Nat
  for +is_dp: Bool
  for +pre_lim: Nat
  for +due: Nat
  {Nat.is_le(lp1, M.next_last_epoch_after_call(lp1, is_dp, pre_lim, due)) == True{} : Bool}
  & {Nat.is_le(M.next_last_epoch_after_call(lp1, is_dp, pre_lim, due), Nat.add(lp1, due)) == True{} : Bool}
  & {M.next_last_epoch_after_call(lp1, is_dp, pre_lim, 0n) == lp1 : Nat}

# =============================================================================
# Section 8: Isolated Per-Contract CollectReward Claim-Once & History (Laws 48-53)
# =============================================================================

# Law 48: CollectReward claim-once: after collecting from contract cid at addr,
# a second CollectReward on the resulting state ALWAYS fails (ErrNothingToWithdraw) and pays (0, 0).
law collect_reward_pays_once_then_refuses:
  for +sys: M.RewardsSys
  for +cid: M.ContractId
  for +addr: Nat
  {M.cres_ok(M.collect_reward(M.cres_sys(M.collect_reward(sys, cid, addr)), cid, addr)) == False{} : Bool}
  & {M.cres_znn(M.collect_reward(M.cres_sys(M.collect_reward(sys, cid, addr)), cid, addr)) == 0n : Nat}
  & {M.cres_qsr(M.collect_reward(M.cres_sys(M.collect_reward(sys, cid, addr)), cid, addr)) == 0n : Nat}

# Law 49: Collecting when both pending ZNN == 0 and QSR == 0 is refused and leaves state unchanged.
law collect_reward_empty_refused:
  for +sys: M.RewardsSys
  for +cid: M.ContractId
  for +addr: Nat
  for hz: {M.dep_get_znn(M.led_deps(M.get_ledger(sys, cid)), addr) == 0n : Nat}
  for hq: {M.dep_get_qsr(M.led_deps(M.get_ledger(sys, cid)), addr) == 0n : Nat}
  {M.cres_ok(M.collect_reward(sys, cid, addr)) == False{} : Bool}
  & {M.cres_sys(M.collect_reward(sys, cid, addr)) == sys : M.RewardsSys}

# Law 50: CollectReward on contract c1 at a1 is strictly isolated from any other contract c2 != c1
# and from any other address a2 != a1 within c1.
law collect_reward_isolated_across_contracts:
  for +sys: M.RewardsSys
  for +c1: M.ContractId
  for +c2: M.ContractId
  for +a1: Nat
  for +a2: Nat
  ({M.cid_eq(c1, c2) == False{} : Bool} ->
     {M.get_ledger(M.cres_sys(M.collect_reward(sys, c1, a1)), c2) == M.get_ledger(sys, c2) : M.ContractLedger})
  & ({Nat.is_eq(a1, a2) == False{} : Bool} ->
       {M.dep_get_znn(M.led_deps(M.get_ledger(M.cres_sys(M.collect_reward(sys, c1, a1)), c1)), a2) ==
        M.dep_get_znn(M.led_deps(M.get_ledger(sys, c1)), a2) : Nat})
  & ({Nat.is_eq(a1, a2) == False{} : Bool} ->
       {M.dep_get_qsr(M.led_deps(M.get_ledger(M.cres_sys(M.collect_reward(sys, c1, a1)), c1)), a2) ==
        M.dep_get_qsr(M.led_deps(M.get_ledger(sys, c1)), a2) : Nat})

# Law 51: addReward accumulates exact (z, q) into [0x80] and [0x84], persists [0x80] even when
# z == 0 && q == 0, preserves deps_no_dups, and never mutates any distinct contract c2 != cid.
law add_reward_isolated_and_accumulates_exact:
  for +sys: M.RewardsSys
  for +cid: M.ContractId
  for +c2: M.ContractId
  for +ep: Nat
  for +addr: Nat
  for +z: Nat
  for +q: Nat
  {M.dep_has(M.led_deps(M.get_ledger(M.add_reward(sys, cid, ep, addr, z, q), cid)), addr) == True{} : Bool}
  & {M.dep_get_znn(M.led_deps(M.get_ledger(M.add_reward(sys, cid, ep, addr, z, q), cid)), addr) ==
     Nat.add(M.dep_get_znn(M.led_deps(M.get_ledger(sys, cid)), addr), z) : Nat}
  & {M.dep_get_qsr(M.led_deps(M.get_ledger(M.add_reward(sys, cid, ep, addr, z, q), cid)), addr) ==
     Nat.add(M.dep_get_qsr(M.led_deps(M.get_ledger(sys, cid)), addr), q) : Nat}
  & {M.hist_get_znn(M.led_hist(M.get_ledger(M.add_reward(sys, cid, ep, addr, z, q), cid)), addr, ep) ==
     Nat.add(M.hist_get_znn(M.led_hist(M.get_ledger(sys, cid)), addr, ep), z) : Nat}
  & {M.hist_get_qsr(M.led_hist(M.get_ledger(M.add_reward(sys, cid, ep, addr, z, q), cid)), addr, ep) ==
     Nat.add(M.hist_get_qsr(M.led_hist(M.get_ledger(sys, cid)), addr, ep), q) : Nat}
  & ({M.cid_eq(cid, c2) == False{} : Bool} ->
       {M.get_ledger(M.add_reward(sys, cid, ep, addr, z, q), c2) == M.get_ledger(sys, c2) : M.ContractLedger})

# Law 52: CollectReward preserves [0x84] history identically and conserves total pending ZNN & QSR.
law collect_reward_preserves_history_and_conserves_total:
  for +sys: M.RewardsSys
  for +cid: M.ContractId
  for +addr: Nat
  for hnd: {M.deps_no_dups(M.led_deps(M.get_ledger(sys, cid))) == True{} : Bool}
  {M.led_hist(M.get_ledger(M.cres_sys(M.collect_reward(sys, cid, addr)), cid)) ==
   M.led_hist(M.get_ledger(sys, cid)) : List<&2, M.HistRec>}
  & {Nat.add(M.cres_znn(M.collect_reward(sys, cid, addr)),
       M.dep_total_znn(M.led_deps(M.get_ledger(M.cres_sys(M.collect_reward(sys, cid, addr)), cid)))) ==
     M.dep_total_znn(M.led_deps(M.get_ledger(sys, cid))) : Nat}
  & {Nat.add(M.cres_qsr(M.collect_reward(sys, cid, addr)),
       M.dep_total_qsr(M.led_deps(M.get_ledger(M.cres_sys(M.collect_reward(sys, cid, addr)), cid)))) ==
     M.dep_total_qsr(M.led_deps(M.get_ledger(sys, cid))) : Nat}

# Law 53: Crediting a positive reward on an empty deposit and collecting pays exact (z, q),
# zeroes pending back to (0, 0), and end-to-end concrete verification story holds.
law rewards_end_to_end_story_and_conservation:
  for +cid: M.ContractId
  for +ep: Nat
  for +addr: Nat
  for +zp: Nat
  for +q: Nat
  {M.cres_ok(M.collect_reward(M.add_reward(M.empty_rewards_sys(), cid, ep, addr, 1n+zp, q), cid, addr)) == True{} : Bool}
  & {M.cres_znn(M.collect_reward(M.add_reward(M.empty_rewards_sys(), cid, ep, addr, 1n+zp, q), cid, addr)) == 1n+zp : Nat}
  & {M.cres_qsr(M.collect_reward(M.add_reward(M.empty_rewards_sys(), cid, ep, addr, 1n+zp, q), cid, addr)) == q : Nat}
  & {M.dep_get_znn(M.led_deps(M.get_ledger(M.cres_sys(M.collect_reward(M.add_reward(M.empty_rewards_sys(), cid, ep, addr, 1n+zp, q), cid, addr)), cid)), addr) == 0n : Nat}
  & {M.story_rewards() == True{} : Bool}
