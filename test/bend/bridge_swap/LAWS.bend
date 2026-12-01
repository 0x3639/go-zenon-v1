import Base
import ./model.bend as M

# Phase 5B (`bridge_swap`) universal laws — 22 open, non-vacuous theorems
# covering SwapContract, BridgeContract, and LiquidityContract (spec/09 §3.6 #2,
# spec/07 §2, §5, §6).

# --- SwapContract (Laws 1-4) ---

# 1. Claiming a positive Swap entry zeroes it; any subsequent claim is refused.
law swap_claim_once:
  for +es: List<&2, M.SwapEntry>
  for +kid: Nat
  for +e1: Nat
  for +e2: Nat
  for hok: {M.swap_status_ok(M.sres_status(M.swap_retrieve(es, kid, e1))) == True{} : Bool}
  {M.swap_status_ok(M.sres_status(M.swap_retrieve(M.sres_entries(M.swap_retrieve(es, kid, e1)), kid, e2))) == False{} : Bool} &
  {M.sres_znn(M.swap_retrieve(M.sres_entries(M.swap_retrieve(es, kid, e1)), kid, e2)) == 0n : Nat} &
  {M.sres_qsr(M.swap_retrieve(M.sres_entries(M.swap_retrieve(es, kid, e1)), kid, e2)) == 0n : Nat}

# 2. Swap decay pays 100% for every epoch <= 118 (both < 90 and 90..118).
law swap_decay_100_through_epoch_118:
  for +e: Nat
  for hle: {Nat.is_le(e, 118n) == True{} : Bool}
  {M.swap_decay_pct(e) == 100n : Nat}

# 3. Swap decay is non-increasing in epoch and drops by 10% every 30 epochs from epoch 90.
law swap_decay_monotone_10pct_per_30_epochs:
  for +e1: Nat
  for +e2: Nat
  for hle: {Nat.is_le(e1, e2) == True{} : Bool}
  {Nat.is_le(M.swap_decay_pct(e2), M.swap_decay_pct(e1)) == True{} : Bool} &
  {M.swap_decay_pct(Nat.add(Nat.add(90n, e1), 30n)) == Nat.sub(M.swap_decay_pct(Nat.add(90n, e1)), 10n) : Nat}

# 4. Swap decay reaches 0% at epoch 389 and remains 0% forever after.
law swap_decay_zero_from_epoch_389:
  for +e: Nat
  for +amt: Nat
  for hge: {Nat.is_le(389n, e) == True{} : Bool}
  {M.swap_decay_pct(e) == 0n : Nat} &
  {M.swap_apply_decay(amt, M.swap_decay_pct(e)) == 0n : Nat}

# --- BridgeContract Wrap, Unwrap, Redeem, Halt, TimeChallenge, Guardians (Laws 5-15) ---

# 5. Bridge WrapToken fee never exceeds amount and satisfies fee + net == amount.
law wrap_fee_plus_net_equals_amount:
  for +owned: Bool
  for +amt: Nat
  for +fee_pct: Nat
  for +bp: Nat
  for +v: M.WrapVault
  for hfee: {Nat.is_le(fee_pct, 1n+bp) == True{} : Bool}
  {Nat.is_le(M.wres_fee(M.bridge_wrap(owned, amt, fee_pct, 1n+bp, v)), amt) == True{} : Bool} &
  {Nat.add(M.wres_fee(M.bridge_wrap(owned, amt, fee_pct, 1n+bp, v)), M.wres_net(M.bridge_wrap(owned, amt, fee_pct, 1n+bp, v))) == amt : Nat}

# 6. Owned Bridge wrap burns exact net = amount - fee, keeps fee, leaves locked untouched.
law owned_wrap_burns_net_keeps_fee:
  for +amt: Nat
  for +fee_pct: Nat
  for +bp: Nat
  for +locked: Nat
  for +fees: Nat
  for +burned: Nat
  for hfee: {Nat.is_le(fee_pct, 1n+bp) == True{} : Bool}
  {M.wvault_locked(M.wres_vault(M.bridge_wrap(True{}, amt, fee_pct, 1n+bp, M.WVault{locked, fees, burned}))) == locked : Nat} &
  {M.wvault_fees(M.wres_vault(M.bridge_wrap(True{}, amt, fee_pct, 1n+bp, M.WVault{locked, fees, burned}))) == Nat.add(fees, M.wres_fee(M.bridge_wrap(True{}, amt, fee_pct, 1n+bp, M.WVault{locked, fees, burned}))) : Nat} &
  {M.wvault_burned(M.wres_vault(M.bridge_wrap(True{}, amt, fee_pct, 1n+bp, M.WVault{locked, fees, burned}))) == Nat.add(burned, M.wres_burn_delta(M.bridge_wrap(True{}, amt, fee_pct, 1n+bp, M.WVault{locked, fees, burned}))) : Nat} &
  {Nat.add(M.wres_burn_delta(M.bridge_wrap(True{}, amt, fee_pct, 1n+bp, M.WVault{locked, fees, burned})), M.wres_fee(M.bridge_wrap(True{}, amt, fee_pct, 1n+bp, M.WVault{locked, fees, burned}))) == amt : Nat}

# 7. Unowned Bridge wrap locks full amount in contract balance, tracks fee, burns 0.
law unowned_wrap_locks_full_amount:
  for +amt: Nat
  for +fee_pct: Nat
  for +bp: Nat
  for +locked: Nat
  for +fees: Nat
  for +burned: Nat
  for hfee: {Nat.is_le(fee_pct, 1n+bp) == True{} : Bool}
  {M.wvault_locked(M.wres_vault(M.bridge_wrap(False{}, amt, fee_pct, 1n+bp, M.WVault{locked, fees, burned}))) == Nat.add(locked, amt) : Nat} &
  {M.wvault_fees(M.wres_vault(M.bridge_wrap(False{}, amt, fee_pct, 1n+bp, M.WVault{locked, fees, burned}))) == Nat.add(fees, M.wres_fee(M.bridge_wrap(False{}, amt, fee_pct, 1n+bp, M.WVault{locked, fees, burned}))) : Nat} &
  {M.wvault_burned(M.wres_vault(M.bridge_wrap(False{}, amt, fee_pct, 1n+bp, M.WVault{locked, fees, burned}))) == burned : Nat} &
  {M.wres_burn_delta(M.bridge_wrap(False{}, amt, fee_pct, 1n+bp, M.WVault{locked, fees, burned})) == 0n : Nat}

# 8. Unwrap requests are keyed uniquely by composite (txHash, logIndex).
law unwrap_txhash_logindex_unique:
  for +bs: M.BridgeState
  for +tx_h: Nat
  for +li1: Nat
  for +li2: Nat
  for +reg_h: Nat
  for +ap: Nat
  for +owned: Bool
  for hfresh1: {M.unwrap_find(M.bstate_unwraps(bs), tx_h, li1) == None{} : Maybe<&2, M.UnwrapRec>}
  for hfresh2: {M.unwrap_find(M.bstate_unwraps(bs), tx_h, li2) == None{} : Maybe<&2, M.UnwrapRec>}
  for hneq: {Nat.is_eq(li1, li2) == False{} : Bool}
  {M.bstatus_ok(M.bres_status(M.bridge_unwrap(True{}, bs, tx_h, li1, reg_h, 1n+ap, owned))) == True{} : Bool} &
  {M.bstatus_ok(M.bres_status(M.bridge_unwrap(True{}, M.bres_state(M.bridge_unwrap(True{}, bs, tx_h, li1, reg_h, 1n+ap, owned)), tx_h, li1, reg_h, 1n+ap, owned))) == False{} : Bool} &
  {M.bstatus_ok(M.bres_status(M.bridge_unwrap(True{}, M.bres_state(M.bridge_unwrap(True{}, bs, tx_h, li1, reg_h, 1n+ap, owned)), tx_h, li2, reg_h, 1n+ap, owned))) == True{} : Bool}

# 9. Redeem refuses requests before reg_h + delay and refuses any revoked request.
law redeem_requires_delay_and_unrevoked:
  for +bs: M.BridgeState
  for +tx_h: Nat
  for +log_i: Nat
  for +reg_h: Nat
  for +ap: Nat
  for +owned: Bool
  for +delay: Nat
  for +h_early: Nat
  for +h_due: Nat
  for hfresh: {M.unwrap_find(M.bstate_unwraps(bs), tx_h, log_i) == None{} : Maybe<&2, M.UnwrapRec>}
  for hearth: {Nat.is_lt(h_early, Nat.add(reg_h, delay)) == True{} : Bool}
  for hdue: {Nat.is_le(Nat.add(reg_h, delay), h_due) == True{} : Bool}
  {M.bstatus_ok(M.bres_status(M.bridge_redeem(True{}, M.bres_state(M.bridge_unwrap(True{}, bs, tx_h, log_i, reg_h, 1n+ap, owned)), tx_h, log_i, h_early, delay))) == False{} : Bool} &
  {M.bstatus_ok(M.bres_status(M.bridge_redeem(True{}, M.bres_state(M.bridge_revoke_unwrap(M.bres_state(M.bridge_unwrap(True{}, bs, tx_h, log_i, reg_h, 1n+ap, owned)), tx_h, log_i)), tx_h, log_i, h_due, delay))) == False{} : Bool}

# 10. A redeemed unwrap request cannot be redeemed a second time.
law redeem_once_only:
  for +bs: M.BridgeState
  for +tx_h: Nat
  for +log_i: Nat
  for +h1: Nat
  for +h2: Nat
  for +d1: Nat
  for +d2: Nat
  for hok: {M.bstatus_ok(M.bres_status(M.bridge_redeem(True{}, bs, tx_h, log_i, h1, d1))) == True{} : Bool}
  {M.bstatus_ok(M.bres_status(M.bridge_redeem(True{}, M.bres_state(M.bridge_redeem(True{}, bs, tx_h, log_i, h1, d1)), tx_h, log_i, h2, d2))) == False{} : Bool} &
  {M.bres_paid(M.bridge_redeem(True{}, M.bres_state(M.bridge_redeem(True{}, bs, tx_h, log_i, h1, d1)), tx_h, log_i, h2, d2)) == 0n : Nat}

# 11. Halt and Unhalt cooldown (strict `<` on UnhaltedAt + UnhaltDuration) block actions.
law halt_blocks_actions_including_unhalt_cooldown:
  for +init: Bool
  for +ng: Nat
  for +ua: Nat
  for +ud: Nat
  for +h_cool: Nat
  for +h_after: Nat
  for +orch: Bool
  for +bs: M.BridgeState
  for +tx_h: Nat
  for +log_i: Nat
  for +amt: Nat
  for hcool: {Nat.is_le(h_cool, Nat.add(ua, ud)) == True{} : Bool}
  for hafter: {Nat.is_lt(Nat.add(ua, ud), h_after) == True{} : Bool}
  for hng: {Nat.is_le(5n, ng) == True{} : Bool}
  {M.bridge_can_perform_action(init, ng, True{}, ua, ud, h_after, orch) == False{} : Bool} &
  {M.bridge_can_perform_action(init, ng, False{}, ua, ud, h_cool, orch) == False{} : Bool} &
  {M.bridge_can_perform_action(True{}, ng, False{}, ua, ud, h_after, True{}) == True{} : Bool} &
  {M.bstatus_ok(M.bres_status(M.bridge_unwrap(False{}, bs, tx_h, log_i, h_cool, amt, True{}))) == False{} : Bool} &
  {M.bstatus_ok(M.bres_status(M.bridge_redeem(False{}, bs, tx_h, log_i, h_cool, ud))) == False{} : Bool}

# 12. CanPerformAction refuses fewer than 5 guardians, uninitialized bridge, or uninitialized orchestrator.
law bridge_can_perform_action_requires_min_guardians:
  for +ng: Nat
  for +ua: Nat
  for +ud: Nat
  for +fh: Nat
  for hlt: {Nat.is_lt(ng, 5n) == True{} : Bool}
  {M.bridge_can_perform_action(True{}, ng, False{}, ua, ud, fh, True{}) == False{} : Bool} &
  {M.bridge_can_perform_action(False{}, 5n, False{}, ua, ud, fh, True{}) == False{} : Bool} &
  {M.bridge_can_perform_action(True{}, 5n, False{}, ua, ud, fh, False{}) == False{} : Bool}

# 13. TimeChallenge starts on first call, refuses <= start + delay, executes strictly after, and clears hash.
law time_challenge_starts_then_executes_strictly_after_delay:
  for +hp: Nat
  for +start_h: Nat
  for +delay: Nat
  for +h_not_due: Nat
  for +h_due: Nat
  for hnd: {Nat.is_le(h_not_due, Nat.add(start_h, delay)) == True{} : Bool}
  for hd: {Nat.is_lt(Nat.add(start_h, delay), h_due) == True{} : Bool}
  {M.tcres_status(M.time_challenge_step(M.CState{0n, 0n}, 1n+hp, delay, start_h)) == M.TCStarted{} : M.TCStatus} &
  {M.tcres_status(M.time_challenge_step(M.tcres_state(M.time_challenge_step(M.CState{0n, 0n}, 1n+hp, delay, start_h)), 1n+hp, delay, h_not_due)) == M.TCNotDue{} : M.TCStatus} &
  {M.tcres_status(M.time_challenge_step(M.tcres_state(M.time_challenge_step(M.tcres_state(M.time_challenge_step(M.CState{0n, 0n}, 1n+hp, delay, start_h)), 1n+hp, delay, h_not_due)), 1n+hp, delay, h_due)) == M.TCExecuted{} : M.TCStatus} &
  {M.cstate_hash(M.tcres_state(M.time_challenge_step(M.tcres_state(M.time_challenge_step(M.tcres_state(M.time_challenge_step(M.CState{0n, 0n}, 1n+hp, delay, start_h)), 1n+hp, delay, h_not_due)), 1n+hp, delay, h_due))) == 0n : Nat} &
  {M.tcres_status(M.time_challenge_step(M.tcres_state(M.time_challenge_step(M.tcres_state(M.time_challenge_step(M.tcres_state(M.time_challenge_step(M.CState{0n, 0n}, 1n+hp, delay, start_h)), 1n+hp, delay, h_not_due)), 1n+hp, delay, h_due)), 1n+hp, delay, 1n+h_due)) == M.TCStarted{} : M.TCStatus}

# 14. TimeChallenge with changed paramsHash never executes and restarts the challenge clock.
law time_challenge_changed_params_restarts_clock:
  for +h1p: Nat
  for +h2p: Nat
  for +sh: Nat
  for +delay: Nat
  for +fh: Nat
  for hneq: {Nat.is_eq(1n+h1p, 1n+h2p) == False{} : Bool}
  {M.tcres_status(M.time_challenge_step(M.CState{1n+h1p, sh}, 1n+h2p, delay, fh)) == M.TCStarted{} : M.TCStatus} &
  {M.cstate_hash(M.tcres_state(M.time_challenge_step(M.CState{1n+h1p, sh}, 1n+h2p, delay, fh))) == 1n+h2p : Nat} &
  {M.cstate_start(M.tcres_state(M.time_challenge_step(M.CState{1n+h1p, sh}, 1n+h2p, delay, fh))) == fh : Nat}

# 15. Guardian emergency proposal requires strict majority (votes > N/2 <=> 2*votes > N), rejecting ties and dual winners.
law guardian_emergency_strict_majority:
  for +n: Nat
  for +v1: Nat
  for +v2: Nat
  for +k: Nat
  for +hn: {Nat.is_le(5n, n) == True{} : Bool}
  for hsum: {Nat.is_le(Nat.add(v1, v2), n) == True{} : Bool}
  {M.guardian_majority_reached(v1, n) == Nat.is_lt(n, Nat.mul(2n, v1)) : Bool} &
  {M.guardian_majority_reached(k, Nat.mul(2n, k)) == False{} : Bool} &
  {Bool.and(M.guardian_majority_reached(v1, n), M.guardian_majority_reached(v2, n)) == False{} : Bool}

# --- LiquidityContract Tuples, 1x..12x Weights, Distribution, Legacy & Post-Spork Update (Laws 16-20) ---

# 16. Post-DP Liquidity tuples enforce exact unwrapped bps sum and element bounds (defeating uint32 wrap).
law liquidity_tuple_10000_bps_exact_post_dp:
  for +zh: Nat
  for +zt: List<&2, Nat>
  for +qh: Nat
  for +qt: List<&2, Nat>
  for +bp: Nat
  for +mc: Nat
  for +hbp_lt: {Nat.is_lt(1n+bp, 1n+mc) == True{} : Bool}
  for hvalid: {M.validate_liquidity_tuples(True{}, zh <> zt, qh <> qt, 1n+bp, 1n+mc) == True{} : Bool}
  {M.validate_liquidity_tuples(True{}, Nil{}, Nil{}, 1n+bp, 1n+mc) == True{} : Bool} &
  {M.sum_list(zh <> zt) == 1n+bp : Nat} &
  {M.all_le(zh <> zt, 1n+bp) == True{} : Bool} &
  {M.validate_liquidity_tuples(True{}, [Nat.add(1n+bp, 1n+mc)], [1n+bp], 1n+bp, 1n+mc) == False{} : Bool} &
  {M.validate_liquidity_tuples(False{}, [Nat.add(1n+bp, 1n+mc)], [1n+bp], 1n+bp, 1n+mc) == True{} : Bool}

# 17. Liquidity stake weights are exact linear 1x..12x (rejecting 0 and >= 13 months) and monotone.
law liquidity_stake_linear_weight_1x_to_12x:
  for +amt1: Nat
  for +amt2: Nat
  for +m1: Nat
  for +m2: Nat
  for +over: Nat
  for ha: {Nat.is_le(amt1, amt2) == True{} : Bool}
  for hm: {Nat.is_le(m1, m2) == True{} : Bool}
  {M.liq_weighted_amount(amt1, 1n) == amt1 : Nat} &
  {M.liq_weighted_amount(amt1, 12n) == Nat.mul(amt1, 12n) : Nat} &
  {Nat.is_le(M.liq_weighted_amount(amt1, m1), M.liq_weighted_amount(amt2, m2)) == True{} : Bool} &
  {M.liq_months_valid(0n) == False{} : Bool} &
  {M.liq_months_valid(Nat.add(13n, over)) == False{} : Bool}

# 18. Liquidity pro-rata reward distribution conserves pool budget plus unallocated remainder.
law liquidity_reward_distribution_conserves_pool:
  for +pool: Nat
  for +ws: List<&2, Nat>
  {Nat.is_le(M.sum_list(M.liq_distribute(pool, ws)), pool) == True{} : Bool} &
  {Nat.add(M.sum_list(M.liq_distribute(pool, ws)), M.liq_unallocated_remainder(pool, ws)) == pool : Nat}

# 19. Legacy Liquidity.Update() preserves exact 11th-epoch skip on >= 11 due epochs and pays all <= 10.
law legacy_liquidity_11th_epoch_skip_preserved:
  for +last_ep: Nat
  for +k: Nat
  for +small: Nat
  for hsm: {Nat.is_le(small, 10n) == True{} : Bool}
  {M.lures_last_ep(M.legacy_liq_update(Nat.add(11n, k), last_ep)) == Nat.add(last_ep, 11n) : Nat} &
  {M.lures_paid(M.legacy_liq_update(Nat.add(11n, k), last_ep)) == 10n : Nat} &
  {M.lures_skipped(M.legacy_liq_update(Nat.add(11n, k), last_ep)) == 1n : Nat} &
  {M.lures_emitted_blocks(M.legacy_liq_update(Nat.add(11n, k), last_ep)) == 20n : Nat} &
  {M.lures_paid(M.legacy_liq_update(small, last_ep)) == small : Nat} &
  {M.lures_skipped(M.legacy_liq_update(small, last_ep)) == 0n : Nat}

# 20. Post-spork Liquidity.Update() caps at 1 epoch with 0 skipped, and mints 100% to contract when halted.
law post_spork_liquidity_update_caps_at_1_epoch:
  for +due: Nat
  for +is_halted: Bool
  for +last_ep: Nat
  for +pool: Nat
  for +ws: List<&2, Nat>
  {Nat.is_le(M.psl_paid(M.post_spork_liq_update(due, is_halted, last_ep, pool, ws)), 1n) == True{} : Bool} &
  {M.psl_skipped(M.post_spork_liq_update(due, is_halted, last_ep, pool, ws)) == 0n : Nat} &
  {M.psl_last_ep(M.post_spork_liq_update(due, is_halted, last_ep, pool, ws)) == Nat.add(last_ep, M.psl_paid(M.post_spork_liq_update(due, is_halted, last_ep, pool, ws))) : Nat} &
  {M.psl_user_paid(M.post_spork_liq_update(1n+due, True{}, last_ep, pool, ws)) == 0n : Nat} &
  {M.psl_contract_minted(M.post_spork_liq_update(1n+due, True{}, last_ep, pool, ws)) == pool : Nat}

# --- Cross-Subsystem Vault Conservation & End-to-End Story (Laws 21-22) ---

# 21. Unowned Bridge wrap + unwrap + redeem restores locked vault exactly and refuses over-vault redeem.
law bridge_unowned_redeem_conserves_locked_vault:
  for +locked: Nat
  for +ap: Nat
  for +fee_pct: Nat
  for +bp: Nat
  for +tx_h: Nat
  for +log_i: Nat
  for +reg_h: Nat
  for +delay: Nat
  for hfee: {Nat.is_le(fee_pct, 1n+bp) == True{} : Bool}
  {M.bstate_locked(M.bres_state(M.bridge_redeem(True{}, M.bres_state(M.bridge_unwrap(True{}, M.BState{Nil{}, M.wvault_locked(M.wres_vault(M.bridge_wrap(False{}, 1n+ap, fee_pct, 1n+bp, M.WVault{locked, 0n, 0n})))}, tx_h, log_i, reg_h, 1n+ap, False{})), tx_h, log_i, Nat.add(reg_h, delay), delay))) == locked : Nat} &
  {M.bstatus_ok(M.bres_status(M.bridge_redeem(True{}, M.bres_state(M.bridge_unwrap(True{}, M.BState{Nil{}, locked}, tx_h, log_i, reg_h, Nat.add(locked, 1n+ap), False{})), tx_h, log_i, Nat.add(reg_h, delay), delay))) == False{} : Bool}

# 22. End-to-end concrete verification story and universal Swap decay upper bound.
law bridge_swap_end_to_end_story_and_conservation:
  for +amt: Nat
  for +e: Nat
  {M.story_bridge_swap() == True{} : Bool} &
  {Nat.is_le(M.swap_decay_pct(e), 100n) == True{} : Bool} &
  {Nat.is_le(M.swap_apply_decay(amt, M.swap_decay_pct(e)), amt) == True{} : Bool}
