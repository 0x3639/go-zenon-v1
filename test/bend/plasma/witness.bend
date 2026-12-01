import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Concrete witness checks for all 37 Phase 2 Plasma mutants in test/bend/plasma/.
# Every witness evaluates to True{} on the unmutated model and flips to False{}
# when its corresponding mutant is applied to model.bend.

def maybe_fe_exp_is(me: Maybe<&2, M.FusionEntry>, target: Nat) -> Bool:
  match me:
    case None{}:
      False{}
    case Some{M.FE{_, _, _, _, ex}}:
      Nat.is_eq(ex, target)

# 1. fuse-accepts-below-min-amount
def w_01_fuse_accepts_below_min_amount() -> Bool:
  cfg = {M.FCfg{10n, 100n, 21n, 50n, 36n} : M.FuseCfg}
  st0 = {M.FState{0n, [M.WE{1n, 500n}], Nil{}} : M.FuseState}
  r = M.fuse(cfg, 10n, st0, 1n, 1n, 2n, 50n)
  Bool.not(M.fres_ok(r))

# 2. fuse-ignores-unit-cost-multiple
def w_02_fuse_ignores_unit_cost_multiple() -> Bool:
  cfg = {M.FCfg{10n, 100n, 21n, 50n, 36n} : M.FuseCfg}
  st0 = {M.FState{0n, [M.WE{1n, 500n}], Nil{}} : M.FuseState}
  r = M.fuse(cfg, 10n, st0, 1n, 1n, 2n, 105n)
  Bool.not(M.fres_ok(r))

# 3. fuse-double-credits-vault
def w_03_fuse_double_credits_vault() -> Bool:
  cfg = {M.FCfg{10n, 100n, 21n, 50n, 36n} : M.FuseCfg}
  st0 = {M.FState{0n, [M.WE{1n, 500n}], Nil{}} : M.FuseState}
  r = M.fuse(cfg, 10n, st0, 1n, 1n, 2n, 200n)
  Nat.is_eq(M.total_qsr(M.fres_state(r)), 500n)

# 4. fuse-wrong-expiration-offset
def w_04_fuse_wrong_expiration_offset() -> Bool:
  cfg = {M.FCfg{10n, 100n, 21n, 50n, 36n} : M.FuseCfg}
  st0 = {M.FState{0n, [M.WE{1n, 500n}], Nil{}} : M.FuseState}
  r = M.fuse(cfg, 10n, st0, 1n, 1n, 2n, 200n)
  maybe_fe_exp_is(M.entries_get(M.fs_entries(M.fres_state(r)), 1n), 46n)

# 5. cancel-allows-early-revoke
def w_05_cancel_allows_early_revoke() -> Bool:
  cfg = {M.FCfg{10n, 100n, 21n, 50n, 36n} : M.FuseCfg}
  st0 = {M.FState{0n, [M.WE{1n, 500n}], Nil{}} : M.FuseState}
  st1 = M.fres_state(M.fuse(cfg, 10n, st0, 1n, 1n, 2n, 200n))
  Bool.not(M.fres_ok(M.cancel_fuse(45n, st1, 1n, 1n)))

# 6. cancel-allows-non-owner
def w_06_cancel_allows_non_owner() -> Bool:
  cfg = {M.FCfg{10n, 100n, 21n, 50n, 36n} : M.FuseCfg}
  st0 = {M.FState{0n, [M.WE{1n, 500n}], Nil{}} : M.FuseState}
  st1 = M.fres_state(M.fuse(cfg, 10n, st0, 1n, 1n, 2n, 200n))
  Bool.not(M.fres_ok(M.cancel_fuse(46n, st1, 2n, 1n)))

# 7. fusion-plasma-ignores-max-cap
def w_07_fusion_plasma_ignores_max_cap() -> Bool:
  cfg = {M.FCfg{10n, 100n, 21n, 5n, 36n} : M.FuseCfg}
  Nat.is_eq(M.fused_plasma_for(cfg, 100n), 105n)

# 8. submit-ignores-pending-in-cap
def w_08_submit_ignores_pending_in_cap() -> Bool:
  ap = {M.AP{100n, 20n, 50n} : M.AcctPlasma}
  Bool.not(M.sres_ok(M.submit_plasma(ap, 40n)))

# 9. confirm-blocked-by-pending
def w_09_confirm_blocked_by_pending() -> Bool:
  ap = {M.AP{100n, 20n, 70n} : M.AcctPlasma}
  M.sres_ok(M.confirm_stateless(ap, 40n))

# 10. tick-drops-pending-without-confirm
def w_10_tick_drops_pending_without_confirm() -> Bool:
  ap = {M.AP{100n, 20n, 30n} : M.AcctPlasma}
  Nat.is_eq(M.ap_used(M.tick_promote(ap, 15n)), 35n)

# 11. selector-releases-used-on-skip
def w_11_selector_releases_used_on_skip() -> Bool:
  so = M.select_blocks([M.SC{1n, 1n, 30n, False{}}], Nil{}, 50n)
  Nat.is_eq(M.sout_released(so), 0n)

# 12. selector-continues-skipped-address
def w_12_selector_continues_skipped_address() -> Bool:
  so = M.select_blocks([M.SC{1n, 1n, 30n, False{}}, M.SC{1n, 2n, 10n, True{}}], Nil{}, 50n)
  Bool.not(M.cands_has_addr(M.sout_selected(so), 1n))

# 13. selector-skip-aborts-other-addresses
def w_13_selector_skip_aborts_other_addresses() -> Bool:
  so = M.select_blocks([M.SC{1n, 1n, 30n, False{}}, M.SC{2n, 1n, 10n, True{}}], Nil{}, 50n)
  M.cands_has_addr(M.sout_selected(so), 2n)

# 14. pow-unsigned-d1-nonzero
def w_14_pow_unsigned_d1_nonzero() -> Bool:
  Nat.is_eq(M.pow_target_unsigned(32n, 1n), 0n)

# 15. pow-unsigned-uses-quotient-not-complement
def w_15_pow_unsigned_uses_quotient_not_complement() -> Bool:
  Nat.is_eq(M.pow_target_unsigned(32n, 4n), 24n)

# 16. pow-legacy-uses-unsigned-above-half
def w_16_pow_legacy_uses_unsigned_above_half() -> Bool:
  Nat.is_eq(M.pow_target_legacy(16n, 16n), 2n)

# 17. pow-legacy-max-diff-nonzero
def w_17_pow_legacy_max_diff_nonzero() -> Bool:
  Nat.is_eq(M.pow_target_legacy(16n, 31n), 0n)

# 18. pow-strict-uses-legacy
def w_18_pow_strict_uses_legacy() -> Bool:
  Bool.not(M.pow_check(True{}, False{}, 16n, 16n, 5n))

# 19. pow-plasma-ignores-cap
def w_19_pow_plasma_ignores_cap() -> Bool:
  Nat.is_eq(M.pow_plasma(100n, 10n, 6n), 6n)

# 20. base-plasma-embedded-nonzero
def w_20_base_plasma_embedded_nonzero() -> Bool:
  bs = M.compute_base_plasma(True{}, 21n, 10n, 0n, 0n, 10n, 10n)
  Nat.is_eq(M.bs_bf(bs), 0n)

# 21. base-plasma-pure-fused-swapped
def w_21_base_plasma_pure_fused_swapped() -> Bool:
  bs = M.compute_base_plasma(False{}, 21n, 10n, 0n, 0n, 10n, 10n)
  Nat.is_eq(M.bs_bf(bs), 21n)

# 22. base-plasma-mixed-drops-remainder
def w_22_base_plasma_mixed_drops_remainder() -> Bool:
  +bs = M.compute_base_plasma(False{}, 7n, 1n, 1n, 1n, 1n, 1n)
  Nat.is_eq(Nat.add(M.bs_bf(bs), M.bs_bw(bs)), 7n)

# 23. base-plasma-mixed-swaps-weights
def w_23_base_plasma_mixed_swaps_weights() -> Bool:
  bs = M.compute_base_plasma(False{}, 10n, 1n, 1n, 1n, 1n, 9n)
  Nat.is_eq(M.bs_bf(bs), 9n)

# 24. valid-price-divides-after-mul
def w_24_valid_price_divides_after_mul() -> Bool:
  M.valid_price(5n, 4n, 1n, 3n, 1n, 3n, 2n)

# 25. valid-price-uses-strict-gt
def w_25_valid_price_uses_strict_gt() -> Bool:
  M.valid_price(2n, 2n, 0n, 10n, 10n, 10n, 10n)

# 26. higher-price-omits-base-scaling
def w_26_higher_price_omits_base_scaling() -> Bool:
  M.price_cmp_eq(M.higher_price(10n, 1n, 15n, 2n), M.PriceHigher{})

# 27. dp-step-down-uses-quo (Euclidean FloorDiv vs Go Quo/TruncDiv)
def w_27_dp_step_down_uses_quo() -> Bool:
  Bool.and(
    Nat.is_eq(M.next_resource_price(25n, 9n, 10n, 20n, 5n, 10n), 24n),
    Nat.is_eq(M.next_resource_price(105n, 99n, 100n, 10n, 20n, 100n), 104n))

# 28. dp-exact-target-clamps-or-changes
def w_28_dp_exact_target_clamps_or_changes() -> Bool:
  Nat.is_eq(M.next_resource_price(25n, 10n, 10n, 20n, 5n, 10n), 25n)

# 29. dp-ignores-min-resource-price
def w_29_dp_ignores_min_resource_price() -> Bool:
  Nat.is_eq(M.next_resource_price(25n, 0n, 10n, 50n, 1n, 20n), 20n)

# 30. dp-ignores-pmax-clamp
def w_30_dp_ignores_pmax_clamp() -> Bool:
  Nat.is_eq(M.next_resource_price(20n, 40n, 10n, 10n, 1n, 5n), 22n)

# 31. dp-ignores-pmin-clamp
def w_31_dp_ignores_pmin_clamp() -> Bool:
  Nat.is_eq(M.next_resource_price(20n, 0n, 10n, 10n, 1n, 5n), 18n)

# 32. dp-step-up-subtracts-delta
def w_32_dp_step_up_subtracts_delta() -> Bool:
  Nat.is_eq(M.next_resource_price(20n, 20n, 10n, 50n, 5n, 5n), 24n)

# 33. spork-active-at-height-one
def w_33_spork_active_at_height_one() -> Bool:
  Bool.not(M.is_spork_active(1n, M.Spork{True{}, 0n}))

# 34. spork-activation-no-delay
def w_34_spork_activation_no_delay() -> Bool:
  r = M.activate_spork(10n, M.Spork{False{}, 0n})
  Bool.not(M.is_spork_active(15n, M.ares_rec(r)))

# 35. spork-allows-reactivation
def w_35_spork_allows_reactivation() -> Bool:
  Bool.not(M.ares_ok(M.activate_spork(20n, M.Spork{True{}, 16n})))

# 36. spork-strict-gt-enforcement
def w_36_spork_strict_gt_enforcement() -> Bool:
  M.is_spork_active(16n, M.Spork{True{}, 16n})

# 37. plasma-vars-allows-target-sum-exceed-max-base
def w_37_plasma_vars_allows_target_sum_exceed_max_base() -> Bool:
  Bool.not(M.plasma_vars_valid(10n, 100n, 50n, 30n, 30n, 10n, 20n))

def all_witnesses_part1() -> Bool:
  Bool.and(w_01_fuse_accepts_below_min_amount(),
    Bool.and(w_02_fuse_ignores_unit_cost_multiple(),
      Bool.and(w_03_fuse_double_credits_vault(),
        Bool.and(w_04_fuse_wrong_expiration_offset(),
          Bool.and(w_05_cancel_allows_early_revoke(),
            Bool.and(w_06_cancel_allows_non_owner(),
              Bool.and(w_07_fusion_plasma_ignores_max_cap(),
                Bool.and(w_08_submit_ignores_pending_in_cap(),
                  Bool.and(w_09_confirm_blocked_by_pending(),
                    Bool.and(w_10_tick_drops_pending_without_confirm(),
                      Bool.and(w_11_selector_releases_used_on_skip(),
                        Bool.and(w_12_selector_continues_skipped_address(),
                          w_13_selector_skip_aborts_other_addresses()))))))))))))

def all_witnesses_part2() -> Bool:
  Bool.and(w_14_pow_unsigned_d1_nonzero(),
    Bool.and(w_15_pow_unsigned_uses_quotient_not_complement(),
      Bool.and(w_16_pow_legacy_uses_unsigned_above_half(),
        Bool.and(w_17_pow_legacy_max_diff_nonzero(),
          Bool.and(w_18_pow_strict_uses_legacy(),
            Bool.and(w_19_pow_plasma_ignores_cap(),
              Bool.and(w_20_base_plasma_embedded_nonzero(),
                Bool.and(w_21_base_plasma_pure_fused_swapped(),
                  Bool.and(w_22_base_plasma_mixed_drops_remainder(),
                    Bool.and(w_23_base_plasma_mixed_swaps_weights(),
                      Bool.and(w_24_valid_price_divides_after_mul(),
                        Bool.and(w_25_valid_price_uses_strict_gt(),
                          w_26_higher_price_omits_base_scaling()))))))))))))

def all_witnesses_part3() -> Bool:
  Bool.and(w_27_dp_step_down_uses_quo(),
    Bool.and(w_28_dp_exact_target_clamps_or_changes(),
      Bool.and(w_29_dp_ignores_min_resource_price(),
        Bool.and(w_30_dp_ignores_pmax_clamp(),
          Bool.and(w_31_dp_ignores_pmin_clamp(),
            Bool.and(w_32_dp_step_up_subtracts_delta(),
              Bool.and(w_33_spork_active_at_height_one(),
                Bool.and(w_34_spork_activation_no_delay(),
                  Bool.and(w_35_spork_allows_reactivation(),
                    Bool.and(w_36_spork_strict_gt_enforcement(),
                      w_37_plasma_vars_allows_target_sum_exceed_max_base()))))))))))

def all_witnesses() -> Bool:
  Bool.and(all_witnesses_part1(), Bool.and(all_witnesses_part2(), all_witnesses_part3()))

def main() -> Bool:
  all_witnesses()
