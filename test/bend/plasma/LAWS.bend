import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Phase 2 (`test/bend/plasma/`) — ALL 54 open universal non-vacuous laws
# covering spec/09 §3.3, spec/04 §1.1-1.2, spec/05 §1.2, spec/06 §2 & §7, and
# spec/08 §2.3. Proven constructively in PROOF.bend with strict structural termination.

# =============================================================================
# Section 1: QSR Fusion Conservation, Caps & Expiration (Laws 1-10)
# =============================================================================

# Law 1: Fuse strictly conserves total QSR (vault + sum of all wallets) and preserves unique wallets.
law fuse_conserves_total_qsr:
  for +cfg: M.FuseCfg
  for +cur_h: Nat
  for +st: M.FuseState
  for +id: Nat
  for +owner: Nat
  for +benef: Nat
  for +amt: Nat
  for hnd: {M.wallet_no_dups(M.fs_wallets(st)) == True{} : Bool}
  {M.total_qsr(M.fres_state(M.fuse(cfg, cur_h, st, id, owner, benef, amt))) == M.total_qsr(st) : Nat}
  & {M.wallet_no_dups(M.fs_wallets(M.fres_state(M.fuse(cfg, cur_h, st, id, owner, benef, amt)))) == True{} : Bool}

# Law 2: CancelFuse strictly conserves total QSR (vault + sum of all wallets) and preserves unique wallets.
law cancel_fuse_conserves_total_qsr:
  for +cur_h: Nat
  for +st: M.FuseState
  for +caller: Nat
  for +id: Nat
  for hnd: {M.wallet_no_dups(M.fs_wallets(st)) == True{} : Bool}
  {M.total_qsr(M.fres_state(M.cancel_fuse(cur_h, st, caller, id))) == M.total_qsr(st) : Nat}
  & {M.wallet_no_dups(M.fs_wallets(M.fres_state(M.cancel_fuse(cur_h, st, caller, id)))) == True{} : Bool}

# Law 3: Fuse below FuseMinAmount is always refused and leaves state unchanged.
law fuse_below_min_amount_refused:
  for +uc: Nat
  for +min_a: Nat
  for +ppu: Nat
  for +max_u: Nat
  for +exp_d: Nat
  for +cur_h: Nat
  for +st: M.FuseState
  for +id: Nat
  for +owner: Nat
  for +benef: Nat
  for +amt: Nat
  for hlt: {Nat.is_lt(amt, min_a) == True{} : Bool}
  {M.fres_ok(M.fuse(M.FCfg{uc, min_a, ppu, max_u, exp_d}, cur_h, st, id, owner, benef, amt)) == False{} : Bool}
  & {M.fres_state(M.fuse(M.FCfg{uc, min_a, ppu, max_u, exp_d}, cur_h, st, id, owner, benef, amt)) == st : M.FuseState}

# Law 4: Fuse with amount not a multiple of CostPerFusionUnit is always refused.
law fuse_non_multiple_of_unit_cost_refused:
  for +uc: Nat
  for +min_a: Nat
  for +ppu: Nat
  for +max_u: Nat
  for +exp_d: Nat
  for +cur_h: Nat
  for +st: M.FuseState
  for +id: Nat
  for +owner: Nat
  for +benef: Nat
  for +amt: Nat
  for hrem: {Nat.is_eq(Nat.mod(amt, uc), 0n) == False{} : Bool}
  {M.fres_ok(M.fuse(M.FCfg{uc, min_a, ppu, max_u, exp_d}, cur_h, st, id, owner, benef, amt)) == False{} : Bool}
  & {M.fres_state(M.fuse(M.FCfg{uc, min_a, ppu, max_u, exp_d}, cur_h, st, id, owner, benef, amt)) == st : M.FuseState}

# Law 5: Fuse exceeding owner's QSR wallet balance is always refused.
law fuse_insufficient_wallet_refused:
  for +cfg: M.FuseCfg
  for +cur_h: Nat
  for +st: M.FuseState
  for +id: Nat
  for +owner: Nat
  for +benef: Nat
  for +amt: Nat
  for hlt: {Nat.is_lt(M.wallet_get(M.fs_wallets(st), owner), amt) == True{} : Bool}
  {M.fres_ok(M.fuse(cfg, cur_h, st, id, owner, benef, amt)) == False{} : Bool}
  & {M.fres_state(M.fuse(cfg, cur_h, st, id, owner, benef, amt)) == st : M.FuseState}

# Law 6: Successful Fuse records exact expirationHeight == cur_h + exp_dur and updates beneficiary sum.
law fuse_sets_exact_expiration_height:
  for +uc: Nat
  for +min_a: Nat
  for +ppu: Nat
  for +max_u: Nat
  for +exp_d: Nat
  for +cur_h: Nat
  for +st: M.FuseState
  for +id: Nat
  for +owner: Nat
  for +benef: Nat
  for +amt: Nat
  for hpos: {Nat.is_gt(uc, 0n) == True{} : Bool}
  for hmin: {Nat.is_le(min_a, amt) == True{} : Bool}
  for hmul: {Nat.is_eq(Nat.mod(amt, uc), 0n) == True{} : Bool}
  for hbal: {Nat.is_le(amt, M.wallet_get(M.fs_wallets(st), owner)) == True{} : Bool}
  for hfresh: {M.entries_has_id(M.fs_entries(st), id) == False{} : Bool}
  {M.fres_ok(M.fuse(M.FCfg{uc, min_a, ppu, max_u, exp_d}, cur_h, st, id, owner, benef, amt)) == True{} : Bool}
  & {M.entries_get(M.fs_entries(M.fres_state(M.fuse(M.FCfg{uc, min_a, ppu, max_u, exp_d}, cur_h, st, id, owner, benef, amt))), id) ==
     Some{M.FE{id, owner, benef, amt, Nat.add(cur_h, exp_d)}} : Maybe<&2, M.FusionEntry>}
  & {M.beneficiary_fused(M.fs_entries(M.fres_state(M.fuse(M.FCfg{uc, min_a, ppu, max_u, exp_d}, cur_h, st, id, owner, benef, amt))), benef) ==
     Nat.add(amt, M.beneficiary_fused(M.fs_entries(st), benef)) : Nat}

# Law 7: CancelFuse before expirationHeight (cur_h < exp_h) is refused and preserves state.
law cancel_before_expiration_refused:
  for +cur_h: Nat
  for +st: M.FuseState
  for +caller: Nat
  for +id: Nat
  for +ow: Nat
  for +bn: Nat
  for +am: Nat
  for +ex: Nat
  for hget: {M.entries_get(M.fs_entries(st), id) == Some{M.FE{id, ow, bn, am, ex}} : Maybe<&2, M.FusionEntry>}
  for hlt: {Nat.is_lt(cur_h, ex) == True{} : Bool}
  {M.fres_ok(M.cancel_fuse(cur_h, st, caller, id)) == False{} : Bool}
  & {M.fres_state(M.cancel_fuse(cur_h, st, caller, id)) == st : M.FuseState}

# Law 8: CancelFuse by a non-owner (caller != entry.owner) is refused and preserves state.
law cancel_by_non_owner_refused:
  for +cur_h: Nat
  for +st: M.FuseState
  for +caller: Nat
  for +id: Nat
  for +ow: Nat
  for +bn: Nat
  for +am: Nat
  for +ex: Nat
  for hget: {M.entries_get(M.fs_entries(st), id) == Some{M.FE{id, ow, bn, am, ex}} : Maybe<&2, M.FusionEntry>}
  for hne: {Nat.is_eq(caller, ow) == False{} : Bool}
  {M.fres_ok(M.cancel_fuse(cur_h, st, caller, id)) == False{} : Bool}
  & {M.fres_state(M.cancel_fuse(cur_h, st, caller, id)) == st : M.FuseState}

# Law 9: CancelFuse by owner at/after expiration removes entry, refunds owner wallet, and debits vault.
law cancel_at_or_after_expiration_refunds_exact:
  for +cur_h: Nat
  for +st: M.FuseState
  for +id: Nat
  for +ow: Nat
  for +bn: Nat
  for +am: Nat
  for +ex: Nat
  for hget: {M.entries_get(M.fs_entries(st), id) == Some{M.FE{id, ow, bn, am, ex}} : Maybe<&2, M.FusionEntry>}
  for hle: {Nat.is_le(ex, cur_h) == True{} : Bool}
  for hv: {Nat.is_le(am, M.fs_vault(st)) == True{} : Bool}
  {M.fres_ok(M.cancel_fuse(cur_h, st, ow, id)) == True{} : Bool}
  & {M.entries_has_id(M.fs_entries(M.fres_state(M.cancel_fuse(cur_h, st, ow, id))), id) == False{} : Bool}
  & {M.wallet_get(M.fs_wallets(M.fres_state(M.cancel_fuse(cur_h, st, ow, id))), ow) ==
     Nat.add(M.wallet_get(M.fs_wallets(st), ow), am) : Nat}
  & {M.fs_vault(M.fres_state(M.cancel_fuse(cur_h, st, ow, id))) == Nat.sub(M.fs_vault(st), am) : Nat}

# Law 10: Fused plasma is bounded by MaxFusionUnits * PlasmaPerFusionUnit and saturates at the cap.
law fused_plasma_bounded_by_max_cap:
  for +uc: Nat
  for +min_a: Nat
  for +ppu: Nat
  for +max_u: Nat
  for +exp_d: Nat
  for +fused_qsr: Nat
  {Nat.is_le(
     M.fused_plasma_for(M.FCfg{uc, min_a, ppu, max_u, exp_d}, fused_qsr),
     Nat.mul(max_u, ppu)) == True{} : Bool}
  & ({Nat.is_le(max_u, Nat.div(fused_qsr, uc)) == True{} : Bool} ->
     {M.fused_plasma_for(M.FCfg{uc, min_a, ppu, max_u, exp_d}, fused_qsr) == Nat.mul(max_u, ppu) : Nat})

# =============================================================================
# Section 2: Submit -> Pending -> Tick vs Stateless Confirm & ContentSelector (Laws 11-18)
# =============================================================================

# Law 11: Submit within cap succeeds, increments pending by fused, leaves used & cap unchanged, preserves invariant.
law submit_respects_cap_and_tracks_pending:
  for +cap: Nat
  for +used: Nat
  for +pending: Nat
  for +fused: Nat
  for hok: {Nat.is_le(Nat.add(used, Nat.add(pending, fused)), cap) == True{} : Bool}
  {M.sres_ok(M.submit_plasma(M.AP{cap, used, pending}, fused)) == True{} : Bool}
  & {M.sres_acct(M.submit_plasma(M.AP{cap, used, pending}, fused)) == M.AP{cap, used, Nat.add(pending, fused)} : M.AcctPlasma}

# Law 12: Submit exceeding available cap (used + pending + fused > cap) is refused and preserves state.
law submit_over_cap_refused:
  for +cap: Nat
  for +used: Nat
  for +pending: Nat
  for +fused: Nat
  for hgt: {Nat.is_lt(cap, Nat.add(used, Nat.add(pending, fused))) == True{} : Bool}
  {M.sres_ok(M.submit_plasma(M.AP{cap, used, pending}, fused)) == False{} : Bool}
  & {M.sres_acct(M.submit_plasma(M.AP{cap, used, pending}, fused)) == M.AP{cap, used, pending} : M.AcctPlasma}

# Law 13: Stateless Confirm depends only on (cap, used, fused) and is completely independent of mempool pending.
law stateless_confirm_independent_of_pending:
  for +cap: Nat
  for +used: Nat
  for +p1: Nat
  for +p2: Nat
  for +fused: Nat
  {M.sres_ok(M.confirm_stateless(M.AP{cap, used, p1}, fused)) ==
   M.sres_ok(M.confirm_stateless(M.AP{cap, used, p2}, fused)) : Bool}
  & {M.ap_used(M.sres_acct(M.confirm_stateless(M.AP{cap, used, p1}, fused))) ==
     M.ap_used(M.sres_acct(M.confirm_stateless(M.AP{cap, used, p2}, fused))) : Nat}

# Law 14: Tick promotion transfers min(confirmed, pending) from pending to used, conserving (used + pending).
law tick_promotes_only_confirmed_pending:
  for +cap: Nat
  for +used: Nat
  for +pending: Nat
  for +confirmed: Nat
  {Nat.add(
     M.ap_used(M.tick_promote(M.AP{cap, used, pending}, confirmed)),
     M.ap_pending(M.tick_promote(M.AP{cap, used, pending}, confirmed))) ==
   Nat.add(used, pending) : Nat}
  & {M.ap_used(M.tick_promote(M.AP{cap, used, pending}, confirmed)) ==
     Nat.add(used, M.nat_min(confirmed, pending)) : Nat}

# Law 15: ContentSelector releases `used` strictly equal to the sum of confirmed/selected blocks (0 for skipped).
law release_used_only_for_confirmed:
  for +cs: List<&2, M.SelCand>
  for +skipped: List<&2, Nat>
  for +budget: Nat
  {M.sout_released(M.select_blocks(cs, skipped, budget)) ==
   M.sum_cand_fused(M.sout_selected(M.select_blocks(cs, skipped, budget))) : Nat}

# Law 16: Once address `a` is skipped (already in skipped, invalid, or over budget), no later block of `a` is selected.
law selector_skip_blocks_higher_heights_same_addr:
  for +a: Nat
  for +h1: Nat
  for +f1: Nat
  for +rest: List<&2, M.SelCand>
  for +skipped: List<&2, Nat>
  for +budget: Nat
  {M.cands_has_addr(
     M.sout_selected(M.select_blocks(M.SC{a, h1, f1, False{}} <> rest, skipped, budget)), a) == False{} : Bool}
  & ({M.nat_mem(skipped, a) == True{} : Bool} ->
     {M.cands_has_addr(M.sout_selected(M.select_blocks(rest, skipped, budget)), a) == False{} : Bool})

# Law 17: Skipping an invalid block for addr1 never drops a valid within-budget block for addr2 != addr1.
law selector_skip_allows_other_addresses:
  for +a1: Nat
  for +h1: Nat
  for +f1: Nat
  for +a2: Nat
  for +h2: Nat
  for +f2: Nat
  for +budget: Nat
  for hne: {Nat.is_eq(a1, a2) == False{} : Bool}
  for hle: {Nat.is_le(f2, budget) == True{} : Bool}
  {M.sout_selected(M.select_blocks([M.SC{a1, h1, f1, False{}}, M.SC{a2, h2, f2, True{}}], Nil{}, budget)) ==
   [M.SC{a2, h2, f2, True{}}] : List<&2, M.SelCand>}

# Law 18: Sum of fused plasma of selected blocks never exceeds remaining momentum budget.
law selector_total_plasma_within_budget:
  for +cs: List<&2, M.SelCand>
  for +skipped: List<&2, Nat>
  for +budget: Nat
  {Nat.is_le(M.sum_cand_fused(M.sout_selected(M.select_blocks(cs, skipped, budget))), budget) == True{} : Bool}

# =============================================================================
# Section 3: PR #346 Unsigned PoW, Legacy Signed Target & PoWPlasma (Laws 19-27)
# =============================================================================

# Law 19: Unsigned PoW target at D=0 and D=1 is 0 (every nonce passes).
law pow_unsigned_zero_and_one_are_zero:
  for +mod_w: Nat
  {M.pow_target_unsigned(mod_w, 0n) == 0n : Nat}
  & {M.pow_target_unsigned(mod_w, 1n) == 0n : Nat}

# Law 20: Unsigned PoW target is monotone non-decreasing for all 1 <= d1 <= d2.
law pow_unsigned_monotone_nondecreasing:
  for +mod_w: Nat
  for +d1: Nat
  for +d2: Nat
  for hle: {Nat.is_le(d1, d2) == True{} : Bool}
  {Nat.is_le(M.pow_target_unsigned(mod_w, d1), M.pow_target_unsigned(mod_w, d2)) == True{} : Bool}

# Law 21: Unsigned PoW target is always strictly below mod_w when mod_w >= 1 and d <= mod_w.
law pow_unsigned_strictly_below_modulus:
  for +mod_p: Nat
  for +d: Nat
  for hle: {Nat.is_le(d, 1n+mod_p) == True{} : Bool}
  {Nat.is_lt(M.pow_target_unsigned(1n+mod_p, d), 1n+mod_p) == True{} : Bool}

# Law 22: Legacy PoW target equals unsigned target for all d < half_w (non-negative int64 range).
law pow_legacy_matches_unsigned_below_half:
  for +half_w: Nat
  for +d: Nat
  for hlt: {Nat.is_lt(d, half_w) == True{} : Bool}
  {M.pow_target_legacy(half_w, d) == M.pow_target_unsigned(Nat.add(half_w, half_w), d) : Nat}

# Law 23: PR #346 test vector 1 — at D = half_w (2^63), legacy signed target == 2 for every half_w >= 2.
law pow_legacy_at_half_is_two:
  for +hp: Nat
  {M.pow_target_legacy(2n+hp, 2n+hp) == 2n : Nat}

# Law 24: PR #346 test vector 2 — at D = 2*half_w - 2 (2^64 - 2), legacy signed target == half_w (2^63).
law pow_legacy_at_mod_minus_two_is_half:
  for +hp: Nat
  {M.pow_target_legacy(2n+hp, Nat.sub(Nat.add(2n+hp, 2n+hp), 2n)) == 2n+hp : Nat}

# Law 25: PR #346 test vector 3 — at D = 2*half_w - 1 (2^64 - 1), legacy signed target == 0 (every nonce passes).
law pow_legacy_at_mod_minus_one_is_zero:
  for +hp: Nat
  {M.pow_target_legacy(2n+hp, Nat.sub(Nat.add(2n+hp, 2n+hp), 1n)) == 0n : Nat}

# Law 26: Strict PoW (mempool/mining) and post-DP always use unsigned target; D=0 accepts any nonce.
law pow_check_strict_and_post_dp_always_unsigned:
  for +is_dp: Bool
  for +strict_pow: Bool
  for +half_w: Nat
  for +dp: Nat
  for +v: Nat
  {M.pow_check(strict_pow, is_dp, half_w, 0n, v) == True{} : Bool}
  & {M.pow_check(True{}, is_dp, half_w, 1n+dp, v) ==
     Nat.is_le(M.pow_target_unsigned(Nat.add(half_w, half_w), 1n+dp), v) : Bool}
  & {M.pow_check(strict_pow, True{}, half_w, 1n+dp, v) ==
     Nat.is_le(M.pow_target_unsigned(Nat.add(half_w, half_w), 1n+dp), v) : Bool}

# Law 27: PoWPlasma is monotone in difficulty and bounded above by max_pow.
law pow_plasma_capped_and_monotone:
  for +d1: Nat
  for +d2: Nat
  for +dpp: Nat
  for +max_pow: Nat
  for hle: {Nat.is_le(d1, d2) == True{} : Bool}
  {Nat.is_le(M.pow_plasma(d1, 1n+dpp, max_pow), M.pow_plasma(d2, 1n+dpp, max_pow)) == True{} : Bool}
  & {Nat.is_le(M.pow_plasma(d2, 1n+dpp, max_pow), max_pow) == True{} : Bool}

# =============================================================================
# Section 4: ComputeBasePlasma, ValidPrice & HigherPrice (Laws 28-38)
# =============================================================================

# Law 28: Embedded blocks always attribute (0, 0) base plasma.
law compute_base_plasma_embedded_zero:
  for base: Nat
  for fused: Nat
  for diff: Nat
  for pow_p: Nat
  for pf: Nat
  for pw: Nat
  {M.compute_base_plasma(True{}, base, fused, diff, pow_p, pf, pw) == M.BS{0n, 0n} : M.BaseSplit}

# Law 29: Non-embedded blocks with Difficulty == 0 attribute (base, 0).
law compute_base_plasma_pure_fused:
  for +base: Nat
  for fused: Nat
  for pow_p: Nat
  for pf: Nat
  for pw: Nat
  {M.compute_base_plasma(False{}, base, fused, 0n, pow_p, pf, pw) == M.BS{base, 0n} : M.BaseSplit}

# Law 30: Non-embedded blocks with Difficulty > 0 and FusedPlasma == 0 attribute (0, base).
law compute_base_plasma_pure_pow:
  for +base: Nat
  for dp: Nat
  for pow_p: Nat
  for pf: Nat
  for pw: Nat
  {M.compute_base_plasma(False{}, base, 0n, 1n+dp, pow_p, pf, pw) == M.BS{0n, base} : M.BaseSplit}

# Law 31: Exact BasePlasma conservation — for EVERY non-embedded block, B_F + B_W == B!
law compute_base_plasma_conserves_base:
  for +base: Nat
  for +fused: Nat
  for +diff: Nat
  for +pow_p: Nat
  for +pf: Nat
  for +pw: Nat
  {Nat.add(
     M.bs_bf(M.compute_base_plasma(False{}, base, fused, diff, pow_p, pf, pw)),
     M.bs_bw(M.compute_base_plasma(False{}, base, fused, diff, pow_p, pf, pw))) == base : Nat}

# Law 32: Mixed ComputeBasePlasma satisfies exact Euclidean floor bounds for f = F*P_W, p = W*P_F.
law compute_base_plasma_mixed_bounds:
  for +base: Nat
  for +fp: Nat
  for +dp: Nat
  for +pow_p: Nat
  for +pf: Nat
  for +pw: Nat
  for hpos: {Nat.is_lt(0n, Nat.add(Nat.mul(1n+fp, pw), Nat.mul(pow_p, pf))) == True{} : Bool}
  {Nat.is_le(
     Nat.mul(M.bs_bf(M.compute_base_plasma(False{}, base, 1n+fp, 1n+dp, pow_p, pf, pw)),
             Nat.add(Nat.mul(1n+fp, pw), Nat.mul(pow_p, pf))),
     Nat.mul(Nat.mul(1n+fp, pw), base)) == True{} : Bool}
  & {Nat.is_lt(
     Nat.mul(Nat.mul(1n+fp, pw), base),
     Nat.mul(1n+M.bs_bf(M.compute_base_plasma(False{}, base, 1n+fp, 1n+dp, pow_p, pf, pw)),
             Nat.add(Nat.mul(1n+fp, pw), Nat.mul(pow_p, pf)))) == True{} : Bool}

# Law 33: ValidPrice is monotone non-decreasing in FusedPlasma.
law valid_price_monotone_in_fused:
  for +base: Nat
  for +f1: Nat
  for +f2: Nat
  for +pow_p: Nat
  for +pf: Nat
  for +pw: Nat
  for +scale_b: Nat
  for +scale_p: Nat
  for hle: {Nat.is_le(f1, f2) == True{} : Bool}
  for hok: {M.valid_price(base, f1, pow_p, pf, pw, scale_b, scale_p) == True{} : Bool}
  {M.valid_price(base, f2, pow_p, pf, pw, scale_b, scale_p) == True{} : Bool}

# Law 34: ValidPrice is monotone non-decreasing in PoWPlasma.
law valid_price_monotone_in_pow:
  for +base: Nat
  for +fused: Nat
  for +w1: Nat
  for +w2: Nat
  for +pf: Nat
  for +pw: Nat
  for +scale_b: Nat
  for +scale_p: Nat
  for hle: {Nat.is_le(w1, w2) == True{} : Bool}
  for hok: {M.valid_price(base, fused, w1, pf, pw, scale_b, scale_p) == True{} : Bool}
  {M.valid_price(base, fused, w2, pf, pw, scale_b, scale_p) == True{} : Bool}

# Law 35: ValidPrice truncates (scale_b * pf / scale_p) BEFORE multiplying by (pw * base), and accepts exact equality.
law valid_price_uses_pre_mul_truncation:
  for +base: Nat
  for +fused: Nat
  for +pow_p: Nat
  for +pf: Nat
  for +pw: Nat
  for +scale_b: Nat
  for +scale_p: Nat
  for heq: {Nat.mul(M.price_value(fused, pow_p, pf, pw), scale_b) ==
            Nat.mul(Nat.div(Nat.mul(scale_b, pf), scale_p), Nat.mul(pw, base)) : Nat}
  {M.valid_price(base, fused, pow_p, pf, pw, scale_b, scale_p) == True{} : Bool}

# Law 36: HigherPrice is irreflexive (same == PriceSame) and antisymmetric (Higher <-> Worse).
law higher_price_irreflexive_and_antisymmetric:
  for +pv_a: Nat
  for +b_a: Nat
  for +pv_b: Nat
  for +b_b: Nat
  {M.higher_price(pv_a, b_a, pv_a, b_a) == M.PriceSame{} : M.PriceCmp}
  & ({M.higher_price(pv_a, b_a, pv_b, b_b) == M.PriceHigher{} : M.PriceCmp} ->
     {M.higher_price(pv_b, b_b, pv_a, b_a) == M.PriceWorse{} : M.PriceCmp})

# Law 37: HigherPrice compares exact cross-multiplied ratios and is invariant under positive common scaling.
law higher_price_ratio_exact_and_scale_invariant:
  for +pv_a: Nat
  for +b_a: Nat
  for +pv_b: Nat
  for +b_b: Nat
  for +kp: Nat
  ({Nat.is_lt(Nat.mul(pv_b, b_a), Nat.mul(pv_a, b_b)) == True{} : Bool} ->
   {M.higher_price(pv_a, b_a, pv_b, b_b) == M.PriceHigher{} : M.PriceCmp})
  & {M.higher_price(Nat.mul(1n+kp, pv_a), Nat.mul(1n+kp, b_a), pv_b, b_b) ==
     M.higher_price(pv_a, b_a, pv_b, b_b) : M.PriceCmp}

# Law 38: HigherPrice is strictly transitive whenever middle base plasma b_b >= 1.
law higher_price_transitive:
  for +pv_a: Nat
  for +b_a: Nat
  for +pv_b: Nat
  for +bbp: Nat
  for +pv_c: Nat
  for +b_c: Nat
  for hab: {M.higher_price(pv_a, b_a, pv_b, 1n+bbp) == M.PriceHigher{} : M.PriceCmp}
  for hbc: {M.higher_price(pv_b, 1n+bbp, pv_c, b_c) == M.PriceHigher{} : M.PriceCmp}
  {M.higher_price(pv_a, b_a, pv_c, b_c) == M.PriceHigher{} : M.PriceCmp}

# =============================================================================
# Section 5: Euclidean NextResourcePrice Control Law (Laws 39-47)
# =============================================================================

# Law 39: When usage U == target T, NextResourcePrice is strictly a no-op (returns P).
law next_price_exact_target_noop:
  for +p: Nat
  for +t: Nat
  for +max_pct: Nat
  for +denom: Nat
  for +min_price: Nat
  {M.next_resource_price(p, t, t, max_pct, denom, min_price) == p : Nat}

# Law 40: NextResourcePrice never drops below MinResourcePrice (when P >= min_price).
law next_price_never_below_min_floor:
  for +p: Nat
  for +u: Nat
  for +t: Nat
  for +max_pct: Nat
  for +denom: Nat
  for +min_price: Nat
  for hp: {Nat.is_le(min_price, p) == True{} : Bool}
  {Nat.is_le(min_price, M.next_resource_price(p, u, t, max_pct, denom, min_price)) == True{} : Bool}

# Law 41: On step-up (U > T), NextResourcePrice never exceeds max(min_price, P_max).
law next_price_step_up_bounded_by_pmax:
  for +p: Nat
  for +u: Nat
  for +t: Nat
  for +max_pct: Nat
  for +denom: Nat
  for +min_price: Nat
  for hgt: {Nat.is_lt(t, u) == True{} : Bool}
  {Nat.is_le(
     M.next_resource_price(p, u, t, max_pct, denom, min_price),
     M.nat_max(min_price, M.next_price_pmax(p, max_pct))) == True{} : Bool}

# Law 42: On step-down (U < T), NextResourcePrice never drops below max(min_price, min(P_min, P_max)).
law next_price_step_down_bounded_by_pmin:
  for +p: Nat
  for +u: Nat
  for +t: Nat
  for +max_pct: Nat
  for +denom: Nat
  for +min_price: Nat
  for hlt: {Nat.is_lt(u, t) == True{} : Bool}
  for hord: {Nat.is_le(M.next_price_pmin(p, max_pct), M.next_price_pmax(p, max_pct)) == True{} : Bool}
  {Nat.is_le(
     M.nat_max(min_price, M.next_price_pmin(p, max_pct)),
     M.next_resource_price(p, u, t, max_pct, denom, min_price)) == True{} : Bool}

# Law 43: On step-up (U > T), NextResourcePrice never decreases below P (for valid P in [P_min, P_max]).
law next_price_step_up_never_decreases:
  for +p: Nat
  for +u: Nat
  for +t: Nat
  for +max_pct: Nat
  for +denom: Nat
  for +min_price: Nat
  for hgt: {Nat.is_lt(t, u) == True{} : Bool}
  for hle_max: {Nat.is_le(p, M.next_price_pmax(p, max_pct)) == True{} : Bool}
  {Nat.is_le(p, M.next_resource_price(p, u, t, max_pct, denom, min_price)) == True{} : Bool}

# Law 44: On step-down (U < T), NextResourcePrice never increases above P (when min_price <= P and P_min <= P).
law next_price_step_down_never_increases:
  for +p: Nat
  for +u: Nat
  for +t: Nat
  for +max_pct: Nat
  for +denom: Nat
  for +min_price: Nat
  for hlt: {Nat.is_lt(u, t) == True{} : Bool}
  for hmin: {Nat.is_le(min_price, p) == True{} : Bool}
  for hpmin: {Nat.is_le(M.next_price_pmin(p, max_pct), p) == True{} : Bool}
  {Nat.is_le(M.next_resource_price(p, u, t, max_pct, denom, min_price), p) == True{} : Bool}

# Law 45: Euclidean FloorDiv step-down strictly decreases P (< P) whenever U < T, P > min_price, P_min < P!
# (Universally refutes `dp-step-down-uses-quo`, where TruncDiv stalls at delta == 0!)
law next_price_step_down_strict_decrease_above_floor:
  for +pp: Nat
  for +u: Nat
  for +tp: Nat
  for +max_pct: Nat
  for +dp: Nat
  for +min_price: Nat
  for hlt: {Nat.is_lt(u, 1n+tp) == True{} : Bool}
  for hmin: {Nat.is_lt(min_price, 1n+pp) == True{} : Bool}
  for hpmin: {Nat.is_lt(M.next_price_pmin(1n+pp, max_pct), 1n+pp) == True{} : Bool}
  {Nat.is_lt(M.next_resource_price(1n+pp, u, 1n+tp, max_pct, 1n+dp, min_price), 1n+pp) == True{} : Bool}

# Law 46: Exact Euclidean FloorDiv step-down identity via double ceil_div.
law next_price_exact_step_down_formula:
  for +pp: Nat
  for +u: Nat
  for +tp: Nat
  for +dp: Nat
  for hlt: {Nat.is_lt(u, 1n+tp) == True{} : Bool}
  {M.next_price_compute_p1(False{}, 1n+pp, u, 1n+tp, 1n+dp) ==
   Nat.sub(1n+pp, Arith.ceil_div(Arith.ceil_div(Nat.mul(Nat.sub(1n+tp, u), 1n+pp), 1n+tp), 1n+dp)) : Nat}

# Law 47: On step-up (T < u1 <= u2), NextResourcePrice is monotone non-decreasing in usage.
law next_price_step_up_monotone_in_usage:
  for +p: Nat
  for +u1: Nat
  for +u2: Nat
  for +tp: Nat
  for +max_pct: Nat
  for +dp: Nat
  for +min_price: Nat
  for h1: {Nat.is_lt(1n+tp, u1) == True{} : Bool}
  for h12: {Nat.is_le(u1, u2) == True{} : Bool}
  {Nat.is_le(
     M.next_resource_price(p, u1, 1n+tp, max_pct, 1n+dp, min_price),
     M.next_resource_price(p, u2, 1n+tp, max_pct, 1n+dp, min_price)) == True{} : Bool}

# =============================================================================
# Section 6: DynamicPlasmaSpork Gates, PlasmaVariables & End-to-End Story (Laws 48-54)
# =============================================================================

# Law 48: Every spork is strictly inactive at height 0 and height 1 (even if activated at height 0).
law spork_inactive_at_height_one:
  for +rec: M.SporkRecord
  {M.is_spork_active(0n, rec) == False{} : Bool}
  & {M.is_spork_active(1n, rec) == False{} : Bool}

# Law 49: An unactivated spork is strictly inactive at every height.
law spork_inactive_when_unactivated:
  for h: Nat
  for eh: Nat
  {M.is_spork_active(h, M.Spork{False{}, eh}) == False{} : Bool}

# Law 50: Activating a spork at cur_h sets exact enforcementHeight == cur_h + 6, inactive < cur_h+6, active >= cur_h+6.
law spork_activation_delay_exact:
  for +cur_h: Nat
  for eh0: Nat
  for +q: Nat
  {M.ares_ok(M.activate_spork(cur_h, M.Spork{False{}, eh0})) == True{} : Bool}
  & {M.ares_rec(M.activate_spork(cur_h, M.Spork{False{}, eh0})) == M.Spork{True{}, Nat.add(cur_h, 6n)} : M.SporkRecord}
  & ({Nat.is_lt(q, Nat.add(cur_h, 6n)) == True{} : Bool} ->
     {M.is_spork_active(q, M.ares_rec(M.activate_spork(cur_h, M.Spork{False{}, eh0}))) == False{} : Bool})
  & ({Nat.is_le(Nat.add(cur_h, 6n), q) == True{} : Bool} ->
     {M.is_spork_active(q, M.ares_rec(M.activate_spork(cur_h, M.Spork{False{}, eh0}))) == True{} : Bool})

# Law 51: Spork activation is strictly irreversible (re-activation is refused and preserves enforcementHeight).
law spork_activation_irreversible:
  for +cur_h: Nat
  for +eh: Nat
  {M.ares_ok(M.activate_spork(cur_h, M.Spork{True{}, eh})) == False{} : Bool}
  & {M.ares_rec(M.activate_spork(cur_h, M.Spork{True{}, eh})) == M.Spork{True{}, eh} : M.SporkRecord}

# Law 52: Spork activation predicate is monotone non-decreasing in momentum height.
law spork_active_monotone_in_height:
  for +rec: M.SporkRecord
  for +h1: Nat
  for +h2: Nat
  for hle: {Nat.is_le(h1, h2) == True{} : Bool}
  for hact: {M.is_spork_active(h1, rec) == True{} : Bool}
  {M.is_spork_active(h2, rec) == True{} : Bool}

# Law 53: Valid PlasmaVariables enforce FusedPlasmaTarget + PowPlasmaTarget <= MaxBasePlasmaInMomentum & bounds.
law plasma_vars_valid_implies_target_sum_le_max_base:
  for +min_mb: Nat
  for +max_mb: Nat
  for +mb: Nat
  for +ft: Nat
  for +pt: Nat
  for +mp: Nat
  for +dn: Nat
  for hok: {M.plasma_vars_valid(min_mb, max_mb, mb, ft, pt, mp, dn) == True{} : Bool}
  {Nat.is_le(Nat.add(ft, pt), mb) == True{} : Bool}
  & {Nat.is_le(1n, ft) == True{} : Bool}
  & {Nat.is_le(1n, pt) == True{} : Bool}
  & {Nat.is_le(mp, 100n) == True{} : Bool}
  & {Nat.is_le(dn, 100n) == True{} : Bool}

# Law 54: End-to-end Phase 2 Plasma pipeline story + DynamicPlasma momentum version gate.
law plasma_end_to_end_story:
  {M.story_plasma_end_to_end() == True{} : Bool}
  & {M.momentum_version_for_dp(False{}) == 1n : Nat}
  & {M.momentum_version_for_dp(True{}) == 2n : Nat}
