import Base
import ../common/arith.bend as Arith

# Phase 2 formal model (`test/bend/plasma/`):
#   1. QSR Fusion conservation, FuseMinAmount / CostPerFusionUnit / MaxFusionPlasmaForAccount
#      caps, and expiration height (h + 3600).
#   2. Mempool Submit -> pending -> Tick vs stateless Confirm separation, and
#      ContentSelector per-address skip rule releasing `used` only for confirmed blocks.
#   3. PR #346 unsigned PoW target monotonicity, pre-spork legacy signed target wrap
#      (D >= 2^(w-1)), strictPoW / isDP dispatch, and PoWPlasma cap.
#   4. ComputeBasePlasma exact conservation (B_F + B_W == B), ValidPrice (pre-mul
#      truncation), and HigherPrice strict ordering.
#   5. Euclidean NextResourcePrice control law (step-up, exact-target no-op, Euclidean
#      FloorDiv step-down catching `dp-step-down-uses-quo`, [P_min, P_max] & MinResourcePrice).
#   6. DynamicPlasmaSpork height-1 false, +6 activation delay, irreversibility,
#      monotonicity, PlasmaVariables target-sum invariants, and end-to-end story.
# Pure terminating Bend 2.0.40 model with strict left-to-right structural termination.

# =============================================================================
# 0. Shared Total Nat / Int Helpers
# =============================================================================

def nat_min_step(le: Bool, a: Nat, b: Nat) -> Nat:
  match le:
    case True{}:
      a
    case False{}:
      b

def nat_min(+a: Nat, +b: Nat) -> Nat:
  nat_min_step(Nat.is_le(a, b), a, b)

def nat_max_step(le: Bool, a: Nat, b: Nat) -> Nat:
  match le:
    case True{}:
      b
    case False{}:
      a

def nat_max(+a: Nat, +b: Nat) -> Nat:
  nat_max_step(Nat.is_le(a, b), a, b)

def nat_mem(xs: List<&2, Nat>, +k: Nat) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case x <> rest:
      Bool.or(Nat.is_eq(x, k), nat_mem(rest, k))

def int_add_nat_clamp0(p: Nat, delta: Arith.Int) -> Nat:
  match delta:
    case Arith.Pos{n}:
      Nat.add(p, n)
    case Arith.Neg{m}:
      Nat.sub(p, 1n+m)

# =============================================================================
# 1. QSR Fusion Conservation, Caps & Expiration (Laws 1-10)
# =============================================================================

type FuseCfg is Data:
  FCfg{
    unit_cost: Nat,
    min_amount: Nat,
    plasma_per_unit: Nat,
    max_units: Nat,
    exp_dur: Nat
  }

type WalletEntry is Data:
  WE{addr: Nat, bal: Nat}

type FusionEntry is Data:
  FE{id: Nat, owner: Nat, benef: Nat, amt: Nat, exp_h: Nat}

type FuseState is Data:
  FState{
    vault: Nat,
    wallets: List<&2, WalletEntry>,
    entries: List<&2, FusionEntry>
  }

type FuseRes is Data:
  FRes{ok: Bool, state: FuseState}

def fres_ok(r: FuseRes) -> Bool:
  match r:
    case FRes{ok, _}:
      ok

def fres_state(r: FuseRes) -> FuseState:
  match r:
    case FRes{_, st}:
      st

def pick_nat(hit: Bool, v: Nat, fallback: Nat) -> Nat:
  match hit:
    case True{}:
      v
    case False{}:
      fallback

def wallet_get(ws: List<&2, WalletEntry>, +a: Nat) -> Nat:
  match ws:
    case Nil{}:
      0n
    case WE{ea, eb} <> rest:
      pick_nat(Nat.is_eq(ea, a), eb, wallet_get(rest, a))

def wallet_remove_keep(drop: Bool, e: WalletEntry, rest: List<&2, WalletEntry>) -> List<&2, WalletEntry>:
  match drop:
    case True{}:
      rest
    case False{}:
      e <> rest

def wallet_remove(ws: List<&2, WalletEntry>, +a: Nat) -> List<&2, WalletEntry>:
  match ws:
    case Nil{}:
      Nil{}
    case WE{+ea, eb} <> rest:
      wallet_remove_keep(Nat.is_eq(ea, a), WE{ea, eb}, wallet_remove(rest, a))

def wallet_sum(ws: List<&2, WalletEntry>) -> Nat:
  match ws:
    case Nil{}:
      0n
    case WE{_, b} <> rest:
      Nat.add(b, wallet_sum(rest))

def wallet_has_addr(ws: List<&2, WalletEntry>, +a: Nat) -> Bool:
  match ws:
    case Nil{}:
      False{}
    case WE{ea, _} <> rest:
      Bool.or(Nat.is_eq(ea, a), wallet_has_addr(rest, a))

def wallet_no_dups(ws: List<&2, WalletEntry>) -> Bool:
  match ws:
    case Nil{}:
      True{}
    case WE{ea, _} <> +rest:
      Bool.and(Bool.not(wallet_has_addr(rest, ea)), wallet_no_dups(rest))

def wallet_set(ws: List<&2, WalletEntry>, +a: Nat, bal: Nat) -> List<&2, WalletEntry>:
  WE{a, bal} <> wallet_remove(ws, a)

def wallet_add(+ws: List<&2, WalletEntry>, +a: Nat, amt: Nat) -> List<&2, WalletEntry>:
  wallet_set(ws, a, Nat.add(wallet_get(ws, a), amt))

def wallet_sub(+ws: List<&2, WalletEntry>, +a: Nat, amt: Nat) -> List<&2, WalletEntry>:
  wallet_set(ws, a, Nat.sub(wallet_get(ws, a), amt))

def fs_vault(st: FuseState) -> Nat:
  match st:
    case FState{v, _, _}:
      v

def fs_wallets(st: FuseState) -> List<&2, WalletEntry>:
  match st:
    case FState{_, ws, _}:
      ws

def fs_entries(st: FuseState) -> List<&2, FusionEntry>:
  match st:
    case FState{_, _, es}:
      es

def total_qsr(st: FuseState) -> Nat:
  match st:
    case FState{vault, ws, _}:
      Nat.add(vault, wallet_sum(ws))

def entries_has_id(es: List<&2, FusionEntry>, +id: Nat) -> Bool:
  match es:
    case Nil{}:
      False{}
    case FE{eid, _, _, _, _} <> rest:
      Bool.or(Nat.is_eq(eid, id), entries_has_id(rest, id))

def entries_no_dups(es: List<&2, FusionEntry>) -> Bool:
  match es:
    case Nil{}:
      True{}
    case FE{eid, _, _, _, _} <> +rest:
      Bool.and(Bool.not(entries_has_id(rest, eid)), entries_no_dups(rest))

def pick_maybe_fe(hit: Bool, e: FusionEntry, fallback: Maybe<&2, FusionEntry>) -> Maybe<&2, FusionEntry>:
  match hit:
    case True{}:
      Some{e}
    case False{}:
      fallback

def entries_get(es: List<&2, FusionEntry>, +id: Nat) -> Maybe<&2, FusionEntry>:
  match es:
    case Nil{}:
      None{}
    case FE{+eid, ow, bn, am, ex} <> rest:
      pick_maybe_fe(Nat.is_eq(eid, id), FE{eid, ow, bn, am, ex}, entries_get(rest, id))

def entries_remove_keep(drop: Bool, e: FusionEntry, rest: List<&2, FusionEntry>) -> List<&2, FusionEntry>:
  match drop:
    case True{}:
      rest
    case False{}:
      e <> rest

def entries_remove(es: List<&2, FusionEntry>, +id: Nat) -> List<&2, FusionEntry>:
  match es:
    case Nil{}:
      Nil{}
    case FE{+eid, ow, bn, am, ex} <> rest:
      entries_remove_keep(Nat.is_eq(eid, id), FE{eid, ow, bn, am, ex}, entries_remove(rest, id))

def benef_add_step(hit: Bool, amt: Nat, rest_sum: Nat) -> Nat:
  match hit:
    case True{}:
      Nat.add(amt, rest_sum)
    case False{}:
      rest_sum

def beneficiary_fused(es: List<&2, FusionEntry>, +b: Nat) -> Nat:
  match es:
    case Nil{}:
      0n
    case FE{_, _, eb, am, _} <> rest:
      benef_add_step(Nat.is_eq(eb, b), am, beneficiary_fused(rest, b))

def fuse_min_check(min_amt: Nat, amt: Nat) -> Bool:
  Nat.is_le(min_amt, amt)

def fuse_mult_check(unit_cost: Nat, amt: Nat) -> Bool:
  Nat.is_eq(Nat.mod(amt, unit_cost), 0n)

def fuse_exp_height(cur_h: Nat, exp_dur: Nat) -> Nat:
  Nat.add(cur_h, exp_dur)

def fuse_vault_credit(vault: Nat, amt: Nat) -> Nat:
  Nat.add(vault, amt)

def fuse_step(
  ok: Bool,
  cur_h: Nat,
  exp_dur: Nat,
  vault: Nat,
  +ws: List<&2, WalletEntry>,
  es: List<&2, FusionEntry>,
  id: Nat,
  +owner: Nat,
  benef: Nat,
  +amt: Nat
) -> FuseRes:
  match ok:
    case False{}:
      FRes{False{}, FState{vault, ws, es}}
    case True{}:
      ws1 = wallet_sub(ws, owner, amt)
      v1 = fuse_vault_credit(vault, amt)
      e1 = {FE{id, owner, benef, amt, fuse_exp_height(cur_h, exp_dur)} : FusionEntry}
      FRes{True{}, FState{v1, ws1, e1 <> es}}

def fuse(
  cfg: FuseCfg,
  cur_h: Nat,
  st: FuseState,
  +id: Nat,
  +owner: Nat,
  benef: Nat,
  +amt: Nat
) -> FuseRes:
  match cfg st:
    case FCfg{+uc, min_a, _, _, exp_d} FState{vault, +ws, +es}:
      c_pos = Nat.is_gt(uc, 0n)
      c_min = fuse_min_check(min_a, amt)
      c_mul = fuse_mult_check(uc, amt)
      c_bal = Nat.is_le(amt, wallet_get(ws, owner))
      c_id = Bool.not(entries_has_id(es, id))
      ok = Bool.and(c_pos, Bool.and(c_min, Bool.and(c_mul, Bool.and(c_bal, c_id))))
      fuse_step(ok, cur_h, exp_d, vault, ws, es, id, owner, benef, amt)

def cancel_owner_check(caller: Nat, owner: Nat) -> Bool:
  Nat.is_eq(caller, owner)

def cancel_exp_check(cur_h: Nat, exp_h: Nat) -> Bool:
  Nat.is_le(exp_h, cur_h)

def cancel_apply_step(
  ok: Bool,
  vault: Nat,
  ws: List<&2, WalletEntry>,
  es: List<&2, FusionEntry>,
  id: Nat,
  owner: Nat,
  +amt: Nat
) -> FuseRes:
  match ok:
    case False{}:
      FRes{False{}, FState{vault, ws, es}}
    case True{}:
      FRes{True{}, FState{Nat.sub(vault, amt), wallet_add(ws, owner, amt), entries_remove(es, id)}}

def cancel_dispatch(
  me: Maybe<&2, FusionEntry>,
  cur_h: Nat,
  +vault: Nat,
  ws: List<&2, WalletEntry>,
  es: List<&2, FusionEntry>,
  caller: Nat,
  id: Nat
) -> FuseRes:
  match me:
    case None{}:
      FRes{False{}, FState{vault, ws, es}}
    case Some{FE{_, +ow, _, +am, ex}}:
      ok = Bool.and(
             cancel_owner_check(caller, ow),
             Bool.and(cancel_exp_check(cur_h, ex), Nat.is_le(am, vault)))
      cancel_apply_step(ok, vault, ws, es, id, ow, am)

def cancel_fuse(cur_h: Nat, st: FuseState, caller: Nat, +id: Nat) -> FuseRes:
  match st:
    case FState{vault, ws, +es}:
      cancel_dispatch(entries_get(es, id), cur_h, vault, ws, es, caller, id)

def fuse_cap_units(raw_units: Nat, max_units: Nat) -> Nat:
  nat_min(raw_units, max_units)

def fused_plasma_for(cfg: FuseCfg, fused_qsr: Nat) -> Nat:
  match cfg:
    case FCfg{uc, _, ppu, max_u, _}:
      units = fuse_cap_units(Nat.div(fused_qsr, uc), max_u)
      Nat.mul(units, ppu)

# =============================================================================
# 2. Submit -> Pending -> Tick vs Stateless Confirm & ContentSelector (Laws 11-18)
# =============================================================================

type AcctPlasma is Data:
  AP{cap: Nat, used: Nat, pending: Nat}

type SubmitRes is Data:
  SRes{ok: Bool, acct: AcctPlasma}

def sres_ok(r: SubmitRes) -> Bool:
  match r:
    case SRes{ok, _}:
      ok

def sres_acct(r: SubmitRes) -> AcctPlasma:
  match r:
    case SRes{_, a}:
      a

def ap_cap(a: AcctPlasma) -> Nat:
  match a:
    case AP{c, _, _}:
      c

def ap_used(a: AcctPlasma) -> Nat:
  match a:
    case AP{_, u, _}:
      u

def ap_pending(a: AcctPlasma) -> Nat:
  match a:
    case AP{_, _, p}:
      p

def submit_check(cap: Nat, used: Nat, pending: Nat, fused: Nat) -> Bool:
  Nat.is_le(Nat.add(used, Nat.add(pending, fused)), cap)

def submit_step(ok: Bool, cap: Nat, used: Nat, pending: Nat, fused: Nat) -> SubmitRes:
  match ok:
    case False{}:
      SRes{False{}, AP{cap, used, pending}}
    case True{}:
      SRes{True{}, AP{cap, used, Nat.add(pending, fused)}}

def submit_plasma(a: AcctPlasma, +fused: Nat) -> SubmitRes:
  match a:
    case AP{+c, +u, +p}:
      submit_step(submit_check(c, u, p, fused), c, u, p, fused)

def confirm_check(cap: Nat, used: Nat, pending: Nat, fused: Nat) -> Bool:
  Nat.is_le(Nat.add(used, fused), cap)

def confirm_step(ok: Bool, cap: Nat, used: Nat, pending: Nat, fused: Nat) -> SubmitRes:
  match ok:
    case False{}:
      SRes{False{}, AP{cap, used, pending}}
    case True{}:
      SRes{True{}, AP{cap, Nat.add(used, fused), pending}}

def confirm_stateless(a: AcctPlasma, +fused: Nat) -> SubmitRes:
  match a:
    case AP{+c, +u, +p}:
      confirm_step(confirm_check(c, u, p, fused), c, u, p, fused)

def tick_promote_used(used: Nat, conf: Nat) -> Nat:
  Nat.add(used, conf)

def tick_promote(a: AcctPlasma, +confirmed: Nat) -> AcctPlasma:
  match a:
    case AP{c, u, +p}:
      +take = nat_min(confirmed, p)
      AP{c, tick_promote_used(u, take), Nat.sub(p, take)}

# ContentSelector per-address skip rule & release-used-only-for-confirmed
type SelCand is Data:
  SC{addr: Nat, height: Nat, fused: Nat, valid: Bool}

type SelOut is Data:
  SOut{
    selected: List<&2, SelCand>,
    skipped: List<&2, Nat>,
    released_used: Nat,
    rem_budget: Nat
  }

def sout_selected(o: SelOut) -> List<&2, SelCand>:
  match o:
    case SOut{s, _, _, _}:
      s

def sout_skipped(o: SelOut) -> List<&2, Nat>:
  match o:
    case SOut{_, sk, _, _}:
      sk

def sout_released(o: SelOut) -> Nat:
  match o:
    case SOut{_, _, r, _}:
      r

def sout_rem(o: SelOut) -> Nat:
  match o:
    case SOut{_, _, _, b}:
      b

def sum_cand_fused(cs: List<&2, SelCand>) -> Nat:
  match cs:
    case Nil{}:
      0n
    case SC{_, _, f, _} <> rest:
      Nat.add(f, sum_cand_fused(rest))

def cands_has_addr(cs: List<&2, SelCand>, +a: Nat) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case SC{ca, _, _, _} <> rest:
      Bool.or(Nat.is_eq(ca, a), cands_has_addr(rest, a))

def release_on_skip(f: Nat) -> Nat:
  0n

def record_skip(a: Nat, skipped: List<&2, Nat>) -> List<&2, Nat>:
  a <> skipped

def continue_after_skip() -> Bool:
  True{}

def select_finish_on_skip(
  cont_flag: Bool,
  rest_out: SelOut,
  skipped_next: List<&2, Nat>,
  rel_skip: Nat,
  budget: Nat
) -> SelOut:
  match cont_flag:
    case True{}:
      match rest_out:
        case SOut{sel, sk, rel, rem}:
          SOut{sel, sk, Nat.add(rel_skip, rel), rem}
    case False{}:
      SOut{Nil{}, skipped_next, rel_skip, budget}

def select_take_cons(c: SelCand, f: Nat, rest_out: SelOut) -> SelOut:
  match rest_out:
    case SOut{sel, sk, rel, rem}:
      SOut{c <> sel, sk, Nat.add(f, rel), rem}

def select_step(
  already_skipped: Bool,
  can_take: Bool,
  c: SelCand,
  +a: Nat,
  +f: Nat,
  +skipped: List<&2, Nat>,
  +budget: Nat,
  cont_same: List<&2, Nat> -> Nat -> SelOut,
  cont_take: List<&2, Nat> -> Nat -> SelOut
) -> SelOut:
  match already_skipped can_take:
    case True{} _:
      select_finish_on_skip(continue_after_skip(), cont_same(skipped, budget), skipped, release_on_skip(f), budget)
    case False{} False{}:
      +sk1 = record_skip(a, skipped)
      select_finish_on_skip(continue_after_skip(), cont_same(sk1, budget), sk1, release_on_skip(f), budget)
    case False{} True{}:
      select_take_cons(c, f, cont_take(skipped, Nat.sub(budget, f)))

def select_blocks(cs: List<&2, SelCand>, +skipped: List<&2, Nat>, +budget: Nat) -> SelOut:
  match cs:
    case Nil{}:
      SOut{Nil{}, skipped, 0n, budget}
    case SC{+a, h, +f, +v} <> +rest:
      already = nat_mem(skipped, a)
      can_take = Bool.and(v, Nat.is_le(f, budget))
      select_step(
        already,
        can_take,
        SC{a, h, f, v},
        a,
        f,
        skipped,
        budget,
        sk => bg => select_blocks(rest, sk, bg),
        sk => bg => select_blocks(rest, sk, bg))

def release_used(used: Nat, sel_out: SelOut) -> Nat:
  Nat.sub(used, sout_released(sel_out))

# =============================================================================
# 3. PR #346 Unsigned PoW Target, Legacy Signed Target & PoWPlasma Cap (Laws 19-27)
# =============================================================================

def pow_unsigned_gt1(+mod_w: Nat, d: Nat) -> Nat:
  Nat.sub(mod_w, Nat.div(mod_w, d))

def pow_unsigned_one() -> Nat:
  0n

def pow_target_unsigned(mod_w: Nat, d: Nat) -> Nat:
  match d:
    case 0n:
      0n
    case 1n+0n:
      pow_unsigned_one()
    case 1n+1n+dp:
      pow_unsigned_gt1(mod_w, 2n+dp)

def pow_legacy_m1(mod_w: Nat) -> Nat:
  0n

def pow_legacy_neg_m(mod_w: Nat, m: Nat) -> Nat:
  match m:
    case 0n:
      0n
    case 1n+0n:
      pow_legacy_m1(mod_w)
    case 1n+1n+mp:
      Nat.div(mod_w, 2n+mp)

def pow_legacy_wrap_enabled() -> Bool:
  True{}

def pow_legacy_high_step(wrap: Bool, +mod_w: Nat, d: Nat) -> Nat:
  match wrap:
    case True{}:
      pow_legacy_neg_m(mod_w, Nat.sub(mod_w, d))
    case False{}:
      pow_target_unsigned(mod_w, d)

def pow_legacy_dispatch(is_low: Bool, +mod_w: Nat, +d: Nat) -> Nat:
  match is_low:
    case True{}:
      pow_target_unsigned(mod_w, d)
    case False{}:
      pow_legacy_high_step(pow_legacy_wrap_enabled(), mod_w, d)

def pow_target_legacy(+half_w: Nat, +d: Nat) -> Nat:
  mod_w = Nat.add(half_w, half_w)
  pow_legacy_dispatch(Nat.is_lt(d, half_w), mod_w, d)

def pow_use_legacy(strict_pow: Bool, is_dp: Bool) -> Bool:
  Bool.and(Bool.not(strict_pow), Bool.not(is_dp))

def pow_target_select(use_leg: Bool, +half_w: Nat, d: Nat) -> Nat:
  match use_leg:
    case True{}:
      pow_target_legacy(half_w, d)
    case False{}:
      pow_target_unsigned(Nat.add(half_w, half_w), d)

def pow_check(strict_pow: Bool, is_dp: Bool, half_w: Nat, +d: Nat, v: Nat) -> Bool:
  match d:
    case 0n:
      True{}
    case 1n+dp:
      t = pow_target_select(pow_use_legacy(strict_pow, is_dp), half_w, 1n+dp)
      Nat.is_le(t, v)

def pow_plasma_cap_apply(raw: Nat, max_pow: Nat) -> Nat:
  nat_min(max_pow, raw)

def pow_plasma(d: Nat, diff_per_plasma: Nat, max_pow: Nat) -> Nat:
  pow_plasma_cap_apply(Nat.div(d, diff_per_plasma), max_pow)

# =============================================================================
# 4. ComputeBasePlasma, ValidPrice & HigherPrice (Laws 28-38)
# =============================================================================

type BaseSplit is Data:
  BS{bf: Nat, bw: Nat}

def bs_bf(s: BaseSplit) -> Nat:
  match s:
    case BS{bf, _}:
      bf

def bs_bw(s: BaseSplit) -> Nat:
  match s:
    case BS{_, bw}:
      bw

def bs_eq(a: BaseSplit, b: BaseSplit) -> Bool:
  match a b:
    case BS{af, aw} BS{bf, bw}:
      Bool.and(Nat.is_eq(af, bf), Nat.is_eq(aw, bw))

def base_plasma_embedded(base: Nat) -> BaseSplit:
  BS{0n, 0n}

def base_plasma_pure_fused(base: Nat) -> BaseSplit:
  BS{base, 0n}

def base_plasma_mixed_weights(fused: Nat, pow_p: Nat, pf: Nat, pw: Nat) -> Nat & Nat:
  (Nat.mul(fused, pw), Nat.mul(pow_p, pf))

def base_plasma_mixed_bw(base: Nat, bf: Nat, p: Nat, denom: Nat) -> Nat:
  Nat.sub(base, bf)

def base_plasma_mixed_div(denom: Nat, f: Nat, p: Nat, +base: Nat) -> BaseSplit:
  match denom:
    case 0n:
      BS{0n, base}
    case 1n+dp:
      +d = {1n+dp : Nat}
      +bf = Nat.div(Nat.mul(f, base), d)
      bw = base_plasma_mixed_bw(base, bf, p, d)
      BS{bf, bw}

def base_plasma_mixed_pair(fp: Nat & Nat, base: Nat) -> BaseSplit:
  (+f, +p) = fp
  base_plasma_mixed_div(Nat.add(f, p), f, p, base)

def compute_base_plasma_user(
  +base: Nat,
  +fused: Nat,
  diff: Nat,
  pow_p: Nat,
  pf: Nat,
  pw: Nat
) -> BaseSplit:
  match fused diff:
    case _ 0n:
      base_plasma_pure_fused(base)
    case 0n 1n+_:
      BS{0n, base}
    case 1n+fp 1n+_:
      base_plasma_mixed_pair(base_plasma_mixed_weights(1n+fp, pow_p, pf, pw), base)

def compute_base_plasma(
  is_embedded: Bool,
  base: Nat,
  fused: Nat,
  diff: Nat,
  pow_p: Nat,
  pf: Nat,
  pw: Nat
) -> BaseSplit:
  match is_embedded:
    case True{}:
      base_plasma_embedded(base)
    case False{}:
      compute_base_plasma_user(base, fused, diff, pow_p, pf, pw)

def price_value(fused: Nat, pow_p: Nat, pf: Nat, pw: Nat) -> Nat:
  Nat.add(Nat.mul(fused, pw), Nat.mul(pow_p, pf))

def valid_price_rhs(base: Nat, pf: Nat, pw: Nat, scale_b: Nat, scale_p: Nat) -> Nat:
  Nat.mul(Nat.div(Nat.mul(scale_b, pf), scale_p), Nat.mul(pw, base))

def valid_price_cmp(rhs: Nat, lhs: Nat) -> Bool:
  Nat.is_le(rhs, lhs)

def valid_price(
  base: Nat,
  fused: Nat,
  pow_p: Nat,
  +pf: Nat,
  +pw: Nat,
  +scale_b: Nat,
  scale_p: Nat
) -> Bool:
  lhs = Nat.mul(price_value(fused, pow_p, pf, pw), scale_b)
  rhs = valid_price_rhs(base, pf, pw, scale_b, scale_p)
  valid_price_cmp(rhs, lhs)

type PriceCmp is Data:
  PriceHigher{}
  PriceSame{}
  PriceWorse{}

def price_cmp_eq(a: PriceCmp, b: PriceCmp) -> Bool:
  match a b:
    case PriceHigher{} PriceHigher{}:
      True{}
    case PriceSame{} PriceSame{}:
      True{}
    case PriceWorse{} PriceWorse{}:
      True{}
    case _ _:
      False{}

def cmp_to_price_cmp(c: Cmp) -> PriceCmp:
  match c:
    case GT{}:
      PriceHigher{}
    case EQ{}:
      PriceSame{}
    case LT{}:
      PriceWorse{}

def higher_price_cmp(pv_a: Nat, base_a: Nat, pv_b: Nat, base_b: Nat) -> Cmp:
  Nat.cmp(Nat.mul(pv_a, base_b), Nat.mul(pv_b, base_a))

def higher_price(pv_a: Nat, base_a: Nat, pv_b: Nat, base_b: Nat) -> PriceCmp:
  cmp_to_price_cmp(higher_price_cmp(pv_a, base_a, pv_b, base_b))

# =============================================================================
# 5. Euclidean NextResourcePrice Control Law (Laws 39-47)
# =============================================================================

def next_price_neg_div(x: Arith.Int, b: Nat) -> Arith.Int:
  Arith.Int.floor_div(x, b)

def next_price_step_up_apply(p: Nat, delta: Nat) -> Nat:
  Nat.add(p, delta)

def next_price_pmin(+p: Nat, max_pct: Nat) -> Nat:
  Nat.div(Nat.mul(p, Nat.sub(100n, max_pct)), 100n)

def next_price_pmax(+p: Nat, max_pct: Nat) -> Nat:
  Nat.div(Nat.mul(p, Nat.add(100n, max_pct)), 100n)

def next_price_clamp_min(p1: Nat, p_min: Nat) -> Nat:
  nat_max(p1, p_min)

def next_price_clamp_max(x: Nat, p_max: Nat) -> Nat:
  nat_min(x, p_max)

def next_price_apply_floor(min_price: Nat, x: Nat) -> Nat:
  nat_max(min_price, x)

def next_price_exact_eq(p: Nat) -> Nat:
  p

def next_price_compute_p1(is_up: Bool, +p: Nat, +u: Nat, +t: Nat, denom: Nat) -> Nat:
  match is_up:
    case True{}:
      du = Nat.sub(u, t)
      n1 = Nat.div(Nat.mul(du, p), t)
      delta = Nat.div(n1, denom)
      next_price_step_up_apply(p, delta)
    case False{}:
      dt = Nat.sub(t, u)
      neg_num = Arith.Int.neg_of_nat(Nat.mul(dt, p))
      n1_i = next_price_neg_div(neg_num, t)
      delta_i = next_price_neg_div(n1_i, denom)
      int_add_nat_clamp0(p, delta_i)

def next_price_dispatch(
  is_eq: Bool,
  +p: Nat,
  +u: Nat,
  +t: Nat,
  +max_pct: Nat,
  denom: Nat,
  min_price: Nat
) -> Nat:
  match is_eq:
    case True{}:
      next_price_exact_eq(p)
    case False{}:
      p1 = next_price_compute_p1(Nat.is_lt(t, u), p, u, t, denom)
      p_min = next_price_pmin(p, max_pct)
      p_max = next_price_pmax(p, max_pct)
      clamped = next_price_clamp_max(next_price_clamp_min(p1, p_min), p_max)
      next_price_apply_floor(min_price, clamped)

def next_resource_price(
  +p: Nat,
  +u: Nat,
  +t: Nat,
  max_pct: Nat,
  denom: Nat,
  min_price: Nat
) -> Nat:
  next_price_dispatch(Nat.is_eq(u, t), p, u, t, max_pct, denom, min_price)

# =============================================================================
# 6. DynamicPlasmaSpork Gates & PlasmaVariables (Laws 48-54)
# =============================================================================

type SporkRecord is Data:
  Spork{activated: Bool, enforcement_h: Nat}

type ActivateRes is Data:
  ARes{ok: Bool, rec: SporkRecord}

def ares_ok(r: ActivateRes) -> Bool:
  match r:
    case ARes{ok, _}:
      ok

def ares_rec(r: ActivateRes) -> SporkRecord:
  match r:
    case ARes{_, rec}:
      rec

def spork_activation_delay() -> Nat:
  6n

def spork_allow_reactivate() -> Bool:
  False{}

def activate_spork_already(allow: Bool, cur_h: Nat, eh: Nat) -> ActivateRes:
  match allow:
    case False{}:
      ARes{False{}, Spork{True{}, eh}}
    case True{}:
      ARes{True{}, Spork{True{}, Nat.add(cur_h, spork_activation_delay())}}

def activate_spork(cur_h: Nat, rec: SporkRecord) -> ActivateRes:
  match rec:
    case Spork{False{}, _}:
      ARes{True{}, Spork{True{}, Nat.add(cur_h, spork_activation_delay())}}
    case Spork{True{}, eh}:
      activate_spork_already(spork_allow_reactivate(), cur_h, eh)

def spork_height_le_check(eh: Nat, q: Nat) -> Bool:
  Nat.is_le(eh, q)

def spork_height_one_blocked() -> Bool:
  True{}

def spork_active_h1(blocked: Bool, rec: SporkRecord) -> Bool:
  match blocked:
    case True{}:
      False{}
    case False{}:
      match rec:
        case Spork{act, eh}:
          Bool.and(act, spork_height_le_check(eh, 1n))

def is_spork_active(query_h: Nat, rec: SporkRecord) -> Bool:
  match query_h:
    case 0n:
      False{}
    case 1n+0n:
      spork_active_h1(spork_height_one_blocked(), rec)
    case 1n+1n+qp:
      match rec:
        case Spork{act, eh}:
          Bool.and(act, spork_height_le_check(eh, 2n+qp))

def momentum_version_for_dp(is_dp: Bool) -> Nat:
  match is_dp:
    case True{}:
      2n
    case False{}:
      1n

def plasma_vars_pow_bound(max_base: Nat, fused_t: Nat, pow_t: Nat) -> Bool:
  Nat.is_le(pow_t, Nat.sub(max_base, fused_t))

def plasma_vars_valid(
  min_mb: Nat,
  max_mb: Nat,
  +max_base: Nat,
  +fused_t: Nat,
  +pow_t: Nat,
  +max_pct: Nat,
  +denom: Nat
) -> Bool:
  c_mb = Bool.and(Nat.is_le(min_mb, max_base), Nat.is_le(max_base, max_mb))
  c_ft = Bool.and(Nat.is_le(1n, fused_t), Nat.is_le(fused_t, max_base))
  c_pt = Bool.and(Nat.is_le(1n, pow_t), plasma_vars_pow_bound(max_base, fused_t, pow_t))
  c_mp = Bool.and(Nat.is_le(1n, max_pct), Nat.is_le(max_pct, 100n))
  c_dn = Bool.and(Nat.is_le(1n, denom), Nat.is_le(denom, 100n))
  Bool.and(c_mb, Bool.and(c_ft, Bool.and(c_pt, Bool.and(c_mp, c_dn))))

# =============================================================================
# 7. Concrete End-to-End Phase 2 Plasma Verification Story
# =============================================================================

def story_plasma_end_to_end() -> Bool:
  # 1. Fusion: fuse 20 units, reject early cancel, succeed at h + exp, conserve QSR
  +cfg = {FCfg{10n, 100n, 21n, 50n, 36n} : FuseCfg}
  +st0 = {FState{0n, [WE{1n, 500n}], Nil{}} : FuseState}
  +r1 = fuse(cfg, 10n, st0, 1n, 1n, 2n, 200n)
  +st1 = fres_state(r1)
  +r_early = cancel_fuse(45n, st1, 1n, 1n)
  +r_ok = cancel_fuse(46n, st1, 1n, 1n)
  fuse_ok = Bool.and(
    fres_ok(r1),
    Bool.and(
      Nat.is_eq(total_qsr(st1), 500n),
      Bool.and(
        Bool.not(fres_ok(r_early)),
        Bool.and(fres_ok(r_ok), Nat.is_eq(total_qsr(fres_state(r_ok)), 500n)))))
  # 2. Submit/Confirm/Selector skip
  +ap0 = {AP{100n, 20n, 30n} : AcctPlasma}
  sub_ok = Bool.and(sres_ok(submit_plasma(ap0, 50n)), Bool.not(sres_ok(submit_plasma(ap0, 51n))))
  conf_ok = sres_ok(confirm_stateless(ap0, 80n))
  +so = select_blocks([SC{1n, 1n, 30n, False{}}, SC{1n, 2n, 10n, True{}}, SC{2n, 1n, 25n, True{}}], Nil{}, 50n)
  sel_ok = Bool.and(
    Bool.not(cands_has_addr(sout_selected(so), 1n)),
    Bool.and(cands_has_addr(sout_selected(so), 2n), Nat.is_eq(sout_released(so), 25n)))
  # 3. PR #346 PoW unsigned + legacy signed wrap (half_w = 16 -> mod_w = 32)
  pow_ok = Bool.and(
    Nat.is_eq(pow_target_legacy(16n, 16n), 2n),
    Bool.and(
      Nat.is_eq(pow_target_legacy(16n, 30n), 16n),
      Bool.and(
        Nat.is_eq(pow_target_legacy(16n, 31n), 0n),
        Nat.is_le(pow_target_unsigned(32n, 4n), pow_target_unsigned(32n, 8n)))))
  # 4. BasePlasma conservation + ValidPrice + HigherPrice
  +bs = compute_base_plasma(False{}, 21n, 10n, 5n, 7n, 12n, 15n)
  bp_ok = Bool.and(
    Nat.is_eq(Nat.add(bs_bf(bs), bs_bw(bs)), 21n),
    Bool.and(
      valid_price(2n, 3n, 0n, 15n, 10n, 21n, 10n),
      price_cmp_eq(higher_price(30n, 2n, 20n, 2n), PriceHigher{})))
  # 5. Euclidean NextResourcePrice step-down (must strictly drop from 25 -> 24 on u=9, t=10)
  nrp_ok = Bool.and(
    Nat.is_eq(next_resource_price(25n, 10n, 10n, 20n, 5n, 10n), 25n),
    Nat.is_eq(next_resource_price(25n, 9n, 10n, 20n, 5n, 10n), 24n))
  # 6. DynamicPlasmaSpork (+6 delay, height-1 false, irreversible)
  +ar = activate_spork(10n, Spork{False{}, 0n})
  +sp = ares_rec(ar)
  sp_ok = Bool.and(
    Bool.not(is_spork_active(1n, Spork{True{}, 0n})),
    Bool.and(
      Bool.not(is_spork_active(15n, sp)),
      Bool.and(is_spork_active(16n, sp), Bool.not(ares_ok(activate_spork(20n, sp))))))
  Bool.and(fuse_ok, Bool.and(sub_ok, Bool.and(conf_ok, Bool.and(sel_ok, Bool.and(pow_ok, Bool.and(bp_ok, Bool.and(nrp_ok, sp_ok)))))))
