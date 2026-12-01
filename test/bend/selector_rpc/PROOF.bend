import Base
import ../common/arith.bend as Arith
import ./model.bend as M
import ./LAWS.bend as Laws

# Constructive proofs for all 16 Phase 7 laws in test/bend/selector_rpc/LAWS.bend.
# Zero @unsafe, zero ?TODO, zero mutual recursion, strict left-to-right structural termination.

# =============================================================================
# Section 0: Shared Proof Combinators & Nat/Bool/List Lemmas
# =============================================================================

law dup_k:
  for -A: Type
  for -a: A
  for -b: A
  for -R: Type
  for e: {a == b : A}
  ({a == b : A} -> {a == b : A} -> R) -> R

def dup_k(A, a, b, R, e):
  %e : ({a == _ : A} -> {a == _ : A} -> R) -> R
  k => k({==}, {==})

law and_k:
  for a: Bool
  for b: Bool
  for -R: Type
  for h: {Bool.and(a, b) == True{} : Bool}
  ({a == True{} : Bool} -> {b == True{} : Bool} -> R) -> R

def and_k(a, b, R, h):
  match a:
    case True{}:
      k => k({==}, h)
    case False{}:
      Arith.absurd(({False{} == True{} : Bool} -> {b == True{} : Bool} -> R) -> R, Arith.bool_false_ne_true(h))

def pair_elim(-A: Type, -B: Type, -R: Type, p: A & B, k: A -> B -> R) -> R:
  match p:
    case (a, b):
      k(a, b)

def cong(-A: Type, -B: Type, -a: A, -b: A, -f: A -> B, e: {a == b : A}) -> {f(a) == f(b) : B}:
  %e : {f(a) == f(_) : B}
  {==}

law bool_and_false_r:
  for a: Bool
  for b: Bool
  for hb: {b == False{} : Bool}
  {Bool.and(a, b) == False{} : Bool}

def bool_and_false_r(a, b, hb):
  match a:
    case True{}:
      hb
    case False{}:
      {==}

law bool_or_true_r:
  for a: Bool
  for b: Bool
  for hb: {b == True{} : Bool}
  {Bool.or(a, b) == True{} : Bool}

def bool_or_true_r(a, b, hb):
  match a:
    case True{}:
      {==}
    case False{}:
      hb

law bool_or_false_l:
  for a: Bool
  for b: Bool
  for ha: {a == False{} : Bool}
  {Bool.or(a, b) == b : Bool}

def bool_or_false_l(a, b, ha):
  %Equal.sym(Bool, a, False{}, ha) : {Bool.or(_, b) == b : Bool}
  {==}

law nat_eq_sym:
  for a: Nat
  for b: Nat
  {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}

def nat_eq_sym(a, b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+ap 1n+bp:
      nat_eq_sym(ap, bp)

law nat_lt_not_le_bool:
  for a: Nat
  for b: Nat
  for h: {Nat.is_lt(a, b) == True{} : Bool}
  {Nat.is_le(b, a) == False{} : Bool}

def nat_lt_not_le_bool(a, b, h):
  match a b:
    case 0n 0n:
      Arith.absurd({Nat.is_le(0n, 0n) == False{} : Bool}, Arith.bool_false_ne_true(h))
    case 0n 1n+_:
      {==}
    case 1n+ap 0n:
      Arith.absurd({Nat.is_le(0n, 1n+ap) == False{} : Bool}, Arith.bool_false_ne_true(h))
    case 1n+ap 1n+bp:
      nat_lt_not_le_bool(ap, bp, h)

law nat_le_not_lt_bool:
  for a: Nat
  for b: Nat
  for h: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_lt(b, a) == False{} : Bool}

def nat_le_not_lt_bool(a, b, h):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+ap 0n:
      Arith.absurd({Nat.is_lt(0n, 1n+ap) == False{} : Bool}, Arith.bool_false_ne_true(h))
    case 1n+ap 1n+bp:
      nat_le_not_lt_bool(ap, bp, h)

law nat_lt_asym:
  for a: Nat
  for b: Nat
  for h: {Nat.is_lt(a, b) == True{} : Bool}
  {Nat.is_lt(b, a) == False{} : Bool}

def nat_lt_asym(a, b, h):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+ap 0n:
      Arith.absurd({Nat.is_lt(0n, 1n+ap) == False{} : Bool}, Arith.bool_false_ne_true(h))
    case 1n+ap 1n+bp:
      nat_lt_asym(ap, bp, h)

law nat_lt_trans:
  for a: Nat
  for b: Nat
  for c: Nat
  for hab: {Nat.is_lt(a, b) == True{} : Bool}
  for hbc: {Nat.is_lt(b, c) == True{} : Bool}
  {Nat.is_lt(a, c) == True{} : Bool}

def nat_lt_trans(a, b, c, hab, hbc):
  match a b c:
    case 0n 0n _:
      Arith.absurd({Nat.is_lt(0n, c) == True{} : Bool}, Arith.bool_false_ne_true(hab))
    case 0n 1n+_ 0n:
      hbc
    case 0n 1n+_ 1n+_:
      {==}
    case 1n+ap 0n _:
      Arith.absurd({Nat.is_lt(1n+ap, c) == True{} : Bool}, Arith.bool_false_ne_true(hab))
    case 1n+ap 1n+bp 0n:
      Arith.absurd({Nat.is_lt(1n+ap, 0n) == True{} : Bool}, Arith.bool_false_ne_true(hbc))
    case 1n+ap 1n+bp 1n+cp:
      nat_lt_trans(ap, bp, cp, hab, hbc)

law nat_lt_implies_succ_le:
  for a: Nat
  for b: Nat
  for h: {Nat.is_lt(a, b) == True{} : Bool}
  {Nat.is_le(1n+a, b) == True{} : Bool}

def nat_lt_implies_succ_le(a, b, h):
  match a b:
    case 0n 0n:
      Arith.absurd({Nat.is_le(1n, 0n) == True{} : Bool}, Arith.bool_false_ne_true(h))
    case 0n 1n+bp:
      Arith.nat_le_zero(bp)
    case 1n+ap 0n:
      Arith.absurd({Nat.is_le(2n+ap, 0n) == True{} : Bool}, Arith.bool_false_ne_true(h))
    case 1n+ap 1n+bp:
      nat_lt_implies_succ_le(ap, bp, h)

law cmp_gt_to_lt_rev:
  for a: Nat
  for b: Nat
  for h: {Nat.cmp(a, b) == GT{} : Cmp}
  {Nat.cmp(b, a) == LT{} : Cmp}

def cmp_gt_to_lt_rev(a, b, h):
  match a b:
    case 0n 0n:
      Arith.absurd({EQ{} == LT{} : Cmp}, Arith.bool_false_ne_true(cong(Cmp, Bool, EQ{}, GT{}, Cmp.is_gt, h)))
    case 0n 1n+bp:
      Arith.absurd({GT{} == LT{} : Cmp}, Arith.bool_false_ne_true(cong(Cmp, Bool, LT{}, GT{}, Cmp.is_gt, h)))
    case 1n+_ 0n:
      {==}
    case 1n+ap 1n+bp:
      cmp_gt_to_lt_rev(ap, bp, h)

law cmp_gt_trans:
  for a: Nat
  for b: Nat
  for c: Nat
  for hab: {Nat.cmp(a, b) == GT{} : Cmp}
  for hbc: {Nat.cmp(b, c) == GT{} : Cmp}
  {Nat.cmp(a, c) == GT{} : Cmp}

def cmp_gt_trans(a, b, c, hab, hbc):
  match a b c:
    case 0n 0n _:
      Arith.absurd({Nat.cmp(0n, c) == GT{} : Cmp}, Arith.bool_false_ne_true(cong(Cmp, Bool, EQ{}, GT{}, Cmp.is_gt, hab)))
    case 0n 1n+_ _:
      Arith.absurd({Nat.cmp(0n, c) == GT{} : Cmp}, Arith.bool_false_ne_true(cong(Cmp, Bool, LT{}, GT{}, Cmp.is_gt, hab)))
    case 1n+_ 0n 0n:
      Arith.absurd({GT{} == GT{} : Cmp}, Arith.bool_false_ne_true(cong(Cmp, Bool, EQ{}, GT{}, Cmp.is_gt, hbc)))
    case 1n+ap 0n 1n+cp:
      Arith.absurd({Nat.cmp(ap, cp) == GT{} : Cmp}, Arith.bool_false_ne_true(cong(Cmp, Bool, LT{}, GT{}, Cmp.is_gt, hbc)))
    case 1n+_ 1n+_ 0n:
      {==}
    case 1n+ap 1n+bp 1n+cp:
      cmp_gt_trans(ap, bp, cp, hab, hbc)

def entry_list_disc(xs: List<&2, M.SelectedEntry>) -> Type:
  match xs:
    case Nil{}:
      Empty
    case _ <> _:
      Unit

law entry_cons_ne_nil:
  for -x: M.SelectedEntry
  for -xs: List<&2, M.SelectedEntry>
  for e: {x <> xs == Nil{} : List<&2, M.SelectedEntry>}
  Empty

def entry_cons_ne_nil(x, xs, e):
  %e : entry_list_disc(_)
  Unit{}

# =============================================================================
# Section 1: Laws 1-9 (ContentSelector)
# =============================================================================

# --- Law 1 Helpers: Phase Ordering ---

law all_contracts_append:
  for xs: List<&2, M.SelectedEntry>
  for ys: List<&2, M.SelectedEntry>
  for hx: {M.all_contracts(xs) == True{} : Bool}
  for hy: {M.all_contracts(ys) == True{} : Bool}
  {M.all_contracts(M.entry_append(xs, ys)) == True{} : Bool}

def all_contracts_append(xs, ys, hx, hy):
  match xs:
    case Nil{}:
      hy
    case M.SEntry{k, _, _, _, _, _, _} <> rest:
      match k:
        case M.KindContract{}:
          all_contracts_append(rest, ys, hx, hy)
        case M.KindUser{}:
          Arith.absurd({False{} == True{} : Bool}, Arith.bool_false_ne_true(hx))

law all_users_append:
  for xs: List<&2, M.SelectedEntry>
  for ys: List<&2, M.SelectedEntry>
  for hx: {M.all_users(xs) == True{} : Bool}
  for hy: {M.all_users(ys) == True{} : Bool}
  {M.all_users(M.entry_append(xs, ys)) == True{} : Bool}

def all_users_append(xs, ys, hx, hy):
  match xs:
    case Nil{}:
      hy
    case M.SEntry{k, _, _, _, _, _, _} <> rest:
      match k:
        case M.KindUser{}:
          all_users_append(rest, ys, hx, hy)
        case M.KindContract{}:
          Arith.absurd({False{} == True{} : Bool}, Arith.bool_false_ne_true(hx))

law contracts_then_users_ok:
  for xs: List<&2, M.SelectedEntry>
  for ys: List<&2, M.SelectedEntry>
  for hx: {M.all_contracts(xs) == True{} : Bool}
  for hy: {M.all_users(ys) == True{} : Bool}
  {M.contracts_precede_users(M.entry_append(xs, ys)) == True{} : Bool}

def contracts_then_users_ok(xs, ys, hx, hy):
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case M.SEntry{k, _, _, _, _, _, _} <> yrest:
          match k:
            case M.KindUser{}:
              hy
            case M.KindContract{}:
              Arith.absurd({M.contracts_precede_users(yrest) == True{} : Bool}, Arith.bool_false_ne_true(hy))
    case M.SEntry{k, _, _, _, _, _, _} <> rest:
      match k:
        case M.KindContract{}:
          contracts_then_users_ok(rest, ys, hx, hy)
        case M.KindUser{}:
          Arith.absurd({M.all_users(M.entry_append(rest, ys)) == True{} : Bool}, Arith.bool_false_ne_true(hx))

law descs_to_entries_all_contracts:
  for ds: List<&2, M.DescSpec>
  for +bid: Nat
  {M.all_contracts(M.descs_to_entries(ds, bid)) == True{} : Bool}

def descs_to_entries_all_contracts(ds, bid):
  match ds:
    case Nil{}:
      {==}
    case M.DSpec{_, _, _, _} <> rest:
      descs_to_entries_all_contracts(rest, bid)

law batch_to_entries_all_contracts:
  for +cb: M.ContractBatch
  {M.all_contracts(M.batch_to_entries(cb)) == True{} : Bool}

def batch_to_entries_all_contracts(cb):
  match cb:
    case M.CBatch{+bid, pa, ph, pw, pp, +ds, _}:
      all_contracts_append(M.descs_to_entries(ds, bid), [M.SEntry{M.KindContract{}, pa, ph, bid, pw, pp, 0n}], descs_to_entries_all_contracts(ds, bid), {==})

law apply_one_cb_step_all_contracts:
  for already: Bool
  for fits: Bool
  for +cb: M.ContractBatch
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  {M.all_contracts(M.sel_entries(M.apply_one_contract_batch_step(already, fits, cb, u, b, sk))) == True{} : Bool}

def apply_one_cb_step_all_contracts(already, fits, cb, u, b, sk):
  match already fits:
    case True{} _:
      {==}
    case False{} True{}:
      batch_to_entries_all_contracts(cb)
    case False{} False{}:
      match cb:
        case M.CBatch{_, _, _, _, _, _, _}:
          {==}

law apply_one_cb_all_contracts:
  for +cb: M.ContractBatch
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  {M.all_contracts(M.sel_entries(M.apply_one_contract_batch(cb, u, b, sk))) == True{} : Bool}

def apply_one_cb_all_contracts(cb, u, b, sk):
  match cb:
    case M.CBatch{bid, +pa, ph, pw, pp, ds, valid}:
      +cb_val = {M.CBatch{bid, pa, ph, pw, pp, ds, valid} : M.ContractBatch}
      apply_one_cb_step_all_contracts(M.check_skipped_addr(sk, pa), Bool.and(valid, M.usage_fits(M.usage_add(u, M.batch_usage(cb_val)), b)), cb_val, u, b, sk)

law join_phases_entries:
  for +p1: M.SelectRes
  for +p2: M.SelectRes
  {M.sel_entries(M.join_phases(p1, p2)) == M.entry_append(M.sel_entries(p1), M.sel_entries(p2)) : List<&2, M.SelectedEntry>}

def join_phases_entries(p1, p2):
  match p1 p2:
    case M.SRes{_, _, _} M.SRes{_, _, _}:
      {==}

law join_phases_usage:
  for +p1: M.SelectRes
  for +p2: M.SelectRes
  {M.sel_usage(M.join_phases(p1, p2)) == M.sel_usage(p2) : M.Usage}

def join_phases_usage(p1, p2):
  match p1 p2:
    case M.SRes{_, _, _} M.SRes{_, _, _}:
      {==}

law select_contracts_all_contracts:
  for +cbs: List<&2, M.ContractBatch>
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  {M.all_contracts(M.sel_entries(M.select_contracts(cbs, u, b, sk))) == True{} : Bool}

def select_contracts_all_contracts(cbs, u, b, sk):
  match cbs:
    case Nil{}:
      {==}
    case +cb <> +rest:
      +step = M.apply_one_contract_batch(cb, u, b, sk)
      +tail_res = M.select_contracts(rest, M.sel_usage(step), b, M.sel_skipped(step))
      e_join = join_phases_entries(step, tail_res)
      Equal.trans(Bool,
        M.all_contracts(M.sel_entries(M.join_phases(step, tail_res))),
        M.all_contracts(M.entry_append(M.sel_entries(step), M.sel_entries(tail_res))),
        True{},
        cong(List<&2, M.SelectedEntry>, Bool, M.sel_entries(M.join_phases(step, tail_res)), M.entry_append(M.sel_entries(step), M.sel_entries(tail_res)), M.all_contracts, e_join),
        all_contracts_append(M.sel_entries(step), M.sel_entries(tail_res), apply_one_cb_all_contracts(cb, u, b, sk), select_contracts_all_contracts(rest, M.sel_usage(step), b, M.sel_skipped(step))))

law apply_one_user_step_all_users:
  for already: Bool
  for fits: Bool
  for +addr: Nat
  for height: Nat
  for +wire: Nat
  for +proto: Nat
  for +plasma: Nat
  for +u: M.Usage
  for +sk: List<&2, Nat>
  {M.all_users(M.sel_entries(M.apply_one_user_step(already, fits, addr, height, wire, proto, plasma, u, sk))) == True{} : Bool}

def apply_one_user_step_all_users(already, fits, addr, height, wire, proto, plasma, u, sk):
  match already fits:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

law apply_one_user_all_users:
  for +uc: M.UserCand
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  {M.all_users(M.sel_entries(M.apply_one_user(uc, u, b, sk))) == True{} : Bool}

def apply_one_user_all_users(uc, u, b, sk):
  match uc:
    case M.UCand{+addr, height, _, _, +wire, +proto, +plasma, valid}:
      apply_one_user_step_all_users(M.check_skipped_addr(sk, addr), Bool.and(valid, M.usage_fits(M.usage_add(u, M.Use{wire, proto, plasma, 0n, 1n}), b)), addr, height, wire, proto, plasma, u, sk)

law select_users_all_users:
  for +us: List<&2, M.UserCand>
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  {M.all_users(M.sel_entries(M.select_users(us, u, b, sk))) == True{} : Bool}

def select_users_all_users(us, u, b, sk):
  match us:
    case Nil{}:
      {==}
    case +uc <> +rest:
      +step = M.apply_one_user(uc, u, b, sk)
      +tail_res = M.select_users(rest, M.sel_usage(step), b, M.sel_skipped(step))
      e_join = join_phases_entries(step, tail_res)
      Equal.trans(Bool,
        M.all_users(M.sel_entries(M.join_phases(step, tail_res))),
        M.all_users(M.entry_append(M.sel_entries(step), M.sel_entries(tail_res))),
        True{},
        cong(List<&2, M.SelectedEntry>, Bool, M.sel_entries(M.join_phases(step, tail_res)), M.entry_append(M.sel_entries(step), M.sel_entries(tail_res)), M.all_users, e_join),
        all_users_append(M.sel_entries(step), M.sel_entries(tail_res), apply_one_user_all_users(uc, u, b, sk), select_users_all_users(rest, M.sel_usage(step), b, M.sel_skipped(step))))

# Law 1
def Laws.selector_contracts_precede_users(contracts, users, base_u, b):
  +p1 = M.select_contracts(contracts, base_u, b, Nil{})
  +p2 = M.select_users(users, M.sel_usage(p1), b, M.sel_skipped(p1))
  e_join = join_phases_entries(p1, p2)
  Equal.trans(Bool,
    M.contracts_precede_users(M.sel_entries(M.join_phases(p1, p2))),
    M.contracts_precede_users(M.entry_append(M.sel_entries(p1), M.sel_entries(p2))),
    True{},
    cong(List<&2, M.SelectedEntry>, Bool, M.sel_entries(M.join_phases(p1, p2)), M.entry_append(M.sel_entries(p1), M.sel_entries(p2)), M.contracts_precede_users, e_join),
    contracts_then_users_ok(M.sel_entries(p1), M.sel_entries(p2), select_contracts_all_contracts(contracts, base_u, b, Nil{}), select_users_all_users(users, M.sel_usage(p1), b, M.sel_skipped(p1))))

# --- Law 2 Helpers: Atomic Contract Batch ---

law len_entry_append:
  for +xs: List<&2, M.SelectedEntry>
  for +ys: List<&2, M.SelectedEntry>
  {List.length(&2, M.SelectedEntry, M.entry_append(xs, ys))
   == Nat.add(List.length(&2, M.SelectedEntry, xs), List.length(&2, M.SelectedEntry, ys)) : Nat}

def len_entry_append(xs, ys):
  match xs:
    case Nil{}:
      {==}
    case _ <> +rest:
      cong(Nat, Nat,
        List.length(&2, M.SelectedEntry, M.entry_append(rest, ys)),
        Nat.add(List.length(&2, M.SelectedEntry, rest), List.length(&2, M.SelectedEntry, ys)),
        x => 1n+x,
        len_entry_append(rest, ys))

law len_descs_to_entries:
  for +ds: List<&2, M.DescSpec>
  for +bid: Nat
  {List.length(&2, M.SelectedEntry, M.descs_to_entries(ds, bid)) == List.length(&2, M.DescSpec, ds) : Nat}

def len_descs_to_entries(ds, bid):
  match ds:
    case Nil{}:
      {==}
    case M.DSpec{_, _, _, _} <> +rest:
      cong(Nat, Nat, List.length(&2, M.SelectedEntry, M.descs_to_entries(rest, bid)), List.length(&2, M.DescSpec, rest), x => 1n+x, len_descs_to_entries(rest, bid))

law len_batch_to_entries:
  for +cb: M.ContractBatch
  {List.length(&2, M.SelectedEntry, M.batch_to_entries(cb)) == 1n+List.length(&2, M.DescSpec, M.cb_descs(cb)) : Nat}

def len_batch_to_entries(cb):
  match cb:
    case M.CBatch{+bid, pa, ph, pw, pp, +ds, _}:
      e1 = len_entry_append(M.descs_to_entries(ds, bid), [M.SEntry{M.KindContract{}, pa, ph, bid, pw, pp, 0n}])
      e2 = cong(Nat, Nat, List.length(&2, M.SelectedEntry, M.descs_to_entries(ds, bid)), List.length(&2, M.DescSpec, ds), x => Nat.add(x, 1n), len_descs_to_entries(ds, bid))
      e3 = Equal.trans(Nat, Nat.add(List.length(&2, M.DescSpec, ds), 1n), 1n+Nat.add(List.length(&2, M.DescSpec, ds), 0n), 1n+List.length(&2, M.DescSpec, ds),
        Arith.add_succ_r(List.length(&2, M.DescSpec, ds), 0n),
        cong(Nat, Nat, Nat.add(List.length(&2, M.DescSpec, ds), 0n), List.length(&2, M.DescSpec, ds), x => 1n+x, Arith.add_zero_r(List.length(&2, M.DescSpec, ds))))
      Equal.trans(Nat,
        List.length(&2, M.SelectedEntry, M.batch_to_entries(M.CBatch{bid, pa, ph, pw, pp, ds, True{}})),
        Nat.add(List.length(&2, M.DescSpec, ds), 1n),
        1n+List.length(&2, M.DescSpec, ds),
        Equal.trans(Nat,
          List.length(&2, M.SelectedEntry, M.entry_append(M.descs_to_entries(ds, bid), [M.SEntry{M.KindContract{}, pa, ph, bid, pw, pp, 0n}])),
          Nat.add(List.length(&2, M.SelectedEntry, M.descs_to_entries(ds, bid)), 1n),
          Nat.add(List.length(&2, M.DescSpec, ds), 1n),
          e1, e2),
        e3)

law entries_all_batch_id_append:
  for +xs: List<&2, M.SelectedEntry>
  for +ys: List<&2, M.SelectedEntry>
  for +bid: Nat
  for hx: {M.entries_all_batch_id(xs, bid) == True{} : Bool}
  for hy: {M.entries_all_batch_id(ys, bid) == True{} : Bool}
  {M.entries_all_batch_id(M.entry_append(xs, ys), bid) == True{} : Bool}

def entries_all_batch_id_append(xs, ys, bid, hx, hy):
  match xs:
    case Nil{}:
      hy
    case M.SEntry{+k, _, _, +id, _, _, _} <> +rest:
      and_k(Bool.and(M.kind_is_contract(k), Nat.is_eq(id, bid)), M.entries_all_batch_id(rest, bid),
        {Bool.and(Bool.and(M.kind_is_contract(k), Nat.is_eq(id, bid)), M.entries_all_batch_id(M.entry_append(rest, ys), bid)) == True{} : Bool},
        hx,
        h1 => hrest =>
          Arith.bool_and_intro(
            Bool.and(M.kind_is_contract(k), Nat.is_eq(id, bid)),
            M.entries_all_batch_id(M.entry_append(rest, ys), bid),
            h1, entries_all_batch_id_append(rest, ys, bid, hrest, hy)))

law descs_to_entries_batch_id:
  for +ds: List<&2, M.DescSpec>
  for +bid: Nat
  {M.entries_all_batch_id(M.descs_to_entries(ds, bid), bid) == True{} : Bool}

def descs_to_entries_batch_id(ds, bid):
  match ds:
    case Nil{}:
      {==}
    case M.DSpec{_, _, _, _} <> +rest:
      Arith.bool_and_intro(Nat.is_eq(bid, bid), M.entries_all_batch_id(M.descs_to_entries(rest, bid), bid), Arith.nat_eq_refl(bid), descs_to_entries_batch_id(rest, bid))

law batch_to_entries_batch_id:
  for +cb: M.ContractBatch
  {M.entries_all_batch_id(M.batch_to_entries(cb), M.cb_id(cb)) == True{} : Bool}

def batch_to_entries_batch_id(cb):
  match cb:
    case M.CBatch{+bid, pa, ph, pw, pp, +ds, _}:
      entries_all_batch_id_append(
        M.descs_to_entries(ds, bid),
        [M.SEntry{M.KindContract{}, pa, ph, bid, pw, pp, 0n}],
        bid,
        descs_to_entries_batch_id(ds, bid),
        Arith.bool_and_intro(Nat.is_eq(bid, bid), True{}, Arith.nat_eq_refl(bid), {==}))

law apply_cb_atomic_step:
  for already: Bool
  for fits: Bool
  for +cb: M.ContractBatch
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  {Bool.or(
     Nat.is_eq(List.length(&2, M.SelectedEntry, M.sel_entries(M.apply_one_contract_batch_step(already, fits, cb, u, b, sk))), 0n),
     Nat.is_eq(List.length(&2, M.SelectedEntry, M.sel_entries(M.apply_one_contract_batch_step(already, fits, cb, u, b, sk))), 1n+List.length(&2, M.DescSpec, M.cb_descs(cb)))) == True{} : Bool}
  & {M.entries_all_batch_id(M.sel_entries(M.apply_one_contract_batch_step(already, fits, cb, u, b, sk)), M.cb_id(cb)) == True{} : Bool}

def apply_cb_atomic_step(already, fits, cb, u, b, sk):
  match already fits:
    case True{} _:
      ({==}, {==})
    case False{} True{}:
      e_len = len_batch_to_entries(cb)
      h_eq = Equal.trans(Bool,
        Nat.is_eq(List.length(&2, M.SelectedEntry, M.batch_to_entries(cb)), 1n+List.length(&2, M.DescSpec, M.cb_descs(cb))),
        Nat.is_eq(1n+List.length(&2, M.DescSpec, M.cb_descs(cb)), 1n+List.length(&2, M.DescSpec, M.cb_descs(cb))),
        True{},
        cong(Nat, Bool, List.length(&2, M.SelectedEntry, M.batch_to_entries(cb)), 1n+List.length(&2, M.DescSpec, M.cb_descs(cb)), x => Nat.is_eq(x, 1n+List.length(&2, M.DescSpec, M.cb_descs(cb))), e_len),
        Arith.nat_eq_refl(1n+List.length(&2, M.DescSpec, M.cb_descs(cb))))
      (bool_or_true_r(Nat.is_eq(List.length(&2, M.SelectedEntry, M.batch_to_entries(cb)), 0n), Nat.is_eq(List.length(&2, M.SelectedEntry, M.batch_to_entries(cb)), 1n+List.length(&2, M.DescSpec, M.cb_descs(cb))), h_eq),
       batch_to_entries_batch_id(cb))
    case False{} False{}:
      match cb:
        case M.CBatch{_, _, _, _, _, _, _}:
          ({==}, {==})

# Law 2
def Laws.selector_contract_batch_all_or_nothing(cb, u, b, sk):
  match cb:
    case M.CBatch{bid, +pa, ph, pw, pp, ds, valid}:
      +cb_val = {M.CBatch{bid, pa, ph, pw, pp, ds, valid} : M.ContractBatch}
      apply_cb_atomic_step(M.check_skipped_addr(sk, pa), Bool.and(valid, M.usage_fits(M.usage_add(u, M.batch_usage(cb_val)), b)), cb_val, u, b, sk)

# --- Law 3 & Law 4 Helpers: Skipped Address Contiguity ---

law entries_has_addr_append_go:
  for c: Bool
  for r1: Bool
  for r2: Bool
  {Bool.or(c, Bool.or(r1, r2)) == Bool.or(Bool.or(c, r1), r2) : Bool}

def entries_has_addr_append_go(c, r1, r2):
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

law entries_has_addr_append_clean:
  for +xs: List<&2, M.SelectedEntry>
  for +ys: List<&2, M.SelectedEntry>
  for +target: Nat
  {M.entries_has_addr(M.entry_append(xs, ys), target)
   == Bool.or(M.entries_has_addr(xs, target), M.entries_has_addr(ys, target)) : Bool}

def entries_has_addr_append_clean(xs, ys, target):
  match xs:
    case Nil{}:
      {==}
    case M.SEntry{_, +a, _, _, _, _, _} <> +rest:
      Equal.trans(Bool,
        Bool.or(Nat.is_eq(a, target), M.entries_has_addr(M.entry_append(rest, ys), target)),
        Bool.or(Nat.is_eq(a, target), Bool.or(M.entries_has_addr(rest, target), M.entries_has_addr(ys, target))),
        Bool.or(Bool.or(Nat.is_eq(a, target), M.entries_has_addr(rest, target)), M.entries_has_addr(ys, target)),
        cong(Bool, Bool, M.entries_has_addr(M.entry_append(rest, ys), target), Bool.or(M.entries_has_addr(rest, target), M.entries_has_addr(ys, target)), x => Bool.or(Nat.is_eq(a, target), x), entries_has_addr_append_clean(rest, ys, target)),
        entries_has_addr_append_go(Nat.is_eq(a, target), M.entries_has_addr(rest, target), M.entries_has_addr(ys, target)))

law apply_one_user_step_preserves_sk:
  for already: Bool
  for fits: Bool
  for +addr: Nat
  for height: Nat
  for +wire: Nat
  for +proto: Nat
  for +plasma: Nat
  for +u: M.Usage
  for +sk: List<&2, Nat>
  for +target: Nat
  for h_mem: {M.nat_list_mem(sk, target) == True{} : Bool}
  {M.nat_list_mem(M.sel_skipped(M.apply_one_user_step(already, fits, addr, height, wire, proto, plasma, u, sk)), target) == True{} : Bool}

def apply_one_user_step_preserves_sk(already, fits, addr, height, wire, proto, plasma, u, sk, target, h_mem):
  match already fits:
    case True{} _:
      h_mem
    case False{} True{}:
      h_mem
    case False{} False{}:
      bool_or_true_r(Nat.is_eq(addr, target), M.nat_list_mem(sk, target), h_mem)

law apply_one_user_step_no_emit:
  for already: Bool
  for fits: Bool
  for eq_at: Bool
  for +addr: Nat
  for height: Nat
  for +wire: Nat
  for +proto: Nat
  for +plasma: Nat
  for +u: M.Usage
  for +sk: List<&2, Nat>
  for +target: Nat
  for hal: {M.nat_list_mem(sk, addr) == already : Bool}
  for heq: {Nat.is_eq(addr, target) == eq_at : Bool}
  for h_mem: {M.nat_list_mem(sk, target) == True{} : Bool}
  {M.entries_has_addr(M.sel_entries(M.apply_one_user_step(already, fits, addr, height, wire, proto, plasma, u, sk)), target) == False{} : Bool}

def apply_one_user_step_no_emit(already, fits, eq_at, addr, height, wire, proto, plasma, u, sk, target, hal, heq, h_mem):
  match already fits eq_at:
    case True{} _ _:
      {==}
    case False{} False{} _:
      {==}
    case False{} True{} True{}:
      e_at = Arith.nat_eq_to_equal(addr, target, heq)
      h_contra = Equal.trans(Bool, True{}, M.nat_list_mem(sk, target), False{},
        Equal.sym(Bool, M.nat_list_mem(sk, target), True{}, h_mem),
        Equal.trans(Bool, M.nat_list_mem(sk, target), M.nat_list_mem(sk, addr), False{},
          cong(Nat, Bool, target, addr, x => M.nat_list_mem(sk, x), Equal.sym(Nat, addr, target, e_at)),
          hal))
      Arith.absurd({Bool.or(Nat.is_eq(addr, target), False{}) == False{} : Bool}, Arith.bool_true_ne_false(h_contra))
    case False{} True{} False{}:
      bool_or_false_l(Nat.is_eq(addr, target), False{}, heq)

law select_users_skipped_no_emit:
  for +us: List<&2, M.UserCand>
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  for +target: Nat
  for h_mem: {M.nat_list_mem(sk, target) == True{} : Bool}
  {M.entries_has_addr(M.sel_entries(M.select_users(us, u, b, sk)), target) == False{} : Bool}

def select_users_skipped_no_emit(us, u, b, sk, target, h_mem):
  match us:
    case Nil{}:
      {==}
    case M.UCand{+addr, height, price, hash, +wire, +proto, +plasma, valid} <> +rest:
      +uc = {M.UCand{addr, height, price, hash, wire, proto, plasma, valid} : M.UserCand}
      +step = M.apply_one_user(uc, u, b, sk)
      +tail_res = M.select_users(rest, M.sel_usage(step), b, M.sel_skipped(step))
      +al = M.check_skipped_addr(sk, addr)
      +ft = Bool.and(valid, M.usage_fits(M.usage_add(u, M.Use{wire, proto, plasma, 0n, 1n}), b))
      dup_k(Bool, M.nat_list_mem(sk, target), True{},
        {M.entries_has_addr(M.sel_entries(M.join_phases(step, tail_res)), target) == False{} : Bool},
        h_mem,
        hm1 => hm2 =>
          h_step_f = apply_one_user_step_no_emit(al, ft, Nat.is_eq(addr, target), addr, height, wire, proto, plasma, u, sk, target, {==}, {==}, hm1)
          h_sk1 = apply_one_user_step_preserves_sk(al, ft, addr, height, wire, proto, plasma, u, sk, target, hm2)
          h_tail_f = select_users_skipped_no_emit(rest, M.sel_usage(step), b, M.sel_skipped(step), target, h_sk1)
          e1 = cong(List<&2, M.SelectedEntry>, Bool, M.sel_entries(M.join_phases(step, tail_res)), M.entry_append(M.sel_entries(step), M.sel_entries(tail_res)), es => M.entries_has_addr(es, target), join_phases_entries(step, tail_res))
          e2 = entries_has_addr_append_clean(M.sel_entries(step), M.sel_entries(tail_res), target)
          e3 = Equal.trans(Bool, Bool.or(M.entries_has_addr(M.sel_entries(step), target), M.entries_has_addr(M.sel_entries(tail_res), target)), M.entries_has_addr(M.sel_entries(tail_res), target), False{},
            bool_or_false_l(M.entries_has_addr(M.sel_entries(step), target), M.entries_has_addr(M.sel_entries(tail_res), target), h_step_f),
            h_tail_f)
          Equal.trans(Bool,
            M.entries_has_addr(M.sel_entries(M.join_phases(step, tail_res)), target),
            Bool.or(M.entries_has_addr(M.sel_entries(step), target), M.entries_has_addr(M.sel_entries(tail_res), target)),
            False{},
            Equal.trans(Bool,
              M.entries_has_addr(M.sel_entries(M.join_phases(step, tail_res)), target),
              M.entries_has_addr(M.entry_append(M.sel_entries(step), M.sel_entries(tail_res)), target),
              Bool.or(M.entries_has_addr(M.sel_entries(step), target), M.entries_has_addr(M.sel_entries(tail_res), target)),
              e1, e2),
            e3))

law apply_one_user_nil_records_sk_step:
  for already: Bool
  for fits: Bool
  for +addr: Nat
  for height: Nat
  for +wire: Nat
  for +proto: Nat
  for +plasma: Nat
  for +u: M.Usage
  for +sk: List<&2, Nat>
  for hal: {M.nat_list_mem(sk, addr) == already : Bool}
  for hnil: {M.sel_entries(M.apply_one_user_step(already, fits, addr, height, wire, proto, plasma, u, sk)) == Nil{} : List<&2, M.SelectedEntry>}
  {M.nat_list_mem(M.sel_skipped(M.apply_one_user_step(already, fits, addr, height, wire, proto, plasma, u, sk)), addr) == True{} : Bool}

def apply_one_user_nil_records_sk_step(already, fits, addr, height, wire, proto, plasma, u, sk, hal, hnil):
  match already fits:
    case True{} _:
      hal
    case False{} True{}:
      Arith.absurd({M.nat_list_mem(sk, addr) == True{} : Bool}, entry_cons_ne_nil(M.SEntry{M.KindUser{}, addr, height, 0n, wire, proto, plasma}, Nil{}, hnil))
    case False{} False{}:
      cong(Bool, Bool, Nat.is_eq(addr, addr), True{}, x => Bool.or(x, M.nat_list_mem(sk, addr)), Arith.nat_eq_refl(addr))

law apply_one_user_nil_records_sk:
  for +uc: M.UserCand
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  for hnil: {M.sel_entries(M.apply_one_user(uc, u, b, sk)) == Nil{} : List<&2, M.SelectedEntry>}
  {M.nat_list_mem(M.sel_skipped(M.apply_one_user(uc, u, b, sk)), M.uc_addr(uc)) == True{} : Bool}

def apply_one_user_nil_records_sk(uc, u, b, sk, hnil):
  match uc:
    case M.UCand{+addr, height, _, _, +wire, +proto, +plasma, valid}:
      apply_one_user_nil_records_sk_step(M.check_skipped_addr(sk, addr), Bool.and(valid, M.usage_fits(M.usage_add(u, M.Use{wire, proto, plasma, 0n, 1n}), b)), addr, height, wire, proto, plasma, u, sk, {==}, hnil)

# Law 3
def Laws.selector_skipped_address_preserves_height_contiguity(uc, rest, u, b, sk, target):
  (hm => select_users_skipped_no_emit(rest, u, b, sk, target, hm),
   hnil =>
     +step = M.apply_one_user(uc, u, b, sk)
     +tail_res = M.select_users(rest, M.sel_usage(step), b, M.sel_skipped(step))
     dup_k(List<&2, M.SelectedEntry>, M.sel_entries(step), Nil{},
       {M.entries_has_addr(M.sel_entries(M.join_phases(step, tail_res)), M.uc_addr(uc)) == False{} : Bool},
       hnil,
       hn1 => hn2 =>
         h_sk = apply_one_user_nil_records_sk(uc, u, b, sk, hn1)
         e1 = cong(List<&2, M.SelectedEntry>, Bool, M.sel_entries(M.join_phases(step, tail_res)), M.entry_append(M.sel_entries(step), M.sel_entries(tail_res)), es => M.entries_has_addr(es, M.uc_addr(uc)), join_phases_entries(step, tail_res))
         e2 = cong(List<&2, M.SelectedEntry>, Bool, M.sel_entries(step), Nil{}, es => M.entries_has_addr(M.entry_append(es, M.sel_entries(tail_res)), M.uc_addr(uc)), hn2)
         Equal.trans(Bool,
           M.entries_has_addr(M.sel_entries(M.join_phases(step, tail_res)), M.uc_addr(uc)),
           M.entries_has_addr(M.sel_entries(tail_res), M.uc_addr(uc)),
           False{},
           Equal.trans(Bool,
             M.entries_has_addr(M.sel_entries(M.join_phases(step, tail_res)), M.uc_addr(uc)),
             M.entries_has_addr(M.entry_append(M.sel_entries(step), M.sel_entries(tail_res)), M.uc_addr(uc)),
             M.entries_has_addr(M.sel_entries(tail_res), M.uc_addr(uc)),
             e1, e2),
           select_users_skipped_no_emit(rest, M.sel_usage(step), b, M.sel_skipped(step), M.uc_addr(uc), h_sk))))

law law4_step1:
  for al1: Bool
  for +a1: Nat
  for +h1: Nat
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
     M.sel_entries(M.join_phases(
       M.apply_one_user_step(al1, False{}, a1, h1, w1, pr1, pl1, u, sk),
       M.select_users([M.UCand{a2, h2, p2, hs2, w2, pr2, pl2, True{}}],
         M.sel_usage(M.apply_one_user_step(al1, False{}, a1, h1, w1, pr1, pl1, u, sk)), b,
         M.sel_skipped(M.apply_one_user_step(al1, False{}, a1, h1, w1, pr1, pl1, u, sk))))),
     a2) == True{} : Bool}
  & {M.entries_has_addr(
       M.sel_entries(M.join_phases(
         M.apply_one_user_step(al1, False{}, a1, h1, w1, pr1, pl1, u, sk),
         M.select_users([M.UCand{a2, h2, p2, hs2, w2, pr2, pl2, True{}}],
           M.sel_usage(M.apply_one_user_step(al1, False{}, a1, h1, w1, pr1, pl1, u, sk)), b,
           M.sel_skipped(M.apply_one_user_step(al1, False{}, a1, h1, w1, pr1, pl1, u, sk))))),
       a1) == False{} : Bool}

def law4_step1(al1, a1, h1, w1, pr1, pl1, a2, h2, p2, hs2, w2, pr2, pl2, u, b, sk, h_neq, h_not_sk, h_fits2):
  match al1:
    case True{}:
      %Equal.sym(Bool, M.nat_list_mem(sk, a2), False{}, h_not_sk) :
        {M.entries_has_addr(M.sel_entries(M.join_phases(M.SRes{Nil{}, u, sk}, M.join_phases(M.apply_one_user_step(_, M.usage_fits(M.usage_add(u, M.Use{w2, pr2, pl2, 0n, 1n}), b), a2, h2, w2, pr2, pl2, u, sk), M.SRes{Nil{}, M.sel_usage(M.apply_one_user_step(_, M.usage_fits(M.usage_add(u, M.Use{w2, pr2, pl2, 0n, 1n}), b), a2, h2, w2, pr2, pl2, u, sk)), M.sel_skipped(M.apply_one_user_step(_, M.usage_fits(M.usage_add(u, M.Use{w2, pr2, pl2, 0n, 1n}), b), a2, h2, w2, pr2, pl2, u, sk))}))), a2) == True{} : Bool}
        & {M.entries_has_addr(M.sel_entries(M.join_phases(M.SRes{Nil{}, u, sk}, M.join_phases(M.apply_one_user_step(_, M.usage_fits(M.usage_add(u, M.Use{w2, pr2, pl2, 0n, 1n}), b), a2, h2, w2, pr2, pl2, u, sk), M.SRes{Nil{}, M.sel_usage(M.apply_one_user_step(_, M.usage_fits(M.usage_add(u, M.Use{w2, pr2, pl2, 0n, 1n}), b), a2, h2, w2, pr2, pl2, u, sk)), M.sel_skipped(M.apply_one_user_step(_, M.usage_fits(M.usage_add(u, M.Use{w2, pr2, pl2, 0n, 1n}), b), a2, h2, w2, pr2, pl2, u, sk))}))), a1) == False{} : Bool}
      %Equal.sym(Bool, M.usage_fits(M.usage_add(u, M.Use{w2, pr2, pl2, 0n, 1n}), b), True{}, h_fits2) :
        {M.entries_has_addr(M.sel_entries(M.join_phases(M.SRes{Nil{}, u, sk}, M.join_phases(M.apply_one_user_step(False{}, _, a2, h2, w2, pr2, pl2, u, sk), M.SRes{Nil{}, M.sel_usage(M.apply_one_user_step(False{}, _, a2, h2, w2, pr2, pl2, u, sk)), M.sel_skipped(M.apply_one_user_step(False{}, _, a2, h2, w2, pr2, pl2, u, sk))}))), a2) == True{} : Bool}
        & {M.entries_has_addr(M.sel_entries(M.join_phases(M.SRes{Nil{}, u, sk}, M.join_phases(M.apply_one_user_step(False{}, _, a2, h2, w2, pr2, pl2, u, sk), M.SRes{Nil{}, M.sel_usage(M.apply_one_user_step(False{}, _, a2, h2, w2, pr2, pl2, u, sk)), M.sel_skipped(M.apply_one_user_step(False{}, _, a2, h2, w2, pr2, pl2, u, sk))}))), a1) == False{} : Bool}
      (cong(Bool, Bool, Nat.is_eq(a2, a2), True{}, x => Bool.or(x, False{}), Arith.nat_eq_refl(a2)),
       bool_or_false_l(Nat.is_eq(a2, a1), False{}, Equal.trans(Bool, Nat.is_eq(a2, a1), Nat.is_eq(a1, a2), False{}, nat_eq_sym(a2, a1), h_neq)))
    case False{}:
      dup_k(Bool, Nat.is_eq(a1, a2), False{},
        {M.entries_has_addr(M.sel_entries(M.join_phases(M.SRes{Nil{}, u, a1 <> sk}, M.select_users([M.UCand{a2, h2, p2, hs2, w2, pr2, pl2, True{}}], u, b, a1 <> sk))), a2) == True{} : Bool}
        & {M.entries_has_addr(M.sel_entries(M.join_phases(M.SRes{Nil{}, u, a1 <> sk}, M.select_users([M.UCand{a2, h2, p2, hs2, w2, pr2, pl2, True{}}], u, b, a1 <> sk))), a1) == False{} : Bool},
        h_neq,
        hne1 => hne2 =>
          h_sk2 = Equal.trans(Bool, Bool.or(Nat.is_eq(a1, a2), M.nat_list_mem(sk, a2)), M.nat_list_mem(sk, a2), False{},
            bool_or_false_l(Nat.is_eq(a1, a2), M.nat_list_mem(sk, a2), hne1), h_not_sk)
          %Equal.sym(Bool, M.nat_list_mem(a1 <> sk, a2), False{}, h_sk2) :
            {M.entries_has_addr(M.sel_entries(M.join_phases(M.SRes{Nil{}, u, a1 <> sk}, M.join_phases(M.apply_one_user_step(_, M.usage_fits(M.usage_add(u, M.Use{w2, pr2, pl2, 0n, 1n}), b), a2, h2, w2, pr2, pl2, u, a1 <> sk), M.SRes{Nil{}, M.sel_usage(M.apply_one_user_step(_, M.usage_fits(M.usage_add(u, M.Use{w2, pr2, pl2, 0n, 1n}), b), a2, h2, w2, pr2, pl2, u, a1 <> sk)), M.sel_skipped(M.apply_one_user_step(_, M.usage_fits(M.usage_add(u, M.Use{w2, pr2, pl2, 0n, 1n}), b), a2, h2, w2, pr2, pl2, u, a1 <> sk))}))), a2) == True{} : Bool}
            & {M.entries_has_addr(M.sel_entries(M.join_phases(M.SRes{Nil{}, u, a1 <> sk}, M.join_phases(M.apply_one_user_step(_, M.usage_fits(M.usage_add(u, M.Use{w2, pr2, pl2, 0n, 1n}), b), a2, h2, w2, pr2, pl2, u, a1 <> sk), M.SRes{Nil{}, M.sel_usage(M.apply_one_user_step(_, M.usage_fits(M.usage_add(u, M.Use{w2, pr2, pl2, 0n, 1n}), b), a2, h2, w2, pr2, pl2, u, a1 <> sk)), M.sel_skipped(M.apply_one_user_step(_, M.usage_fits(M.usage_add(u, M.Use{w2, pr2, pl2, 0n, 1n}), b), a2, h2, w2, pr2, pl2, u, a1 <> sk))}))), a1) == False{} : Bool}
          %Equal.sym(Bool, M.usage_fits(M.usage_add(u, M.Use{w2, pr2, pl2, 0n, 1n}), b), True{}, h_fits2) :
            {M.entries_has_addr(M.sel_entries(M.join_phases(M.SRes{Nil{}, u, a1 <> sk}, M.join_phases(M.apply_one_user_step(False{}, _, a2, h2, w2, pr2, pl2, u, a1 <> sk), M.SRes{Nil{}, M.sel_usage(M.apply_one_user_step(False{}, _, a2, h2, w2, pr2, pl2, u, a1 <> sk)), M.sel_skipped(M.apply_one_user_step(False{}, _, a2, h2, w2, pr2, pl2, u, a1 <> sk))}))), a2) == True{} : Bool}
            & {M.entries_has_addr(M.sel_entries(M.join_phases(M.SRes{Nil{}, u, a1 <> sk}, M.join_phases(M.apply_one_user_step(False{}, _, a2, h2, w2, pr2, pl2, u, a1 <> sk), M.SRes{Nil{}, M.sel_usage(M.apply_one_user_step(False{}, _, a2, h2, w2, pr2, pl2, u, a1 <> sk)), M.sel_skipped(M.apply_one_user_step(False{}, _, a2, h2, w2, pr2, pl2, u, a1 <> sk))}))), a1) == False{} : Bool}
          (cong(Bool, Bool, Nat.is_eq(a2, a2), True{}, x => Bool.or(x, False{}), Arith.nat_eq_refl(a2)),
           bool_or_false_l(Nat.is_eq(a2, a1), False{}, Equal.trans(Bool, Nat.is_eq(a2, a1), Nat.is_eq(a1, a2), False{}, nat_eq_sym(a2, a1), hne2))))

# Law 4
def Laws.selector_skipped_address_continues_other_addresses(a1, h1, p1, hs1, w1, pr1, pl1, a2, h2, p2, hs2, w2, pr2, pl2, u, b, sk, h_neq, h_not_sk, h_fits2):
  law4_step1(M.check_skipped_addr(sk, a1), a1, h1, w1, pr1, pl1, a2, h2, p2, hs2, w2, pr2, pl2, u, b, sk, h_neq, h_not_sk, h_fits2)

# --- Law 5 Helpers: All 5 Budgets Preserved ---

def FiveOk(+u: M.Usage, +b: M.Budgets) -> Type:
  {M.usage_within_wire(u, b) == True{} : Bool}
  & {M.usage_within_proto(u, b) == True{} : Bool}
  & {M.usage_within_plasma(u, b) == True{} : Bool}
  & {M.usage_within_contract_cnt(u, b) == True{} : Bool}
  & {M.usage_within_account_cnt(u, b) == True{} : Bool}

law usage_fits_to_five:
  for +u: M.Usage
  for +b: M.Budgets
  for hf: {M.usage_fits(u, b) == True{} : Bool}
  FiveOk(u, b)

def usage_fits_to_five(u, b, hf):
  and_k(M.usage_within_wire(u, b),
    Bool.and(M.usage_within_proto(u, b), Bool.and(M.usage_within_plasma(u, b), Bool.and(M.usage_within_contract_cnt(u, b), M.usage_within_account_cnt(u, b)))),
    FiveOk(u, b), hf,
    hw => hr1 => and_k(M.usage_within_proto(u, b),
      Bool.and(M.usage_within_plasma(u, b), Bool.and(M.usage_within_contract_cnt(u, b), M.usage_within_account_cnt(u, b))),
      FiveOk(u, b), hr1,
      hp => hr2 => and_k(M.usage_within_plasma(u, b),
        Bool.and(M.usage_within_contract_cnt(u, b), M.usage_within_account_cnt(u, b)),
        FiveOk(u, b), hr2,
        hpl => hr3 => and_k(M.usage_within_contract_cnt(u, b), M.usage_within_account_cnt(u, b),
          FiveOk(u, b), hr3,
          hcb => hab => (hw, (hp, (hpl, (hcb, hab))))))))

def apply_cb_step_five_clean(
  already: Bool,
  fits: Bool,
  +cb: M.ContractBatch,
  +u: M.Usage,
  +b: M.Budgets,
  +sk: List<&2, Nat>,
  valid: Bool,
  hfits_eq: {Bool.and(valid, M.usage_fits(M.usage_add(u, M.batch_usage(cb)), b)) == fits : Bool},
  h5: FiveOk(u, b)
) -> FiveOk(M.sel_usage(M.apply_one_contract_batch_step(already, fits, cb, u, b, sk)), b):
  match already fits:
    case True{} _:
      h5
    case False{} True{}:
      and_k(valid, M.usage_fits(M.usage_add(u, M.batch_usage(cb)), b), FiveOk(M.usage_add(u, M.batch_usage(cb)), b), hfits_eq,
        _ => huf => usage_fits_to_five(M.usage_add(u, M.batch_usage(cb)), b, huf))
    case False{} False{}:
      match cb:
        case M.CBatch{_, _, _, _, _, _, _}:
          h5

law apply_one_cb_five:
  for +cb: M.ContractBatch
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  for h5: FiveOk(u, b)
  FiveOk(M.sel_usage(M.apply_one_contract_batch(cb, u, b, sk)), b)

def apply_one_cb_five(cb, u, b, sk, h5):
  match cb:
    case M.CBatch{bid, +pa, ph, pw, pp, ds, +valid}:
      +cb_val = {M.CBatch{bid, pa, ph, pw, pp, ds, valid} : M.ContractBatch}
      apply_cb_step_five_clean(M.check_skipped_addr(sk, pa), Bool.and(valid, M.usage_fits(M.usage_add(u, M.batch_usage(cb_val)), b)), cb_val, u, b, sk, valid, {==}, h5)

law select_contracts_five:
  for +cbs: List<&2, M.ContractBatch>
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  for h5: FiveOk(u, b)
  FiveOk(M.sel_usage(M.select_contracts(cbs, u, b, sk)), b)

def select_contracts_five(cbs, u, b, sk, h5):
  match cbs:
    case Nil{}:
      h5
    case +cb <> +rest:
      +step = M.apply_one_contract_batch(cb, u, b, sk)
      +tail_res = M.select_contracts(rest, M.sel_usage(step), b, M.sel_skipped(step))
      %Equal.sym(M.Usage, M.sel_usage(M.join_phases(step, tail_res)), M.sel_usage(tail_res), join_phases_usage(step, tail_res)) : FiveOk(_, b)
      select_contracts_five(rest, M.sel_usage(step), b, M.sel_skipped(step), apply_one_cb_five(cb, u, b, sk, h5))

def apply_user_step_five_clean(
  already: Bool,
  fits: Bool,
  +addr: Nat,
  height: Nat,
  +wire: Nat,
  +proto: Nat,
  +plasma: Nat,
  +u: M.Usage,
  +b: M.Budgets,
  +sk: List<&2, Nat>,
  valid: Bool,
  hfits_eq: {Bool.and(valid, M.usage_fits(M.usage_add(u, M.Use{wire, proto, plasma, 0n, 1n}), b)) == fits : Bool},
  h5: FiveOk(u, b)
) -> FiveOk(M.sel_usage(M.apply_one_user_step(already, fits, addr, height, wire, proto, plasma, u, sk)), b):
  match already fits:
    case True{} _:
      h5
    case False{} True{}:
      and_k(valid, M.usage_fits(M.usage_add(u, M.Use{wire, proto, plasma, 0n, 1n}), b), FiveOk(M.usage_add(u, M.Use{wire, proto, plasma, 0n, 1n}), b), hfits_eq,
        _ => huf => usage_fits_to_five(M.usage_add(u, M.Use{wire, proto, plasma, 0n, 1n}), b, huf))
    case False{} False{}:
      h5

law apply_one_user_five:
  for +uc: M.UserCand
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  for h5: FiveOk(u, b)
  FiveOk(M.sel_usage(M.apply_one_user(uc, u, b, sk)), b)

def apply_one_user_five(uc, u, b, sk, h5):
  match uc:
    case M.UCand{+addr, height, _, _, +wire, +proto, +plasma, +valid}:
      apply_user_step_five_clean(M.check_skipped_addr(sk, addr), Bool.and(valid, M.usage_fits(M.usage_add(u, M.Use{wire, proto, plasma, 0n, 1n}), b)), addr, height, wire, proto, plasma, u, b, sk, valid, {==}, h5)

law select_users_five:
  for +us: List<&2, M.UserCand>
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  for h5: FiveOk(u, b)
  FiveOk(M.sel_usage(M.select_users(us, u, b, sk)), b)

def select_users_five(us, u, b, sk, h5):
  match us:
    case Nil{}:
      h5
    case +uc <> +rest:
      +step = M.apply_one_user(uc, u, b, sk)
      +tail_res = M.select_users(rest, M.sel_usage(step), b, M.sel_skipped(step))
      %Equal.sym(M.Usage, M.sel_usage(M.join_phases(step, tail_res)), M.sel_usage(tail_res), join_phases_usage(step, tail_res)) : FiveOk(_, b)
      select_users_five(rest, M.sel_usage(step), b, M.sel_skipped(step), apply_one_user_five(uc, u, b, sk, h5))

# Law 5
def Laws.selector_respects_all_five_budgets(contracts, users, base_u, b, h_w, h_p, h_pl, h_cb, h_ab):
  +p1 = M.select_contracts(contracts, base_u, b, Nil{})
  +p2 = M.select_users(users, M.sel_usage(p1), b, M.sel_skipped(p1))
  %Equal.sym(M.Usage, M.sel_usage(M.join_phases(p1, p2)), M.sel_usage(p2), join_phases_usage(p1, p2)) : FiveOk(_, b)
  select_users_five(users, M.sel_usage(p1), b, M.sel_skipped(p1),
    select_contracts_five(contracts, base_u, b, Nil{}, (h_w, (h_p, (h_pl, (h_cb, h_ab))))))

# --- Law 6 Helpers: Exact Usage Accounting ---

law usage_add_zero_r:
  for +u: M.Usage
  {M.usage_add(u, M.zero_usage()) == u : M.Usage}

def usage_add_zero_r(u):
  match u:
    case M.Use{+w, +p, +pl, +cb, +ab}:
      %Arith.add_zero_r(w) : {M.Use{Nat.add(w, 0n), Nat.add(p, 0n), Nat.add(pl, 0n), Nat.add(cb, 0n), Nat.add(ab, 0n)} == M.Use{_, p, pl, cb, ab} : M.Usage}
      %Arith.add_zero_r(p) : {M.Use{Nat.add(w, 0n), Nat.add(p, 0n), Nat.add(pl, 0n), Nat.add(cb, 0n), Nat.add(ab, 0n)} == M.Use{Nat.add(w, 0n), _, pl, cb, ab} : M.Usage}
      %Arith.add_zero_r(pl) : {M.Use{Nat.add(w, 0n), Nat.add(p, 0n), Nat.add(pl, 0n), Nat.add(cb, 0n), Nat.add(ab, 0n)} == M.Use{Nat.add(w, 0n), Nat.add(p, 0n), _, cb, ab} : M.Usage}
      %Arith.add_zero_r(cb) : {M.Use{Nat.add(w, 0n), Nat.add(p, 0n), Nat.add(pl, 0n), Nat.add(cb, 0n), Nat.add(ab, 0n)} == M.Use{Nat.add(w, 0n), Nat.add(p, 0n), Nat.add(pl, 0n), _, ab} : M.Usage}
      %Arith.add_zero_r(ab) : {M.Use{Nat.add(w, 0n), Nat.add(p, 0n), Nat.add(pl, 0n), Nat.add(cb, 0n), Nat.add(ab, 0n)} == M.Use{Nat.add(w, 0n), Nat.add(p, 0n), Nat.add(pl, 0n), Nat.add(cb, 0n), _} : M.Usage}
      {==}

law usage_add_assoc:
  for +a: M.Usage
  for +b: M.Usage
  for +c: M.Usage
  {M.usage_add(M.usage_add(a, b), c) == M.usage_add(a, M.usage_add(b, c)) : M.Usage}

def usage_add_assoc(a, b, c):
  match a b c:
    case M.Use{+w1, +p1, +pl1, +cb1, +ab1} M.Use{+w2, +p2, +pl2, +cb2, +ab2} M.Use{+w3, +p3, +pl3, +cb3, +ab3}:
      %Arith.add_assoc(w1, w2, w3) : {M.Use{Nat.add(Nat.add(w1, w2), w3), Nat.add(Nat.add(p1, p2), p3), Nat.add(Nat.add(pl1, pl2), pl3), Nat.add(Nat.add(cb1, cb2), cb3), Nat.add(Nat.add(ab1, ab2), ab3)} == M.Use{_, Nat.add(p1, Nat.add(p2, p3)), Nat.add(pl1, Nat.add(pl2, pl3)), Nat.add(cb1, Nat.add(cb2, cb3)), Nat.add(ab1, Nat.add(ab2, ab3))} : M.Usage}
      %Arith.add_assoc(p1, p2, p3) : {M.Use{Nat.add(Nat.add(w1, w2), w3), Nat.add(Nat.add(p1, p2), p3), Nat.add(Nat.add(pl1, pl2), pl3), Nat.add(Nat.add(cb1, cb2), cb3), Nat.add(Nat.add(ab1, ab2), ab3)} == M.Use{Nat.add(Nat.add(w1, w2), w3), _, Nat.add(pl1, Nat.add(pl2, pl3)), Nat.add(cb1, Nat.add(cb2, cb3)), Nat.add(ab1, Nat.add(ab2, ab3))} : M.Usage}
      %Arith.add_assoc(pl1, pl2, pl3) : {M.Use{Nat.add(Nat.add(w1, w2), w3), Nat.add(Nat.add(p1, p2), p3), Nat.add(Nat.add(pl1, pl2), pl3), Nat.add(Nat.add(cb1, cb2), cb3), Nat.add(Nat.add(ab1, ab2), ab3)} == M.Use{Nat.add(Nat.add(w1, w2), w3), Nat.add(Nat.add(p1, p2), p3), _, Nat.add(cb1, Nat.add(cb2, cb3)), Nat.add(ab1, Nat.add(ab2, ab3))} : M.Usage}
      %Arith.add_assoc(cb1, cb2, cb3) : {M.Use{Nat.add(Nat.add(w1, w2), w3), Nat.add(Nat.add(p1, p2), p3), Nat.add(Nat.add(pl1, pl2), pl3), Nat.add(Nat.add(cb1, cb2), cb3), Nat.add(Nat.add(ab1, ab2), ab3)} == M.Use{Nat.add(Nat.add(w1, w2), w3), Nat.add(Nat.add(p1, p2), p3), Nat.add(Nat.add(pl1, pl2), pl3), _, Nat.add(ab1, Nat.add(ab2, ab3))} : M.Usage}
      %Arith.add_assoc(ab1, ab2, ab3) : {M.Use{Nat.add(Nat.add(w1, w2), w3), Nat.add(Nat.add(p1, p2), p3), Nat.add(Nat.add(pl1, pl2), pl3), Nat.add(Nat.add(cb1, cb2), cb3), Nat.add(Nat.add(ab1, ab2), ab3)} == M.Use{Nat.add(Nat.add(w1, w2), w3), Nat.add(Nat.add(p1, p2), p3), Nat.add(Nat.add(pl1, pl2), pl3), Nat.add(Nat.add(cb1, cb2), cb3), _} : M.Usage}
      {==}

law usage_add_zero_l:
  for u: M.Usage
  {M.usage_add(M.zero_usage(), u) == u : M.Usage}

def usage_add_zero_l(u):
  match u:
    case M.Use{_, _, _, _, _}:
      {==}

law entries_usage_append_clean:
  for +xs: List<&2, M.SelectedEntry>
  for +ys: List<&2, M.SelectedEntry>
  {M.entries_usage(M.entry_append(xs, ys)) == M.usage_add(M.entries_usage(xs), M.entries_usage(ys)) : M.Usage}

def entries_usage_append_clean(xs, ys):
  match xs:
    case Nil{}:
      Equal.sym(M.Usage, M.usage_add(M.zero_usage(), M.entries_usage(ys)), M.entries_usage(ys), usage_add_zero_l(M.entries_usage(ys)))
    case +e <> +rest:
      Equal.trans(M.Usage,
        M.usage_add(M.entry_usage(e), M.entries_usage(M.entry_append(rest, ys))),
        M.usage_add(M.entry_usage(e), M.usage_add(M.entries_usage(rest), M.entries_usage(ys))),
        M.usage_add(M.usage_add(M.entry_usage(e), M.entries_usage(rest)), M.entries_usage(ys)),
        cong(M.Usage, M.Usage, M.entries_usage(M.entry_append(rest, ys)), M.usage_add(M.entries_usage(rest), M.entries_usage(ys)), u => M.usage_add(M.entry_usage(e), u), entries_usage_append_clean(rest, ys)),
        Equal.sym(M.Usage, M.usage_add(M.usage_add(M.entry_usage(e), M.entries_usage(rest)), M.entries_usage(ys)), M.usage_add(M.entry_usage(e), M.usage_add(M.entries_usage(rest), M.entries_usage(ys))), usage_add_assoc(M.entry_usage(e), M.entries_usage(rest), M.entries_usage(ys))))

law descs_entries_usage_eq:
  for +ds: List<&2, M.DescSpec>
  for +bid: Nat
  {M.entries_usage(M.descs_to_entries(ds, bid)) == M.descs_usage(ds) : M.Usage}

def descs_entries_usage_eq(ds, bid):
  match ds:
    case Nil{}:
      {==}
    case M.DSpec{_, _, w, p} <> +rest:
      cong(M.Usage, M.Usage, M.entries_usage(M.descs_to_entries(rest, bid)), M.descs_usage(rest), u => M.usage_add(M.Use{w, p, 0n, 1n, 1n}, u), descs_entries_usage_eq(rest, bid))

law batch_entries_usage_eq:
  for +cb: M.ContractBatch
  {M.entries_usage(M.batch_to_entries(cb)) == M.batch_usage(cb) : M.Usage}

def batch_entries_usage_eq(cb):
  match cb:
    case M.CBatch{+bid, pa, ph, +pw, +pp, +ds, _}:
      +pu = {M.Use{pw, pp, 0n, 1n, 1n} : M.Usage}
      e1 = entries_usage_append_clean(M.descs_to_entries(ds, bid), [M.SEntry{M.KindContract{}, pa, ph, bid, pw, pp, 0n}])
      e2 = cong(M.Usage, M.Usage, M.entries_usage(M.descs_to_entries(ds, bid)), M.descs_usage(ds), x => M.usage_add(x, M.usage_add(pu, M.zero_usage())), descs_entries_usage_eq(ds, bid))
      e3 = cong(M.Usage, M.Usage, M.usage_add(pu, M.zero_usage()), pu, x => M.usage_add(M.descs_usage(ds), x), usage_add_zero_r(pu))
      Equal.trans(M.Usage,
        M.entries_usage(M.entry_append(M.descs_to_entries(ds, bid), [M.SEntry{M.KindContract{}, pa, ph, bid, pw, pp, 0n}])),
        M.usage_add(M.descs_usage(ds), M.usage_add(pu, M.zero_usage())),
        M.usage_add(M.descs_usage(ds), pu),
        Equal.trans(M.Usage,
          M.entries_usage(M.entry_append(M.descs_to_entries(ds, bid), [M.SEntry{M.KindContract{}, pa, ph, bid, pw, pp, 0n}])),
          M.usage_add(M.entries_usage(M.descs_to_entries(ds, bid)), M.usage_add(pu, M.zero_usage())),
          M.usage_add(M.descs_usage(ds), M.usage_add(pu, M.zero_usage())),
          e1, e2),
        e3)

law apply_cb_step_usage_exact:
  for already: Bool
  for fits: Bool
  for +cb: M.ContractBatch
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  {M.sel_usage(M.apply_one_contract_batch_step(already, fits, cb, u, b, sk))
   == M.usage_add(u, M.entries_usage(M.sel_entries(M.apply_one_contract_batch_step(already, fits, cb, u, b, sk)))) : M.Usage}

def apply_cb_step_usage_exact(already, fits, cb, u, b, sk):
  match already fits:
    case True{} _:
      Equal.sym(M.Usage, M.usage_add(u, M.zero_usage()), u, usage_add_zero_r(u))
    case False{} True{}:
      cong(M.Usage, M.Usage, M.batch_usage(cb), M.entries_usage(M.batch_to_entries(cb)), x => M.usage_add(u, x),
        Equal.sym(M.Usage, M.entries_usage(M.batch_to_entries(cb)), M.batch_usage(cb), batch_entries_usage_eq(cb)))
    case False{} False{}:
      match cb:
        case M.CBatch{_, _, _, _, _, _, _}:
          Equal.sym(M.Usage, M.usage_add(u, M.zero_usage()), u, usage_add_zero_r(u))

law apply_one_cb_usage_exact:
  for +cb: M.ContractBatch
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  {M.sel_usage(M.apply_one_contract_batch(cb, u, b, sk))
   == M.usage_add(u, M.entries_usage(M.sel_entries(M.apply_one_contract_batch(cb, u, b, sk)))) : M.Usage}

def apply_one_cb_usage_exact(cb, u, b, sk):
  match cb:
    case M.CBatch{bid, +pa, ph, pw, pp, ds, valid}:
      +cb_val = {M.CBatch{bid, pa, ph, pw, pp, ds, valid} : M.ContractBatch}
      apply_cb_step_usage_exact(M.check_skipped_addr(sk, pa), Bool.and(valid, M.usage_fits(M.usage_add(u, M.batch_usage(cb_val)), b)), cb_val, u, b, sk)

law join_usage_exact:
  for +u0: M.Usage
  for +p1: M.SelectRes
  for +p2: M.SelectRes
  for h1: {M.sel_usage(p1) == M.usage_add(u0, M.entries_usage(M.sel_entries(p1))) : M.Usage}
  for h2: {M.sel_usage(p2) == M.usage_add(M.sel_usage(p1), M.entries_usage(M.sel_entries(p2))) : M.Usage}
  {M.sel_usage(M.join_phases(p1, p2))
   == M.usage_add(u0, M.entries_usage(M.sel_entries(M.join_phases(p1, p2)))) : M.Usage}

def join_usage_exact(u0, p1, p2, h1, h2):
  +eu1 = M.entries_usage(M.sel_entries(p1))
  +eu2 = M.entries_usage(M.sel_entries(p2))
  e_l = Equal.trans(M.Usage, M.sel_usage(M.join_phases(p1, p2)), M.sel_usage(p2), M.usage_add(M.usage_add(u0, eu1), eu2),
    join_phases_usage(p1, p2),
    Equal.trans(M.Usage, M.sel_usage(p2), M.usage_add(M.sel_usage(p1), eu2), M.usage_add(M.usage_add(u0, eu1), eu2),
      h2, cong(M.Usage, M.Usage, M.sel_usage(p1), M.usage_add(u0, eu1), x => M.usage_add(x, eu2), h1)))
  e_r = Equal.trans(M.Usage,
    M.usage_add(u0, M.usage_add(eu1, eu2)),
    M.usage_add(u0, M.entries_usage(M.entry_append(M.sel_entries(p1), M.sel_entries(p2)))),
    M.usage_add(u0, M.entries_usage(M.sel_entries(M.join_phases(p1, p2)))),
    cong(M.Usage, M.Usage, M.usage_add(eu1, eu2), M.entries_usage(M.entry_append(M.sel_entries(p1), M.sel_entries(p2))), x => M.usage_add(u0, x),
      Equal.sym(M.Usage, M.entries_usage(M.entry_append(M.sel_entries(p1), M.sel_entries(p2))), M.usage_add(eu1, eu2), entries_usage_append_clean(M.sel_entries(p1), M.sel_entries(p2)))),
    cong(List<&2, M.SelectedEntry>, M.Usage, M.entry_append(M.sel_entries(p1), M.sel_entries(p2)), M.sel_entries(M.join_phases(p1, p2)), es => M.usage_add(u0, M.entries_usage(es)),
      Equal.sym(List<&2, M.SelectedEntry>, M.sel_entries(M.join_phases(p1, p2)), M.entry_append(M.sel_entries(p1), M.sel_entries(p2)), join_phases_entries(p1, p2))))
  Equal.trans(M.Usage,
    M.sel_usage(M.join_phases(p1, p2)),
    M.usage_add(u0, M.usage_add(eu1, eu2)),
    M.usage_add(u0, M.entries_usage(M.sel_entries(M.join_phases(p1, p2)))),
    Equal.trans(M.Usage, M.sel_usage(M.join_phases(p1, p2)), M.usage_add(M.usage_add(u0, eu1), eu2), M.usage_add(u0, M.usage_add(eu1, eu2)), e_l, usage_add_assoc(u0, eu1, eu2)),
    e_r)

law select_contracts_usage_exact:
  for +cbs: List<&2, M.ContractBatch>
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  {M.sel_usage(M.select_contracts(cbs, u, b, sk))
   == M.usage_add(u, M.entries_usage(M.sel_entries(M.select_contracts(cbs, u, b, sk)))) : M.Usage}

def select_contracts_usage_exact(cbs, u, b, sk):
  match cbs:
    case Nil{}:
      Equal.sym(M.Usage, M.usage_add(u, M.zero_usage()), u, usage_add_zero_r(u))
    case +cb <> +rest:
      +step = M.apply_one_contract_batch(cb, u, b, sk)
      +tail_res = M.select_contracts(rest, M.sel_usage(step), b, M.sel_skipped(step))
      join_usage_exact(u, step, tail_res, apply_one_cb_usage_exact(cb, u, b, sk), select_contracts_usage_exact(rest, M.sel_usage(step), b, M.sel_skipped(step)))

law apply_user_step_usage_exact:
  for already: Bool
  for fits: Bool
  for +addr: Nat
  for height: Nat
  for +wire: Nat
  for +proto: Nat
  for +plasma: Nat
  for +u: M.Usage
  for +sk: List<&2, Nat>
  {M.sel_usage(M.apply_one_user_step(already, fits, addr, height, wire, proto, plasma, u, sk))
   == M.usage_add(u, M.entries_usage(M.sel_entries(M.apply_one_user_step(already, fits, addr, height, wire, proto, plasma, u, sk)))) : M.Usage}

def apply_user_step_usage_exact(already, fits, addr, height, wire, proto, plasma, u, sk):
  match already fits:
    case True{} _:
      Equal.sym(M.Usage, M.usage_add(u, M.zero_usage()), u, usage_add_zero_r(u))
    case False{} True{}:
      +du = {M.Use{wire, proto, plasma, 0n, 1n} : M.Usage}
      cong(M.Usage, M.Usage, du, M.usage_add(du, M.zero_usage()), x => M.usage_add(u, x), Equal.sym(M.Usage, M.usage_add(du, M.zero_usage()), du, usage_add_zero_r(du)))
    case False{} False{}:
      Equal.sym(M.Usage, M.usage_add(u, M.zero_usage()), u, usage_add_zero_r(u))

law apply_one_user_usage_exact:
  for +uc: M.UserCand
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  {M.sel_usage(M.apply_one_user(uc, u, b, sk))
   == M.usage_add(u, M.entries_usage(M.sel_entries(M.apply_one_user(uc, u, b, sk)))) : M.Usage}

def apply_one_user_usage_exact(uc, u, b, sk):
  match uc:
    case M.UCand{+addr, height, _, _, +wire, +proto, +plasma, valid}:
      apply_user_step_usage_exact(M.check_skipped_addr(sk, addr), Bool.and(valid, M.usage_fits(M.usage_add(u, M.Use{wire, proto, plasma, 0n, 1n}), b)), addr, height, wire, proto, plasma, u, sk)

law select_users_usage_exact:
  for +us: List<&2, M.UserCand>
  for +u: M.Usage
  for +b: M.Budgets
  for +sk: List<&2, Nat>
  {M.sel_usage(M.select_users(us, u, b, sk))
   == M.usage_add(u, M.entries_usage(M.sel_entries(M.select_users(us, u, b, sk)))) : M.Usage}

def select_users_usage_exact(us, u, b, sk):
  match us:
    case Nil{}:
      Equal.sym(M.Usage, M.usage_add(u, M.zero_usage()), u, usage_add_zero_r(u))
    case +uc <> +rest:
      +step = M.apply_one_user(uc, u, b, sk)
      +tail_res = M.select_users(rest, M.sel_usage(step), b, M.sel_skipped(step))
      join_usage_exact(u, step, tail_res, apply_one_user_usage_exact(uc, u, b, sk), select_users_usage_exact(rest, M.sel_usage(step), b, M.sel_skipped(step)))

# Law 6
def Laws.selector_usage_accounting_exact(contracts, users, base_u, b):
  +p1 = M.select_contracts(contracts, base_u, b, Nil{})
  +p2 = M.select_users(users, M.sel_usage(p1), b, M.sel_skipped(p1))
  join_usage_exact(base_u, p1, p2, select_contracts_usage_exact(contracts, base_u, b, Nil{}), select_users_usage_exact(users, M.sel_usage(p1), b, M.sel_skipped(p1)))

# --- Law 7 & Law 8: Tie-Breaker Polarity & Strict Partial Order ---

# Law 7
def Laws.selector_tiebreak_prefers_larger_hash_vs_pool_smaller_hash(a1, h1, a2, h2, price, hash1, hash2, w1, p1, pl1, v1, w2, p2, pl2, v2, h_lt):
  dup_k(Bool, Nat.is_lt(hash1, hash2), True{},
    {M.priority_by_cmp(Nat.cmp(price, price), Nat.is_lt(hash1, hash2)) == True{} : Bool}
    & {M.priority_by_cmp(Nat.cmp(price, price), Nat.is_lt(hash2, hash1)) == False{} : Bool}
    & {M.priority_by_cmp(Nat.cmp(price, price), Nat.is_lt(hash1, hash2)) == True{} : Bool}
    & {M.priority_by_cmp(Nat.cmp(price, price), Nat.is_lt(hash2, hash1)) == False{} : Bool},
    h_lt,
    hlt1 => hlt2 => dup_k(Bool, Nat.is_lt(hash1, hash2), True{},
      {M.priority_by_cmp(Nat.cmp(price, price), Nat.is_lt(hash1, hash2)) == True{} : Bool}
      & {M.priority_by_cmp(Nat.cmp(price, price), Nat.is_lt(hash2, hash1)) == False{} : Bool}
      & {M.priority_by_cmp(Nat.cmp(price, price), Nat.is_lt(hash1, hash2)) == True{} : Bool}
      & {M.priority_by_cmp(Nat.cmp(price, price), Nat.is_lt(hash2, hash1)) == False{} : Bool},
      hlt2,
      hlt2a => hlt2b => dup_k(Bool, Nat.is_lt(hash1, hash2), True{},
        {M.priority_by_cmp(Nat.cmp(price, price), Nat.is_lt(hash1, hash2)) == True{} : Bool}
        & {M.priority_by_cmp(Nat.cmp(price, price), Nat.is_lt(hash2, hash1)) == False{} : Bool}
        & {M.priority_by_cmp(Nat.cmp(price, price), Nat.is_lt(hash1, hash2)) == True{} : Bool}
        & {M.priority_by_cmp(Nat.cmp(price, price), Nat.is_lt(hash2, hash1)) == False{} : Bool},
        hlt2b,
        hlt3a => hlt3b =>
          %Equal.sym(Cmp, Nat.cmp(price, price), EQ{}, Arith.cmp_refl(price)) :
            {M.priority_by_cmp(_, Nat.is_lt(hash1, hash2)) == True{} : Bool}
            & {M.priority_by_cmp(_, Nat.is_lt(hash2, hash1)) == False{} : Bool}
            & {M.priority_by_cmp(_, Nat.is_lt(hash1, hash2)) == True{} : Bool}
            & {M.priority_by_cmp(_, Nat.is_lt(hash2, hash1)) == False{} : Bool}
          (hlt1, (nat_lt_asym(hash1, hash2, hlt2a), (hlt3a, nat_lt_asym(hash1, hash2, hlt3b)))))))

law prio_asym_go:
  for cab: Cmp
  for +pa: Nat
  for +ha: Nat
  for +pb: Nat
  for +hb: Nat
  for hcab: {Nat.cmp(pa, pb) == cab : Cmp}
  for hab: {M.priority_by_cmp(cab, Nat.is_lt(hb, ha)) == True{} : Bool}
  {M.priority_by_cmp(Nat.cmp(pb, pa), Nat.is_lt(ha, hb)) == False{} : Bool}

def prio_asym_go(cab, pa, ha, pb, hb, hcab, hab):
  match cab:
    case LT{}:
      Arith.absurd({M.priority_by_cmp(Nat.cmp(pb, pa), Nat.is_lt(ha, hb)) == False{} : Bool}, Arith.bool_false_ne_true(hab))
    case GT{}:
      cong(Cmp, Bool, Nat.cmp(pb, pa), LT{}, c => M.priority_by_cmp(c, Nat.is_lt(ha, hb)), cmp_gt_to_lt_rev(pa, pb, hcab))
    case EQ{}:
      e_ab = Arith.nat_eq_to_equal(pa, pb, cong(Cmp, Bool, Nat.cmp(pa, pb), EQ{}, Cmp.is_eq, hcab))
      %e_ab : {M.priority_by_cmp(Nat.cmp(_, pa), Nat.is_lt(ha, hb)) == False{} : Bool}
      %Equal.sym(Cmp, Nat.cmp(pa, pa), EQ{}, Arith.cmp_refl(pa)) : {M.priority_by_cmp(_, Nat.is_lt(ha, hb)) == False{} : Bool}
      nat_lt_asym(hb, ha, hab)

law prio_trans_go:
  for cab: Cmp
  for cbc: Cmp
  for +pa: Nat
  for +ha: Nat
  for +pb: Nat
  for +hb: Nat
  for +pc: Nat
  for +hc: Nat
  for hcab: {Nat.cmp(pa, pb) == cab : Cmp}
  for hcbc: {Nat.cmp(pb, pc) == cbc : Cmp}
  for hab: {M.priority_by_cmp(cab, Nat.is_lt(hb, ha)) == True{} : Bool}
  for hbc: {M.priority_by_cmp(cbc, Nat.is_lt(hc, hb)) == True{} : Bool}
  {M.priority_by_cmp(Nat.cmp(pa, pc), Nat.is_lt(hc, ha)) == True{} : Bool}

def prio_trans_go(cab, cbc, pa, ha, pb, hb, pc, hc, hcab, hcbc, hab, hbc):
  match cab cbc:
    case LT{} _:
      Arith.absurd({M.priority_by_cmp(Nat.cmp(pa, pc), Nat.is_lt(hc, ha)) == True{} : Bool}, Arith.bool_false_ne_true(hab))
    case _ LT{}:
      Arith.absurd({M.priority_by_cmp(Nat.cmp(pa, pc), Nat.is_lt(hc, ha)) == True{} : Bool}, Arith.bool_false_ne_true(hbc))
    case GT{} GT{}:
      cong(Cmp, Bool, Nat.cmp(pa, pc), GT{}, c => M.priority_by_cmp(c, Nat.is_lt(hc, ha)), cmp_gt_trans(pa, pb, pc, hcab, hcbc))
    case GT{} EQ{}:
      e_bc = Arith.nat_eq_to_equal(pb, pc, cong(Cmp, Bool, Nat.cmp(pb, pc), EQ{}, Cmp.is_eq, hcbc))
      %e_bc : {M.priority_by_cmp(Nat.cmp(pa, _), Nat.is_lt(hc, ha)) == True{} : Bool}
      cong(Cmp, Bool, Nat.cmp(pa, pb), GT{}, c => M.priority_by_cmp(c, Nat.is_lt(hc, ha)), hcab)
    case EQ{} GT{}:
      e_ab = Arith.nat_eq_to_equal(pa, pb, cong(Cmp, Bool, Nat.cmp(pa, pb), EQ{}, Cmp.is_eq, hcab))
      %Equal.sym(Nat, pa, pb, e_ab) : {M.priority_by_cmp(Nat.cmp(_, pc), Nat.is_lt(hc, ha)) == True{} : Bool}
      cong(Cmp, Bool, Nat.cmp(pb, pc), GT{}, c => M.priority_by_cmp(c, Nat.is_lt(hc, ha)), hcbc)
    case EQ{} EQ{}:
      e_ab = Arith.nat_eq_to_equal(pa, pb, cong(Cmp, Bool, Nat.cmp(pa, pb), EQ{}, Cmp.is_eq, hcab))
      e_bc = Arith.nat_eq_to_equal(pb, pc, cong(Cmp, Bool, Nat.cmp(pb, pc), EQ{}, Cmp.is_eq, hcbc))
      e_ac = Equal.trans(Nat, pa, pb, pc, e_ab, e_bc)
      %e_ac : {M.priority_by_cmp(Nat.cmp(pa, _), Nat.is_lt(hc, ha)) == True{} : Bool}
      %Equal.sym(Cmp, Nat.cmp(pa, pa), EQ{}, Arith.cmp_refl(pa)) : {M.priority_by_cmp(_, Nat.is_lt(hc, ha)) == True{} : Bool}
      nat_lt_trans(hc, hb, ha, hbc, hab)

# Law 8
def Laws.selector_priority_strict_order(a, b, c):
  match a b c:
    case M.UCand{_, _, +pa, +ha, _, _, _, _} M.UCand{_, _, +pb, +hb, _, _, _, _} M.UCand{_, _, +pc, +hc, _, _, _, _}:
      p_irrefl = Equal.trans(Bool, M.priority_by_cmp(Nat.cmp(pa, pa), Nat.is_lt(ha, ha)), Nat.is_lt(ha, ha), False{},
        cong(Cmp, Bool, Nat.cmp(pa, pa), EQ{}, x => M.priority_by_cmp(x, Nat.is_lt(ha, ha)), Arith.cmp_refl(pa)),
        Arith.nat_lt_irrefl(ha))
      (p_irrefl,
       (hab => prio_asym_go(Nat.cmp(pa, pb), pa, ha, pb, hb, {==}, hab),
        hab => hbc => prio_trans_go(Nat.cmp(pa, pb), Nat.cmp(pb, pc), pa, ha, pb, hb, pc, hc, {==}, {==}, hab, hbc)))

# Law 9
def Laws.selector_valid_fitting_user_accepted(addr, height, price, hash, wire, proto, plasma, u, b, sk, h_not_sk, h_fits):
  %Equal.sym(Bool, M.nat_list_mem(sk, addr), False{}, h_not_sk) :
    {M.apply_one_user_step(_, M.usage_fits(M.usage_add(u, M.Use{wire, proto, plasma, 0n, 1n}), b), addr, height, wire, proto, plasma, u, sk)
     == M.SRes{[M.SEntry{M.KindUser{}, addr, height, 0n, wire, proto, plasma}], M.usage_add(u, M.Use{wire, proto, plasma, 0n, 1n}), sk} : M.SelectRes}
  %Equal.sym(Bool, M.usage_fits(M.usage_add(u, M.Use{wire, proto, plasma, 0n, 1n}), b), True{}, h_fits) :
    {M.apply_one_user_step(False{}, _, addr, height, wire, proto, plasma, u, sk)
     == M.SRes{[M.SEntry{M.KindUser{}, addr, height, 0n, wire, proto, plasma}], M.usage_add(u, M.Use{wire, proto, plasma, 0n, 1n}), sk} : M.SelectRes}
  {==}

# =============================================================================
# Section 2: Laws 10-16 (JSON-RPC 2.0 Admission, Batch Caps, HTTP & WS Caps)
# =============================================================================

# --- Law 10 Helpers: Batch Response Byte Cap & Sticky -32003 Tail ---

def BatchPackInv(+sizes: List<&2, Nat>, +used: Nat, +max_bytes: Nat, +tr: Bool) -> Type:
  {List.length(&2, M.BatchItemRes, M.rpc_pack_batch_go(sizes, used, max_bytes, tr)) == List.length(&2, Nat, sizes) : Nat}
  & {Nat.is_le(Nat.add(used, M.batch_ok_bytes(M.rpc_pack_batch_go(sizes, used, max_bytes, tr))), max_bytes) == True{} : Bool}
  & {M.batch_is_ok_then_32003_tail(M.rpc_pack_batch_go(sizes, used, max_bytes, tr)) == True{} : Bool}
  & ({tr == True{} : Bool} -> {M.batch_all_32003(M.rpc_pack_batch_go(sizes, used, max_bytes, tr)) == True{} : Bool})

law rpc_pack_step:
  for stick: Bool
  for fits: Bool
  for +sz: Nat
  for +rest: List<&2, Nat>
  for +used: Nat
  for +max_bytes: Nat
  for hfits: {Nat.is_le(Nat.add(used, sz), max_bytes) == fits : Bool}
  for ih_keep: BatchPackInv(rest, used, max_bytes, True{})
  for ih_adv: ({Nat.is_le(Nat.add(used, sz), max_bytes) == True{} : Bool} -> BatchPackInv(rest, Nat.add(used, sz), max_bytes, False{}))
  {List.length(&2, M.BatchItemRes, M.rpc_pack_batch_branch(stick, fits, sz, used, nu => ntr => M.rpc_pack_batch_go(rest, nu, max_bytes, ntr))) == 1n+List.length(&2, Nat, rest) : Nat}
  & {Nat.is_le(Nat.add(used, M.batch_ok_bytes(M.rpc_pack_batch_branch(stick, fits, sz, used, nu => ntr => M.rpc_pack_batch_go(rest, nu, max_bytes, ntr)))), max_bytes) == True{} : Bool}
  & {M.batch_is_ok_then_32003_tail(M.rpc_pack_batch_branch(stick, fits, sz, used, nu => ntr => M.rpc_pack_batch_go(rest, nu, max_bytes, ntr))) == True{} : Bool}
  & ({stick == True{} : Bool} -> {M.batch_all_32003(M.rpc_pack_batch_branch(stick, fits, sz, used, nu => ntr => M.rpc_pack_batch_go(rest, nu, max_bytes, ntr))) == True{} : Bool})

def rpc_pack_step(stick, fits, sz, rest, used, max_bytes, hfits, ih_keep, ih_adv):
  match stick fits:
    case True{} _:
      +r = M.rpc_pack_batch_go(rest, used, max_bytes, True{})
      pair_elim(
        {List.length(&2, M.BatchItemRes, r) == List.length(&2, Nat, rest) : Nat},
        {Nat.is_le(Nat.add(used, M.batch_ok_bytes(r)), max_bytes) == True{} : Bool}
        & {M.batch_is_ok_then_32003_tail(r) == True{} : Bool}
        & ({True{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool}),
        {1n+List.length(&2, M.BatchItemRes, r) == 1n+List.length(&2, Nat, rest) : Nat}
        & {Nat.is_le(Nat.add(used, M.batch_ok_bytes(r)), max_bytes) == True{} : Bool}
        & {M.batch_all_32003(r) == True{} : Bool}
        & ({True{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool}),
        ih_keep,
        plen => r1 => pair_elim(
          {Nat.is_le(Nat.add(used, M.batch_ok_bytes(r)), max_bytes) == True{} : Bool},
          {M.batch_is_ok_then_32003_tail(r) == True{} : Bool}
          & ({True{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool}),
          {1n+List.length(&2, M.BatchItemRes, r) == 1n+List.length(&2, Nat, rest) : Nat}
          & {Nat.is_le(Nat.add(used, M.batch_ok_bytes(r)), max_bytes) == True{} : Bool}
          & {M.batch_all_32003(r) == True{} : Bool}
          & ({True{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool}),
          r1,
          pbytes => r2 => pair_elim(
            {M.batch_is_ok_then_32003_tail(r) == True{} : Bool},
            {True{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool},
            {1n+List.length(&2, M.BatchItemRes, r) == 1n+List.length(&2, Nat, rest) : Nat}
            & {Nat.is_le(Nat.add(used, M.batch_ok_bytes(r)), max_bytes) == True{} : Bool}
            & {M.batch_all_32003(r) == True{} : Bool}
            & ({True{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool}),
            r2,
            _ => pall =>
              dup_k(Bool, M.batch_all_32003(r), True{},
                {1n+List.length(&2, M.BatchItemRes, r) == 1n+List.length(&2, Nat, rest) : Nat}
                & {Nat.is_le(Nat.add(used, M.batch_ok_bytes(r)), max_bytes) == True{} : Bool}
                & {M.batch_all_32003(r) == True{} : Bool}
                & ({True{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool}),
                pall({==}),
                pa1 => pa2 => (cong(Nat, Nat, List.length(&2, M.BatchItemRes, r), List.length(&2, Nat, rest), x => 1n+x, plen), (pbytes, (pa1, _ => pa2)))))))
    case False{} True{}:
      +r = M.rpc_pack_batch_go(rest, Nat.add(used, sz), max_bytes, False{})
      pair_elim(
        {List.length(&2, M.BatchItemRes, r) == List.length(&2, Nat, rest) : Nat},
        {Nat.is_le(Nat.add(Nat.add(used, sz), M.batch_ok_bytes(r)), max_bytes) == True{} : Bool}
        & {M.batch_is_ok_then_32003_tail(r) == True{} : Bool}
        & ({False{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool}),
        {1n+List.length(&2, M.BatchItemRes, r) == 1n+List.length(&2, Nat, rest) : Nat}
        & {Nat.is_le(Nat.add(used, Nat.add(sz, M.batch_ok_bytes(r))), max_bytes) == True{} : Bool}
        & {M.batch_is_ok_then_32003_tail(r) == True{} : Bool}
        & ({False{} == True{} : Bool} -> {False{} == True{} : Bool}),
        ih_adv(hfits),
        plen => r1 => pair_elim(
          {Nat.is_le(Nat.add(Nat.add(used, sz), M.batch_ok_bytes(r)), max_bytes) == True{} : Bool},
          {M.batch_is_ok_then_32003_tail(r) == True{} : Bool}
          & ({False{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool}),
          {1n+List.length(&2, M.BatchItemRes, r) == 1n+List.length(&2, Nat, rest) : Nat}
          & {Nat.is_le(Nat.add(used, Nat.add(sz, M.batch_ok_bytes(r))), max_bytes) == True{} : Bool}
          & {M.batch_is_ok_then_32003_tail(r) == True{} : Bool}
          & ({False{} == True{} : Bool} -> {False{} == True{} : Bool}),
          r1,
          pbytes => r2 => pair_elim(
            {M.batch_is_ok_then_32003_tail(r) == True{} : Bool},
            {False{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool},
            {1n+List.length(&2, M.BatchItemRes, r) == 1n+List.length(&2, Nat, rest) : Nat}
            & {Nat.is_le(Nat.add(used, Nat.add(sz, M.batch_ok_bytes(r))), max_bytes) == True{} : Bool}
            & {M.batch_is_ok_then_32003_tail(r) == True{} : Bool}
            & ({False{} == True{} : Bool} -> {False{} == True{} : Bool}),
            r2,
            ptail => _ =>
              pbytes2 = Equal.trans(Bool,
                Nat.is_le(Nat.add(used, Nat.add(sz, M.batch_ok_bytes(r))), max_bytes),
                Nat.is_le(Nat.add(Nat.add(used, sz), M.batch_ok_bytes(r)), max_bytes),
                True{},
                cong(Nat, Bool, Nat.add(used, Nat.add(sz, M.batch_ok_bytes(r))), Nat.add(Nat.add(used, sz), M.batch_ok_bytes(r)), x => Nat.is_le(x, max_bytes),
                  Equal.sym(Nat, Nat.add(Nat.add(used, sz), M.batch_ok_bytes(r)), Nat.add(used, Nat.add(sz, M.batch_ok_bytes(r))), Arith.add_assoc(used, sz, M.batch_ok_bytes(r)))),
                pbytes)
              (cong(Nat, Nat, List.length(&2, M.BatchItemRes, r), List.length(&2, Nat, rest), x => 1n+x, plen),
               (pbytes2, (ptail, h => h))))))
    case False{} False{}:
      +r = M.rpc_pack_batch_go(rest, used, max_bytes, True{})
      pair_elim(
        {List.length(&2, M.BatchItemRes, r) == List.length(&2, Nat, rest) : Nat},
        {Nat.is_le(Nat.add(used, M.batch_ok_bytes(r)), max_bytes) == True{} : Bool}
        & {M.batch_is_ok_then_32003_tail(r) == True{} : Bool}
        & ({True{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool}),
        {1n+List.length(&2, M.BatchItemRes, r) == 1n+List.length(&2, Nat, rest) : Nat}
        & {Nat.is_le(Nat.add(used, M.batch_ok_bytes(r)), max_bytes) == True{} : Bool}
        & {M.batch_all_32003(r) == True{} : Bool}
        & ({False{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool}),
        ih_keep,
        plen => r1 => pair_elim(
          {Nat.is_le(Nat.add(used, M.batch_ok_bytes(r)), max_bytes) == True{} : Bool},
          {M.batch_is_ok_then_32003_tail(r) == True{} : Bool}
          & ({True{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool}),
          {1n+List.length(&2, M.BatchItemRes, r) == 1n+List.length(&2, Nat, rest) : Nat}
          & {Nat.is_le(Nat.add(used, M.batch_ok_bytes(r)), max_bytes) == True{} : Bool}
          & {M.batch_all_32003(r) == True{} : Bool}
          & ({False{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool}),
          r1,
          pbytes => r2 => pair_elim(
            {M.batch_is_ok_then_32003_tail(r) == True{} : Bool},
            {True{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool},
            {1n+List.length(&2, M.BatchItemRes, r) == 1n+List.length(&2, Nat, rest) : Nat}
            & {Nat.is_le(Nat.add(used, M.batch_ok_bytes(r)), max_bytes) == True{} : Bool}
            & {M.batch_all_32003(r) == True{} : Bool}
            & ({False{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool}),
            r2,
            _ => pall =>
              (cong(Nat, Nat, List.length(&2, M.BatchItemRes, r), List.length(&2, Nat, rest), x => 1n+x, plen),
               (pbytes, (pall({==}), h => Arith.absurd({M.batch_all_32003(r) == True{} : Bool}, Arith.bool_false_ne_true(h))))))))

law rpc_pack_batch_go_inv:
  for +sizes: List<&2, Nat>
  for +used: Nat
  for +max_bytes: Nat
  for +tr: Bool
  for h_le: {Nat.is_le(used, max_bytes) == True{} : Bool}
  BatchPackInv(sizes, used, max_bytes, tr)

def rpc_pack_batch_go_inv(sizes, used, max_bytes, tr, h_le):
  match sizes:
    case Nil{}:
      ({==},
       (Equal.trans(Bool, Nat.is_le(Nat.add(used, 0n), max_bytes), Nat.is_le(used, max_bytes), True{},
          cong(Nat, Bool, Nat.add(used, 0n), used, x => Nat.is_le(x, max_bytes), Arith.add_zero_r(used)), h_le),
        ({==}, _ => {==})))
    case +sz <> +rest:
      rpc_pack_step(tr, Nat.is_le(Nat.add(used, sz), max_bytes), sz, rest, used, max_bytes, {==},
        rpc_pack_batch_go_inv(rest, used, max_bytes, True{}, h_le),
        h_adv => rpc_pack_batch_go_inv(rest, Nat.add(used, sz), max_bytes, False{}, h_adv))

# Law 10
def Laws.rpc_batch_response_cap_truncates_tail_with_32003(sizes, max_bytes):
  +r = M.rpc_pack_batch(sizes, max_bytes)
  pair_elim(
    {List.length(&2, M.BatchItemRes, r) == List.length(&2, Nat, sizes) : Nat},
    {Nat.is_le(M.batch_ok_bytes(r), max_bytes) == True{} : Bool}
    & {M.batch_is_ok_then_32003_tail(r) == True{} : Bool}
    & ({False{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool}),
    {List.length(&2, M.BatchItemRes, r) == List.length(&2, Nat, sizes) : Nat}
    & {Nat.is_le(M.batch_ok_bytes(r), max_bytes) == True{} : Bool}
    & {M.batch_is_ok_then_32003_tail(r) == True{} : Bool},
    rpc_pack_batch_go_inv(sizes, 0n, max_bytes, False{}, Arith.nat_le_zero(max_bytes)),
    plen => r1 => pair_elim(
      {Nat.is_le(M.batch_ok_bytes(r), max_bytes) == True{} : Bool},
      {M.batch_is_ok_then_32003_tail(r) == True{} : Bool}
      & ({False{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool}),
      {List.length(&2, M.BatchItemRes, r) == List.length(&2, Nat, sizes) : Nat}
      & {Nat.is_le(M.batch_ok_bytes(r), max_bytes) == True{} : Bool}
      & {M.batch_is_ok_then_32003_tail(r) == True{} : Bool},
      r1,
      pbytes => r2 => pair_elim(
        {M.batch_is_ok_then_32003_tail(r) == True{} : Bool},
        {False{} == True{} : Bool} -> {M.batch_all_32003(r) == True{} : Bool},
        {List.length(&2, M.BatchItemRes, r) == List.length(&2, Nat, sizes) : Nat}
        & {Nat.is_le(M.batch_ok_bytes(r), max_bytes) == True{} : Bool}
        & {M.batch_is_ok_then_32003_tail(r) == True{} : Bool},
        r2,
        ptail => _ => (plen, (pbytes, ptail)))))

# --- Law 11: All-Fitting Batch Has Zero Truncation ---

law rpc_pack_all_fit_go:
  for +sizes: List<&2, Nat>
  for +used: Nat
  for +max_bytes: Nat
  for h_fit: {Nat.is_le(Nat.add(used, M.sum_nat_list(sizes)), max_bytes) == True{} : Bool}
  {M.batch_all_ok(M.rpc_pack_batch_go(sizes, used, max_bytes, False{})) == True{} : Bool}
  & {M.batch_ok_bytes(M.rpc_pack_batch_go(sizes, used, max_bytes, False{})) == M.sum_nat_list(sizes) : Nat}

def rpc_pack_all_fit_go(sizes, used, max_bytes, h_fit):
  match sizes:
    case Nil{}:
      ({==}, {==})
    case +sz <> +rest:
      +srest = M.sum_nat_list(rest)
      e_assoc = Arith.add_assoc(used, sz, srest)
      h_fit_assoc = Equal.trans(Bool,
        Nat.is_le(Nat.add(Nat.add(used, sz), srest), max_bytes),
        Nat.is_le(Nat.add(used, Nat.add(sz, srest)), max_bytes),
        True{},
        cong(Nat, Bool, Nat.add(Nat.add(used, sz), srest), Nat.add(used, Nat.add(sz, srest)), x => Nat.is_le(x, max_bytes), e_assoc),
        h_fit)
      dup_k(Bool, Nat.is_le(Nat.add(Nat.add(used, sz), srest), max_bytes), True{},
        {M.batch_all_ok(M.rpc_pack_batch_branch(False{}, Nat.is_le(Nat.add(used, sz), max_bytes), sz, used, nu => ntr => M.rpc_pack_batch_go(rest, nu, max_bytes, ntr))) == True{} : Bool}
        & {M.batch_ok_bytes(M.rpc_pack_batch_branch(False{}, Nat.is_le(Nat.add(used, sz), max_bytes), sz, used, nu => ntr => M.rpc_pack_batch_go(rest, nu, max_bytes, ntr))) == Nat.add(sz, srest) : Nat},
        h_fit_assoc,
        hf1 => hf2 =>
          h_sz_fits = Arith.nat_le_trans(Nat.add(used, sz), Nat.add(Nat.add(used, sz), srest), max_bytes, Arith.nat_le_add_r(Nat.add(used, sz), srest), hf1)
          %Equal.sym(Bool, Nat.is_le(Nat.add(used, sz), max_bytes), True{}, h_sz_fits) :
            {M.batch_all_ok(M.rpc_pack_batch_branch(False{}, _, sz, used, nu => ntr => M.rpc_pack_batch_go(rest, nu, max_bytes, ntr))) == True{} : Bool}
            & {M.batch_ok_bytes(M.rpc_pack_batch_branch(False{}, _, sz, used, nu => ntr => M.rpc_pack_batch_go(rest, nu, max_bytes, ntr))) == Nat.add(sz, srest) : Nat}
          ih = rpc_pack_all_fit_go(rest, Nat.add(used, sz), max_bytes, hf2)
          pair_elim(
            {M.batch_all_ok(M.rpc_pack_batch_go(rest, Nat.add(used, sz), max_bytes, False{})) == True{} : Bool},
            {M.batch_ok_bytes(M.rpc_pack_batch_go(rest, Nat.add(used, sz), max_bytes, False{})) == srest : Nat},
            {M.batch_all_ok(M.rpc_pack_batch_go(rest, Nat.add(used, sz), max_bytes, False{})) == True{} : Bool}
            & {Nat.add(sz, M.batch_ok_bytes(M.rpc_pack_batch_go(rest, Nat.add(used, sz), max_bytes, False{}))) == Nat.add(sz, srest) : Nat},
            ih,
            pok => psum => (pok, cong(Nat, Nat, M.batch_ok_bytes(M.rpc_pack_batch_go(rest, Nat.add(used, sz), max_bytes, False{})), srest, x => Nat.add(sz, x), psum))))

# Law 11
def Laws.rpc_batch_all_fitting_no_truncation(sizes, max_bytes, h_fit):
  rpc_pack_all_fit_go(sizes, 0n, max_bytes, h_fit)

# --- Law 12: Batch Call Count Cap (`1..1,000`, `-32600`) ---

# Law 12
def Laws.rpc_batch_call_count_cap_enforced(count, max_calls):
  ({==},
   (h_gt =>
      h_not_le = nat_lt_not_le_bool(max_calls, count, h_gt)
      h_f = bool_and_false_r(Nat.is_lt(0n, count), Nat.is_le(count, max_calls), h_not_le)
      cong(Bool, M.RpcAdmStatus, Bool.and(Nat.is_lt(0n, count), Nat.is_le(count, max_calls)), False{}, c => M.pick_rpc_status(c, M.RpcOk{}, M.RpcErr32600{}), h_f),
    h_pos => h_le =>
      h_t = Arith.bool_and_intro(Nat.is_lt(0n, count), Nat.is_le(count, max_calls), h_pos, h_le)
      cong(Bool, M.RpcAdmStatus, Bool.and(Nat.is_lt(0n, count), Nat.is_le(count, max_calls)), True{}, c => M.pick_rpc_status(c, M.RpcOk{}, M.RpcErr32600{}), h_t)))

# --- Law 13 & Law 14: HTTP Concurrency Gate (`256`, `503` + `-32005`) ---

# Law 13
def Laws.rpc_concurrency_gate_rejects_above_256(in_flight, cap):
  (h_ge =>
     cong(Bool, M.GateRes, Nat.is_lt(in_flight, cap), False{}, c => M.http_gate_admit_step(c, in_flight), nat_le_not_lt_bool(cap, in_flight, h_ge)),
   (h_lt =>
      cong(Bool, M.GateRes, Nat.is_lt(in_flight, cap), True{}, c => M.http_gate_admit_step(c, in_flight), h_lt),
    {==}))

law gate_bounded_go:
  for c: Bool
  for +in_flight: Nat
  for +cap: Nat
  for hc: {Nat.is_lt(in_flight, cap) == c : Bool}
  for h_le: {Nat.is_le(in_flight, cap) == True{} : Bool}
  {Nat.is_le(M.gate_in_flight(M.http_gate_admit_step(c, in_flight)), cap) == True{} : Bool}

def gate_bounded_go(c, in_flight, cap, hc, h_le):
  match c:
    case True{}:
      nat_lt_implies_succ_le(in_flight, cap, hc)
    case False{}:
      h_le

# Law 14
def Laws.rpc_concurrency_gate_bounded_and_release_recovers(in_flight, cap):
  (h_le => gate_bounded_go(Nat.is_lt(in_flight, cap), in_flight, cap, {==}, h_le),
   h_lt =>
     %Equal.sym(Bool, Nat.is_lt(in_flight, cap), True{}, h_lt) :
       {M.http_gate_release(M.gate_in_flight(M.http_gate_admit_step(_, in_flight))) == in_flight : Nat}
     Arith.sub_zero_r(in_flight))

# --- Law 15: WebSocket Subscription Caps (`64`/conn, `4,096`/global) ---

# Law 15
def Laws.rpc_ws_subscription_caps_enforced(conn_subs, global_subs, conn_cap, global_cap):
  (h_cge =>
     h_cf = nat_le_not_lt_bool(conn_cap, conn_subs, h_cge)
     cong(Bool, M.WsSubRes, Nat.is_lt(conn_subs, conn_cap), False{}, c => M.ws_sub_admit_step(Bool.and(c, Nat.is_lt(global_subs, global_cap)), conn_subs, global_subs), h_cf),
   (h_gge =>
      h_gf = nat_le_not_lt_bool(global_cap, global_subs, h_gge)
      h_f = bool_and_false_r(Nat.is_lt(conn_subs, conn_cap), Nat.is_lt(global_subs, global_cap), h_gf)
      cong(Bool, M.WsSubRes, Bool.and(Nat.is_lt(conn_subs, conn_cap), Nat.is_lt(global_subs, global_cap)), False{}, c => M.ws_sub_admit_step(c, conn_subs, global_subs), h_f),
    h_clt => h_glt =>
      h_t = Arith.bool_and_intro(Nat.is_lt(conn_subs, conn_cap), Nat.is_lt(global_subs, global_cap), h_clt, h_glt)
      cong(Bool, M.WsSubRes, Bool.and(Nat.is_lt(conn_subs, conn_cap), Nat.is_lt(global_subs, global_cap)), True{}, c => M.ws_sub_admit_step(c, conn_subs, global_subs), h_t)))

# --- Law 16: End-to-End Story & Canonical Cap Constants ---

# Law 16
def Laws.selector_rpc_end_to_end_story_and_invariants():
  ({==}, ({==}, {==}))
