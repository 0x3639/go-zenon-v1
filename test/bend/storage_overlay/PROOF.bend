import Base
import ../common/arith.bend as Arith
import ./model.bend as M
import ./LAWS.bend as Laws

# Constructive proofs for all 24 Phase 1 laws in test/bend/storage_overlay/LAWS.bend.
# Zero @unsafe, zero ?TODO, strict left-to-right structural termination.

# =============================================================================
# Section 0: Shared Proof Combinators & Basic Nat/Bool Lemmas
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

law or_false_k:
  for a: Bool
  for b: Bool
  for -R: Type
  for h: {Bool.or(a, b) == False{} : Bool}
  ({a == False{} : Bool} -> {b == False{} : Bool} -> R) -> R

def or_false_k(a, b, R, h):
  match a:
    case True{}:
      Arith.absurd(({True{} == False{} : Bool} -> {b == False{} : Bool} -> R) -> R, Arith.bool_true_ne_false(h))
    case False{}:
      k => k({==}, h)

law or_false_elim_r:
  for a: Bool
  for b: Bool
  for h: {Bool.or(a, b) == False{} : Bool}
  {b == False{} : Bool}

def or_false_elim_r(a, b, h):
  match a:
    case True{}:
      Arith.absurd({b == False{} : Bool}, Arith.bool_true_ne_false(h))
    case False{}:
      h

def sym_t(-a: Bool, e: {a == True{} : Bool}) -> {True{} == a : Bool}:
  Equal.sym(Bool, a, True{}, e)

def sym_f(-a: Bool, e: {a == False{} : Bool}) -> {False{} == a : Bool}:
  Equal.sym(Bool, a, False{}, e)

def cong(-A: Type, -B: Type, -a: A, -b: A, -f: A -> B, e: {a == b : A}) -> {f(a) == f(b) : B}:
  %e : {f(a) == f(_) : B}
  {==}

law bool_or_intro_l:
  for a: Bool
  for b: Bool
  for ha: {a == True{} : Bool}
  {Bool.or(a, b) == True{} : Bool}

def bool_or_intro_l(a, b, ha):
  match a:
    case True{}:
      {==}
    case False{}:
      Arith.absurd({Bool.or(False{}, b) == True{} : Bool}, Arith.bool_false_ne_true(ha))

law bool_or_intro_r:
  for a: Bool
  for b: Bool
  for hb: {b == True{} : Bool}
  {Bool.or(a, b) == True{} : Bool}

def bool_or_intro_r(a, b, hb):
  match a:
    case True{}:
      {==}
    case False{}:
      hb

law bool_or_false_intro:
  for a: Bool
  for b: Bool
  for ha: {a == False{} : Bool}
  for hb: {b == False{} : Bool}
  {Bool.or(a, b) == False{} : Bool}

def bool_or_false_intro(a, b, ha, hb):
  match a:
    case True{}:
      Arith.absurd({Bool.or(True{}, b) == False{} : Bool}, Arith.bool_true_ne_false(ha))
    case False{}:
      hb

law bool_or_false_split:
  for a: Bool
  for b: Bool
  for h: {Bool.or(a, b) == False{} : Bool}
  {a == False{} : Bool} & {b == False{} : Bool}

def bool_or_false_split(a, b, h):
  match a:
    case True{}:
      Arith.absurd({True{} == False{} : Bool} & {b == False{} : Bool}, Arith.bool_true_ne_false(h))
    case False{}:
      ({==}, h)

law bool_and_false_l:
  for a: Bool
  for b: Bool
  for ha: {a == False{} : Bool}
  {Bool.and(a, b) == False{} : Bool}

def bool_and_false_l(a, b, ha):
  match a:
    case True{}:
      Arith.absurd({Bool.and(True{}, b) == False{} : Bool}, Arith.bool_true_ne_false(ha))
    case False{}:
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

law bool_not_true_eq_false:
  for b: Bool
  for h: {Bool.not(b) == True{} : Bool}
  {b == False{} : Bool}

def bool_not_true_eq_false(b, h):
  match b:
    case True{}:
      Arith.absurd({True{} == False{} : Bool}, Arith.bool_false_ne_true(h))
    case False{}:
      {==}

law bool_not_false_eq_true:
  for b: Bool
  for h: {Bool.not(b) == False{} : Bool}
  {b == True{} : Bool}

def bool_not_false_eq_true(b, h):
  match b:
    case True{}:
      {==}
    case False{}:
      Arith.absurd({False{} == True{} : Bool}, Arith.bool_true_ne_false(h))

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

law nat_eq_false_sym:
  for a: Nat
  for b: Nat
  for h: {Nat.is_eq(a, b) == False{} : Bool}
  {Nat.is_eq(b, a) == False{} : Bool}

def nat_eq_false_sym(a, b, h):
  Equal.trans(Bool, Nat.is_eq(b, a), Nat.is_eq(a, b), False{}, nat_eq_sym(b, a), h)

law nat_eq_false_of_lt:
  for a: Nat
  for b: Nat
  for h: {Nat.is_lt(a, b) == True{} : Bool}
  {Nat.is_eq(a, b) == False{} : Bool}

def nat_eq_false_of_lt(a, b, h):
  match a b:
    case 0n 0n:
      Arith.absurd({Nat.is_eq(0n, 0n) == False{} : Bool}, Arith.bool_false_ne_true(h))
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+ap 1n+bp:
      nat_eq_false_of_lt(ap, bp, h)

law nat_eq_false_of_gt:
  for +a: Nat
  for +b: Nat
  for h: {Nat.is_lt(b, a) == True{} : Bool}
  {Nat.is_eq(a, b) == False{} : Bool}

def nat_eq_false_of_gt(a, b, h):
  nat_eq_false_sym(b, a, nat_eq_false_of_lt(b, a, h))

law nat_lt_trans:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for h1: {Nat.is_lt(a, b) == True{} : Bool}
  for h2: {Nat.is_lt(b, c) == True{} : Bool}
  {Nat.is_lt(a, c) == True{} : Bool}

def nat_lt_trans(a, b, c, h1, h2):
  Arith.nat_lt_trans_le(a, b, c, h1, Arith.nat_lt_implies_le(b, c, h2))

law nat_lt_of_le_neq:
  for a: Nat
  for b: Nat
  for hle: {Nat.is_le(a, b) == True{} : Bool}
  for hne: {Nat.is_eq(a, b) == False{} : Bool}
  {Nat.is_lt(a, b) == True{} : Bool}

def nat_lt_of_le_neq(a, b, hle, hne):
  match a b:
    case 0n 0n:
      Arith.absurd({Nat.is_lt(0n, 0n) == True{} : Bool}, Arith.bool_true_ne_false(hne))
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      Arith.absurd({False{} == True{} : Bool}, Arith.bool_false_ne_true(hle))
    case 1n+ap 1n+bp:
      nat_lt_of_le_neq(ap, bp, hle, hne)

law nat_lt_swap_of_not_lt_neq:
  for +a: Nat
  for +b: Nat
  for hnlt: {Nat.is_lt(a, b) == False{} : Bool}
  for hne: {Nat.is_eq(a, b) == False{} : Bool}
  {Nat.is_lt(b, a) == True{} : Bool}

def nat_lt_swap_of_not_lt_neq(a, b, hnlt, hne):
  nat_lt_of_le_neq(b, a, Arith.nat_lt_false_implies_le(a, b, hnlt), nat_eq_false_sym(a, b, hne))

law nat_le_succ_false:
  for +h: Nat
  for +fin: Nat
  for hfin: {Nat.is_le(fin, h) == True{} : Bool}
  {Nat.is_le(1n+h, fin) == False{} : Bool}

def nat_le_succ_false(h, fin, hfin):
  Arith.nat_le_false_of_lt(fin, 1n+h, Arith.nat_le_trans_lt(fin, h, 1n+h, hfin, Arith.nat_lt_succ_self(h)))

law nat_eq_false_of_le_succ:
  for +ho: Nat
  for +h: Nat
  for hle: {Nat.is_le(ho, h) == True{} : Bool}
  {Nat.is_eq(1n+h, ho) == False{} : Bool}

def nat_eq_false_of_le_succ(ho, h, hle):
  nat_eq_false_of_gt(1n+h, ho, Arith.nat_le_trans_lt(ho, h, 1n+h, hle, Arith.nat_lt_succ_self(h)))

# =============================================================================
# Section 1: FlatOverlay Single-Pass Lookup & Tombstones (Laws 1-4)
# =============================================================================

law ov_lookup_cons_eq:
  for +k: Nat
  for ov: M.OvVal
  for es: List<&2, M.OvEntry>
  {M.ov_lookup(M.OE{k, ov} <> es, k) == Some{ov} : Maybe<&2, M.OvVal>}

def ov_lookup_cons_eq(k, ov, es):
  %sym_t(Nat.is_eq(k, k), Arith.nat_eq_refl(k)) : {M.pick_maybe_ov(_, ov, M.ov_lookup(es, k)) == Some{ov} : Maybe<&2, M.OvVal>}
  {==}

law ov_lookup_cons_neq:
  for +k1: Nat
  for +k2: Nat
  for ov: M.OvVal
  for es: List<&2, M.OvEntry>
  for hne: {Nat.is_eq(k1, k2) == False{} : Bool}
  {M.ov_lookup(M.OE{k1, ov} <> es, k2) == M.ov_lookup(es, k2) : Maybe<&2, M.OvVal>}

def ov_lookup_cons_neq(k1, k2, ov, es, hne):
  %sym_f(Nat.is_eq(k1, k2), hne) : {M.pick_maybe_ov(_, ov, M.ov_lookup(es, k2)) == M.ov_lookup(es, k2) : Maybe<&2, M.OvVal>}
  {==}

def Laws.overlay_get_put_same_key(st, k, v):
  match st:
    case M.Ov{base, hot, entries, _, _}:
      e = ov_lookup_cons_eq(k, M.OvPut{v}, entries)
      cong(Maybe<&2, M.OvVal>, Maybe<&2, Nat>,
        M.ov_lookup(M.OE{k, M.OvPut{v}} <> entries, k), Some{M.OvPut{v}},
        mo => M.overlay_get_dispatch(mo, hot, base, k), e)

def Laws.overlay_get_put_other_key(st, k1, k2, v, hne):
  match st:
    case M.Ov{base, hot, entries, _, _}:
      e = ov_lookup_cons_neq(k1, k2, M.OvPut{v}, entries, hne)
      cong(Maybe<&2, M.OvVal>, Maybe<&2, Nat>,
        M.ov_lookup(M.OE{k1, M.OvPut{v}} <> entries, k2), M.ov_lookup(entries, k2),
        mo => M.overlay_get_dispatch(mo, hot, base, k2), e)

def Laws.overlay_delete_hides_base(st, k):
  match st:
    case M.Ov{base, hot, entries, _, _}:
      e = ov_lookup_cons_eq(k, M.OvDel{}, entries)
      cong(Maybe<&2, M.OvVal>, Maybe<&2, Nat>,
        M.ov_lookup(M.OE{k, M.OvDel{}} <> entries, k), Some{M.OvDel{}},
        mo => M.overlay_get_dispatch(mo, hot, base, k), e)

law overlay_del_other_key:
  for +st: M.Overlay
  for +k: Nat
  for +other: Nat
  for hne: {Nat.is_eq(k, other) == False{} : Bool}
  {M.overlay_get(M.overlay_delete(st, k), other) == M.overlay_get(st, other) : Maybe<&2, Nat>}

def overlay_del_other_key(st, k, other, hne):
  match st:
    case M.Ov{base, hot, entries, _, _}:
      e = ov_lookup_cons_neq(k, other, M.OvDel{}, entries, hne)
      cong(Maybe<&2, M.OvVal>, Maybe<&2, Nat>,
        M.ov_lookup(M.OE{k, M.OvDel{}} <> entries, other), M.ov_lookup(entries, other),
        mo => M.overlay_get_dispatch(mo, hot, base, other), e)

def Laws.overlay_put_after_delete_restores(st, k, v, other):
  (Laws.overlay_get_put_same_key(M.overlay_delete(st, k), k, v),
   hne => overlay_del_other_key(st, k, other, hne))

# =============================================================================
# Section 2: FlatOverlay Undo Log & Checkpoints (Laws 5-8)
# =============================================================================

law ov_lookup_remove_eq_step:
  for hit: Bool
  for +ek: Nat
  for ov: M.OvVal
  for +k: Nat
  for rest: List<&2, M.OvEntry>
  for hhit: {Nat.is_eq(ek, k) == hit : Bool}
  for ih: {M.ov_lookup(M.ov_remove(rest, k), k) == None{} : Maybe<&2, M.OvVal>}
  {M.ov_lookup(M.ov_remove_keep(hit, M.OE{ek, ov}, M.ov_remove(rest, k)), k) == None{} : Maybe<&2, M.OvVal>}

def ov_lookup_remove_eq_step(hit, ek, ov, k, rest, hhit, ih):
  match hit:
    case True{}:
      ih
    case False{}:
      Equal.trans(Maybe<&2, M.OvVal>,
        M.ov_lookup(M.OE{ek, ov} <> M.ov_remove(rest, k), k),
        M.ov_lookup(M.ov_remove(rest, k), k),
        None{},
        ov_lookup_cons_neq(ek, k, ov, M.ov_remove(rest, k), hhit),
        ih)

law ov_lookup_remove_eq:
  for es: List<&2, M.OvEntry>
  for +k: Nat
  {M.ov_lookup(M.ov_remove(es, k), k) == None{} : Maybe<&2, M.OvVal>}

def ov_lookup_remove_eq(es, k):
  match es:
    case Nil{}:
      {==}
    case M.OE{+ek, ov} <> +rest:
      ov_lookup_remove_eq_step(Nat.is_eq(ek, k), ek, ov, k, rest, {==}, ov_lookup_remove_eq(rest, k))

law ov_lookup_remove_neq_step:
  for hit: Bool
  for +ek: Nat
  for ov: M.OvVal
  for +k1: Nat
  for +k2: Nat
  for rest: List<&2, M.OvEntry>
  for hne: {Nat.is_eq(k1, k2) == False{} : Bool}
  for hhit: {Nat.is_eq(ek, k1) == hit : Bool}
  for ih: {M.ov_lookup(M.ov_remove(rest, k1), k2) == M.ov_lookup(rest, k2) : Maybe<&2, M.OvVal>}
  {M.ov_lookup(M.ov_remove_keep(hit, M.OE{ek, ov}, M.ov_remove(rest, k1)), k2) ==
   M.ov_lookup(M.OE{ek, ov} <> rest, k2) : Maybe<&2, M.OvVal>}

def ov_lookup_remove_neq_step(hit, ek, ov, k1, k2, rest, hne, hhit, ih):
  match hit:
    case True{}:
      ek_eq = Arith.nat_eq_to_equal(ek, k1, hhit)
      ek_ne_k2 = Equal.trans(Bool, Nat.is_eq(ek, k2), Nat.is_eq(k1, k2), False{},
        cong(Nat, Bool, ek, k1, x => Nat.is_eq(x, k2), ek_eq), hne)
      Equal.trans(Maybe<&2, M.OvVal>,
        M.ov_lookup(M.ov_remove(rest, k1), k2),
        M.ov_lookup(rest, k2),
        M.ov_lookup(M.OE{ek, ov} <> rest, k2),
        ih,
        Equal.sym(Maybe<&2, M.OvVal>, M.ov_lookup(M.OE{ek, ov} <> rest, k2), M.ov_lookup(rest, k2),
          ov_lookup_cons_neq(ek, k2, ov, rest, ek_ne_k2)))
    case False{}:
      cong(Maybe<&2, M.OvVal>, Maybe<&2, M.OvVal>,
        M.ov_lookup(M.ov_remove(rest, k1), k2), M.ov_lookup(rest, k2),
        fb => M.pick_maybe_ov(Nat.is_eq(ek, k2), ov, fb), ih)

law ov_lookup_remove_neq:
  for es: List<&2, M.OvEntry>
  for +k1: Nat
  for +k2: Nat
  for hne: {Nat.is_eq(k1, k2) == False{} : Bool}
  {M.ov_lookup(M.ov_remove(es, k1), k2) == M.ov_lookup(es, k2) : Maybe<&2, M.OvVal>}

def ov_lookup_remove_neq(es, k1, k2, hne):
  match es:
    case Nil{}:
      {==}
    case M.OE{+ek, +ov} <> +rest:
      dup_k(Bool, Nat.is_eq(k1, k2), False{},
        {M.ov_lookup(M.ov_remove(M.OE{ek, ov} <> rest, k1), k2) == M.ov_lookup(M.OE{ek, ov} <> rest, k2) : Maybe<&2, M.OvVal>}, hne)(h1 => h2 =>
          ov_lookup_remove_neq_step(Nat.is_eq(ek, k1), ek, ov, k1, k2, rest, h1, {==},
            ov_lookup_remove_neq(rest, k1, k2, h2)))

law ov_lookup_restore_same:
  for es: List<&2, M.OvEntry>
  for +k: Nat
  for prev: Maybe<&2, M.OvVal>
  {M.ov_lookup(M.ov_restore(es, k, prev), k) == prev : Maybe<&2, M.OvVal>}

def ov_lookup_restore_same(es, k, prev):
  match prev:
    case None{}:
      ov_lookup_remove_eq(es, k)
    case Some{ov}:
      ov_lookup_cons_eq(k, ov, M.ov_remove(es, k))

law ov_lookup_restore_other:
  for +es: List<&2, M.OvEntry>
  for +k1: Nat
  for +k2: Nat
  for prev: Maybe<&2, M.OvVal>
  for hne: {Nat.is_eq(k1, k2) == False{} : Bool}
  {M.ov_lookup(M.ov_restore(es, k1, prev), k2) == M.ov_lookup(es, k2) : Maybe<&2, M.OvVal>}

def ov_lookup_restore_other(es, k1, k2, prev, hne):
  match prev:
    case None{}:
      ov_lookup_remove_neq(es, k1, k2, hne)
    case Some{ov}:
      dup_k(Bool, Nat.is_eq(k1, k2), False{},
        {M.ov_lookup(M.OE{k1, ov} <> M.ov_remove(es, k1), k2) == M.ov_lookup(es, k2) : Maybe<&2, M.OvVal>}, hne)(
        h1 => h2 =>
          Equal.trans(Maybe<&2, M.OvVal>,
            M.ov_lookup(M.OE{k1, ov} <> M.ov_remove(es, k1), k2),
            M.ov_lookup(M.ov_remove(es, k1), k2),
            M.ov_lookup(es, k2),
            ov_lookup_cons_neq(k1, k2, ov, M.ov_remove(es, k1), h1),
            ov_lookup_remove_neq(es, k1, k2, h2)))

law ov_lookup_restore_after_cons_go:
  for eqb: Bool
  for +es: List<&2, M.OvEntry>
  for +k: Nat
  for +ov: M.OvVal
  for +q: Nat
  for heq: {Nat.is_eq(k, q) == eqb : Bool}
  {M.ov_lookup(M.ov_restore(M.OE{k, ov} <> es, k, M.ov_lookup(es, k)), q) ==
   M.ov_lookup(es, q) : Maybe<&2, M.OvVal>}

def ov_lookup_restore_after_cons_go(eqb, es, k, ov, q, heq):
  match eqb:
    case True{}:
      kq = Arith.nat_eq_to_equal(k, q, heq)
      %kq : {M.ov_lookup(M.ov_restore(M.OE{k, ov} <> es, k, M.ov_lookup(es, k)), _) == M.ov_lookup(es, _) : Maybe<&2, M.OvVal>}
      ov_lookup_restore_same(M.OE{k, ov} <> es, k, M.ov_lookup(es, k))
    case False{}:
      dup_k(Bool, Nat.is_eq(k, q), False{},
        {M.ov_lookup(M.ov_restore(M.OE{k, ov} <> es, k, M.ov_lookup(es, k)), q) == M.ov_lookup(es, q) : Maybe<&2, M.OvVal>}, heq)(
        h1 => h2 =>
          Equal.trans(Maybe<&2, M.OvVal>,
            M.ov_lookup(M.ov_restore(M.OE{k, ov} <> es, k, M.ov_lookup(es, k)), q),
            M.ov_lookup(M.OE{k, ov} <> es, q),
            M.ov_lookup(es, q),
            ov_lookup_restore_other(M.OE{k, ov} <> es, k, q, M.ov_lookup(es, k), h1),
            ov_lookup_cons_neq(k, q, ov, es, h2)))

law ov_lookup_restore_after_cons:
  for +es: List<&2, M.OvEntry>
  for +k: Nat
  for +ov: M.OvVal
  for +q: Nat
  {M.ov_lookup(M.ov_restore(M.OE{k, ov} <> es, k, M.ov_lookup(es, k)), q) ==
   M.ov_lookup(es, q) : Maybe<&2, M.OvVal>}

def ov_lookup_restore_after_cons(es, k, ov, q):
  ov_lookup_restore_after_cons_go(Nat.is_eq(k, q), es, k, ov, q, {==})

law ov_restore_ext_pt_go:
  for eqb: Bool
  for +e1: List<&2, M.OvEntry>
  for +e2: List<&2, M.OvEntry>
  for +k: Nat
  for +prev: Maybe<&2, M.OvVal>
  for +q: Nat
  for heq: {Nat.is_eq(k, q) == eqb : Bool}
  for h: {M.ov_lookup(e1, q) == M.ov_lookup(e2, q) : Maybe<&2, M.OvVal>}
  {M.ov_lookup(M.ov_restore(e1, k, prev), q) == M.ov_lookup(M.ov_restore(e2, k, prev), q) : Maybe<&2, M.OvVal>}

def ov_restore_ext_pt_go(eqb, e1, e2, k, prev, q, heq, h):
  match eqb:
    case True{}:
      kq = Arith.nat_eq_to_equal(k, q, heq)
      %kq : {M.ov_lookup(M.ov_restore(e1, k, prev), _) == M.ov_lookup(M.ov_restore(e2, k, prev), _) : Maybe<&2, M.OvVal>}
      Equal.trans(Maybe<&2, M.OvVal>,
        M.ov_lookup(M.ov_restore(e1, k, prev), k),
        prev,
        M.ov_lookup(M.ov_restore(e2, k, prev), k),
        ov_lookup_restore_same(e1, k, prev),
        Equal.sym(Maybe<&2, M.OvVal>, M.ov_lookup(M.ov_restore(e2, k, prev), k), prev,
          ov_lookup_restore_same(e2, k, prev)))
    case False{}:
      dup_k(Bool, Nat.is_eq(k, q), False{},
        {M.ov_lookup(M.ov_restore(e1, k, prev), q) == M.ov_lookup(M.ov_restore(e2, k, prev), q) : Maybe<&2, M.OvVal>}, heq)(
        h1 => h2 =>
          Equal.trans(Maybe<&2, M.OvVal>,
            M.ov_lookup(M.ov_restore(e1, k, prev), q),
            M.ov_lookup(e1, q),
            M.ov_lookup(M.ov_restore(e2, k, prev), q),
            ov_lookup_restore_other(e1, k, q, prev, h1),
            Equal.trans(Maybe<&2, M.OvVal>,
              M.ov_lookup(e1, q),
              M.ov_lookup(e2, q),
              M.ov_lookup(M.ov_restore(e2, k, prev), q),
              h,
              Equal.sym(Maybe<&2, M.OvVal>, M.ov_lookup(M.ov_restore(e2, k, prev), q), M.ov_lookup(e2, q),
                ov_lookup_restore_other(e2, k, q, prev, h2)))))

law rewind_undo_ext_pt:
  for n: Nat
  for +e1: List<&2, M.OvEntry>
  for +e2: List<&2, M.OvEntry>
  for u: List<&2, M.UndoEntry>
  for +q: Nat
  for h: {M.ov_lookup(e1, q) == M.ov_lookup(e2, q) : Maybe<&2, M.OvVal>}
  {M.ov_lookup(M.rw_entries(M.rewind_undo(n, e1, u)), q) ==
   M.ov_lookup(M.rw_entries(M.rewind_undo(n, e2, u)), q) : Maybe<&2, M.OvVal>}

def rewind_undo_ext_pt(n, e1, e2, u, q, h):
  match n u:
    case 0n _:
      h
    case 1n+_ Nil{}:
      h
    case 1n+np M.Undo{+k, +prev} <> urest:
      rewind_undo_ext_pt(np, M.ov_restore(e1, k, prev), M.ov_restore(e2, k, prev), urest, q,
        ov_restore_ext_pt_go(Nat.is_eq(k, q), e1, e2, k, prev, q, {==}, h))

law reset_ops_get_inv:
  for ops: List<&2, M.OvOp>
  for +b: List<&2, M.KVEntry>
  for +h: List<&2, M.KVEntry>
  for +e: List<&2, M.OvEntry>
  for +u: List<&2, M.UndoEntry>
  for +d: Nat
  for cps: List<&2, Nat>
  for +q: Nat
  {M.overlay_get(M.overlay_reset(M.apply_overlay_ops(ops, M.Ov{b, h, e, u, d <> cps})), q) ==
   M.overlay_get_dispatch(M.ov_lookup(M.rw_entries(M.rewind_undo(d, e, u)), q), h, b, q) : Maybe<&2, Nat>}

def reset_ops_get_inv(ops, b, h, e, u, d, cps, q):
  match ops:
    case Nil{}:
      {==}
    case M.OpPut{+ko, +vo} <> rest:
      ih = reset_ops_get_inv(rest, b, h,
        M.OE{ko, M.OvPut{vo}} <> e,
        M.Undo{ko, M.ov_lookup(e, ko)} <> u,
        1n+d, cps, q)
      step = cong(Maybe<&2, M.OvVal>, Maybe<&2, Nat>,
        M.ov_lookup(M.rw_entries(M.rewind_undo(d, M.ov_restore(M.OE{ko, M.OvPut{vo}} <> e, ko, M.ov_lookup(e, ko)), u)), q),
        M.ov_lookup(M.rw_entries(M.rewind_undo(d, e, u)), q),
        mo => M.overlay_get_dispatch(mo, h, b, q),
        rewind_undo_ext_pt(d, M.ov_restore(M.OE{ko, M.OvPut{vo}} <> e, ko, M.ov_lookup(e, ko)), e, u, q,
          ov_lookup_restore_after_cons(e, ko, M.OvPut{vo}, q)))
      Equal.trans(Maybe<&2, Nat>,
        M.overlay_get(M.overlay_reset(M.apply_overlay_ops(rest,
          M.Ov{b, h, M.OE{ko, M.OvPut{vo}} <> e, M.Undo{ko, M.ov_lookup(e, ko)} <> u, (1n+d) <> cps})), q),
        M.overlay_get_dispatch(M.ov_lookup(M.rw_entries(M.rewind_undo(d, M.ov_restore(M.OE{ko, M.OvPut{vo}} <> e, ko, M.ov_lookup(e, ko)), u)), q), h, b, q),
        M.overlay_get_dispatch(M.ov_lookup(M.rw_entries(M.rewind_undo(d, e, u)), q), h, b, q),
        ih, step)
    case M.OpDel{+ko} <> rest:
      ih = reset_ops_get_inv(rest, b, h,
        M.OE{ko, M.OvDel{}} <> e,
        M.Undo{ko, M.ov_lookup(e, ko)} <> u,
        1n+d, cps, q)
      step = cong(Maybe<&2, M.OvVal>, Maybe<&2, Nat>,
        M.ov_lookup(M.rw_entries(M.rewind_undo(d, M.ov_restore(M.OE{ko, M.OvDel{}} <> e, ko, M.ov_lookup(e, ko)), u)), q),
        M.ov_lookup(M.rw_entries(M.rewind_undo(d, e, u)), q),
        mo => M.overlay_get_dispatch(mo, h, b, q),
        rewind_undo_ext_pt(d, M.ov_restore(M.OE{ko, M.OvDel{}} <> e, ko, M.ov_lookup(e, ko)), e, u, q,
          ov_lookup_restore_after_cons(e, ko, M.OvDel{}, q)))
      Equal.trans(Maybe<&2, Nat>,
        M.overlay_get(M.overlay_reset(M.apply_overlay_ops(rest,
          M.Ov{b, h, M.OE{ko, M.OvDel{}} <> e, M.Undo{ko, M.ov_lookup(e, ko)} <> u, (1n+d) <> cps})), q),
        M.overlay_get_dispatch(M.ov_lookup(M.rw_entries(M.rewind_undo(d, M.ov_restore(M.OE{ko, M.OvDel{}} <> e, ko, M.ov_lookup(e, ko)), u)), q), h, b, q),
        M.overlay_get_dispatch(M.ov_lookup(M.rw_entries(M.rewind_undo(d, e, u)), q), h, b, q),
        ih, step)

def Laws.save_reset_restores_exact_state(st, ops, k):
  match st:
    case M.Ov{b, h, e, u, cps}:
      reset_ops_get_inv(ops, b, h, e, u, 0n, cps, k)

law done_ops_get_inv:
  for ops: List<&2, M.OvOp>
  for +b: List<&2, M.KVEntry>
  for +h: List<&2, M.KVEntry>
  for +e: List<&2, M.OvEntry>
  for +u: List<&2, M.UndoEntry>
  for +d: Nat
  for cps1: List<&2, Nat>
  for cps2: List<&2, Nat>
  for +q: Nat
  {M.overlay_get(M.overlay_done(M.apply_overlay_ops(ops, M.Ov{b, h, e, u, d <> cps1})), q) ==
   M.overlay_get(M.apply_overlay_ops(ops, M.Ov{b, h, e, u, cps2}), q) : Maybe<&2, Nat>}

def done_ops_get_inv(ops, b, h, e, u, d, cps1, cps2, q):
  match ops:
    case Nil{}:
      {==}
    case M.OpPut{+ko, vo} <> rest:
      done_ops_get_inv(rest, b, h,
        M.OE{ko, M.OvPut{vo}} <> e,
        M.Undo{ko, M.ov_lookup(e, ko)} <> u,
        1n+d, cps1, M.bump_checkpoint(cps2), q)
    case M.OpDel{+ko} <> rest:
      done_ops_get_inv(rest, b, h,
        M.OE{ko, M.OvDel{}} <> e,
        M.Undo{ko, M.ov_lookup(e, ko)} <> u,
        1n+d, cps1, M.bump_checkpoint(cps2), q)

def Laws.save_done_commits_exact_writes(st, ops, k):
  match st:
    case M.Ov{b, h, e, u, +cps}:
      done_ops_get_inv(ops, b, h, e, u, 0n, cps, cps, k)

law reset_nil_cps_inv:
  for ops: List<&2, M.OvOp>
  for +b: List<&2, M.KVEntry>
  for +h: List<&2, M.KVEntry>
  for +e: List<&2, M.OvEntry>
  for +u: List<&2, M.UndoEntry>
  {M.overlay_reset(M.apply_overlay_ops(ops, M.Ov{b, h, e, u, Nil{}})) ==
   M.apply_overlay_ops(ops, M.Ov{b, h, e, u, Nil{}}) : M.Overlay}

def reset_nil_cps_inv(ops, b, h, e, u):
  match ops:
    case Nil{}:
      {==}
    case M.OpPut{+ko, vo} <> rest:
      reset_nil_cps_inv(rest, b, h,
        M.OE{ko, M.OvPut{vo}} <> e,
        M.Undo{ko, M.ov_lookup(e, ko)} <> u)
    case M.OpDel{+ko} <> rest:
      reset_nil_cps_inv(rest, b, h,
        M.OE{ko, M.OvDel{}} <> e,
        M.Undo{ko, M.ov_lookup(e, ko)} <> u)

def Laws.reset_without_save_is_noop(base, hot, ops):
  reset_nil_cps_inv(ops, base, hot, Nil{}, Nil{})

law ops_get_cps_irrel:
  for ops: List<&2, M.OvOp>
  for +b: List<&2, M.KVEntry>
  for +h: List<&2, M.KVEntry>
  for +e: List<&2, M.OvEntry>
  for +u: List<&2, M.UndoEntry>
  for cps1: List<&2, Nat>
  for cps2: List<&2, Nat>
  for +q: Nat
  {M.overlay_get(M.apply_overlay_ops(ops, M.Ov{b, h, e, u, cps1}), q) ==
   M.overlay_get(M.apply_overlay_ops(ops, M.Ov{b, h, e, u, cps2}), q) : Maybe<&2, Nat>}

def ops_get_cps_irrel(ops, b, h, e, u, cps1, cps2, q):
  match ops:
    case Nil{}:
      {==}
    case M.OpPut{+ko, vo} <> rest:
      ops_get_cps_irrel(rest, b, h,
        M.OE{ko, M.OvPut{vo}} <> e,
        M.Undo{ko, M.ov_lookup(e, ko)} <> u,
        M.bump_checkpoint(cps1), M.bump_checkpoint(cps2), q)
    case M.OpDel{+ko} <> rest:
      ops_get_cps_irrel(rest, b, h,
        M.OE{ko, M.OvDel{}} <> e,
        M.Undo{ko, M.ov_lookup(e, ko)} <> u,
        M.bump_checkpoint(cps1), M.bump_checkpoint(cps2), q)

def Laws.nested_save_reset_preserves_outer_writes(st, ops1, ops2, k):
  match st:
    case M.Ov{+b, +h, +e, +u, +cps}:
      +mid = M.apply_overlay_ops(ops1, M.overlay_save(M.Ov{b, h, e, u, cps}))
      e1 = Laws.save_reset_restores_exact_state(mid, ops2, k)
      e2 = ops_get_cps_irrel(ops1, b, h, e, u, 0n <> cps, cps, k)
      Equal.trans(Maybe<&2, Nat>,
        M.overlay_get(M.overlay_reset(M.apply_overlay_ops(ops2, M.overlay_save(mid))), k),
        M.overlay_get(mid, k),
        M.overlay_get(M.apply_overlay_ops(ops1, M.Ov{b, h, e, u, cps}), k),
        e1, e2)

# =============================================================================
# Section 3: Canonical Sorted Patch, Deduplication & SetFrontier (Laws 9-12)
# =============================================================================

def patch_no_dups(p: List<&2, M.PatchEntry>) -> Bool:
  match p:
    case Nil{}:
      True{}
    case e <> +rest:
      Bool.and(Bool.not(M.patch_has_key(rest, M.pe_key(e))), patch_no_dups(rest))

law nat_eq_false_of_mem_diff_go:
  for eqb: Bool
  for +seen: List<&2, Nat>
  for +ek: Nat
  for +k: Nat
  for heq: {Nat.is_eq(ek, k) == eqb : Bool}
  for hmem: {M.nat_mem(seen, k) == True{} : Bool}
  for hnot: {M.nat_mem(seen, ek) == False{} : Bool}
  {eqb == False{} : Bool}

def nat_eq_false_of_mem_diff_go(eqb, seen, ek, k, heq, hmem, hnot):
  match eqb:
    case False{}:
      {==}
    case True{}:
      ek_eq = Arith.nat_eq_to_equal(ek, k, heq)
      hcontra = Equal.trans(Bool, True{}, M.nat_mem(seen, k), False{},
        Equal.sym(Bool, M.nat_mem(seen, k), True{}, hmem),
        Equal.trans(Bool, M.nat_mem(seen, k), M.nat_mem(seen, ek), False{},
          cong(Nat, Bool, k, ek, x => M.nat_mem(seen, x), Equal.sym(Nat, ek, k, ek_eq)),
          hnot))
      Arith.absurd({True{} == False{} : Bool}, Arith.bool_true_ne_false(hcontra))

law nat_eq_false_of_mem_diff:
  for +seen: List<&2, Nat>
  for +ek: Nat
  for +k: Nat
  for hmem: {M.nat_mem(seen, k) == True{} : Bool}
  for hnot: {M.nat_mem(seen, ek) == False{} : Bool}
  {Nat.is_eq(ek, k) == False{} : Bool}

def nat_eq_false_of_mem_diff(seen, ek, k, hmem, hnot):
  nat_eq_false_of_mem_diff_go(Nat.is_eq(ek, k), seen, ek, k, {==}, hmem, hnot)

law pe_key_ov_entry:
  for k: Nat
  for ov: M.OvVal
  {M.pe_key(M.ov_entry_to_patch(M.OE{k, ov})) == k : Nat}

def pe_key_ov_entry(k, ov):
  match ov:
    case M.OvPut{_}:
      {==}
    case M.OvDel{}:
      {==}

law dedup_seen_absent_go:
  for hit: Bool
  for +ek: Nat
  for +ov: M.OvVal
  for +seen: List<&2, Nat>
  for +rest: List<&2, M.OvEntry>
  for +k: Nat
  for hmem: {M.nat_mem(seen, k) == True{} : Bool}
  for hhit: {M.nat_mem(seen, ek) == hit : Bool}
  for ih: (@+s: List<&2, Nat> -> {M.nat_mem(s, k) == True{} : Bool} ->
           {M.patch_has_key(M.ov_entries_dedup_go(rest, s), k) == False{} : Bool})
  {M.patch_has_key(
     M.ov_entries_dedup_step(hit, M.ov_entry_to_patch(M.OE{ek, ov}), ek, seen,
       s => M.ov_entries_dedup_go(rest, s)), k) == False{} : Bool}

def dedup_seen_absent_go(hit, ek, ov, seen, rest, k, hmem, hhit, ih):
  match hit:
    case True{}:
      ih(seen, hmem)
    case False{}:
      dup_k(Bool, M.nat_mem(seen, k), True{},
        {M.patch_has_key(M.ov_entry_to_patch(M.OE{ek, ov}) <> M.ov_entries_dedup_go(rest, ek <> seen), k) == False{} : Bool},
        hmem)(hm1 => hm2 =>
          hne = nat_eq_false_of_mem_diff(seen, ek, k, hm1, hhit)
          hpk = Equal.trans(Bool,
            Nat.is_eq(M.pe_key(M.ov_entry_to_patch(M.OE{ek, ov})), k),
            Nat.is_eq(ek, k),
            False{},
            cong(Nat, Bool, M.pe_key(M.ov_entry_to_patch(M.OE{ek, ov})), ek,
              x => Nat.is_eq(x, k), pe_key_ov_entry(ek, ov)),
            hne)
          htail = ih(ek <> seen, bool_or_intro_r(Nat.is_eq(ek, k), M.nat_mem(seen, k), hm2))
          bool_or_false_intro(
            Nat.is_eq(M.pe_key(M.ov_entry_to_patch(M.OE{ek, ov})), k),
            M.patch_has_key(M.ov_entries_dedup_go(rest, ek <> seen), k),
            hpk, htail))

law dedup_seen_absent:
  for es: List<&2, M.OvEntry>
  for +seen: List<&2, Nat>
  for +k: Nat
  for hmem: {M.nat_mem(seen, k) == True{} : Bool}
  {M.patch_has_key(M.ov_entries_dedup_go(es, seen), k) == False{} : Bool}

def dedup_seen_absent(es, seen, k, hmem):
  match es:
    case Nil{}:
      {==}
    case M.OE{+ek, +ov} <> +rest:
      dedup_seen_absent_go(M.nat_mem(seen, ek), ek, ov, seen, rest, k, hmem, {==},
        s => hm => dedup_seen_absent(rest, s, k, hm))

law dedup_no_dups_go:
  for hit: Bool
  for +ek: Nat
  for +ov: M.OvVal
  for +seen: List<&2, Nat>
  for +rest: List<&2, M.OvEntry>
  for ih: (@+s: List<&2, Nat> -> {patch_no_dups(M.ov_entries_dedup_go(rest, s)) == True{} : Bool})
  {patch_no_dups(
     M.ov_entries_dedup_step(hit, M.ov_entry_to_patch(M.OE{ek, ov}), ek, seen,
       s => M.ov_entries_dedup_go(rest, s))) == True{} : Bool}

def dedup_no_dups_go(hit, ek, ov, seen, rest, ih):
  match hit:
    case True{}:
      ih(seen)
    case False{}:
      hmem = bool_or_intro_l(Nat.is_eq(ek, ek), M.nat_mem(seen, ek), Arith.nat_eq_refl(ek))
      habs_ek = dedup_seen_absent(rest, ek <> seen, ek, hmem)
      habs = Equal.trans(Bool,
        M.patch_has_key(M.ov_entries_dedup_go(rest, ek <> seen), M.pe_key(M.ov_entry_to_patch(M.OE{ek, ov}))),
        M.patch_has_key(M.ov_entries_dedup_go(rest, ek <> seen), ek),
        False{},
        cong(Nat, Bool, M.pe_key(M.ov_entry_to_patch(M.OE{ek, ov})), ek,
          x => M.patch_has_key(M.ov_entries_dedup_go(rest, ek <> seen), x),
          pe_key_ov_entry(ek, ov)),
        habs_ek)
      hnot = cong(Bool, Bool,
        M.patch_has_key(M.ov_entries_dedup_go(rest, ek <> seen), M.pe_key(M.ov_entry_to_patch(M.OE{ek, ov}))),
        False{},
        b => Bool.not(b), habs)
      Arith.bool_and_intro(
        Bool.not(M.patch_has_key(M.ov_entries_dedup_go(rest, ek <> seen), M.pe_key(M.ov_entry_to_patch(M.OE{ek, ov})))),
        patch_no_dups(M.ov_entries_dedup_go(rest, ek <> seen)),
        hnot, ih(ek <> seen))

law dedup_no_dups:
  for es: List<&2, M.OvEntry>
  for +seen: List<&2, Nat>
  {patch_no_dups(M.ov_entries_dedup_go(es, seen)) == True{} : Bool}

def dedup_no_dups(es, seen):
  match es:
    case Nil{}:
      {==}
    case M.OE{+ek, +ov} <> +rest:
      dedup_no_dups_go(M.nat_mem(seen, ek), ek, ov, seen, rest, s => dedup_no_dups(rest, s))

law patch_all_gt_weaken:
  for ps: List<&2, M.PatchEntry>
  for +a: Nat
  for +b: Nat
  for hlt: {Nat.is_lt(a, b) == True{} : Bool}
  for hgt: {M.patch_all_gt(ps, b) == True{} : Bool}
  {M.patch_all_gt(ps, a) == True{} : Bool}

def patch_all_gt_weaken(ps, a, b, hlt, hgt):
  match ps:
    case Nil{}:
      {==}
    case +e <> +rest:
      and_k(Nat.is_lt(b, M.pe_key(e)), M.patch_all_gt(rest, b),
        {M.patch_all_gt(e <> rest, a) == True{} : Bool}, hgt)(h1 => h2 =>
          dup_k(Bool, Nat.is_lt(a, b), True{},
            {M.patch_all_gt(e <> rest, a) == True{} : Bool}, hlt)(hlt1 => hlt2 =>
              Arith.bool_and_intro(Nat.is_lt(a, M.pe_key(e)), M.patch_all_gt(rest, a),
                nat_lt_trans(a, b, M.pe_key(e), hlt1, h1),
                patch_all_gt_weaken(rest, a, b, hlt2, h2))))

law insert_preserves_all_gt_step:
  for lt: Bool
  for +e: M.PatchEntry
  for +h: M.PatchEntry
  for +t: List<&2, M.PatchEntry>
  for +bound: Nat
  for hlt_e: {Nat.is_lt(bound, M.pe_key(e)) == True{} : Bool}
  for hlt_h: {Nat.is_lt(bound, M.pe_key(h)) == True{} : Bool}
  for hgt_t: {M.patch_all_gt(t, bound) == True{} : Bool}
  for ih: {M.patch_all_gt(M.insert_patch_entry(t, e), bound) == True{} : Bool}
  {M.patch_all_gt(M.insert_patch_step(lt, e, h, t, M.insert_patch_entry(t, e)), bound) == True{} : Bool}

def insert_preserves_all_gt_step(lt, e, h, t, bound, hlt_e, hlt_h, hgt_t, ih):
  match lt:
    case True{}:
      Arith.bool_and_intro(Nat.is_lt(bound, M.pe_key(e)),
        Bool.and(Nat.is_lt(bound, M.pe_key(h)), M.patch_all_gt(t, bound)),
        hlt_e, Arith.bool_and_intro(Nat.is_lt(bound, M.pe_key(h)), M.patch_all_gt(t, bound), hlt_h, hgt_t))
    case False{}:
      Arith.bool_and_intro(Nat.is_lt(bound, M.pe_key(h)), M.patch_all_gt(M.insert_patch_entry(t, e), bound),
        hlt_h, ih)

law insert_preserves_all_gt:
  for ps: List<&2, M.PatchEntry>
  for +e: M.PatchEntry
  for +bound: Nat
  for hlt_e: {Nat.is_lt(bound, M.pe_key(e)) == True{} : Bool}
  for hgt: {M.patch_all_gt(ps, bound) == True{} : Bool}
  {M.patch_all_gt(M.insert_patch_entry(ps, e), bound) == True{} : Bool}

def insert_preserves_all_gt(ps, e, bound, hlt_e, hgt):
  match ps:
    case Nil{}:
      Arith.bool_and_intro(Nat.is_lt(bound, M.pe_key(e)), True{}, hlt_e, {==})
    case +h <> +t:
      and_k(Nat.is_lt(bound, M.pe_key(h)), M.patch_all_gt(t, bound),
        {M.patch_all_gt(M.insert_patch_entry(h <> t, e), bound) == True{} : Bool}, hgt)(h1 => h2 =>
          dup_k(Bool, Nat.is_lt(bound, M.pe_key(e)), True{},
            {M.patch_all_gt(M.insert_patch_entry(h <> t, e), bound) == True{} : Bool}, hlt_e)(he1 => he2 =>
              dup_k(Bool, M.patch_all_gt(t, bound), True{},
                {M.patch_all_gt(M.insert_patch_entry(h <> t, e), bound) == True{} : Bool}, h2)(ht1 => ht2 =>
                  insert_preserves_all_gt_step(Nat.is_lt(M.pe_key(e), M.pe_key(h)), e, h, t, bound,
                    he1, h1, ht1, insert_preserves_all_gt(t, e, bound, he2, ht2)))))

law insert_preserves_sorted_step:
  for lt: Bool
  for +e: M.PatchEntry
  for +h: M.PatchEntry
  for +t: List<&2, M.PatchEntry>
  for hlt_eq: {Nat.is_lt(M.pe_key(e), M.pe_key(h)) == lt : Bool}
  for hgt_t: {M.patch_all_gt(t, M.pe_key(h)) == True{} : Bool}
  for hs_t: {M.patch_is_strictly_sorted(t) == True{} : Bool}
  for hne_h: {Nat.is_eq(M.pe_key(h), M.pe_key(e)) == False{} : Bool}
  for ih: {M.patch_is_strictly_sorted(M.insert_patch_entry(t, e)) == True{} : Bool}
  {M.patch_is_strictly_sorted(M.insert_patch_step(lt, e, h, t, M.insert_patch_entry(t, e))) == True{} : Bool}

def insert_preserves_sorted_step(lt, e, h, t, hlt_eq, hgt_t, hs_t, hne_h, ih):
  match lt:
    case True{}:
      dup_k(Bool, Nat.is_lt(M.pe_key(e), M.pe_key(h)), True{},
        {M.patch_is_strictly_sorted(e <> h <> t) == True{} : Bool}, hlt_eq)(h1 => h2 =>
          dup_k(Bool, M.patch_all_gt(t, M.pe_key(h)), True{},
            {M.patch_is_strictly_sorted(e <> h <> t) == True{} : Bool}, hgt_t)(gt1 => gt2 =>
              gt_e_t = patch_all_gt_weaken(t, M.pe_key(e), M.pe_key(h), h1, gt1)
              gt_e_ht = Arith.bool_and_intro(Nat.is_lt(M.pe_key(e), M.pe_key(h)), M.patch_all_gt(t, M.pe_key(e)), h2, gt_e_t)
              hs_ht = Arith.bool_and_intro(M.patch_all_gt(t, M.pe_key(h)), M.patch_is_strictly_sorted(t), gt2, hs_t)
              Arith.bool_and_intro(
                Bool.and(Nat.is_lt(M.pe_key(e), M.pe_key(h)), M.patch_all_gt(t, M.pe_key(e))),
                Bool.and(M.patch_all_gt(t, M.pe_key(h)), M.patch_is_strictly_sorted(t)),
                gt_e_ht, hs_ht)))
    case False{}:
      hlt_he = nat_lt_swap_of_not_lt_neq(M.pe_key(e), M.pe_key(h), hlt_eq, nat_eq_false_sym(M.pe_key(h), M.pe_key(e), hne_h))
      gt_h_ins = insert_preserves_all_gt(t, e, M.pe_key(h), hlt_he, hgt_t)
      Arith.bool_and_intro(
        M.patch_all_gt(M.insert_patch_entry(t, e), M.pe_key(h)),
        M.patch_is_strictly_sorted(M.insert_patch_entry(t, e)),
        gt_h_ins, ih)

law insert_preserves_sorted:
  for ps: List<&2, M.PatchEntry>
  for +e: M.PatchEntry
  for hs: {M.patch_is_strictly_sorted(ps) == True{} : Bool}
  for habs: {M.patch_has_key(ps, M.pe_key(e)) == False{} : Bool}
  {M.patch_is_strictly_sorted(M.insert_patch_entry(ps, e)) == True{} : Bool}

def insert_preserves_sorted(ps, e, hs, habs):
  match ps:
    case Nil{}:
      {==}
    case +h <> +t:
      and_k(M.patch_all_gt(t, M.pe_key(h)), M.patch_is_strictly_sorted(t),
        {M.patch_is_strictly_sorted(M.insert_patch_entry(h <> t, e)) == True{} : Bool}, hs)(hgt => hst =>
          or_false_k(Nat.is_eq(M.pe_key(h), M.pe_key(e)), M.patch_has_key(t, M.pe_key(e)),
            {M.patch_is_strictly_sorted(M.insert_patch_entry(h <> t, e)) == True{} : Bool}, habs)(hne => habst =>
              dup_k(Bool, M.patch_is_strictly_sorted(t), True{},
                {M.patch_is_strictly_sorted(M.insert_patch_entry(h <> t, e)) == True{} : Bool}, hst)(hst1 => hst2 =>
                  insert_preserves_sorted_step(Nat.is_lt(M.pe_key(e), M.pe_key(h)), e, h, t, {==},
                    hgt, hst1, hne, insert_preserves_sorted(t, e, hst2, habst)))))

law bool_or_assoc_swap:
  for a: Bool
  for b: Bool
  for c: Bool
  {Bool.or(b, Bool.or(a, c)) == Bool.or(a, Bool.or(b, c)) : Bool}

def bool_or_assoc_swap(a, b, c):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

law insert_has_key_step:
  for lt: Bool
  for +e: M.PatchEntry
  for +h: M.PatchEntry
  for +t: List<&2, M.PatchEntry>
  for +k: Nat
  for ih: {M.patch_has_key(M.insert_patch_entry(t, e), k) ==
           Bool.or(Nat.is_eq(M.pe_key(e), k), M.patch_has_key(t, k)) : Bool}
  {M.patch_has_key(M.insert_patch_step(lt, e, h, t, M.insert_patch_entry(t, e)), k) ==
   Bool.or(Nat.is_eq(M.pe_key(e), k), Bool.or(Nat.is_eq(M.pe_key(h), k), M.patch_has_key(t, k))) : Bool}

def insert_has_key_step(lt, e, h, t, k, ih):
  match lt:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Bool,
        Bool.or(Nat.is_eq(M.pe_key(h), k), M.patch_has_key(M.insert_patch_entry(t, e), k)),
        Bool.or(Nat.is_eq(M.pe_key(h), k), Bool.or(Nat.is_eq(M.pe_key(e), k), M.patch_has_key(t, k))),
        Bool.or(Nat.is_eq(M.pe_key(e), k), Bool.or(Nat.is_eq(M.pe_key(h), k), M.patch_has_key(t, k))),
        cong(Bool, Bool, M.patch_has_key(M.insert_patch_entry(t, e), k),
          Bool.or(Nat.is_eq(M.pe_key(e), k), M.patch_has_key(t, k)),
          x => Bool.or(Nat.is_eq(M.pe_key(h), k), x), ih),
        bool_or_assoc_swap(Nat.is_eq(M.pe_key(e), k), Nat.is_eq(M.pe_key(h), k), M.patch_has_key(t, k)))

law insert_has_key:
  for ps: List<&2, M.PatchEntry>
  for +e: M.PatchEntry
  for +k: Nat
  {M.patch_has_key(M.insert_patch_entry(ps, e), k) ==
   Bool.or(Nat.is_eq(M.pe_key(e), k), M.patch_has_key(ps, k)) : Bool}

def insert_has_key(ps, e, k):
  match ps:
    case Nil{}:
      {==}
    case +h <> +t:
      insert_has_key_step(Nat.is_lt(M.pe_key(e), M.pe_key(h)), e, h, t, k, insert_has_key(t, e, k))

law sort_has_key:
  for ps: List<&2, M.PatchEntry>
  for +k: Nat
  {M.patch_has_key(M.sort_patch(ps), k) == M.patch_has_key(ps, k) : Bool}

def sort_has_key(ps, k):
  match ps:
    case Nil{}:
      {==}
    case +e <> +rest:
      Equal.trans(Bool,
        M.patch_has_key(M.insert_patch_entry(M.sort_patch(rest), e), k),
        Bool.or(Nat.is_eq(M.pe_key(e), k), M.patch_has_key(M.sort_patch(rest), k)),
        Bool.or(Nat.is_eq(M.pe_key(e), k), M.patch_has_key(rest, k)),
        insert_has_key(M.sort_patch(rest), e, k),
        cong(Bool, Bool, M.patch_has_key(M.sort_patch(rest), k), M.patch_has_key(rest, k),
          x => Bool.or(Nat.is_eq(M.pe_key(e), k), x), sort_has_key(rest, k)))

law sort_strictly_sorted:
  for ps: List<&2, M.PatchEntry>
  for hnd: {patch_no_dups(ps) == True{} : Bool}
  {M.patch_is_strictly_sorted(M.sort_patch(ps)) == True{} : Bool}

def sort_strictly_sorted(ps, hnd):
  match ps:
    case Nil{}:
      {==}
    case +e <> +rest:
      and_k(Bool.not(M.patch_has_key(rest, M.pe_key(e))), patch_no_dups(rest),
        {M.patch_is_strictly_sorted(M.sort_patch(e <> rest)) == True{} : Bool}, hnd)(hnot => hnd_r =>
          habs_r = bool_not_true_eq_false(M.patch_has_key(rest, M.pe_key(e)), hnot)
          habs_s = Equal.trans(Bool,
            M.patch_has_key(M.sort_patch(rest), M.pe_key(e)),
            M.patch_has_key(rest, M.pe_key(e)),
            False{},
            sort_has_key(rest, M.pe_key(e)), habs_r)
          insert_preserves_sorted(M.sort_patch(rest), e, sort_strictly_sorted(rest, hnd_r), habs_s))

law changes_comm_2_go:
  for lt12: Bool
  for +k1: Nat
  for +v1: Nat
  for +k2: Nat
  for +v2: Nat
  for hne: {Nat.is_eq(k1, k2) == False{} : Bool}
  for hlt: {Nat.is_lt(k1, k2) == lt12 : Bool}
  {M.insert_patch_step(Nat.is_lt(k2, k1), M.PPut{k2, v2}, M.PPut{k1, v1}, Nil{}, [M.PPut{k2, v2}]) ==
   M.insert_patch_step(lt12, M.PPut{k1, v1}, M.PPut{k2, v2}, Nil{}, [M.PPut{k1, v1}]) : List<&2, M.PatchEntry>}

def changes_comm_2_go(lt12, k1, v1, k2, v2, hne, hlt):
  match lt12:
    case True{}:
      hn21 = Arith.nat_lt_false_of_le(k2, k1, Arith.nat_lt_implies_le(k1, k2, hlt))
      %sym_f(Nat.is_lt(k2, k1), hn21) : {M.insert_patch_step(_, M.PPut{k2, v2}, M.PPut{k1, v1}, Nil{}, [M.PPut{k2, v2}]) ==
               [M.PPut{k1, v1}, M.PPut{k2, v2}] : List<&2, M.PatchEntry>}
      {==}
    case False{}:
      hlt21 = nat_lt_swap_of_not_lt_neq(k1, k2, hlt, hne)
      %sym_t(Nat.is_lt(k2, k1), hlt21) : {M.insert_patch_step(_, M.PPut{k2, v2}, M.PPut{k1, v1}, Nil{}, [M.PPut{k2, v2}]) ==
                [M.PPut{k2, v2}, M.PPut{k1, v1}] : List<&2, M.PatchEntry>}
      {==}

law changes_comm_2:
  for +base: List<&2, M.KVEntry>
  for +hot: List<&2, M.KVEntry>
  for +k1: Nat
  for +v1: Nat
  for +k2: Nat
  for +v2: Nat
  for hne: {Nat.is_eq(k1, k2) == False{} : Bool}
  {M.overlay_changes(M.overlay_put(M.overlay_put(M.empty_overlay(base, hot), k1, v1), k2, v2)) ==
   M.overlay_changes(M.overlay_put(M.overlay_put(M.empty_overlay(base, hot), k2, v2), k1, v1)) : List<&2, M.PatchEntry>}

def changes_comm_2(base, hot, k1, v1, k2, v2, hne):
  dup_k(Bool, Nat.is_eq(k1, k2), False{},
    {M.overlay_changes(M.overlay_put(M.overlay_put(M.empty_overlay(base, hot), k1, v1), k2, v2)) ==
     M.overlay_changes(M.overlay_put(M.overlay_put(M.empty_overlay(base, hot), k2, v2), k1, v1)) : List<&2, M.PatchEntry>},
    hne)(h1 => h2 =>
      h21 = nat_eq_false_sym(k1, k2, h1)
      dup_k(Bool, Nat.is_eq(k1, k2), False{},
        {M.overlay_changes(M.overlay_put(M.overlay_put(M.empty_overlay(base, hot), k1, v1), k2, v2)) ==
         M.overlay_changes(M.overlay_put(M.overlay_put(M.empty_overlay(base, hot), k2, v2), k1, v1)) : List<&2, M.PatchEntry>},
        h2)(h1a => h1b =>
          %sym_f(Nat.is_eq(k2, k1), h21) : {M.sort_patch(M.PPut{k2, v2} <> M.ov_entries_dedup_step(Bool.or(_, False{}), M.PPut{k1, v1}, k1, [k2], s => Nil{})) ==
                  M.sort_patch(M.PPut{k1, v1} <> M.ov_entries_dedup_step(Bool.or(Nat.is_eq(k1, k2), False{}), M.PPut{k2, v2}, k2, [k1], s => Nil{})) : List<&2, M.PatchEntry>}
          %sym_f(Nat.is_eq(k1, k2), h1a) : {M.sort_patch([M.PPut{k2, v2}, M.PPut{k1, v1}]) ==
                  M.sort_patch(M.PPut{k1, v1} <> M.ov_entries_dedup_step(Bool.or(_, False{}), M.PPut{k2, v2}, k2, [k1], s => Nil{})) : List<&2, M.PatchEntry>}
          changes_comm_2_go(Nat.is_lt(k1, k2), k1, v1, k2, v2, h1b, {==})))

def Laws.changes_dump_sorted_canonical(st, base, hot, k1, v1, k2, v2):
  match st:
    case M.Ov{_, _, +entries, _, _}:
      (sort_strictly_sorted(M.ov_entries_dedup_go(entries, Nil{}), dedup_no_dups(entries, Nil{})),
       hne => changes_comm_2(base, hot, k1, v1, k2, v2, hne))

# Law 10: Deduplication on overwrite
law patch_count_zero_of_absent:
  for ps: List<&2, M.PatchEntry>
  for +k: Nat
  for habs: {M.patch_has_key(ps, k) == False{} : Bool}
  {M.patch_count_key(ps, k) == 0n : Nat}

def patch_count_zero_of_absent(ps, k, habs):
  match ps:
    case Nil{}:
      {==}
    case +e <> +rest:
      or_false_k(Nat.is_eq(M.pe_key(e), k), M.patch_has_key(rest, k),
        {M.patch_count_key(e <> rest, k) == 0n : Nat}, habs)(hne => habsr =>
          %sym_f(Nat.is_eq(M.pe_key(e), k), hne) : {M.patch_count_step(_, M.patch_count_key(rest, k)) == 0n : Nat}
          patch_count_zero_of_absent(rest, k, habsr))

law patch_count_step_comm:
  for a: Bool
  for b: Bool
  for n: Nat
  {M.patch_count_step(b, M.patch_count_step(a, n)) == M.patch_count_step(a, M.patch_count_step(b, n)) : Nat}

def patch_count_step_comm(a, b, n):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

law insert_count_key_step:
  for lt: Bool
  for +e: M.PatchEntry
  for +h: M.PatchEntry
  for +t: List<&2, M.PatchEntry>
  for +k: Nat
  for ih: {M.patch_count_key(M.insert_patch_entry(t, e), k) ==
           M.patch_count_step(Nat.is_eq(M.pe_key(e), k), M.patch_count_key(t, k)) : Nat}
  {M.patch_count_key(M.insert_patch_step(lt, e, h, t, M.insert_patch_entry(t, e)), k) ==
   M.patch_count_step(Nat.is_eq(M.pe_key(e), k),
     M.patch_count_step(Nat.is_eq(M.pe_key(h), k), M.patch_count_key(t, k))) : Nat}

def insert_count_key_step(lt, e, h, t, k, ih):
  match lt:
    case True{}:
      {==}
    case False{}:
      Equal.trans(Nat,
        M.patch_count_step(Nat.is_eq(M.pe_key(h), k), M.patch_count_key(M.insert_patch_entry(t, e), k)),
        M.patch_count_step(Nat.is_eq(M.pe_key(h), k), M.patch_count_step(Nat.is_eq(M.pe_key(e), k), M.patch_count_key(t, k))),
        M.patch_count_step(Nat.is_eq(M.pe_key(e), k), M.patch_count_step(Nat.is_eq(M.pe_key(h), k), M.patch_count_key(t, k))),
        cong(Nat, Nat,
          M.patch_count_key(M.insert_patch_entry(t, e), k),
          M.patch_count_step(Nat.is_eq(M.pe_key(e), k), M.patch_count_key(t, k)),
          x => M.patch_count_step(Nat.is_eq(M.pe_key(h), k), x), ih),
        patch_count_step_comm(Nat.is_eq(M.pe_key(e), k), Nat.is_eq(M.pe_key(h), k), M.patch_count_key(t, k)))

law insert_count_key:
  for ps: List<&2, M.PatchEntry>
  for +e: M.PatchEntry
  for +k: Nat
  {M.patch_count_key(M.insert_patch_entry(ps, e), k) ==
   M.patch_count_step(Nat.is_eq(M.pe_key(e), k), M.patch_count_key(ps, k)) : Nat}

def insert_count_key(ps, e, k):
  match ps:
    case Nil{}:
      {==}
    case +h <> +t:
      insert_count_key_step(Nat.is_lt(M.pe_key(e), M.pe_key(h)), e, h, t, k, insert_count_key(t, e, k))

law sort_count_key:
  for ps: List<&2, M.PatchEntry>
  for +k: Nat
  {M.patch_count_key(M.sort_patch(ps), k) == M.patch_count_key(ps, k) : Nat}

def sort_count_key(ps, k):
  match ps:
    case Nil{}:
      {==}
    case +e <> +rest:
      Equal.trans(Nat,
        M.patch_count_key(M.insert_patch_entry(M.sort_patch(rest), e), k),
        M.patch_count_step(Nat.is_eq(M.pe_key(e), k), M.patch_count_key(M.sort_patch(rest), k)),
        M.patch_count_step(Nat.is_eq(M.pe_key(e), k), M.patch_count_key(rest, k)),
        insert_count_key(M.sort_patch(rest), e, k),
        cong(Nat, Nat, M.patch_count_key(M.sort_patch(rest), k), M.patch_count_key(rest, k),
          x => M.patch_count_step(Nat.is_eq(M.pe_key(e), k), x), sort_count_key(rest, k)))

law insert_lookup_same_step:
  for lt: Bool
  for +e: M.PatchEntry
  for +h: M.PatchEntry
  for +t: List<&2, M.PatchEntry>
  for +k: Nat
  for heq: {Nat.is_eq(M.pe_key(e), k) == True{} : Bool}
  for hne: {Nat.is_eq(M.pe_key(h), k) == False{} : Bool}
  for ih: {M.patch_lookup(M.insert_patch_entry(t, e), k) == M.pe_to_lookup(e) : M.PatchLookup}
  {M.patch_lookup(M.insert_patch_step(lt, e, h, t, M.insert_patch_entry(t, e)), k) ==
   M.pe_to_lookup(e) : M.PatchLookup}

def insert_lookup_same_step(lt, e, h, t, k, heq, hne, ih):
  match lt:
    case True{}:
      %sym_t(Nat.is_eq(M.pe_key(e), k), heq) : {M.pick_patch_lookup(_, e, M.patch_lookup(h <> t, k)) == M.pe_to_lookup(e) : M.PatchLookup}
      {==}
    case False{}:
      %sym_f(Nat.is_eq(M.pe_key(h), k), hne) : {M.pick_patch_lookup(_, h, M.patch_lookup(M.insert_patch_entry(t, e), k)) == M.pe_to_lookup(e) : M.PatchLookup}
      ih

law insert_lookup_same:
  for ps: List<&2, M.PatchEntry>
  for +e: M.PatchEntry
  for +k: Nat
  for heq: {Nat.is_eq(M.pe_key(e), k) == True{} : Bool}
  for habs: {M.patch_has_key(ps, k) == False{} : Bool}
  {M.patch_lookup(M.insert_patch_entry(ps, e), k) == M.pe_to_lookup(e) : M.PatchLookup}

def insert_lookup_same(ps, e, k, heq, habs):
  match ps:
    case Nil{}:
      %sym_t(Nat.is_eq(M.pe_key(e), k), heq) : {M.pick_patch_lookup(_, e, M.PNone{}) == M.pe_to_lookup(e) : M.PatchLookup}
      {==}
    case +h <> +t:
      or_false_k(Nat.is_eq(M.pe_key(h), k), M.patch_has_key(t, k),
        {M.patch_lookup(M.insert_patch_entry(h <> t, e), k) == M.pe_to_lookup(e) : M.PatchLookup}, habs)(hne => habst =>
          dup_k(Bool, Nat.is_eq(M.pe_key(e), k), True{},
            {M.patch_lookup(M.insert_patch_entry(h <> t, e), k) == M.pe_to_lookup(e) : M.PatchLookup}, heq)(he1 => he2 =>
              insert_lookup_same_step(Nat.is_lt(M.pe_key(e), M.pe_key(h)), e, h, t, k,
                he1, hne, insert_lookup_same(t, e, k, he2, habst))))

law overwrite_dedup_eq:
  for +k: Nat
  for v1: Nat
  for v2: Nat
  for es: List<&2, M.OvEntry>
  {M.ov_entries_dedup_go(M.OE{k, M.OvPut{v2}} <> M.OE{k, M.OvPut{v1}} <> es, Nil{}) ==
   M.PPut{k, v2} <> M.ov_entries_dedup_go(es, [k]) : List<&2, M.PatchEntry>}

def overwrite_dedup_eq(k, v1, v2, es):
  %sym_t(Nat.is_eq(k, k), Arith.nat_eq_refl(k)) : {M.PPut{k, v2} <> M.ov_entries_dedup_step(Bool.or(_, False{}), M.PPut{k, v1}, k, [k], s => M.ov_entries_dedup_go(es, s)) ==
         M.PPut{k, v2} <> M.ov_entries_dedup_go(es, [k]) : List<&2, M.PatchEntry>}
  {==}

def Laws.changes_deduplicates_overwrite(st, k, v1, v2):
  match st:
    case M.Ov{_, _, +entries, _, _}:
      +tail = M.ov_entries_dedup_go(entries, [k])
      hmem = bool_or_intro_l(Nat.is_eq(k, k), False{}, Arith.nat_eq_refl(k))
      habs_tail = dedup_seen_absent(entries, [k], k, hmem)
      ed = overwrite_dedup_eq(k, v1, v2, entries)
      dup_k(Bool, M.patch_has_key(tail, k), False{},
        {M.patch_count_key(M.sort_patch(M.ov_entries_dedup_go(M.OE{k, M.OvPut{v2}} <> M.OE{k, M.OvPut{v1}} <> entries, Nil{})), k) == 1n : Nat}
        & {M.patch_lookup(M.sort_patch(M.ov_entries_dedup_go(M.OE{k, M.OvPut{v2}} <> M.OE{k, M.OvPut{v1}} <> entries, Nil{})), k) == M.FoundPut{v2} : M.PatchLookup},
        habs_tail)(ht1 => ht2 =>
          dup_k(List<&2, M.PatchEntry>,
            M.ov_entries_dedup_go(M.OE{k, M.OvPut{v2}} <> M.OE{k, M.OvPut{v1}} <> entries, Nil{}),
            M.PPut{k, v2} <> tail,
            {M.patch_count_key(M.sort_patch(M.ov_entries_dedup_go(M.OE{k, M.OvPut{v2}} <> M.OE{k, M.OvPut{v1}} <> entries, Nil{})), k) == 1n : Nat}
            & {M.patch_lookup(M.sort_patch(M.ov_entries_dedup_go(M.OE{k, M.OvPut{v2}} <> M.OE{k, M.OvPut{v1}} <> entries, Nil{})), k) == M.FoundPut{v2} : M.PatchLookup},
            ed)(ed1 => ed2 =>
              p_cnt = Equal.trans(Nat,
                M.patch_count_key(M.sort_patch(M.ov_entries_dedup_go(M.OE{k, M.OvPut{v2}} <> M.OE{k, M.OvPut{v1}} <> entries, Nil{})), k),
                M.patch_count_key(M.sort_patch(M.PPut{k, v2} <> tail), k),
                1n,
                cong(List<&2, M.PatchEntry>, Nat,
                  M.ov_entries_dedup_go(M.OE{k, M.OvPut{v2}} <> M.OE{k, M.OvPut{v1}} <> entries, Nil{}),
                  M.PPut{k, v2} <> tail,
                  xs => M.patch_count_key(M.sort_patch(xs), k), ed1),
                Equal.trans(Nat,
                  M.patch_count_key(M.sort_patch(M.PPut{k, v2} <> tail), k),
                  M.patch_count_key(M.PPut{k, v2} <> tail, k),
                  1n,
                  sort_count_key(M.PPut{k, v2} <> tail, k),
                  Equal.trans(Nat,
                    M.patch_count_step(Nat.is_eq(k, k), M.patch_count_key(tail, k)),
                    1n+M.patch_count_key(tail, k),
                    1n,
                    cong(Bool, Nat, Nat.is_eq(k, k), True{},
                      b => M.patch_count_step(b, M.patch_count_key(tail, k)), Arith.nat_eq_refl(k)),
                    cong(Nat, Nat, M.patch_count_key(tail, k), 0n, x => 1n+x,
                      patch_count_zero_of_absent(tail, k, ht1)))))
              habs_sorted = Equal.trans(Bool,
                M.patch_has_key(M.sort_patch(tail), k), M.patch_has_key(tail, k), False{},
                sort_has_key(tail, k), ht2)
              p_look = Equal.trans(M.PatchLookup,
                M.patch_lookup(M.sort_patch(M.ov_entries_dedup_go(M.OE{k, M.OvPut{v2}} <> M.OE{k, M.OvPut{v1}} <> entries, Nil{})), k),
                M.patch_lookup(M.sort_patch(M.PPut{k, v2} <> tail), k),
                M.FoundPut{v2},
                cong(List<&2, M.PatchEntry>, M.PatchLookup,
                  M.ov_entries_dedup_go(M.OE{k, M.OvPut{v2}} <> M.OE{k, M.OvPut{v1}} <> entries, Nil{}),
                  M.PPut{k, v2} <> tail,
                  xs => M.patch_lookup(M.sort_patch(xs), k), ed2),
                insert_lookup_same(M.sort_patch(tail), M.PPut{k, v2}, k, Arith.nat_eq_refl(k), habs_sorted))
              (p_cnt, p_look)))

# Laws 11 & 12: SetFrontier filter properties
law nat_eq_false_of_pred_diff:
  for eqb: Bool
  for +a: Nat
  for +b: Nat
  for -f: Nat -> Bool
  for heq: {Nat.is_eq(a, b) == eqb : Bool}
  for ha: {f(a) == False{} : Bool}
  for hb: {f(b) == True{} : Bool}
  {eqb == False{} : Bool}

def nat_eq_false_of_pred_diff(eqb, a, b, f, heq, ha, hb):
  match eqb:
    case False{}:
      {==}
    case True{}:
      ab = Arith.nat_eq_to_equal(a, b, heq)
      hc = Equal.trans(Bool, False{}, f(a), True{},
        Equal.sym(Bool, f(a), False{}, ha),
        Equal.trans(Bool, f(a), f(b), True{}, cong(Nat, Bool, a, b, f, ab), hb))
      Arith.absurd({True{} == False{} : Bool}, Arith.bool_false_ne_true(hc))

law filter_own_sf_excludes_step:
  for keep: Bool
  for +e: M.PatchEntry
  for rest: List<&2, M.PatchEntry>
  for +k: Nat
  for hown: {M.is_own_set_frontier(k) == True{} : Bool}
  for hkeep: {Bool.not(M.is_own_set_frontier(M.pe_key(e))) == keep : Bool}
  for ih: {M.patch_has_key(M.filter_own_sf(rest), k) == False{} : Bool}
  {M.patch_has_key(M.filter_patch_step(keep, e, M.filter_own_sf(rest)), k) == False{} : Bool}

def filter_own_sf_excludes_step(keep, e, rest, k, hown, hkeep, ih):
  match keep:
    case False{}:
      ih
    case True{}:
      he_not = bool_not_true_eq_false(M.is_own_set_frontier(M.pe_key(e)), hkeep)
      hne = nat_eq_false_of_pred_diff(Nat.is_eq(M.pe_key(e), k), M.pe_key(e), k,
        x => M.is_own_set_frontier(x), {==}, he_not, hown)
      bool_or_false_intro(Nat.is_eq(M.pe_key(e), k), M.patch_has_key(M.filter_own_sf(rest), k), hne, ih)

law filter_own_sf_excludes:
  for p: List<&2, M.PatchEntry>
  for +k: Nat
  for hown: {M.is_own_set_frontier(k) == True{} : Bool}
  {M.patch_has_key(M.filter_own_sf(p), k) == False{} : Bool}

def filter_own_sf_excludes(p, k, hown):
  match p:
    case Nil{}:
      {==}
    case +e <> +rest:
      dup_k(Bool, M.is_own_set_frontier(k), True{},
        {M.patch_has_key(M.filter_own_sf(e <> rest), k) == False{} : Bool}, hown)(h1 => h2 =>
          filter_own_sf_excludes_step(Bool.not(M.is_own_set_frontier(M.pe_key(e))), e, rest, k,
            h1, {==}, filter_own_sf_excludes(rest, k, h2)))

law filter_own_sf_preserves_step:
  for keep: Bool
  for +e: M.PatchEntry
  for rest: List<&2, M.PatchEntry>
  for +k: Nat
  for hnot: {M.is_own_set_frontier(k) == False{} : Bool}
  for hkeep: {Bool.not(M.is_own_set_frontier(M.pe_key(e))) == keep : Bool}
  for ih: {M.patch_lookup(M.filter_own_sf(rest), k) == M.patch_lookup(rest, k) : M.PatchLookup}
  {M.patch_lookup(M.filter_patch_step(keep, e, M.filter_own_sf(rest)), k) ==
   M.patch_lookup(e <> rest, k) : M.PatchLookup}

def filter_own_sf_preserves_step(keep, e, rest, k, hnot, hkeep, ih):
  match keep:
    case True{}:
      cong(M.PatchLookup, M.PatchLookup,
        M.patch_lookup(M.filter_own_sf(rest), k), M.patch_lookup(rest, k),
        fb => M.pick_patch_lookup(Nat.is_eq(M.pe_key(e), k), e, fb), ih)
    case False{}:
      he_own = bool_not_false_eq_true(M.is_own_set_frontier(M.pe_key(e)), hkeep)
      hne = nat_eq_false_sym(k, M.pe_key(e),
        nat_eq_false_of_pred_diff(Nat.is_eq(k, M.pe_key(e)), k, M.pe_key(e),
          x => M.is_own_set_frontier(x), {==}, hnot, he_own))
      %sym_f(Nat.is_eq(M.pe_key(e), k), hne) : {M.patch_lookup(M.filter_own_sf(rest), k) == M.pick_patch_lookup(_, e, M.patch_lookup(rest, k)) : M.PatchLookup}
      ih

law filter_own_sf_preserves:
  for p: List<&2, M.PatchEntry>
  for +k: Nat
  for hnot: {M.is_own_set_frontier(k) == False{} : Bool}
  {M.patch_lookup(M.filter_own_sf(p), k) == M.patch_lookup(p, k) : M.PatchLookup}

def filter_own_sf_preserves(p, k, hnot):
  match p:
    case Nil{}:
      {==}
    case +e <> +rest:
      dup_k(Bool, M.is_own_set_frontier(k), False{},
        {M.patch_lookup(M.filter_own_sf(e <> rest), k) == M.patch_lookup(e <> rest, k) : M.PatchLookup}, hnot)(h1 => h2 =>
          filter_own_sf_preserves_step(Bool.not(M.is_own_set_frontier(M.pe_key(e))), e, rest, k,
            h1, {==}, filter_own_sf_preserves(rest, k, h2)))

def Laws.changes_excludes_own_set_frontier(st, k):
  (hown => filter_own_sf_excludes(M.overlay_changes(st), k, hown),
   hnot => filter_own_sf_preserves(M.overlay_changes(st), k, hnot))

law acct_sf_not_own_sf:
  for +k: Nat
  for hacct: {M.is_acct_set_frontier(k) == True{} : Bool}
  {M.is_own_set_frontier(k) == False{} : Bool}

def acct_sf_not_own_sf(k, hacct):
  match k:
    case 0n:
      Arith.absurd({True{} == False{} : Bool}, Arith.bool_false_ne_true(hacct))
    case 1n+0n:
      Arith.absurd({True{} == False{} : Bool}, Arith.bool_false_ne_true(hacct))
    case 1n+1n+0n:
      Arith.absurd({True{} == False{} : Bool}, Arith.bool_false_ne_true(hacct))
    case 1n+1n+1n+0n:
      {==}
    case 1n+1n+1n+1n+_:
      {==}

def Laws.momentum_changes_includes_account_set_frontier(st, k):
  (hown => filter_own_sf_excludes(M.overlay_changes(st), k, hown),
   hacct => filter_own_sf_preserves(M.overlay_changes(st), k, acct_sf_not_own_sf(k, hacct)))

# =============================================================================
# Section 4: VersionedStore, Rollback Left-Inverse, Native Delete, Pop, HotCache (Laws 13-19)
# =============================================================================

law store_get_cons_eq:
  for +k: Nat
  for v: Nat
  for s: List<&2, M.KVEntry>
  {M.store_get(M.KV{k, v} <> s, k) == Some{v} : Maybe<&2, Nat>}

def store_get_cons_eq(k, v, s):
  %sym_t(Nat.is_eq(k, k), Arith.nat_eq_refl(k)) : {M.pick_maybe_nat(_, v, M.store_get(s, k)) == Some{v} : Maybe<&2, Nat>}
  {==}

law store_get_cons_neq:
  for +k1: Nat
  for +k2: Nat
  for v: Nat
  for s: List<&2, M.KVEntry>
  for hne: {Nat.is_eq(k1, k2) == False{} : Bool}
  {M.store_get(M.KV{k1, v} <> s, k2) == M.store_get(s, k2) : Maybe<&2, Nat>}

def store_get_cons_neq(k1, k2, v, s, hne):
  %sym_f(Nat.is_eq(k1, k2), hne) : {M.pick_maybe_nat(_, v, M.store_get(s, k2)) == M.store_get(s, k2) : Maybe<&2, Nat>}
  {==}

law store_get_remove_eq_step:
  for hit: Bool
  for +ek: Nat
  for ev: Nat
  for +k: Nat
  for rest: List<&2, M.KVEntry>
  for hhit: {Nat.is_eq(ek, k) == hit : Bool}
  for ih: {M.store_get(M.store_remove(rest, k), k) == None{} : Maybe<&2, Nat>}
  {M.store_get(M.store_remove_keep(hit, M.KV{ek, ev}, M.store_remove(rest, k)), k) == None{} : Maybe<&2, Nat>}

def store_get_remove_eq_step(hit, ek, ev, k, rest, hhit, ih):
  match hit:
    case True{}:
      ih
    case False{}:
      Equal.trans(Maybe<&2, Nat>,
        M.store_get(M.KV{ek, ev} <> M.store_remove(rest, k), k),
        M.store_get(M.store_remove(rest, k), k),
        None{},
        store_get_cons_neq(ek, k, ev, M.store_remove(rest, k), hhit),
        ih)

law store_get_remove_eq:
  for s: List<&2, M.KVEntry>
  for +k: Nat
  {M.store_get(M.store_remove(s, k), k) == None{} : Maybe<&2, Nat>}

def store_get_remove_eq(s, k):
  match s:
    case Nil{}:
      {==}
    case M.KV{+ek, ev} <> +rest:
      store_get_remove_eq_step(Nat.is_eq(ek, k), ek, ev, k, rest, {==}, store_get_remove_eq(rest, k))

law store_get_remove_neq_step:
  for hit: Bool
  for +ek: Nat
  for ev: Nat
  for +k1: Nat
  for +k2: Nat
  for rest: List<&2, M.KVEntry>
  for hne: {Nat.is_eq(k1, k2) == False{} : Bool}
  for hhit: {Nat.is_eq(ek, k1) == hit : Bool}
  for ih: {M.store_get(M.store_remove(rest, k1), k2) == M.store_get(rest, k2) : Maybe<&2, Nat>}
  {M.store_get(M.store_remove_keep(hit, M.KV{ek, ev}, M.store_remove(rest, k1)), k2) ==
   M.store_get(M.KV{ek, ev} <> rest, k2) : Maybe<&2, Nat>}

def store_get_remove_neq_step(hit, ek, ev, k1, k2, rest, hne, hhit, ih):
  match hit:
    case True{}:
      ek_eq = Arith.nat_eq_to_equal(ek, k1, hhit)
      ek_ne_k2 = Equal.trans(Bool, Nat.is_eq(ek, k2), Nat.is_eq(k1, k2), False{},
        cong(Nat, Bool, ek, k1, x => Nat.is_eq(x, k2), ek_eq), hne)
      Equal.trans(Maybe<&2, Nat>,
        M.store_get(M.store_remove(rest, k1), k2),
        M.store_get(rest, k2),
        M.store_get(M.KV{ek, ev} <> rest, k2),
        ih,
        Equal.sym(Maybe<&2, Nat>, M.store_get(M.KV{ek, ev} <> rest, k2), M.store_get(rest, k2),
          store_get_cons_neq(ek, k2, ev, rest, ek_ne_k2)))
    case False{}:
      cong(Maybe<&2, Nat>, Maybe<&2, Nat>,
        M.store_get(M.store_remove(rest, k1), k2), M.store_get(rest, k2),
        fb => M.pick_maybe_nat(Nat.is_eq(ek, k2), ev, fb), ih)

law store_get_remove_neq:
  for s: List<&2, M.KVEntry>
  for +k1: Nat
  for +k2: Nat
  for hne: {Nat.is_eq(k1, k2) == False{} : Bool}
  {M.store_get(M.store_remove(s, k1), k2) == M.store_get(s, k2) : Maybe<&2, Nat>}

def store_get_remove_neq(s, k1, k2, hne):
  match s:
    case Nil{}:
      {==}
    case M.KV{+ek, +ev} <> +rest:
      dup_k(Bool, Nat.is_eq(k1, k2), False{},
        {M.store_get(M.store_remove(M.KV{ek, ev} <> rest, k1), k2) == M.store_get(M.KV{ek, ev} <> rest, k2) : Maybe<&2, Nat>}, hne)(h1 => h2 =>
          store_get_remove_neq_step(Nat.is_eq(ek, k1), ek, ev, k1, k2, rest, h1, {==},
            store_get_remove_neq(rest, k1, k2, h2)))

law store_get_put_eq:
  for s: List<&2, M.KVEntry>
  for +k: Nat
  for v: Nat
  {M.store_get(M.store_put(s, k, v), k) == Some{v} : Maybe<&2, Nat>}

def store_get_put_eq(s, k, v):
  store_get_cons_eq(k, v, M.store_remove(s, k))

law store_get_put_neq:
  for +s: List<&2, M.KVEntry>
  for +k1: Nat
  for +k2: Nat
  for +v: Nat
  for hne: {Nat.is_eq(k1, k2) == False{} : Bool}
  {M.store_get(M.store_put(s, k1, v), k2) == M.store_get(s, k2) : Maybe<&2, Nat>}

def store_get_put_neq(s, k1, k2, v, hne):
  dup_k(Bool, Nat.is_eq(k1, k2), False{},
    {M.store_get(M.store_put(s, k1, v), k2) == M.store_get(s, k2) : Maybe<&2, Nat>}, hne)(h1 => h2 =>
      Equal.trans(Maybe<&2, Nat>,
        M.store_get(M.KV{k1, v} <> M.store_remove(s, k1), k2),
        M.store_get(M.store_remove(s, k1), k2),
        M.store_get(s, k2),
        store_get_cons_neq(k1, k2, v, M.store_remove(s, k1), h1),
        store_get_remove_neq(s, k1, k2, h2)))

law apply_entry_other:
  for +e: M.PatchEntry
  for +s: List<&2, M.KVEntry>
  for +q: Nat
  for hne: {Nat.is_eq(M.pe_key(e), q) == False{} : Bool}
  {M.store_get(M.apply_entry(e, s), q) == M.store_get(s, q) : Maybe<&2, Nat>}

def apply_entry_other(e, s, q, hne):
  match e:
    case M.PPut{k, v}:
      store_get_put_neq(s, k, q, v, hne)
    case M.PDel{k}:
      store_get_remove_neq(s, k, q, hne)

law apply_patch_app:
  for p1: List<&2, M.PatchEntry>
  for p2: List<&2, M.PatchEntry>
  for s: List<&2, M.KVEntry>
  {M.apply_patch(List.append(&2, M.PatchEntry, p1, p2), s) ==
   M.apply_patch(p2, M.apply_patch(p1, s)) : List<&2, M.KVEntry>}

def apply_patch_app(p1, p2, s):
  match p1:
    case Nil{}:
      {==}
    case e <> rest:
      apply_patch_app(rest, p2, M.apply_entry(e, s))

law apply_patch_all_gt:
  for p: List<&2, M.PatchEntry>
  for +s: List<&2, M.KVEntry>
  for +q: Nat
  for hgt: {M.patch_all_gt(p, q) == True{} : Bool}
  {M.store_get(M.apply_patch(p, s), q) == M.store_get(s, q) : Maybe<&2, Nat>}

def apply_patch_all_gt(p, s, q, hgt):
  match p:
    case Nil{}:
      {==}
    case +e <> +rest:
      and_k(Nat.is_lt(q, M.pe_key(e)), M.patch_all_gt(rest, q),
        {M.store_get(M.apply_patch(e <> rest, s), q) == M.store_get(s, q) : Maybe<&2, Nat>}, hgt)(hlt => hgtr =>
          hne = nat_eq_false_of_gt(M.pe_key(e), q, hlt)
          Equal.trans(Maybe<&2, Nat>,
            M.store_get(M.apply_patch(rest, M.apply_entry(e, s)), q),
            M.store_get(M.apply_entry(e, s), q),
            M.store_get(s, q),
            apply_patch_all_gt(rest, M.apply_entry(e, s), q, hgtr),
            apply_entry_other(e, s, q, hne)))

law apply_entry_ext_pt_go:
  for eqb: Bool
  for +e: M.PatchEntry
  for +s1: List<&2, M.KVEntry>
  for +s2: List<&2, M.KVEntry>
  for +q: Nat
  for heq: {Nat.is_eq(M.pe_key(e), q) == eqb : Bool}
  for h: {M.store_get(s1, q) == M.store_get(s2, q) : Maybe<&2, Nat>}
  {M.store_get(M.apply_entry(e, s1), q) == M.store_get(M.apply_entry(e, s2), q) : Maybe<&2, Nat>}

def apply_entry_ext_pt_go(eqb, e, s1, s2, q, heq, h):
  match eqb:
    case True{}:
      match e:
        case M.PPut{+k, +v}:
          kq = Arith.nat_eq_to_equal(k, q, heq)
          %kq : {M.store_get(M.store_put(s1, k, v), _) == M.store_get(M.store_put(s2, k, v), _) : Maybe<&2, Nat>}
          Equal.trans(Maybe<&2, Nat>,
            M.store_get(M.store_put(s1, k, v), k), Some{v}, M.store_get(M.store_put(s2, k, v), k),
            store_get_put_eq(s1, k, v),
            Equal.sym(Maybe<&2, Nat>, M.store_get(M.store_put(s2, k, v), k), Some{v}, store_get_put_eq(s2, k, v)))
        case M.PDel{+k}:
          kq = Arith.nat_eq_to_equal(k, q, heq)
          %kq : {M.store_get(M.store_remove(s1, k), _) == M.store_get(M.store_remove(s2, k), _) : Maybe<&2, Nat>}
          Equal.trans(Maybe<&2, Nat>,
            M.store_get(M.store_remove(s1, k), k), None{}, M.store_get(M.store_remove(s2, k), k),
            store_get_remove_eq(s1, k),
            Equal.sym(Maybe<&2, Nat>, M.store_get(M.store_remove(s2, k), k), None{}, store_get_remove_eq(s2, k)))
    case False{}:
      dup_k(Bool, Nat.is_eq(M.pe_key(e), q), False{},
        {M.store_get(M.apply_entry(e, s1), q) == M.store_get(M.apply_entry(e, s2), q) : Maybe<&2, Nat>}, heq)(h1 => h2 =>
          Equal.trans(Maybe<&2, Nat>,
            M.store_get(M.apply_entry(e, s1), q),
            M.store_get(s1, q),
            M.store_get(M.apply_entry(e, s2), q),
            apply_entry_other(e, s1, q, h1),
            Equal.trans(Maybe<&2, Nat>,
              M.store_get(s1, q), M.store_get(s2, q), M.store_get(M.apply_entry(e, s2), q),
              h,
              Equal.sym(Maybe<&2, Nat>, M.store_get(M.apply_entry(e, s2), q), M.store_get(s2, q),
                apply_entry_other(e, s2, q, h2)))))

law apply_patch_ext_pt:
  for p: List<&2, M.PatchEntry>
  for +s1: List<&2, M.KVEntry>
  for +s2: List<&2, M.KVEntry>
  for +q: Nat
  for h: {M.store_get(s1, q) == M.store_get(s2, q) : Maybe<&2, Nat>}
  {M.store_get(M.apply_patch(p, s1), q) == M.store_get(M.apply_patch(p, s2), q) : Maybe<&2, Nat>}

def apply_patch_ext_pt(p, s1, s2, q, h):
  match p:
    case Nil{}:
      h
    case +e <> rest:
      apply_patch_ext_pt(rest, M.apply_entry(e, s1), M.apply_entry(e, s2), q,
        apply_entry_ext_pt_go(Nat.is_eq(M.pe_key(e), q), e, s1, s2, q, {==}, h))

law rb_for_put_other:
  for prev: Maybe<&2, Nat>
  for +k: Nat
  for post: Nat
  for s: List<&2, M.KVEntry>
  for +q: Nat
  for hne: {Nat.is_eq(k, q) == False{} : Bool}
  {M.store_get(M.apply_patch(M.rb_for_put(k, post, prev), s), q) == M.store_get(s, q) : Maybe<&2, Nat>}

def rb_for_put_other(prev, k, post, s, q, hne):
  match prev:
    case Some{prior}:
      store_get_put_neq(s, k, q, prior, hne)
    case None{}:
      store_get_remove_neq(s, k, q, hne)

law rb_for_del_other:
  for prev: Maybe<&2, Nat>
  for +k: Nat
  for s: List<&2, M.KVEntry>
  for +q: Nat
  for hne: {Nat.is_eq(k, q) == False{} : Bool}
  {M.store_get(M.apply_patch(M.rb_for_del(k, prev), s), q) == M.store_get(s, q) : Maybe<&2, Nat>}

def rb_for_del_other(prev, k, s, q, hne):
  match prev:
    case Some{prior}:
      store_get_put_neq(s, k, q, prior, hne)
    case None{}:
      {==}

law rb_for_entry_other:
  for +base: List<&2, M.KVEntry>
  for +e: M.PatchEntry
  for s: List<&2, M.KVEntry>
  for +q: Nat
  for hne: {Nat.is_eq(M.pe_key(e), q) == False{} : Bool}
  {M.store_get(M.apply_patch(M.rb_for_entry(base, e), s), q) == M.store_get(s, q) : Maybe<&2, Nat>}

def rb_for_entry_other(base, e, s, q, hne):
  match e:
    case M.PPut{+k, post}:
      rb_for_put_other(M.store_get(base, k), k, post, s, q, hne)
    case M.PDel{+k}:
      rb_for_del_other(M.store_get(base, k), k, s, q, hne)

law rb_for_put_all_gt:
  for prev: Maybe<&2, Nat>
  for +k: Nat
  for post: Nat
  for +q: Nat
  for hlt: {Nat.is_lt(q, k) == True{} : Bool}
  {M.patch_all_gt(M.rb_for_put(k, post, prev), q) == True{} : Bool}

def rb_for_put_all_gt(prev, k, post, q, hlt):
  match prev:
    case Some{prior}:
      Arith.bool_and_intro(Nat.is_lt(q, k), True{}, hlt, {==})
    case None{}:
      Arith.bool_and_intro(Nat.is_lt(q, k), True{}, hlt, {==})

law rb_for_del_all_gt:
  for prev: Maybe<&2, Nat>
  for +k: Nat
  for +q: Nat
  for hlt: {Nat.is_lt(q, k) == True{} : Bool}
  {M.patch_all_gt(M.rb_for_del(k, prev), q) == True{} : Bool}

def rb_for_del_all_gt(prev, k, q, hlt):
  match prev:
    case Some{prior}:
      Arith.bool_and_intro(Nat.is_lt(q, k), True{}, hlt, {==})
    case None{}:
      {==}

law rb_for_entry_all_gt:
  for +base: List<&2, M.KVEntry>
  for +e: M.PatchEntry
  for +q: Nat
  for hlt: {Nat.is_lt(q, M.pe_key(e)) == True{} : Bool}
  {M.patch_all_gt(M.rb_for_entry(base, e), q) == True{} : Bool}

def rb_for_entry_all_gt(base, e, q, hlt):
  match e:
    case M.PPut{+k, post}:
      rb_for_put_all_gt(M.store_get(base, k), k, post, q, hlt)
    case M.PDel{+k}:
      rb_for_del_all_gt(M.store_get(base, k), k, q, hlt)

law patch_all_gt_app:
  for p1: List<&2, M.PatchEntry>
  for +p2: List<&2, M.PatchEntry>
  for +q: Nat
  for h1: {M.patch_all_gt(p1, q) == True{} : Bool}
  for h2: {M.patch_all_gt(p2, q) == True{} : Bool}
  {M.patch_all_gt(List.append(&2, M.PatchEntry, p1, p2), q) == True{} : Bool}

def patch_all_gt_app(p1, p2, q, h1, h2):
  match p1:
    case Nil{}:
      h2
    case +e <> +rest:
      and_k(Nat.is_lt(q, M.pe_key(e)), M.patch_all_gt(rest, q),
        {M.patch_all_gt(List.append(&2, M.PatchEntry, e <> rest, p2), q) == True{} : Bool}, h1)(ha => hb =>
          Arith.bool_and_intro(Nat.is_lt(q, M.pe_key(e)), M.patch_all_gt(List.append(&2, M.PatchEntry, rest, p2), q),
            ha, patch_all_gt_app(rest, p2, q, hb, h2)))

law compute_rollback_all_gt:
  for p: List<&2, M.PatchEntry>
  for +base: List<&2, M.KVEntry>
  for +q: Nat
  for hgt: {M.patch_all_gt(p, q) == True{} : Bool}
  {M.patch_all_gt(M.compute_rollback(p, base), q) == True{} : Bool}

def compute_rollback_all_gt(p, base, q, hgt):
  match p:
    case Nil{}:
      {==}
    case +e <> +rest:
      and_k(Nat.is_lt(q, M.pe_key(e)), M.patch_all_gt(rest, q),
        {M.patch_all_gt(M.compute_rollback(e <> rest, base), q) == True{} : Bool}, hgt)(hlt => hgtr =>
          patch_all_gt_app(M.rb_for_entry(base, e), M.compute_rollback(rest, base), q,
            rb_for_entry_all_gt(base, e, q, hlt),
            compute_rollback_all_gt(rest, base, q, hgtr)))

law rb_for_entry_base_other:
  for +base: List<&2, M.KVEntry>
  for +e1: M.PatchEntry
  for +e2: M.PatchEntry
  for hne: {Nat.is_eq(M.pe_key(e1), M.pe_key(e2)) == False{} : Bool}
  {M.rb_for_entry(M.apply_entry(e1, base), e2) == M.rb_for_entry(base, e2) : List<&2, M.PatchEntry>}

def rb_for_entry_base_other(base, e1, e2, hne):
  match e2:
    case M.PPut{+k2, post2}:
      cong(Maybe<&2, Nat>, List<&2, M.PatchEntry>,
        M.store_get(M.apply_entry(e1, base), k2), M.store_get(base, k2),
        mv => M.rb_for_put(k2, post2, mv), apply_entry_other(e1, base, k2, hne))
    case M.PDel{+k2}:
      cong(Maybe<&2, Nat>, List<&2, M.PatchEntry>,
        M.store_get(M.apply_entry(e1, base), k2), M.store_get(base, k2),
        mv => M.rb_for_del(k2, mv), apply_entry_other(e1, base, k2, hne))

law compute_rollback_base_after_entry:
  for p: List<&2, M.PatchEntry>
  for +base: List<&2, M.KVEntry>
  for +e1: M.PatchEntry
  for hgt: {M.patch_all_gt(p, M.pe_key(e1)) == True{} : Bool}
  {M.compute_rollback(p, M.apply_entry(e1, base)) == M.compute_rollback(p, base) : List<&2, M.PatchEntry>}

def compute_rollback_base_after_entry(p, base, e1, hgt):
  match p:
    case Nil{}:
      {==}
    case +e2 <> +rest:
      and_k(Nat.is_lt(M.pe_key(e1), M.pe_key(e2)), M.patch_all_gt(rest, M.pe_key(e1)),
        {M.compute_rollback(e2 <> rest, M.apply_entry(e1, base)) == M.compute_rollback(e2 <> rest, base) : List<&2, M.PatchEntry>},
        hgt)(hlt => hgtr =>
          hne = nat_eq_false_of_lt(M.pe_key(e1), M.pe_key(e2), hlt)
          e_head = rb_for_entry_base_other(base, e1, e2, hne)
          e_tail = compute_rollback_base_after_entry(rest, base, e1, hgtr)
          %e_head : {List.append(&2, M.PatchEntry, M.rb_for_entry(M.apply_entry(e1, base), e2), M.compute_rollback(rest, M.apply_entry(e1, base))) ==
                     List.append(&2, M.PatchEntry, _, M.compute_rollback(rest, base)) : List<&2, M.PatchEntry>}
          %e_tail : {List.append(&2, M.PatchEntry, M.rb_for_entry(M.apply_entry(e1, base), e2), M.compute_rollback(rest, M.apply_entry(e1, base))) ==
                     List.append(&2, M.PatchEntry, M.rb_for_entry(M.apply_entry(e1, base), e2), _) : List<&2, M.PatchEntry>}
          {==})

law rb_for_put_same_mid:
  for prev: Maybe<&2, Nat>
  for +k: Nat
  for post: Nat
  for mid: List<&2, M.KVEntry>
  {M.store_get(M.apply_patch(M.rb_for_put(k, post, prev), mid), k) == prev : Maybe<&2, Nat>}

def rb_for_put_same_mid(prev, k, post, mid):
  match prev:
    case Some{prior}:
      store_get_put_eq(mid, k, prior)
    case None{}:
      store_get_remove_eq(mid, k)

law rb_for_del_same_mid:
  for prev: Maybe<&2, Nat>
  for +k: Nat
  for +base: List<&2, M.KVEntry>
  for +rest: List<&2, M.PatchEntry>
  for hgt: {M.patch_all_gt(rest, k) == True{} : Bool}
  {M.store_get(M.apply_patch(M.rb_for_del(k, prev), M.apply_patch(rest, M.store_delete(base, k))), k) ==
   prev : Maybe<&2, Nat>}

def rb_for_del_same_mid(prev, k, base, rest, hgt):
  match prev:
    case Some{prior}:
      store_get_put_eq(M.apply_patch(rest, M.store_delete(base, k)), k, prior)
    case None{}:
      Equal.trans(Maybe<&2, Nat>,
        M.store_get(M.apply_patch(rest, M.store_delete(base, k)), k),
        M.store_get(M.store_delete(base, k), k),
        None{},
        apply_patch_all_gt(rest, M.store_delete(base, k), k, hgt),
        store_get_remove_eq(base, k))

law rb_for_entry_same_mid:
  for +base: List<&2, M.KVEntry>
  for +e: M.PatchEntry
  for +rest: List<&2, M.PatchEntry>
  for hgt: {M.patch_all_gt(rest, M.pe_key(e)) == True{} : Bool}
  {M.store_get(M.apply_patch(M.rb_for_entry(base, e), M.apply_patch(rest, M.apply_entry(e, base))), M.pe_key(e)) ==
   M.store_get(base, M.pe_key(e)) : Maybe<&2, Nat>}

def rb_for_entry_same_mid(base, e, rest, hgt):
  match e:
    case M.PPut{+k, +post}:
      rb_for_put_same_mid(M.store_get(base, k), k, post, M.apply_patch(rest, M.store_put(base, k, post)))
    case M.PDel{+k}:
      rb_for_del_same_mid(M.store_get(base, k), k, base, rest, hgt)

law rollback_step_go:
  for eqb: Bool
  for +base: List<&2, M.KVEntry>
  for +e: M.PatchEntry
  for +rest: List<&2, M.PatchEntry>
  for +k: Nat
  for heq: {Nat.is_eq(M.pe_key(e), k) == eqb : Bool}
  for hgt: {M.patch_all_gt(rest, M.pe_key(e)) == True{} : Bool}
  for ih: {M.store_get(M.apply_patch(M.compute_rollback(rest, M.apply_entry(e, base)),
                         M.apply_patch(rest, M.apply_entry(e, base))), k) ==
           M.store_get(M.apply_entry(e, base), k) : Maybe<&2, Nat>}
  {M.store_get(M.apply_patch(List.append(&2, M.PatchEntry, M.rb_for_entry(base, e), M.compute_rollback(rest, base)),
                 M.apply_patch(rest, M.apply_entry(e, base))), k) ==
   M.store_get(base, k) : Maybe<&2, Nat>}

def rollback_step_go(eqb, base, e, rest, k, heq, hgt, ih):
  match eqb:
    case True{}:
      ek = Arith.nat_eq_to_equal(M.pe_key(e), k, heq)
      %ek : {M.store_get(M.apply_patch(List.append(&2, M.PatchEntry, M.rb_for_entry(base, e), M.compute_rollback(rest, base)),
               M.apply_patch(rest, M.apply_entry(e, base))), _) == M.store_get(base, _) : Maybe<&2, Nat>}
      +mid = M.apply_patch(rest, M.apply_entry(e, base))
      dup_k(Bool, M.patch_all_gt(rest, M.pe_key(e)), True{},
        {M.store_get(M.apply_patch(List.append(&2, M.PatchEntry, M.rb_for_entry(base, e), M.compute_rollback(rest, base)), mid), M.pe_key(e)) ==
         M.store_get(base, M.pe_key(e)) : Maybe<&2, Nat>}, hgt)(hg1 => hg2 =>
          s1 = cong(List<&2, M.KVEntry>, Maybe<&2, Nat>,
            M.apply_patch(List.append(&2, M.PatchEntry, M.rb_for_entry(base, e), M.compute_rollback(rest, base)), mid),
            M.apply_patch(M.compute_rollback(rest, base), M.apply_patch(M.rb_for_entry(base, e), mid)),
            st => M.store_get(st, M.pe_key(e)),
            apply_patch_app(M.rb_for_entry(base, e), M.compute_rollback(rest, base), mid))
          s2 = apply_patch_all_gt(M.compute_rollback(rest, base), M.apply_patch(M.rb_for_entry(base, e), mid),
            M.pe_key(e), compute_rollback_all_gt(rest, base, M.pe_key(e), hg1))
          s3 = rb_for_entry_same_mid(base, e, rest, hg2)
          Equal.trans(Maybe<&2, Nat>,
            M.store_get(M.apply_patch(List.append(&2, M.PatchEntry, M.rb_for_entry(base, e), M.compute_rollback(rest, base)), mid), M.pe_key(e)),
            M.store_get(M.apply_patch(M.compute_rollback(rest, base), M.apply_patch(M.rb_for_entry(base, e), mid)), M.pe_key(e)),
            M.store_get(base, M.pe_key(e)),
            s1,
            Equal.trans(Maybe<&2, Nat>,
              M.store_get(M.apply_patch(M.compute_rollback(rest, base), M.apply_patch(M.rb_for_entry(base, e), mid)), M.pe_key(e)),
              M.store_get(M.apply_patch(M.rb_for_entry(base, e), mid), M.pe_key(e)),
              M.store_get(base, M.pe_key(e)),
              s2, s3)))
    case False{}:
      +mid = M.apply_patch(rest, M.apply_entry(e, base))
      dup_k(Bool, Nat.is_eq(M.pe_key(e), k), False{},
        {M.store_get(M.apply_patch(List.append(&2, M.PatchEntry, M.rb_for_entry(base, e), M.compute_rollback(rest, base)), mid), k) ==
         M.store_get(base, k) : Maybe<&2, Nat>}, heq)(hne1 => hne2 =>
          s1 = cong(List<&2, M.KVEntry>, Maybe<&2, Nat>,
            M.apply_patch(List.append(&2, M.PatchEntry, M.rb_for_entry(base, e), M.compute_rollback(rest, base)), mid),
            M.apply_patch(M.compute_rollback(rest, base), M.apply_patch(M.rb_for_entry(base, e), mid)),
            st => M.store_get(st, k),
            apply_patch_app(M.rb_for_entry(base, e), M.compute_rollback(rest, base), mid))
          s2 = apply_patch_ext_pt(M.compute_rollback(rest, base),
            M.apply_patch(M.rb_for_entry(base, e), mid), mid, k,
            rb_for_entry_other(base, e, mid, k, hne1))
          erb = Equal.sym(List<&2, M.PatchEntry>,
            M.compute_rollback(rest, M.apply_entry(e, base)),
            M.compute_rollback(rest, base),
            compute_rollback_base_after_entry(rest, base, e, hgt))
          s3 = cong(List<&2, M.PatchEntry>, Maybe<&2, Nat>,
            M.compute_rollback(rest, base), M.compute_rollback(rest, M.apply_entry(e, base)),
            rb => M.store_get(M.apply_patch(rb, mid), k), erb)
          s4 = apply_entry_other(e, base, k, hne2)
          Equal.trans(Maybe<&2, Nat>,
            M.store_get(M.apply_patch(List.append(&2, M.PatchEntry, M.rb_for_entry(base, e), M.compute_rollback(rest, base)), mid), k),
            M.store_get(M.apply_patch(M.compute_rollback(rest, base), M.apply_patch(M.rb_for_entry(base, e), mid)), k),
            M.store_get(base, k),
            s1,
            Equal.trans(Maybe<&2, Nat>,
              M.store_get(M.apply_patch(M.compute_rollback(rest, base), M.apply_patch(M.rb_for_entry(base, e), mid)), k),
              M.store_get(M.apply_patch(M.compute_rollback(rest, base), mid), k),
              M.store_get(base, k),
              s2,
              Equal.trans(Maybe<&2, Nat>,
                M.store_get(M.apply_patch(M.compute_rollback(rest, base), mid), k),
                M.store_get(M.apply_patch(M.compute_rollback(rest, M.apply_entry(e, base)), mid), k),
                M.store_get(base, k),
                s3,
                Equal.trans(Maybe<&2, Nat>,
                  M.store_get(M.apply_patch(M.compute_rollback(rest, M.apply_entry(e, base)), mid), k),
                  M.store_get(M.apply_entry(e, base), k),
                  M.store_get(base, k),
                  ih, s4)))))

law rollback_left_inv_go:
  for p: List<&2, M.PatchEntry>
  for +base: List<&2, M.KVEntry>
  for +k: Nat
  for hs: {M.patch_is_strictly_sorted(p) == True{} : Bool}
  {M.store_get(M.apply_patch(M.compute_rollback(p, base), M.apply_patch(p, base)), k) ==
   M.store_get(base, k) : Maybe<&2, Nat>}

def rollback_left_inv_go(p, base, k, hs):
  match p:
    case Nil{}:
      {==}
    case +e <> +rest:
      and_k(M.patch_all_gt(rest, M.pe_key(e)), M.patch_is_strictly_sorted(rest),
        {M.store_get(M.apply_patch(M.compute_rollback(e <> rest, base), M.apply_patch(e <> rest, base)), k) ==
         M.store_get(base, k) : Maybe<&2, Nat>}, hs)(hgt => hsr =>
          rollback_step_go(Nat.is_eq(M.pe_key(e), k), base, e, rest, k, {==}, hgt,
            rollback_left_inv_go(rest, M.apply_entry(e, base), k, hsr)))

def Laws.rollback_patch_left_inverse(base, p, k, hs):
  rollback_left_inv_go(p, base, k, hs)

# Law 14: delete_nonexistent_preserves_base
law del_nonexistent_both:
  for +base: List<&2, M.KVEntry>
  for +k: Nat
  for hnone: {M.store_get(base, k) == None{} : Maybe<&2, Nat>}
  {M.store_get(M.apply_patch([M.PDel{k}], base), k) == None{} : Maybe<&2, Nat>}
  & {M.store_get(M.apply_patch(M.compute_rollback([M.PDel{k}], base), M.apply_patch([M.PDel{k}], base)), k) == None{} : Maybe<&2, Nat>}

def del_nonexistent_both(base, k, hnone):
  p1 = store_get_remove_eq(base, k)
  p2 = Equal.trans(Maybe<&2, Nat>,
    M.store_get(M.apply_patch(M.compute_rollback([M.PDel{k}], base), M.apply_patch([M.PDel{k}], base)), k),
    M.store_get(base, k),
    None{},
    Laws.rollback_patch_left_inverse(base, [M.PDel{k}], k, {==}),
    hnone)
  (p1, p2)

def Laws.delete_nonexistent_preserves_base(base, k, other):
  (hnone => del_nonexistent_both(base, k, hnone),
   hne => store_get_remove_neq(base, k, other, hne))

# Law 15: native_delete_matches_empty_tombstone
law legacy_get_cons_val_eq:
  for +k: Nat
  for v: Nat
  for s: List<&2, M.LegacyEntry>
  {M.legacy_get(M.LVal{k, v} <> s, k) == Some{v} : Maybe<&2, Nat>}

def legacy_get_cons_val_eq(k, v, s):
  %sym_t(Nat.is_eq(k, k), Arith.nat_eq_refl(k)) : {M.pick_maybe_nat(_, v, M.legacy_get(s, k)) == Some{v} : Maybe<&2, Nat>}
  {==}

law legacy_get_cons_val_neq:
  for +k1: Nat
  for +k2: Nat
  for v: Nat
  for s: List<&2, M.LegacyEntry>
  for hne: {Nat.is_eq(k1, k2) == False{} : Bool}
  {M.legacy_get(M.LVal{k1, v} <> s, k2) == M.legacy_get(s, k2) : Maybe<&2, Nat>}

def legacy_get_cons_val_neq(k1, k2, v, s, hne):
  %sym_f(Nat.is_eq(k1, k2), hne) : {M.pick_maybe_nat(_, v, M.legacy_get(s, k2)) == M.legacy_get(s, k2) : Maybe<&2, Nat>}
  {==}

law legacy_get_cons_tomb_eq:
  for +k: Nat
  for s: List<&2, M.LegacyEntry>
  {M.legacy_get(M.LTomb{k} <> s, k) == None{} : Maybe<&2, Nat>}

def legacy_get_cons_tomb_eq(k, s):
  %sym_t(Nat.is_eq(k, k), Arith.nat_eq_refl(k)) : {M.pick_tomb_none(_, M.legacy_get(s, k)) == None{} : Maybe<&2, Nat>}
  {==}

law legacy_get_cons_tomb_neq:
  for +k1: Nat
  for +k2: Nat
  for s: List<&2, M.LegacyEntry>
  for hne: {Nat.is_eq(k1, k2) == False{} : Bool}
  {M.legacy_get(M.LTomb{k1} <> s, k2) == M.legacy_get(s, k2) : Maybe<&2, Nat>}

def legacy_get_cons_tomb_neq(k1, k2, s, hne):
  %sym_f(Nat.is_eq(k1, k2), hne) : {M.pick_tomb_none(_, M.legacy_get(s, k2)) == M.legacy_get(s, k2) : Maybe<&2, Nat>}
  {==}

law legacy_get_remove_neq_val_step:
  for hit: Bool
  for +ek: Nat
  for ev: Nat
  for +k1: Nat
  for +k2: Nat
  for rest: List<&2, M.LegacyEntry>
  for hne: {Nat.is_eq(k1, k2) == False{} : Bool}
  for hhit: {Nat.is_eq(ek, k1) == hit : Bool}
  for ih: {M.legacy_get(M.legacy_remove(rest, k1), k2) == M.legacy_get(rest, k2) : Maybe<&2, Nat>}
  {M.legacy_get(M.legacy_remove_keep(hit, M.LVal{ek, ev}, M.legacy_remove(rest, k1)), k2) ==
   M.legacy_get(M.LVal{ek, ev} <> rest, k2) : Maybe<&2, Nat>}

def legacy_get_remove_neq_val_step(hit, ek, ev, k1, k2, rest, hne, hhit, ih):
  match hit:
    case True{}:
      ek_eq = Arith.nat_eq_to_equal(ek, k1, hhit)
      ek_ne_k2 = Equal.trans(Bool, Nat.is_eq(ek, k2), Nat.is_eq(k1, k2), False{},
        cong(Nat, Bool, ek, k1, x => Nat.is_eq(x, k2), ek_eq), hne)
      Equal.trans(Maybe<&2, Nat>,
        M.legacy_get(M.legacy_remove(rest, k1), k2),
        M.legacy_get(rest, k2),
        M.legacy_get(M.LVal{ek, ev} <> rest, k2),
        ih,
        Equal.sym(Maybe<&2, Nat>, M.legacy_get(M.LVal{ek, ev} <> rest, k2), M.legacy_get(rest, k2),
          legacy_get_cons_val_neq(ek, k2, ev, rest, ek_ne_k2)))
    case False{}:
      cong(Maybe<&2, Nat>, Maybe<&2, Nat>,
        M.legacy_get(M.legacy_remove(rest, k1), k2), M.legacy_get(rest, k2),
        fb => M.pick_maybe_nat(Nat.is_eq(ek, k2), ev, fb), ih)

law legacy_get_remove_neq_tomb_step:
  for hit: Bool
  for +ek: Nat
  for +k1: Nat
  for +k2: Nat
  for rest: List<&2, M.LegacyEntry>
  for hne: {Nat.is_eq(k1, k2) == False{} : Bool}
  for hhit: {Nat.is_eq(ek, k1) == hit : Bool}
  for ih: {M.legacy_get(M.legacy_remove(rest, k1), k2) == M.legacy_get(rest, k2) : Maybe<&2, Nat>}
  {M.legacy_get(M.legacy_remove_keep(hit, M.LTomb{ek}, M.legacy_remove(rest, k1)), k2) ==
   M.legacy_get(M.LTomb{ek} <> rest, k2) : Maybe<&2, Nat>}

def legacy_get_remove_neq_tomb_step(hit, ek, k1, k2, rest, hne, hhit, ih):
  match hit:
    case True{}:
      ek_eq = Arith.nat_eq_to_equal(ek, k1, hhit)
      ek_ne_k2 = Equal.trans(Bool, Nat.is_eq(ek, k2), Nat.is_eq(k1, k2), False{},
        cong(Nat, Bool, ek, k1, x => Nat.is_eq(x, k2), ek_eq), hne)
      Equal.trans(Maybe<&2, Nat>,
        M.legacy_get(M.legacy_remove(rest, k1), k2),
        M.legacy_get(rest, k2),
        M.legacy_get(M.LTomb{ek} <> rest, k2),
        ih,
        Equal.sym(Maybe<&2, Nat>, M.legacy_get(M.LTomb{ek} <> rest, k2), M.legacy_get(rest, k2),
          legacy_get_cons_tomb_neq(ek, k2, rest, ek_ne_k2)))
    case False{}:
      cong(Maybe<&2, Nat>, Maybe<&2, Nat>,
        M.legacy_get(M.legacy_remove(rest, k1), k2), M.legacy_get(rest, k2),
        fb => M.pick_tomb_none(Nat.is_eq(ek, k2), fb), ih)

law legacy_get_remove_neq:
  for s: List<&2, M.LegacyEntry>
  for +k1: Nat
  for +k2: Nat
  for hne: {Nat.is_eq(k1, k2) == False{} : Bool}
  {M.legacy_get(M.legacy_remove(s, k1), k2) == M.legacy_get(s, k2) : Maybe<&2, Nat>}

def legacy_get_remove_neq(s, k1, k2, hne):
  match s:
    case Nil{}:
      {==}
    case M.LVal{+ek, +ev} <> +rest:
      dup_k(Bool, Nat.is_eq(k1, k2), False{},
        {M.legacy_get(M.legacy_remove(M.LVal{ek, ev} <> rest, k1), k2) == M.legacy_get(M.LVal{ek, ev} <> rest, k2) : Maybe<&2, Nat>}, hne)(h1 => h2 =>
          legacy_get_remove_neq_val_step(Nat.is_eq(ek, k1), ek, ev, k1, k2, rest, h1, {==},
            legacy_get_remove_neq(rest, k1, k2, h2)))
    case M.LTomb{+ek} <> +rest:
      dup_k(Bool, Nat.is_eq(k1, k2), False{},
        {M.legacy_get(M.legacy_remove(M.LTomb{ek} <> rest, k1), k2) == M.legacy_get(M.LTomb{ek} <> rest, k2) : Maybe<&2, Nat>}, hne)(h1 => h2 =>
          legacy_get_remove_neq_tomb_step(Nat.is_eq(ek, k1), ek, k1, k2, rest, h1, {==},
            legacy_get_remove_neq(rest, k1, k2, h2)))

law apply_entry_legacy_other:
  for e: M.PatchEntry
  for +ls: List<&2, M.LegacyEntry>
  for +q: Nat
  for hne: {Nat.is_eq(M.pe_key(e), q) == False{} : Bool}
  {M.legacy_get(M.apply_entry_legacy(e, ls), q) == M.legacy_get(ls, q) : Maybe<&2, Nat>}

def apply_entry_legacy_other(e, ls, q, hne):
  match e:
    case M.PPut{+k, +v}:
      dup_k(Bool, Nat.is_eq(k, q), False{},
        {M.legacy_get(M.LVal{k, v} <> M.legacy_remove(ls, k), q) == M.legacy_get(ls, q) : Maybe<&2, Nat>}, hne)(ha => hb =>
          Equal.trans(Maybe<&2, Nat>,
            M.legacy_get(M.LVal{k, v} <> M.legacy_remove(ls, k), q),
            M.legacy_get(M.legacy_remove(ls, k), q),
            M.legacy_get(ls, q),
            legacy_get_cons_val_neq(k, q, v, M.legacy_remove(ls, k), ha),
            legacy_get_remove_neq(ls, k, q, hb)))
    case M.PDel{+k}:
      dup_k(Bool, Nat.is_eq(k, q), False{},
        {M.legacy_get(M.LTomb{k} <> M.legacy_remove(ls, k), q) == M.legacy_get(ls, q) : Maybe<&2, Nat>}, hne)(ha => hb =>
          Equal.trans(Maybe<&2, Nat>,
            M.legacy_get(M.LTomb{k} <> M.legacy_remove(ls, k), q),
            M.legacy_get(M.legacy_remove(ls, k), q),
            M.legacy_get(ls, q),
            legacy_get_cons_tomb_neq(k, q, M.legacy_remove(ls, k), ha),
            legacy_get_remove_neq(ls, k, q, hb)))

law apply_entry_native_vs_legacy_go:
  for eqb: Bool
  for +e: M.PatchEntry
  for +s: List<&2, M.KVEntry>
  for +ls: List<&2, M.LegacyEntry>
  for +q: Nat
  for heq: {Nat.is_eq(M.pe_key(e), q) == eqb : Bool}
  for h: {M.store_get(s, q) == M.legacy_get(ls, q) : Maybe<&2, Nat>}
  {M.store_get(M.apply_entry(e, s), q) == M.legacy_get(M.apply_entry_legacy(e, ls), q) : Maybe<&2, Nat>}

def apply_entry_native_vs_legacy_go(eqb, e, s, ls, q, heq, h):
  match eqb:
    case True{}:
      match e:
        case M.PPut{+k, +v}:
          kq = Arith.nat_eq_to_equal(k, q, heq)
          %kq : {M.store_get(M.store_put(s, k, v), _) == M.legacy_get(M.legacy_put(ls, k, v), _) : Maybe<&2, Nat>}
          Equal.trans(Maybe<&2, Nat>,
            M.store_get(M.store_put(s, k, v), k), Some{v}, M.legacy_get(M.legacy_put(ls, k, v), k),
            store_get_put_eq(s, k, v),
            Equal.sym(Maybe<&2, Nat>, M.legacy_get(M.legacy_put(ls, k, v), k), Some{v},
              legacy_get_cons_val_eq(k, v, M.legacy_remove(ls, k))))
        case M.PDel{+k}:
          kq = Arith.nat_eq_to_equal(k, q, heq)
          %kq : {M.store_get(M.store_remove(s, k), _) == M.legacy_get(M.legacy_delete(ls, k), _) : Maybe<&2, Nat>}
          Equal.trans(Maybe<&2, Nat>,
            M.store_get(M.store_remove(s, k), k), None{}, M.legacy_get(M.legacy_delete(ls, k), k),
            store_get_remove_eq(s, k),
            Equal.sym(Maybe<&2, Nat>, M.legacy_get(M.legacy_delete(ls, k), k), None{},
              legacy_get_cons_tomb_eq(k, M.legacy_remove(ls, k))))
    case False{}:
      dup_k(Bool, Nat.is_eq(M.pe_key(e), q), False{},
        {M.store_get(M.apply_entry(e, s), q) == M.legacy_get(M.apply_entry_legacy(e, ls), q) : Maybe<&2, Nat>},
        heq)(h1 => h2 =>
          s_eq = apply_entry_other(e, s, q, h1)
          l_eq = apply_entry_legacy_other(e, ls, q, h2)
          Equal.trans(Maybe<&2, Nat>,
            M.store_get(M.apply_entry(e, s), q), M.store_get(s, q), M.legacy_get(M.apply_entry_legacy(e, ls), q),
            s_eq,
            Equal.trans(Maybe<&2, Nat>, M.store_get(s, q), M.legacy_get(ls, q), M.legacy_get(M.apply_entry_legacy(e, ls), q),
              h, Equal.sym(Maybe<&2, Nat>, M.legacy_get(M.apply_entry_legacy(e, ls), q), M.legacy_get(ls, q), l_eq))))

law apply_patch_native_vs_legacy:
  for p: List<&2, M.PatchEntry>
  for +s: List<&2, M.KVEntry>
  for +ls: List<&2, M.LegacyEntry>
  for +q: Nat
  for h: {M.store_get(s, q) == M.legacy_get(ls, q) : Maybe<&2, Nat>}
  {M.store_get(M.apply_patch(p, s), q) == M.legacy_get(M.apply_patch_legacy(p, ls), q) : Maybe<&2, Nat>}

def apply_patch_native_vs_legacy(p, s, ls, q, h):
  match p:
    case Nil{}:
      h
    case +e <> rest:
      apply_patch_native_vs_legacy(rest, M.apply_entry(e, s), M.apply_entry_legacy(e, ls), q,
        apply_entry_native_vs_legacy_go(Nat.is_eq(M.pe_key(e), q), e, s, ls, q, {==}, h))

law to_legacy_get:
  for base: List<&2, M.KVEntry>
  for +q: Nat
  {M.store_get(base, q) == M.legacy_get(M.to_legacy(base), q) : Maybe<&2, Nat>}

def to_legacy_get(base, q):
  match base:
    case Nil{}:
      {==}
    case M.KV{ek, ev} <> +rest:
      cong(Maybe<&2, Nat>, Maybe<&2, Nat>,
        M.store_get(rest, q), M.legacy_get(M.to_legacy(rest), q),
        fb => M.pick_maybe_nat(Nat.is_eq(ek, q), ev, fb), to_legacy_get(rest, q))

def Laws.native_delete_matches_empty_tombstone(base, p, k):
  apply_patch_native_vs_legacy(p, base, M.to_legacy(base), k, to_legacy_get(base, k))

# Laws 16, 17, 18, 19: VersionedStore Pop, Multi-Pop, HotStateCache, FinalityWatermark
law hp_has_remove_eq_step:
  for hit: Bool
  for +eh: Nat
  for ep: List<&2, M.PatchEntry>
  for +h: Nat
  for rest: List<&2, M.HeightPatch>
  for hhit: {Nat.is_eq(eh, h) == hit : Bool}
  for ih: {M.hp_has(M.hp_remove(rest, h), h) == False{} : Bool}
  {M.hp_has(M.hp_remove_keep(hit, M.HP{eh, ep}, M.hp_remove(rest, h)), h) == False{} : Bool}

def hp_has_remove_eq_step(hit, eh, ep, h, rest, hhit, ih):
  match hit:
    case True{}:
      ih
    case False{}:
      bool_or_false_intro(Nat.is_eq(eh, h), M.hp_has(M.hp_remove(rest, h), h), hhit, ih)

law hp_has_remove_eq:
  for hps: List<&2, M.HeightPatch>
  for +h: Nat
  {M.hp_has(M.hp_remove(hps, h), h) == False{} : Bool}

def hp_has_remove_eq(hps, h):
  match hps:
    case Nil{}:
      {==}
    case M.HP{+eh, ep} <> +rest:
      hp_has_remove_eq_step(Nat.is_eq(eh, h), eh, ep, h, rest, {==}, hp_has_remove_eq(rest, h))

law hp_get_cons_eq:
  for +h: Nat
  for p: List<&2, M.PatchEntry>
  for rest: List<&2, M.HeightPatch>
  {M.hp_get(M.HP{h, p} <> rest, h) == Some{p} : Maybe<&2, List<&2, M.PatchEntry>>}

def hp_get_cons_eq(h, p, rest):
  %sym_t(Nat.is_eq(h, h), Arith.nat_eq_refl(h)) : {M.pick_maybe_patch(_, p, M.hp_get(rest, h)) == Some{p} : Maybe<&2, List<&2, M.PatchEntry>>}
  {==}

law hp_get_cons_neq:
  for +h1: Nat
  for +h2: Nat
  for p: List<&2, M.PatchEntry>
  for rest: List<&2, M.HeightPatch>
  for hne: {Nat.is_eq(h1, h2) == False{} : Bool}
  {M.hp_get(M.HP{h1, p} <> rest, h2) == M.hp_get(rest, h2) : Maybe<&2, List<&2, M.PatchEntry>>}

def hp_get_cons_neq(h1, h2, p, rest, hne):
  %sym_f(Nat.is_eq(h1, h2), hne) : {M.pick_maybe_patch(_, p, M.hp_get(rest, h2)) == M.hp_get(rest, h2) : Maybe<&2, List<&2, M.PatchEntry>>}
  {==}

law hp_get_remove_neq_step:
  for hit: Bool
  for +eh: Nat
  for ep: List<&2, M.PatchEntry>
  for +h1: Nat
  for +h2: Nat
  for rest: List<&2, M.HeightPatch>
  for hne: {Nat.is_eq(h1, h2) == False{} : Bool}
  for hhit: {Nat.is_eq(eh, h1) == hit : Bool}
  for ih: {M.hp_get(M.hp_remove(rest, h1), h2) == M.hp_get(rest, h2) : Maybe<&2, List<&2, M.PatchEntry>>}
  {M.hp_get(M.hp_remove_keep(hit, M.HP{eh, ep}, M.hp_remove(rest, h1)), h2) ==
   M.hp_get(M.HP{eh, ep} <> rest, h2) : Maybe<&2, List<&2, M.PatchEntry>>}

def hp_get_remove_neq_step(hit, eh, ep, h1, h2, rest, hne, hhit, ih):
  match hit:
    case True{}:
      eh_eq = Arith.nat_eq_to_equal(eh, h1, hhit)
      eh_ne_h2 = Equal.trans(Bool, Nat.is_eq(eh, h2), Nat.is_eq(h1, h2), False{},
        cong(Nat, Bool, eh, h1, x => Nat.is_eq(x, h2), eh_eq), hne)
      Equal.trans(Maybe<&2, List<&2, M.PatchEntry>>,
        M.hp_get(M.hp_remove(rest, h1), h2),
        M.hp_get(rest, h2),
        M.hp_get(M.HP{eh, ep} <> rest, h2),
        ih,
        Equal.sym(Maybe<&2, List<&2, M.PatchEntry>>,
          M.hp_get(M.HP{eh, ep} <> rest, h2), M.hp_get(rest, h2),
          hp_get_cons_neq(eh, h2, ep, rest, eh_ne_h2)))
    case False{}:
      cong(Maybe<&2, List<&2, M.PatchEntry>>, Maybe<&2, List<&2, M.PatchEntry>>,
        M.hp_get(M.hp_remove(rest, h1), h2), M.hp_get(rest, h2),
        fb => M.pick_maybe_patch(Nat.is_eq(eh, h2), ep, fb), ih)

law hp_get_remove_neq:
  for hps: List<&2, M.HeightPatch>
  for +h1: Nat
  for +h2: Nat
  for hne: {Nat.is_eq(h1, h2) == False{} : Bool}
  {M.hp_get(M.hp_remove(hps, h1), h2) == M.hp_get(hps, h2) : Maybe<&2, List<&2, M.PatchEntry>>}

def hp_get_remove_neq(hps, h1, h2, hne):
  match hps:
    case Nil{}:
      {==}
    case M.HP{+eh, +ep} <> +rest:
      dup_k(Bool, Nat.is_eq(h1, h2), False{},
        {M.hp_get(M.hp_remove(M.HP{eh, ep} <> rest, h1), h2) == M.hp_get(M.HP{eh, ep} <> rest, h2) : Maybe<&2, List<&2, M.PatchEntry>>}, hne)(ha => hb =>
          hp_get_remove_neq_step(Nat.is_eq(eh, h1), eh, ep, h1, h2, rest, ha, {==},
            hp_get_remove_neq(rest, h1, h2, hb)))

law vs_pop_after_add_eq:
  for +h: Nat
  for +fin: Nat
  for +fr: List<&2, M.KVEntry>
  for +hot: List<&2, M.KVEntry>
  for +fwds: List<&2, M.HeightPatch>
  for +rbs: List<&2, M.HeightPatch>
  for +p: List<&2, M.PatchEntry>
  for hfin: {Nat.is_le(fin, h) == True{} : Bool}
  {M.vs_pop(M.vs_add(M.VS{h, fin, fr, hot, fwds, rbs}, p)) ==
   M.VS{h, fin,
     M.apply_patch(M.compute_rollback(p, fr), M.apply_patch(p, fr)),
     M.pop_update_hot(M.compute_rollback(p, fr), M.apply_patch(p, hot)),
     M.pop_clean_patches(M.HP{1n+h, p} <> M.hp_remove(fwds, 1n+h), 1n+h),
     M.pop_clean_patches(M.HP{1n+h, M.compute_rollback(p, fr)} <> M.hp_remove(rbs, 1n+h), 1n+h)} : M.VersionedStore}

def vs_pop_after_add_eq(h, fin, fr, hot, fwds, rbs, p, hfin):
  hblk = nat_le_succ_false(h, fin, hfin)
  +h1 = {1n+h : Nat}
  +rb = M.compute_rollback(p, fr)
  +fwds1 = {M.HP{h1, p} <> M.hp_remove(fwds, h1) : List<&2, M.HeightPatch>}
  +rbs1 = {M.HP{h1, rb} <> M.hp_remove(rbs, h1) : List<&2, M.HeightPatch>}
  hget = hp_get_cons_eq(h1, rb, M.hp_remove(rbs, h1))
  %sym_f(Nat.is_le(h1, fin), hblk) : {M.vs_pop_do(_, h1, fin, M.apply_patch(p, fr), M.apply_patch(p, hot), fwds1, rbs1) ==
           M.VS{h, fin, M.apply_patch(rb, M.apply_patch(p, fr)), M.pop_update_hot(rb, M.apply_patch(p, hot)),
             M.pop_clean_patches(fwds1, h1), M.pop_clean_patches(rbs1, h1)} : M.VersionedStore}
  %Equal.sym(Maybe<&2, List<&2, M.PatchEntry>>, M.hp_get(rbs1, h1), Some{rb}, hget) : {M.VS{h, fin,
             M.apply_patch(Maybe.default(&2, List<&2, M.PatchEntry>, _, Nil{}), M.apply_patch(p, fr)),
             M.pop_update_hot(Maybe.default(&2, List<&2, M.PatchEntry>, _, Nil{}), M.apply_patch(p, hot)),
             M.pop_clean_patches(fwds1, h1), M.pop_clean_patches(rbs1, h1)} ==
           M.VS{h, fin, M.apply_patch(rb, M.apply_patch(p, fr)), M.pop_update_hot(rb, M.apply_patch(p, hot)),
             M.pop_clean_patches(fwds1, h1), M.pop_clean_patches(rbs1, h1)} : M.VersionedStore}
  {==}

def Laws.pop_restores_frontier_and_cleans_patches(vs, p, k, hs, hfin):
  match vs:
    case M.VS{+h, +fin, +fr, +hot, +fwds, +rbs}:
      +h1 = {1n+h : Nat}
      +rb = M.compute_rollback(p, fr)
      +fwds_c = M.pop_clean_patches(M.HP{h1, p} <> M.hp_remove(fwds, h1), h1)
      +rbs_c = M.pop_clean_patches(M.HP{h1, rb} <> M.hp_remove(rbs, h1), h1)
      +rhs_vs = {M.VS{h, fin, M.apply_patch(rb, M.apply_patch(p, fr)),
                   M.pop_update_hot(rb, M.apply_patch(p, hot)), fwds_c, rbs_c} : M.VersionedStore}
      +popped = M.vs_pop(M.vs_add(M.VS{h, fin, fr, hot, fwds, rbs}, p))
      ev = vs_pop_after_add_eq(h, fin, fr, hot, fwds, rbs, p, hfin)
      dup_k(M.VersionedStore, popped, rhs_vs,
        {M.vs_height(popped) == h : Nat}
        & {M.vs_frontier_get(popped, k) == M.store_get(fr, k) : Maybe<&2, Nat>}
        & {M.vs_has_patch_at(popped, h1) == False{} : Bool}, ev)(ev1 => ev23 =>
          dup_k(M.VersionedStore, popped, rhs_vs,
            {M.vs_height(popped) == h : Nat}
            & {M.vs_frontier_get(popped, k) == M.store_get(fr, k) : Maybe<&2, Nat>}
            & {M.vs_has_patch_at(popped, h1) == False{} : Bool}, ev23)(ev2 => ev3 =>
              p_h = cong(M.VersionedStore, Nat, popped, rhs_vs, x => M.vs_height(x), ev1)
              p_fr = Equal.trans(Maybe<&2, Nat>,
                M.vs_frontier_get(popped, k),
                M.store_get(M.apply_patch(rb, M.apply_patch(p, fr)), k),
                M.store_get(fr, k),
                cong(M.VersionedStore, Maybe<&2, Nat>, popped, rhs_vs, x => M.vs_frontier_get(x, k), ev2),
                Laws.rollback_patch_left_inverse(fr, p, k, hs))
              p_clean = Equal.trans(Bool,
                M.vs_has_patch_at(popped, h1),
                Bool.or(M.hp_has(fwds_c, h1), M.hp_has(rbs_c, h1)),
                False{},
                cong(M.VersionedStore, Bool, popped, rhs_vs, x => M.vs_has_patch_at(x, h1), ev3),
                bool_or_false_intro(M.hp_has(fwds_c, h1), M.hp_has(rbs_c, h1),
                  hp_has_remove_eq(M.HP{h1, p} <> M.hp_remove(fwds, h1), h1),
                  hp_has_remove_eq(M.HP{h1, rb} <> M.hp_remove(rbs, h1), h1)))
              (p_h, (p_fr, p_clean))))

# Law 17: pop_n_restores_ancestor_exact (modularly decomposed: finalized -> height -> rbs -> frontier)
law vs_pop_n_succ_r:
  for n: Nat
  for vs: M.VersionedStore
  {M.vs_pop_n(1n+n, vs) == M.vs_pop(M.vs_pop_n(n, vs)) : M.VersionedStore}

def vs_pop_n_succ_r(n, vs):
  match n:
    case 0n:
      {==}
    case 1n+np:
      vs_pop_n_succ_r(np, M.vs_pop(vs))

law vs_pop_do_finalized:
  for blocked: Bool
  for +h: Nat
  for fin: Nat
  for fr: List<&2, M.KVEntry>
  for hot: List<&2, M.KVEntry>
  for fwds: List<&2, M.HeightPatch>
  for +rbs: List<&2, M.HeightPatch>
  {M.vs_finalized(M.vs_pop_do(blocked, h, fin, fr, hot, fwds, rbs)) == fin : Nat}

def vs_pop_do_finalized(blocked, h, fin, fr, hot, fwds, rbs):
  match blocked h:
    case True{} _:
      {==}
    case False{} 0n:
      {==}
    case False{} 1n+_:
      {==}

law vs_pop_finalized:
  for vs: M.VersionedStore
  {M.vs_finalized(M.vs_pop(vs)) == M.vs_finalized(vs) : Nat}

def vs_pop_finalized(vs):
  match vs:
    case M.VS{+h, +fin, fr, hot, fwds, rbs}:
      vs_pop_do_finalized(Nat.is_le(h, fin), h, fin, fr, hot, fwds, rbs)

law vs_pop_n_finalized:
  for n: Nat
  for +vs: M.VersionedStore
  {M.vs_finalized(M.vs_pop_n(n, vs)) == M.vs_finalized(vs) : Nat}

def vs_pop_n_finalized(n, vs):
  match n:
    case 0n:
      {==}
    case 1n+np:
      Equal.trans(Nat,
        M.vs_finalized(M.vs_pop_n(np, M.vs_pop(vs))),
        M.vs_finalized(M.vs_pop(vs)),
        M.vs_finalized(vs),
        vs_pop_n_finalized(np, M.vs_pop(vs)),
        vs_pop_finalized(vs))

law vs_add_many_finalized:
  for ps: List<&2, List<&2, M.PatchEntry>>
  for vs: M.VersionedStore
  {M.vs_finalized(M.vs_add_many(ps, vs)) == M.vs_finalized(vs) : Nat}

def vs_add_many_finalized(ps, vs):
  match ps:
    case Nil{}:
      {==}
    case p <> rest:
      match vs:
        case M.VS{h, fin, fr, hot, fwds, rbs}:
          vs_add_many_finalized(rest, M.vs_add(M.VS{h, fin, fr, hot, fwds, rbs}, p))

law pop_n_finalized:
  for +ps: List<&2, List<&2, M.PatchEntry>>
  for +vs: M.VersionedStore
  {M.vs_finalized(M.vs_pop_n(List.length(&2, List<&2, M.PatchEntry>, ps), M.vs_add_many(ps, vs))) == M.vs_finalized(vs) : Nat}

def pop_n_finalized(ps, vs):
  Equal.trans(Nat,
    M.vs_finalized(M.vs_pop_n(List.length(&2, List<&2, M.PatchEntry>, ps), M.vs_add_many(ps, vs))),
    M.vs_finalized(M.vs_add_many(ps, vs)),
    M.vs_finalized(vs),
    vs_pop_n_finalized(List.length(&2, List<&2, M.PatchEntry>, ps), M.vs_add_many(ps, vs)),
    vs_add_many_finalized(ps, vs))

law vs_pop_step_h:
  for vs: M.VersionedStore
  for +h: Nat
  for +fin: Nat
  for eh: {M.vs_height(vs) == 1n+h : Nat}
  for efin: {M.vs_finalized(vs) == fin : Nat}
  for hfin: {Nat.is_le(fin, h) == True{} : Bool}
  {M.vs_height(M.vs_pop(vs)) == h : Nat}

def vs_pop_step_h(vs, h, fin, eh, efin, hfin):
  match vs:
    case M.VS{+vh, +vfin, fr, hot, fwds, rbs}:
      %Equal.sym(Nat, vh, 1n+h, eh) : {M.vs_height(M.vs_pop(M.VS{_, vfin, fr, hot, fwds, rbs})) == h : Nat}
      %Equal.sym(Nat, vfin, fin, efin) : {M.vs_height(M.vs_pop(M.VS{1n+h, _, fr, hot, fwds, rbs})) == h : Nat}
      hblk = nat_le_succ_false(h, fin, hfin)
      %sym_f(Nat.is_le(1n+h, fin), hblk) : {M.vs_height(M.vs_pop_do(_, 1n+h, fin, fr, hot, fwds, rbs)) == h : Nat}
      {==}

law vs_pop_step_rbs:
  for vs: M.VersionedStore
  for +h: Nat
  for +fin: Nat
  for eh: {M.vs_height(vs) == 1n+h : Nat}
  for efin: {M.vs_finalized(vs) == fin : Nat}
  for hfin: {Nat.is_le(fin, h) == True{} : Bool}
  {M.vs_rbs(M.vs_pop(vs)) == M.pop_clean_patches(M.vs_rbs(vs), 1n+h) : List<&2, M.HeightPatch>}

def vs_pop_step_rbs(vs, h, fin, eh, efin, hfin):
  match vs:
    case M.VS{+vh, +vfin, fr, hot, fwds, +rbs}:
      %Equal.sym(Nat, vh, 1n+h, eh) : {M.vs_rbs(M.vs_pop(M.VS{_, vfin, fr, hot, fwds, rbs})) == M.pop_clean_patches(rbs, 1n+h) : List<&2, M.HeightPatch>}
      %Equal.sym(Nat, vfin, fin, efin) : {M.vs_rbs(M.vs_pop(M.VS{1n+h, _, fr, hot, fwds, rbs})) == M.pop_clean_patches(rbs, 1n+h) : List<&2, M.HeightPatch>}
      hblk = nat_le_succ_false(h, fin, hfin)
      %sym_f(Nat.is_le(1n+h, fin), hblk) : {M.vs_rbs(M.vs_pop_do(_, 1n+h, fin, fr, hot, fwds, rbs)) == M.pop_clean_patches(rbs, 1n+h) : List<&2, M.HeightPatch>}
      {==}

law vs_pop_step_fr:
  for vs: M.VersionedStore
  for +h: Nat
  for +fin: Nat
  for eh: {M.vs_height(vs) == 1n+h : Nat}
  for efin: {M.vs_finalized(vs) == fin : Nat}
  for hfin: {Nat.is_le(fin, h) == True{} : Bool}
  {M.vs_frontier(M.vs_pop(vs)) ==
   M.apply_patch(Maybe.default(&2, List<&2, M.PatchEntry>, M.hp_get(M.vs_rbs(vs), 1n+h), Nil{}),
     M.vs_frontier(vs)) : List<&2, M.KVEntry>}

def vs_pop_step_fr(vs, h, fin, eh, efin, hfin):
  match vs:
    case M.VS{+vh, +vfin, fr, hot, fwds, +rbs}:
      %Equal.sym(Nat, vh, 1n+h, eh) : {M.vs_frontier(M.vs_pop(M.VS{_, vfin, fr, hot, fwds, rbs})) ==
             M.apply_patch(Maybe.default(&2, List<&2, M.PatchEntry>, M.hp_get(rbs, 1n+h), Nil{}), fr) : List<&2, M.KVEntry>}
      %Equal.sym(Nat, vfin, fin, efin) : {M.vs_frontier(M.vs_pop(M.VS{1n+h, _, fr, hot, fwds, rbs})) ==
               M.apply_patch(Maybe.default(&2, List<&2, M.PatchEntry>, M.hp_get(rbs, 1n+h), Nil{}), fr) : List<&2, M.KVEntry>}
      hblk = nat_le_succ_false(h, fin, hfin)
      %sym_f(Nat.is_le(1n+h, fin), hblk) : {M.vs_frontier(M.vs_pop_do(_, 1n+h, fin, fr, hot, fwds, rbs)) ==
               M.apply_patch(Maybe.default(&2, List<&2, M.PatchEntry>, M.hp_get(rbs, 1n+h), Nil{}), fr) : List<&2, M.KVEntry>}
      {==}

law pop_n_height:
  for ps: List<&2, List<&2, M.PatchEntry>>
  for +vs: M.VersionedStore
  for hfin: {Nat.is_le(M.vs_finalized(vs), M.vs_height(vs)) == True{} : Bool}
  {M.vs_height(M.vs_pop_n(List.length(&2, List<&2, M.PatchEntry>, ps), M.vs_add_many(ps, vs))) == M.vs_height(vs) : Nat}

def pop_n_height(ps, vs, hfin):
  match ps:
    case Nil{}:
      {==}
    case +p <> +rest:
      match vs:
        case M.VS{+h, +fin, +fr, +hot, +fwds, +rbs}:
          +vs0 = {M.VS{h, fin, fr, hot, fwds, rbs} : M.VersionedStore}
          +vs1 = M.vs_add(vs0, p)
          +mid = M.vs_pop_n(List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))
          dup_k(Bool, Nat.is_le(fin, h), True{},
            {M.vs_height(M.vs_pop_n(1n+List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))) == h : Nat},
            hfin)(hf1 => hf2 =>
              hfin1 = Arith.nat_lt_implies_le(fin, 1n+h, Arith.nat_le_trans_lt(fin, h, 1n+h, hf1, Arith.nat_lt_succ_self(h)))
              ih_h = pop_n_height(rest, vs1, hfin1)
              ih_f = pop_n_finalized(rest, vs1)
              e_succ = vs_pop_n_succ_r(List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))
              Equal.trans(Nat,
                M.vs_height(M.vs_pop_n(1n+List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))),
                M.vs_height(M.vs_pop(mid)), h,
                cong(M.VersionedStore, Nat,
                  M.vs_pop_n(1n+List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1)),
                  M.vs_pop(mid), x => M.vs_height(x), e_succ),
                vs_pop_step_h(mid, h, fin, ih_h, ih_f, hf2)))

law pop_n_rbs:
  for ps: List<&2, List<&2, M.PatchEntry>>
  for +vs: M.VersionedStore
  for hfin: {Nat.is_le(M.vs_finalized(vs), M.vs_height(vs)) == True{} : Bool}
  for +ho: Nat
  for hle: {Nat.is_le(ho, M.vs_height(vs)) == True{} : Bool}
  {M.hp_get(M.vs_rbs(M.vs_pop_n(List.length(&2, List<&2, M.PatchEntry>, ps), M.vs_add_many(ps, vs))), ho) ==
   M.hp_get(M.vs_rbs(vs), ho) : Maybe<&2, List<&2, M.PatchEntry>>}

def pop_n_rbs(ps, vs, hfin, ho, hle):
  match ps:
    case Nil{}:
      {==}
    case +p <> +rest:
      match vs:
        case M.VS{+h, +fin, +fr, +hot, +fwds, +rbs}:
          +vs0 = {M.VS{h, fin, fr, hot, fwds, rbs} : M.VersionedStore}
          +vs1 = M.vs_add(vs0, p)
          +mid = M.vs_pop_n(List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))
          dup_k(Bool, Nat.is_le(fin, h), True{},
            {M.hp_get(M.vs_rbs(M.vs_pop_n(1n+List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))), ho) ==
             M.hp_get(rbs, ho) : Maybe<&2, List<&2, M.PatchEntry>>}, hfin)(hf1 => hf2 =>
              hfin1 = Arith.nat_lt_implies_le(fin, 1n+h, Arith.nat_le_trans_lt(fin, h, 1n+h, hf1, Arith.nat_lt_succ_self(h)))
              dup_k(Bool, Nat.is_le(fin, 1n+h), True{},
                {M.hp_get(M.vs_rbs(M.vs_pop_n(1n+List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))), ho) ==
                 M.hp_get(rbs, ho) : Maybe<&2, List<&2, M.PatchEntry>>}, hfin1)(hf1a => hf1b =>
                  dup_k(Bool, Nat.is_le(ho, h), True{},
                    {M.hp_get(M.vs_rbs(M.vs_pop_n(1n+List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))), ho) ==
                     M.hp_get(rbs, ho) : Maybe<&2, List<&2, M.PatchEntry>>}, hle)(hl1 => hl2 =>
                      hle1 = Arith.nat_lt_implies_le(ho, 1n+h, Arith.nat_le_trans_lt(ho, h, 1n+h, hl1, Arith.nat_lt_succ_self(h)))
                      hne = nat_eq_false_of_le_succ(ho, h, hl2)
                      dup_k(Bool, Nat.is_eq(1n+h, ho), False{},
                        {M.hp_get(M.vs_rbs(M.vs_pop_n(1n+List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))), ho) ==
                         M.hp_get(rbs, ho) : Maybe<&2, List<&2, M.PatchEntry>>}, hne)(hne1 => hne2 =>
                          dup_k(Bool, Nat.is_eq(1n+h, ho), False{},
                            {M.hp_get(M.vs_rbs(M.vs_pop_n(1n+List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))), ho) ==
                             M.hp_get(rbs, ho) : Maybe<&2, List<&2, M.PatchEntry>>}, hne2)(hne2a => hne2b =>
                              e_rbs_pop = vs_pop_step_rbs(mid, h, fin, pop_n_height(rest, vs1, hf1a), pop_n_finalized(rest, vs1), hf2)
                              e_succ = vs_pop_n_succ_r(List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))
                              ih_rbs = pop_n_rbs(rest, vs1, hf1b, ho, hle1)
                              s1 = cong(M.VersionedStore, Maybe<&2, List<&2, M.PatchEntry>>,
                                M.vs_pop_n(1n+List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1)),
                                M.vs_pop(mid), x => M.hp_get(M.vs_rbs(x), ho), e_succ)
                              s2 = cong(List<&2, M.HeightPatch>, Maybe<&2, List<&2, M.PatchEntry>>,
                                M.vs_rbs(M.vs_pop(mid)), M.hp_remove(M.vs_rbs(mid), 1n+h),
                                xs => M.hp_get(xs, ho), e_rbs_pop)
                              s3 = hp_get_remove_neq(M.vs_rbs(mid), 1n+h, ho, hne1)
                              s4 = Equal.trans(Maybe<&2, List<&2, M.PatchEntry>>,
                                M.hp_get(M.HP{1n+h, M.compute_rollback(p, fr)} <> M.hp_remove(rbs, 1n+h), ho),
                                M.hp_get(M.hp_remove(rbs, 1n+h), ho),
                                M.hp_get(rbs, ho),
                                hp_get_cons_neq(1n+h, ho, M.compute_rollback(p, fr), M.hp_remove(rbs, 1n+h), hne2a),
                                hp_get_remove_neq(rbs, 1n+h, ho, hne2b))
                              Equal.trans(Maybe<&2, List<&2, M.PatchEntry>>,
                                M.hp_get(M.vs_rbs(M.vs_pop_n(1n+List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))), ho),
                                M.hp_get(M.vs_rbs(M.vs_pop(mid)), ho),
                                M.hp_get(rbs, ho),
                                s1,
                                Equal.trans(Maybe<&2, List<&2, M.PatchEntry>>,
                                  M.hp_get(M.vs_rbs(M.vs_pop(mid)), ho),
                                  M.hp_get(M.hp_remove(M.vs_rbs(mid), 1n+h), ho),
                                  M.hp_get(rbs, ho),
                                  s2,
                                  Equal.trans(Maybe<&2, List<&2, M.PatchEntry>>,
                                    M.hp_get(M.hp_remove(M.vs_rbs(mid), 1n+h), ho),
                                    M.hp_get(M.vs_rbs(mid), ho),
                                    M.hp_get(rbs, ho),
                                    s3,
                                    Equal.trans(Maybe<&2, List<&2, M.PatchEntry>>,
                                      M.hp_get(M.vs_rbs(mid), ho),
                                      M.hp_get(M.vs_rbs(vs1), ho),
                                      M.hp_get(rbs, ho),
                                      ih_rbs, s4)))))))))

law vs_frontier_get_eq:
  for vs: M.VersionedStore
  for k: Nat
  {M.vs_frontier_get(vs, k) == M.store_get(M.vs_frontier(vs), k) : Maybe<&2, Nat>}

def vs_frontier_get_eq(vs, k):
  match vs:
    case M.VS{_, _, _, _, _, _}:
      {==}

law pop_n_frontier:
  for ps: List<&2, List<&2, M.PatchEntry>>
  for +vs: M.VersionedStore
  for hs: {M.all_patches_sorted(ps) == True{} : Bool}
  for hfin: {Nat.is_le(M.vs_finalized(vs), M.vs_height(vs)) == True{} : Bool}
  for +k: Nat
  {M.store_get(M.vs_frontier(M.vs_pop_n(List.length(&2, List<&2, M.PatchEntry>, ps), M.vs_add_many(ps, vs))), k) ==
   M.store_get(M.vs_frontier(vs), k) : Maybe<&2, Nat>}

def pop_n_frontier(ps, vs, hs, hfin, k):
  match ps vs:
    case Nil{} _:
      {==}
    case (+p <> +rest) M.VS{+h, +fin, +fr, +hot, +fwds, +rbs}:
      +vs0 = {M.VS{h, fin, fr, hot, fwds, rbs} : M.VersionedStore}
      +vs1 = M.vs_add(vs0, p)
      +mid = M.vs_pop_n(List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))
      and_k(M.patch_is_strictly_sorted(p), M.all_patches_sorted(rest),
        {M.store_get(M.vs_frontier(M.vs_pop_n(1n+List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))), k) ==
         M.store_get(fr, k) : Maybe<&2, Nat>}, hs)(hs_p => hs_r =>
          dup_k(Bool, Nat.is_le(fin, h), True{},
            {M.store_get(M.vs_frontier(M.vs_pop_n(1n+List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))), k) ==
             M.store_get(fr, k) : Maybe<&2, Nat>}, hfin)(hf1 => hf2 =>
              hfin1 = Arith.nat_lt_implies_le(fin, 1n+h, Arith.nat_le_trans_lt(fin, h, 1n+h, hf1, Arith.nat_lt_succ_self(h)))
              dup_k(Bool, Nat.is_le(fin, 1n+h), True{},
                {M.store_get(M.vs_frontier(M.vs_pop_n(1n+List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))), k) ==
                 M.store_get(fr, k) : Maybe<&2, Nat>}, hfin1)(hf1a => hf1bc =>
                  dup_k(Bool, Nat.is_le(fin, 1n+h), True{},
                    {M.store_get(M.vs_frontier(M.vs_pop_n(1n+List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))), k) ==
                     M.store_get(fr, k) : Maybe<&2, Nat>}, hf1bc)(hf1b => hf1c =>
                      e_fr_pop = vs_pop_step_fr(mid, h, fin, pop_n_height(rest, vs1, hf1a), pop_n_finalized(rest, vs1), hf2)
                      e_succ = vs_pop_n_succ_r(List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))
                      erb = Equal.trans(Maybe<&2, List<&2, M.PatchEntry>>,
                        M.hp_get(M.vs_rbs(mid), 1n+h),
                        M.hp_get(M.vs_rbs(vs1), 1n+h),
                        Some{M.compute_rollback(p, fr)},
                        pop_n_rbs(rest, vs1, hf1b, 1n+h, Arith.nat_le_refl(1n+h)),
                        hp_get_cons_eq(1n+h, M.compute_rollback(p, fr), M.hp_remove(rbs, 1n+h)))
                      ih_fr = pop_n_frontier(rest, vs1, hs_r, hf1c, k)
                      s1 = cong(M.VersionedStore, Maybe<&2, Nat>,
                        M.vs_pop_n(1n+List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1)),
                        M.vs_pop(mid), x => M.store_get(M.vs_frontier(x), k), e_succ)
                      s2 = cong(List<&2, M.KVEntry>, Maybe<&2, Nat>,
                        M.vs_frontier(M.vs_pop(mid)),
                        M.apply_patch(Maybe.default(&2, List<&2, M.PatchEntry>, M.hp_get(M.vs_rbs(mid), 1n+h), Nil{}), M.vs_frontier(mid)),
                        x => M.store_get(x, k), e_fr_pop)
                      s3 = cong(Maybe<&2, List<&2, M.PatchEntry>>, Maybe<&2, Nat>,
                        M.hp_get(M.vs_rbs(mid), 1n+h), Some{M.compute_rollback(p, fr)},
                        mp => M.store_get(M.apply_patch(Maybe.default(&2, List<&2, M.PatchEntry>, mp, Nil{}), M.vs_frontier(mid)), k),
                        erb)
                      s4 = apply_patch_ext_pt(M.compute_rollback(p, fr), M.vs_frontier(mid), M.apply_patch(p, fr), k, ih_fr)
                      s5 = Laws.rollback_patch_left_inverse(fr, p, k, hs_p)
                      Equal.trans(Maybe<&2, Nat>,
                        M.store_get(M.vs_frontier(M.vs_pop_n(1n+List.length(&2, List<&2, M.PatchEntry>, rest), M.vs_add_many(rest, vs1))), k),
                        M.store_get(M.vs_frontier(M.vs_pop(mid)), k),
                        M.store_get(fr, k),
                        s1,
                        Equal.trans(Maybe<&2, Nat>,
                          M.store_get(M.vs_frontier(M.vs_pop(mid)), k),
                          M.store_get(M.apply_patch(Maybe.default(&2, List<&2, M.PatchEntry>, M.hp_get(M.vs_rbs(mid), 1n+h), Nil{}), M.vs_frontier(mid)), k),
                          M.store_get(fr, k),
                          s2,
                          Equal.trans(Maybe<&2, Nat>,
                            M.store_get(M.apply_patch(Maybe.default(&2, List<&2, M.PatchEntry>, M.hp_get(M.vs_rbs(mid), 1n+h), Nil{}), M.vs_frontier(mid)), k),
                            M.store_get(M.apply_patch(M.compute_rollback(p, fr), M.vs_frontier(mid)), k),
                            M.store_get(fr, k),
                            s3,
                            Equal.trans(Maybe<&2, Nat>,
                              M.store_get(M.apply_patch(M.compute_rollback(p, fr), M.vs_frontier(mid)), k),
                              M.store_get(M.apply_patch(M.compute_rollback(p, fr), M.apply_patch(p, fr)), k),
                              M.store_get(fr, k),
                              s4, s5))))))))

def Laws.pop_n_restores_ancestor_exact(vs, ps, k, hs, hfin):
  +res = M.vs_pop_n(List.length(&2, List<&2, M.PatchEntry>, ps), M.vs_add_many(ps, vs))
  dup_k(Bool, Nat.is_le(M.vs_finalized(vs), M.vs_height(vs)), True{},
    {M.vs_height(res) == M.vs_height(vs) : Nat}
    & {M.vs_frontier_get(res, k) == M.vs_frontier_get(vs, k) : Maybe<&2, Nat>}, hfin)(hf1 => hf2 =>
      p_fr = Equal.trans(Maybe<&2, Nat>,
        M.vs_frontier_get(res, k),
        M.store_get(M.vs_frontier(res), k),
        M.vs_frontier_get(vs, k),
        vs_frontier_get_eq(res, k),
        Equal.trans(Maybe<&2, Nat>,
          M.store_get(M.vs_frontier(res), k),
          M.store_get(M.vs_frontier(vs), k),
          M.vs_frontier_get(vs, k),
          pop_n_frontier(ps, vs, hs, hf2, k),
          Equal.sym(Maybe<&2, Nat>, M.vs_frontier_get(vs, k), M.store_get(M.vs_frontier(vs), k), vs_frontier_get_eq(vs, k))))
      (pop_n_height(ps, vs, hf1), p_fr))

# Law 18: hot_cache_coherent_after_add_and_pop
def Laws.hot_cache_coherent_after_add_and_pop(vs, p, k, hcoh, hs, hfin):
  match vs:
    case M.VS{+h, +fin, +fr, +hot, +fwds, +rbs}:
      +vs0 = {M.VS{h, fin, fr, hot, fwds, rbs} : M.VersionedStore}
      +popped = M.vs_pop(M.vs_add(vs0, p))
      +h1 = {1n+h : Nat}
      +rb = M.compute_rollback(p, fr)
      +fwds_c = M.pop_clean_patches(M.HP{h1, p} <> M.hp_remove(fwds, h1), h1)
      +rbs_c = M.pop_clean_patches(M.HP{h1, rb} <> M.hp_remove(rbs, h1), h1)
      +rhs_vs = {M.VS{h, fin, M.apply_patch(rb, M.apply_patch(p, fr)),
                   M.pop_update_hot(rb, M.apply_patch(p, hot)), fwds_c, rbs_c} : M.VersionedStore}
      dup_k(List<&2, M.KVEntry>, hot, fr,
        {M.vs_hot_get(M.vs_add(vs0, p), k) == M.vs_frontier_get(M.vs_add(vs0, p), k) : Maybe<&2, Nat>}
        & {M.vs_hot_get(popped, k) == M.vs_frontier_get(popped, k) : Maybe<&2, Nat>}
        & {M.vs_hot_get(popped, k) == M.store_get(fr, k) : Maybe<&2, Nat>}, hcoh)(hc1 => hc2 =>
          p_add = cong(List<&2, M.KVEntry>, Maybe<&2, Nat>, hot, fr,
            s => M.store_get(M.apply_patch(p, s), k), hc1)
          ev = vs_pop_after_add_eq(h, fin, fr, hot, fwds, rbs, p, hfin)
          dup_k(M.VersionedStore, popped, rhs_vs,
            {M.vs_hot_get(M.vs_add(vs0, p), k) == M.vs_frontier_get(M.vs_add(vs0, p), k) : Maybe<&2, Nat>}
            & {M.vs_hot_get(popped, k) == M.vs_frontier_get(popped, k) : Maybe<&2, Nat>}
            & {M.vs_hot_get(popped, k) == M.store_get(fr, k) : Maybe<&2, Nat>}, ev)(ev1 => ev23 =>
              dup_k(M.VersionedStore, popped, rhs_vs,
                {M.vs_hot_get(M.vs_add(vs0, p), k) == M.vs_frontier_get(M.vs_add(vs0, p), k) : Maybe<&2, Nat>}
                & {M.vs_hot_get(popped, k) == M.vs_frontier_get(popped, k) : Maybe<&2, Nat>}
                & {M.vs_hot_get(popped, k) == M.store_get(fr, k) : Maybe<&2, Nat>}, ev23)(ev2 => ev3 =>
                  p_pop_eq = Equal.trans(Maybe<&2, Nat>,
                    M.vs_hot_get(popped, k),
                    M.store_get(M.pop_update_hot(rb, M.apply_patch(p, hot)), k),
                    M.vs_frontier_get(popped, k),
                    cong(M.VersionedStore, Maybe<&2, Nat>, popped, rhs_vs, x => M.vs_hot_get(x, k), ev1),
                    Equal.trans(Maybe<&2, Nat>,
                      M.store_get(M.apply_patch(rb, M.apply_patch(p, hot)), k),
                      M.store_get(M.apply_patch(rb, M.apply_patch(p, fr)), k),
                      M.vs_frontier_get(popped, k),
                      cong(List<&2, M.KVEntry>, Maybe<&2, Nat>, hot, fr,
                        s => M.store_get(M.apply_patch(rb, M.apply_patch(p, s)), k), hc2),
                      Equal.sym(Maybe<&2, Nat>,
                        M.vs_frontier_get(popped, k),
                        M.store_get(M.apply_patch(rb, M.apply_patch(p, fr)), k),
                        cong(M.VersionedStore, Maybe<&2, Nat>, popped, rhs_vs, x => M.vs_frontier_get(x, k), ev2))))
                  dup_k(Maybe<&2, Nat>, M.vs_hot_get(popped, k), M.vs_frontier_get(popped, k),
                    {M.vs_hot_get(M.vs_add(vs0, p), k) == M.vs_frontier_get(M.vs_add(vs0, p), k) : Maybe<&2, Nat>}
                    & {M.vs_hot_get(popped, k) == M.vs_frontier_get(popped, k) : Maybe<&2, Nat>}
                    & {M.vs_hot_get(popped, k) == M.store_get(fr, k) : Maybe<&2, Nat>}, p_pop_eq)(pe1 => pe2 =>
                      p_fr = Equal.trans(Maybe<&2, Nat>,
                        M.vs_frontier_get(popped, k),
                        M.store_get(M.apply_patch(rb, M.apply_patch(p, fr)), k),
                        M.store_get(fr, k),
                        cong(M.VersionedStore, Maybe<&2, Nat>, popped, rhs_vs, x => M.vs_frontier_get(x, k), ev3),
                        Laws.rollback_patch_left_inverse(fr, p, k, hs))
                      p_pop_orig = Equal.trans(Maybe<&2, Nat>,
                        M.vs_hot_get(popped, k), M.vs_frontier_get(popped, k), M.store_get(fr, k), pe2, p_fr)
                      (p_add, (pe1, p_pop_orig))))))

# Law 19: finality_watermark_forbids_deep_pop
# Pop only unblocks when finalized < height, so the popped height still covers finalized.
law vs_pop_do_fin_le_height:
  for blocked: Bool
  for +h: Nat
  for +fin: Nat
  for fr: List<&2, M.KVEntry>
  for hot: List<&2, M.KVEntry>
  for fwds: List<&2, M.HeightPatch>
  for +rbs: List<&2, M.HeightPatch>
  for hb: {Nat.is_le(h, fin) == blocked : Bool}
  for hinv: {Nat.is_le(fin, h) == True{} : Bool}
  {Nat.is_le(M.vs_finalized(M.vs_pop_do(blocked, h, fin, fr, hot, fwds, rbs)),
             M.vs_height(M.vs_pop_do(blocked, h, fin, fr, hot, fwds, rbs))) == True{} : Bool}

def vs_pop_do_fin_le_height(blocked, h, fin, fr, hot, fwds, rbs, hb, hinv):
  match blocked h:
    case True{} _:
      hinv
    case False{} 0n:
      Arith.absurd({Nat.is_le(fin, 0n) == True{} : Bool},
        Arith.bool_true_ne_false(Equal.trans(Bool, True{}, Nat.is_le(0n, fin), False{},
          Equal.sym(Bool, Nat.is_le(0n, fin), True{}, Arith.nat_le_zero(fin)), hb)))
    case False{} 1n+hp:
      Equal.trans(Bool, Nat.is_le(fin, hp), Nat.is_lt(fin, 1n+hp), True{},
        Equal.sym(Bool, Nat.is_lt(fin, 1n+hp), Nat.is_le(fin, hp), Arith.nat_lt_succ_le(fin, hp)),
        Arith.nat_le_false_implies_lt(1n+hp, fin, hb))

# An applied advance names a height <= h; an ignored one keeps the old watermark.
law vs_set_finalized_do_bounded:
  for adv: Bool
  for +h: Nat
  for +fin: Nat
  for +n: Nat
  for fr: List<&2, M.KVEntry>
  for hot: List<&2, M.KVEntry>
  for fwds: List<&2, M.HeightPatch>
  for rbs: List<&2, M.HeightPatch>
  for hadv: {Bool.and(Nat.is_lt(fin, n), Nat.is_le(n, h)) == adv : Bool}
  for hinv: {Nat.is_le(fin, h) == True{} : Bool}
  {Nat.is_le(M.vs_finalized(M.vs_set_finalized_do(adv, h, fin, n, fr, hot, fwds, rbs)),
             M.vs_height(M.vs_set_finalized_do(adv, h, fin, n, fr, hot, fwds, rbs))) == True{} : Bool}

def vs_set_finalized_do_bounded(adv, h, fin, n, fr, hot, fwds, rbs, hadv, hinv):
  match adv:
    case True{}:
      Arith.bool_and_elim_r(Nat.is_lt(fin, n), Nat.is_le(n, h), hadv)
    case False{}:
      hinv

# SetFinalizedHeight is monotonic, advances to exactly n when allowed, and is otherwise a no-op.
law vs_set_finalized_do_spec:
  for adv: Bool
  for +h: Nat
  for +fin: Nat
  for +n: Nat
  for +fr: List<&2, M.KVEntry>
  for +hot: List<&2, M.KVEntry>
  for +fwds: List<&2, M.HeightPatch>
  for +rbs: List<&2, M.HeightPatch>
  for hadv: {Bool.and(Nat.is_lt(fin, n), Nat.is_le(n, h)) == adv : Bool}
  {Nat.is_le(fin, M.vs_finalized(M.vs_set_finalized_do(adv, h, fin, n, fr, hot, fwds, rbs))) == True{} : Bool}
  & ({adv == True{} : Bool} ->
     {M.vs_finalized(M.vs_set_finalized_do(adv, h, fin, n, fr, hot, fwds, rbs)) == n : Nat})
  & ({adv == False{} : Bool} ->
     {M.vs_set_finalized_do(adv, h, fin, n, fr, hot, fwds, rbs) == M.VS{h, fin, fr, hot, fwds, rbs} : M.VersionedStore})

def vs_set_finalized_do_spec(adv, h, fin, n, fr, hot, fwds, rbs, hadv):
  match adv:
    case True{}:
      (Arith.nat_lt_implies_le(fin, n, Arith.bool_and_elim_l(Nat.is_lt(fin, n), Nat.is_le(n, h), hadv)),
       (ht => {==},
        hf => Arith.absurd({M.VS{h, n, fr, hot, fwds, rbs} == M.VS{h, fin, fr, hot, fwds, rbs} : M.VersionedStore},
          Arith.bool_true_ne_false(hf))))
    case False{}:
      (Arith.nat_le_refl(fin),
       (ht => Arith.absurd({fin == n : Nat}, Arith.bool_false_ne_true(ht)),
        hf => {==}))

law vs_pop_blocked_eq:
  for +h: Nat
  for +fin: Nat
  for fr: List<&2, M.KVEntry>
  for hot: List<&2, M.KVEntry>
  for fwds: List<&2, M.HeightPatch>
  for rbs: List<&2, M.HeightPatch>
  for hle: {Nat.is_le(h, fin) == True{} : Bool}
  {M.vs_pop(M.VS{h, fin, fr, hot, fwds, rbs}) == M.VS{h, fin, fr, hot, fwds, rbs} : M.VersionedStore}

def vs_pop_blocked_eq(h, fin, fr, hot, fwds, rbs, hle):
  %sym_t(Nat.is_le(h, fin), hle) : {M.vs_pop_do(_, h, fin, fr, hot, fwds, rbs) == M.VS{h, fin, fr, hot, fwds, rbs} : M.VersionedStore}
  {==}

def Laws.finality_watermark_forbids_deep_pop(vs, new_fin):
  match vs:
    case M.VS{+h, +fin, +fr, +hot, +fwds, +rbs}:
      (hle => vs_pop_blocked_eq(h, fin, fr, hot, fwds, rbs, hle),
       (hinv => vs_pop_do_fin_le_height(Nat.is_le(h, fin), h, fin, fr, hot, fwds, rbs, {==}, hinv),
        (hinv => vs_set_finalized_do_bounded(Bool.and(Nat.is_lt(fin, new_fin), Nat.is_le(new_fin, h)),
                   h, fin, new_fin, fr, hot, fwds, rbs, {==}, hinv),
         vs_set_finalized_do_spec(Bool.and(Nat.is_lt(fin, new_fin), Nat.is_le(new_fin, h)),
           h, fin, new_fin, fr, hot, fwds, rbs, {==}))))

# =============================================================================
# Section 5: ChainCache & End-to-End BatchCommitter Story (Laws 20-24)
# =============================================================================

# Law 20: cache_find_value_at_height_exact
law cache_find_acc_height_le_step:
  for take: Bool
  for +ea: Nat
  for +eh: Nat
  for ev: M.CacheVal
  for +a: Nat
  for +target: Nat
  for acc: Maybe<&2, M.CacheFound>
  for htake: {Bool.and(Nat.is_eq(ea, a), M.cache_height_ok(eh, target)) == take : Bool}
  for hacc: {M.cf_height_le(acc, target) == True{} : Bool}
  {M.cf_height_le(M.cache_find_step(take, eh, ev, acc), target) == True{} : Bool}

def cache_find_acc_height_le_step(take, ea, eh, ev, a, target, acc, htake, hacc):
  match take:
    case True{}:
      Arith.bool_and_elim_r(Nat.is_eq(ea, a), Nat.is_le(eh, target), htake)
    case False{}:
      hacc

law cache_find_acc_height_le:
  for c: List<&2, M.CacheEntry>
  for +a: Nat
  for +target: Nat
  for +acc: Maybe<&2, M.CacheFound>
  for hacc: {M.cf_height_le(acc, target) == True{} : Bool}
  {M.cf_height_le(M.cache_find_acc(c, a, target, acc), target) == True{} : Bool}

def cache_find_acc_height_le(c, a, target, acc, hacc):
  match c:
    case Nil{}:
      hacc
    case M.CE{+ea, +eh, +ev} <> rest:
      cache_find_acc_height_le(rest, a, target,
        M.cache_find_step(Bool.and(Nat.is_eq(ea, a), M.cache_height_ok(eh, target)), eh, ev, acc),
        cache_find_acc_height_le_step(Bool.and(Nat.is_eq(ea, a), M.cache_height_ok(eh, target)),
          ea, eh, ev, a, target, acc, {==}, hacc))

law ce_lt_trans_go:
  for lt1: Bool
  for lt2: Bool
  for +a1: Nat
  for +h1: Nat
  for +a2: Nat
  for +h2: Nat
  for +a3: Nat
  for +h3: Nat
  for e1: {Nat.is_lt(a1, a2) == lt1 : Bool}
  for e2: {Nat.is_lt(a2, a3) == lt2 : Bool}
  for h12: {M.ce_lt(a1, h1, a2, h2) == True{} : Bool}
  for h23: {M.ce_lt(a2, h2, a3, h3) == True{} : Bool}
  {M.ce_lt(a1, h1, a3, h3) == True{} : Bool}

def ce_lt_trans_go(lt1, lt2, a1, h1, a2, h2, a3, h3, e1, e2, h12, h23):
  match lt1 lt2:
    case True{} True{}:
      bool_or_intro_l(Nat.is_lt(a1, a3), Bool.and(Nat.is_eq(a1, a3), Nat.is_lt(h1, h3)),
        nat_lt_trans(a1, a2, a3, e1, e2))
    case True{} False{}:
      h23r = Equal.trans(Bool, Bool.and(Nat.is_eq(a2, a3), Nat.is_lt(h2, h3)),
        M.ce_lt(a2, h2, a3, h3), True{},
        cong(Bool, Bool, False{}, Nat.is_lt(a2, a3),
          b => Bool.or(b, Bool.and(Nat.is_eq(a2, a3), Nat.is_lt(h2, h3))),
          Equal.sym(Bool, Nat.is_lt(a2, a3), False{}, e2)),
        h23)
      eq23 = Arith.bool_and_elim_l(Nat.is_eq(a2, a3), Nat.is_lt(h2, h3), h23r)
      a23 = Arith.nat_eq_to_equal(a2, a3, eq23)
      hlt13 = Equal.trans(Bool, Nat.is_lt(a1, a3), Nat.is_lt(a1, a2), True{},
        cong(Nat, Bool, a3, a2, x => Nat.is_lt(a1, x), Equal.sym(Nat, a2, a3, a23)), e1)
      bool_or_intro_l(Nat.is_lt(a1, a3), Bool.and(Nat.is_eq(a1, a3), Nat.is_lt(h1, h3)), hlt13)
    case False{} True{}:
      h12r = Equal.trans(Bool, Bool.and(Nat.is_eq(a1, a2), Nat.is_lt(h1, h2)),
        M.ce_lt(a1, h1, a2, h2), True{},
        cong(Bool, Bool, False{}, Nat.is_lt(a1, a2),
          b => Bool.or(b, Bool.and(Nat.is_eq(a1, a2), Nat.is_lt(h1, h2))),
          Equal.sym(Bool, Nat.is_lt(a1, a2), False{}, e1)),
        h12)
      eq12 = Arith.bool_and_elim_l(Nat.is_eq(a1, a2), Nat.is_lt(h1, h2), h12r)
      a12 = Arith.nat_eq_to_equal(a1, a2, eq12)
      hlt13 = Equal.trans(Bool, Nat.is_lt(a1, a3), Nat.is_lt(a2, a3), True{},
        cong(Nat, Bool, a1, a2, x => Nat.is_lt(x, a3), a12), e2)
      bool_or_intro_l(Nat.is_lt(a1, a3), Bool.and(Nat.is_eq(a1, a3), Nat.is_lt(h1, h3)), hlt13)
    case False{} False{}:
      h12r = Equal.trans(Bool, Bool.and(Nat.is_eq(a1, a2), Nat.is_lt(h1, h2)),
        M.ce_lt(a1, h1, a2, h2), True{},
        cong(Bool, Bool, False{}, Nat.is_lt(a1, a2),
          b => Bool.or(b, Bool.and(Nat.is_eq(a1, a2), Nat.is_lt(h1, h2))),
          Equal.sym(Bool, Nat.is_lt(a1, a2), False{}, e1)),
        h12)
      h23r = Equal.trans(Bool, Bool.and(Nat.is_eq(a2, a3), Nat.is_lt(h2, h3)),
        M.ce_lt(a2, h2, a3, h3), True{},
        cong(Bool, Bool, False{}, Nat.is_lt(a2, a3),
          b => Bool.or(b, Bool.and(Nat.is_eq(a2, a3), Nat.is_lt(h2, h3))),
          Equal.sym(Bool, Nat.is_lt(a2, a3), False{}, e2)),
        h23)
      and_k(Nat.is_eq(a1, a2), Nat.is_lt(h1, h2),
        {M.ce_lt(a1, h1, a3, h3) == True{} : Bool}, h12r)(eq12 => lt_h12 =>
          and_k(Nat.is_eq(a2, a3), Nat.is_lt(h2, h3),
            {M.ce_lt(a1, h1, a3, h3) == True{} : Bool}, h23r)(eq23 => lt_h23 =>
              a13 = Equal.trans(Nat, a1, a2, a3, Arith.nat_eq_to_equal(a1, a2, eq12), Arith.nat_eq_to_equal(a2, a3, eq23))
              eq13 = Equal.trans(Bool, Nat.is_eq(a1, a3), Nat.is_eq(a3, a3), True{},
                cong(Nat, Bool, a1, a3, x => Nat.is_eq(x, a3), a13), Arith.nat_eq_refl(a3))
              bool_or_intro_r(Nat.is_lt(a1, a3), Bool.and(Nat.is_eq(a1, a3), Nat.is_lt(h1, h3)),
                Arith.bool_and_intro(Nat.is_eq(a1, a3), Nat.is_lt(h1, h3), eq13, nat_lt_trans(h1, h2, h3, lt_h12, lt_h23)))))

law ce_lt_trans:
  for +a1: Nat
  for +h1: Nat
  for +a2: Nat
  for +h2: Nat
  for +a3: Nat
  for +h3: Nat
  for h12: {M.ce_lt(a1, h1, a2, h2) == True{} : Bool}
  for h23: {M.ce_lt(a2, h2, a3, h3) == True{} : Bool}
  {M.ce_lt(a1, h1, a3, h3) == True{} : Bool}

def ce_lt_trans(a1, h1, a2, h2, a3, h3, h12, h23):
  ce_lt_trans_go(Nat.is_lt(a1, a2), Nat.is_lt(a2, a3), a1, h1, a2, h2, a3, h3, {==}, {==}, h12, h23)

law ce_lt_swap_go:
  for lt_a: Bool
  for eq_a: Bool
  for +a1: Nat
  for +h1: Nat
  for +a2: Nat
  for +h2: Nat
  for e_lta: {Nat.is_lt(a1, a2) == lt_a : Bool}
  for e_eqa: {Nat.is_eq(a1, a2) == eq_a : Bool}
  for hnlt: {M.ce_lt(a1, h1, a2, h2) == False{} : Bool}
  for hneq: {Bool.and(Nat.is_eq(a1, a2), Nat.is_eq(h1, h2)) == False{} : Bool}
  {M.ce_lt(a2, h2, a1, h1) == True{} : Bool}

def ce_lt_swap_go(lt_a, eq_a, a1, h1, a2, h2, e_lta, e_eqa, hnlt, hneq):
  match lt_a eq_a:
    case True{} _:
      hc = Equal.trans(Bool, True{}, M.ce_lt(a1, h1, a2, h2), False{},
        Equal.sym(Bool, M.ce_lt(a1, h1, a2, h2), True{},
          bool_or_intro_l(Nat.is_lt(a1, a2), Bool.and(Nat.is_eq(a1, a2), Nat.is_lt(h1, h2)), e_lta)),
        hnlt)
      Arith.absurd({M.ce_lt(a2, h2, a1, h1) == True{} : Bool}, Arith.bool_true_ne_false(hc))
    case False{} False{}:
      hlt21 = nat_lt_swap_of_not_lt_neq(a1, a2, e_lta, e_eqa)
      bool_or_intro_l(Nat.is_lt(a2, a1), Bool.and(Nat.is_eq(a2, a1), Nat.is_lt(h2, h1)), hlt21)
    case False{} True{}:
      h_and_f = or_false_elim_r(Nat.is_lt(a1, a2), Bool.and(Nat.is_eq(a1, a2), Nat.is_lt(h1, h2)), hnlt)
      dup_k(Bool, Nat.is_eq(a1, a2), True{},
        {M.ce_lt(a2, h2, a1, h1) == True{} : Bool}, e_eqa)(ea1 => ea23 =>
          dup_k(Bool, Nat.is_eq(a1, a2), True{},
            {M.ce_lt(a2, h2, a1, h1) == True{} : Bool}, ea23)(ea2 => ea3 =>
              hnlt_h = Equal.trans(Bool, Nat.is_lt(h1, h2), Bool.and(Nat.is_eq(a1, a2), Nat.is_lt(h1, h2)), False{},
                cong(Bool, Bool, True{}, Nat.is_eq(a1, a2),
                  b => Bool.and(b, Nat.is_lt(h1, h2)), Equal.sym(Bool, Nat.is_eq(a1, a2), True{}, ea1)),
                h_and_f)
              hneq_h = Equal.trans(Bool, Nat.is_eq(h1, h2), Bool.and(Nat.is_eq(a1, a2), Nat.is_eq(h1, h2)), False{},
                cong(Bool, Bool, True{}, Nat.is_eq(a1, a2),
                  b => Bool.and(b, Nat.is_eq(h1, h2)), Equal.sym(Bool, Nat.is_eq(a1, a2), True{}, ea2)),
                hneq)
              hlt_h21 = nat_lt_swap_of_not_lt_neq(h1, h2, hnlt_h, hneq_h)
              eq21 = Equal.trans(Bool, Nat.is_eq(a2, a1), Nat.is_eq(a1, a2), True{}, nat_eq_sym(a2, a1), ea3)
              bool_or_intro_r(Nat.is_lt(a2, a1), Bool.and(Nat.is_eq(a2, a1), Nat.is_lt(h2, h1)),
                Arith.bool_and_intro(Nat.is_eq(a2, a1), Nat.is_lt(h2, h1), eq21, hlt_h21))))

law ce_lt_swap:
  for +a1: Nat
  for +h1: Nat
  for +a2: Nat
  for +h2: Nat
  for hnlt: {M.ce_lt(a1, h1, a2, h2) == False{} : Bool}
  for hneq: {Bool.and(Nat.is_eq(a1, a2), Nat.is_eq(h1, h2)) == False{} : Bool}
  {M.ce_lt(a2, h2, a1, h1) == True{} : Bool}

def ce_lt_swap(a1, h1, a2, h2, hnlt, hneq):
  ce_lt_swap_go(Nat.is_lt(a1, a2), Nat.is_eq(a1, a2), a1, h1, a2, h2, {==}, {==}, hnlt, hneq)

law ce_lt_implies_take_false_go:
  for lt_a: Bool
  for +a: Nat
  for +h: Nat
  for +ea: Nat
  for +eh: Nat
  for e_lta: {Nat.is_lt(a, ea) == lt_a : Bool}
  for hce: {M.ce_lt(a, h, ea, eh) == True{} : Bool}
  {Bool.and(Nat.is_eq(ea, a), M.cache_height_ok(eh, h)) == False{} : Bool}

def ce_lt_implies_take_false_go(lt_a, a, h, ea, eh, e_lta, hce):
  match lt_a:
    case True{}:
      bool_and_false_l(Nat.is_eq(ea, a), Nat.is_le(eh, h), nat_eq_false_of_gt(ea, a, e_lta))
    case False{}:
      h_and = Equal.trans(Bool, Bool.and(Nat.is_eq(a, ea), Nat.is_lt(h, eh)),
        M.ce_lt(a, h, ea, eh), True{},
        cong(Bool, Bool, False{}, Nat.is_lt(a, ea),
          b => Bool.or(b, Bool.and(Nat.is_eq(a, ea), Nat.is_lt(h, eh))),
          Equal.sym(Bool, Nat.is_lt(a, ea), False{}, e_lta)),
        hce)
      hlt_h = Arith.bool_and_elim_r(Nat.is_eq(a, ea), Nat.is_lt(h, eh), h_and)
      bool_and_false_r(Nat.is_eq(ea, a), Nat.is_le(eh, h), Arith.nat_le_false_of_lt(h, eh, hlt_h))

law ce_lt_implies_take_false:
  for +a: Nat
  for +h: Nat
  for +ea: Nat
  for +eh: Nat
  for hce: {M.ce_lt(a, h, ea, eh) == True{} : Bool}
  {Bool.and(Nat.is_eq(ea, a), M.cache_height_ok(eh, h)) == False{} : Bool}

def ce_lt_implies_take_false(a, h, ea, eh, hce):
  ce_lt_implies_take_false_go(Nat.is_lt(a, ea), a, h, ea, eh, {==}, hce)

law cache_find_all_gt_skip:
  for c: List<&2, M.CacheEntry>
  for +a: Nat
  for +h: Nat
  for acc: Maybe<&2, M.CacheFound>
  for hgt: {M.cache_all_gt(c, a, h) == True{} : Bool}
  {M.cache_find_acc(c, a, h, acc) == acc : Maybe<&2, M.CacheFound>}

def cache_find_all_gt_skip(c, a, h, acc, hgt):
  match c:
    case Nil{}:
      {==}
    case M.CE{+ea, +eh, ev} <> +rest:
      and_k(M.ce_lt(a, h, ea, eh), M.cache_all_gt(rest, a, h),
        {M.cache_find_acc(M.CE{ea, eh, ev} <> rest, a, h, acc) == acc : Maybe<&2, M.CacheFound>}, hgt)(hce => hgtr =>
          htf = ce_lt_implies_take_false(a, h, ea, eh, hce)
          %sym_f(Bool.and(Nat.is_eq(ea, a), M.cache_height_ok(eh, h)), htf) : {M.cache_find_acc(rest, a, h, M.cache_find_step(_, eh, ev, acc)) == acc : Maybe<&2, M.CacheFound>}
          cache_find_all_gt_skip(rest, a, h, acc, hgtr))

law cache_all_gt_weaken:
  for c: List<&2, M.CacheEntry>
  for +a1: Nat
  for +h1: Nat
  for +a2: Nat
  for +h2: Nat
  for hlt: {M.ce_lt(a1, h1, a2, h2) == True{} : Bool}
  for hgt: {M.cache_all_gt(c, a2, h2) == True{} : Bool}
  {M.cache_all_gt(c, a1, h1) == True{} : Bool}

def cache_all_gt_weaken(c, a1, h1, a2, h2, hlt, hgt):
  match c:
    case Nil{}:
      {==}
    case M.CE{+ea, +eh, ev} <> +rest:
      and_k(M.ce_lt(a2, h2, ea, eh), M.cache_all_gt(rest, a2, h2),
        {M.cache_all_gt(M.CE{ea, eh, ev} <> rest, a1, h1) == True{} : Bool}, hgt)(hce => hgtr =>
          dup_k(Bool, M.ce_lt(a1, h1, a2, h2), True{},
            {M.cache_all_gt(M.CE{ea, eh, ev} <> rest, a1, h1) == True{} : Bool}, hlt)(hl1 => hl2 =>
              Arith.bool_and_intro(M.ce_lt(a1, h1, ea, eh), M.cache_all_gt(rest, a1, h1),
                ce_lt_trans(a1, h1, a2, h2, ea, eh, hl1, hce),
                cache_all_gt_weaken(rest, a1, h1, a2, h2, hl2, hgtr))))

law cache_find_upsert_exact_step:
  for lt: Bool
  for eq: Bool
  for +a: Nat
  for +h: Nat
  for +v: M.CacheVal
  for +ea: Nat
  for +eh: Nat
  for +ev: M.CacheVal
  for +rest: List<&2, M.CacheEntry>
  for acc: Maybe<&2, M.CacheFound>
  for hlt_eq: {M.ce_lt(a, h, ea, eh) == lt : Bool}
  for heq_eq: {Bool.and(Nat.is_eq(a, ea), Nat.is_eq(h, eh)) == eq : Bool}
  for hgt_r: {M.cache_all_gt(rest, ea, eh) == True{} : Bool}
  for ih: (@acc2: Maybe<&2, M.CacheFound> ->
           {M.cache_find_acc(M.cache_upsert(rest, a, h, v), a, h, acc2) == Some{M.CF{h, v}} : Maybe<&2, M.CacheFound>})
  {M.cache_find_acc(
     M.cache_upsert_step(lt, eq, M.CE{a, h, v}, M.CE{ea, eh, ev}, rest, M.cache_upsert(rest, a, h, v)),
     a, h, acc) == Some{M.CF{h, v}} : Maybe<&2, M.CacheFound>}

def cache_find_upsert_exact_step(lt, eq, a, h, v, ea, eh, ev, rest, acc, hlt_eq, heq_eq, hgt_r, ih):
  match lt eq:
    case True{} _:
      dup_k(Bool, M.ce_lt(a, h, ea, eh), True{},
        {M.cache_find_acc(M.CE{a, h, v} <> M.CE{ea, eh, ev} <> rest, a, h, acc) == Some{M.CF{h, v}} : Maybe<&2, M.CacheFound>},
        hlt_eq)(hl1 => hl2 =>
          take_ok = Arith.bool_and_intro(Nat.is_eq(a, a), Nat.is_le(h, h), Arith.nat_eq_refl(a), Arith.nat_le_refl(h))
          %sym_t(Bool.and(Nat.is_eq(a, a), Nat.is_le(h, h)), take_ok) : {M.cache_find_acc(M.CE{ea, eh, ev} <> rest, a, h, M.cache_find_step(_, h, v, acc)) ==
                      Some{M.CF{h, v}} : Maybe<&2, M.CacheFound>}
          hgt_all = Arith.bool_and_intro(M.ce_lt(a, h, ea, eh), M.cache_all_gt(rest, a, h),
            hl1, cache_all_gt_weaken(rest, a, h, ea, eh, hl2, hgt_r))
          cache_find_all_gt_skip(M.CE{ea, eh, ev} <> rest, a, h, Some{M.CF{h, v}}, hgt_all))
    case False{} True{}:
      and_k(Nat.is_eq(a, ea), Nat.is_eq(h, eh),
        {M.cache_find_acc(M.CE{a, h, v} <> rest, a, h, acc) == Some{M.CF{h, v}} : Maybe<&2, M.CacheFound>},
        heq_eq)(eq_a => eq_h =>
          ae = Arith.nat_eq_to_equal(a, ea, eq_a)
          he = Arith.nat_eq_to_equal(h, eh, eq_h)
          hgt_ah = Equal.trans(Bool, M.cache_all_gt(rest, a, h), M.cache_all_gt(rest, ea, eh), True{},
            Equal.trans(Bool, M.cache_all_gt(rest, a, h), M.cache_all_gt(rest, ea, h), M.cache_all_gt(rest, ea, eh),
              cong(Nat, Bool, a, ea, x => M.cache_all_gt(rest, x, h), ae),
              cong(Nat, Bool, h, eh, y => M.cache_all_gt(rest, ea, y), he)),
            hgt_r)
          take_ok = Arith.bool_and_intro(Nat.is_eq(a, a), Nat.is_le(h, h), Arith.nat_eq_refl(a), Arith.nat_le_refl(h))
          %sym_t(Bool.and(Nat.is_eq(a, a), Nat.is_le(h, h)), take_ok) : {M.cache_find_acc(rest, a, h, M.cache_find_step(_, h, v, acc)) ==
                      Some{M.CF{h, v}} : Maybe<&2, M.CacheFound>}
          cache_find_all_gt_skip(rest, a, h, Some{M.CF{h, v}}, hgt_ah))
    case False{} False{}:
      ih(M.cache_find_step(Bool.and(Nat.is_eq(ea, a), M.cache_height_ok(eh, h)), eh, ev, acc))

law cache_find_upsert_exact:
  for c: List<&2, M.CacheEntry>
  for +a: Nat
  for +h: Nat
  for +v: M.CacheVal
  for acc: Maybe<&2, M.CacheFound>
  for hs: {M.cache_sorted(c) == True{} : Bool}
  {M.cache_find_acc(M.cache_upsert(c, a, h, v), a, h, acc) == Some{M.CF{h, v}} : Maybe<&2, M.CacheFound>}

def cache_find_upsert_exact(c, a, h, v, acc, hs):
  match c:
    case Nil{}:
      take_ok = Arith.bool_and_intro(Nat.is_eq(a, a), Nat.is_le(h, h), Arith.nat_eq_refl(a), Arith.nat_le_refl(h))
      %sym_t(Bool.and(Nat.is_eq(a, a), Nat.is_le(h, h)), take_ok) : {M.cache_find_step(_, h, v, acc) == Some{M.CF{h, v}} : Maybe<&2, M.CacheFound>}
      {==}
    case M.CE{+ea, +eh, +ev} <> +rest:
      and_k(M.cache_all_gt(rest, ea, eh), M.cache_sorted(rest),
        {M.cache_find_acc(M.cache_upsert(M.CE{ea, eh, ev} <> rest, a, h, v), a, h, acc) == Some{M.CF{h, v}} : Maybe<&2, M.CacheFound>},
        hs)(hgt_r => hsr =>
          cache_find_upsert_exact_step(
            M.ce_lt(a, h, ea, eh),
            Bool.and(Nat.is_eq(a, ea), Nat.is_eq(h, eh)),
            a, h, v, ea, eh, ev, rest, acc, {==}, {==}, hgt_r,
            acc2 => cache_find_upsert_exact(rest, a, h, v, acc2, hsr)))

def Laws.cache_find_value_at_height_exact(c, a, h, v, target):
  (cache_find_acc_height_le(c, a, target, None{}, {==}),
   hs => cong(Maybe<&2, M.CacheFound>, Maybe<&2, M.CacheVal>,
           M.cache_find_found(M.cache_put(c, a, h, v), a, h), Some{M.CF{h, M.CVal{v}}},
           mf => M.cf_val(mf), cache_find_upsert_exact(c, a, h, M.CVal{v}, None{}, hs)))

# Law 21: cache_delete_writes_zero_marker_not_tombstone
law cache_upsert_all_gt_step:
  for lt: Bool
  for eq: Bool
  for +a: Nat
  for +h: Nat
  for +v: M.CacheVal
  for +ea: Nat
  for +eh: Nat
  for +ev: M.CacheVal
  for +rest: List<&2, M.CacheEntry>
  for +ba: Nat
  for +bh: Nat
  for hlt_new: {M.ce_lt(ba, bh, a, h) == True{} : Bool}
  for hlt_cur: {M.ce_lt(ba, bh, ea, eh) == True{} : Bool}
  for hgt_r: {M.cache_all_gt(rest, ba, bh) == True{} : Bool}
  for ih: {M.cache_all_gt(M.cache_upsert(rest, a, h, v), ba, bh) == True{} : Bool}
  {M.cache_all_gt(
     M.cache_upsert_step(lt, eq, M.CE{a, h, v}, M.CE{ea, eh, ev}, rest, M.cache_upsert(rest, a, h, v)),
     ba, bh) == True{} : Bool}

def cache_upsert_all_gt_step(lt, eq, a, h, v, ea, eh, ev, rest, ba, bh, hlt_new, hlt_cur, hgt_r, ih):
  match lt eq:
    case True{} _:
      Arith.bool_and_intro(M.ce_lt(ba, bh, a, h),
        Bool.and(M.ce_lt(ba, bh, ea, eh), M.cache_all_gt(rest, ba, bh)),
        hlt_new, Arith.bool_and_intro(M.ce_lt(ba, bh, ea, eh), M.cache_all_gt(rest, ba, bh), hlt_cur, hgt_r))
    case False{} True{}:
      Arith.bool_and_intro(M.ce_lt(ba, bh, a, h), M.cache_all_gt(rest, ba, bh), hlt_new, hgt_r)
    case False{} False{}:
      Arith.bool_and_intro(M.ce_lt(ba, bh, ea, eh), M.cache_all_gt(M.cache_upsert(rest, a, h, v), ba, bh), hlt_cur, ih)

law cache_upsert_all_gt:
  for c: List<&2, M.CacheEntry>
  for +a: Nat
  for +h: Nat
  for +v: M.CacheVal
  for +ba: Nat
  for +bh: Nat
  for hlt_new: {M.ce_lt(ba, bh, a, h) == True{} : Bool}
  for hgt: {M.cache_all_gt(c, ba, bh) == True{} : Bool}
  {M.cache_all_gt(M.cache_upsert(c, a, h, v), ba, bh) == True{} : Bool}

def cache_upsert_all_gt(c, a, h, v, ba, bh, hlt_new, hgt):
  match c:
    case Nil{}:
      Arith.bool_and_intro(M.ce_lt(ba, bh, a, h), True{}, hlt_new, {==})
    case M.CE{+ea, +eh, +ev} <> +rest:
      and_k(M.ce_lt(ba, bh, ea, eh), M.cache_all_gt(rest, ba, bh),
        {M.cache_all_gt(M.cache_upsert(M.CE{ea, eh, ev} <> rest, a, h, v), ba, bh) == True{} : Bool}, hgt)(hc => hr =>
          dup_k(Bool, M.ce_lt(ba, bh, a, h), True{},
            {M.cache_all_gt(M.cache_upsert(M.CE{ea, eh, ev} <> rest, a, h, v), ba, bh) == True{} : Bool}, hlt_new)(hn1 => hn2 =>
              dup_k(Bool, M.cache_all_gt(rest, ba, bh), True{},
                {M.cache_all_gt(M.cache_upsert(M.CE{ea, eh, ev} <> rest, a, h, v), ba, bh) == True{} : Bool}, hr)(hr1 => hr2 =>
                  cache_upsert_all_gt_step(
                    M.ce_lt(a, h, ea, eh), Bool.and(Nat.is_eq(a, ea), Nat.is_eq(h, eh)),
                    a, h, v, ea, eh, ev, rest, ba, bh, hn1, hc, hr1,
                    cache_upsert_all_gt(rest, a, h, v, ba, bh, hn2, hr2)))))

law cache_upsert_sorted_step:
  for lt: Bool
  for eq: Bool
  for +a: Nat
  for +h: Nat
  for +v: M.CacheVal
  for +ea: Nat
  for +eh: Nat
  for +ev: M.CacheVal
  for +rest: List<&2, M.CacheEntry>
  for hlt_eq: {M.ce_lt(a, h, ea, eh) == lt : Bool}
  for heq_eq: {Bool.and(Nat.is_eq(a, ea), Nat.is_eq(h, eh)) == eq : Bool}
  for hgt_r: {M.cache_all_gt(rest, ea, eh) == True{} : Bool}
  for hsr: {M.cache_sorted(rest) == True{} : Bool}
  for ih: {M.cache_sorted(M.cache_upsert(rest, a, h, v)) == True{} : Bool}
  {M.cache_sorted(
     M.cache_upsert_step(lt, eq, M.CE{a, h, v}, M.CE{ea, eh, ev}, rest, M.cache_upsert(rest, a, h, v))) == True{} : Bool}

def cache_upsert_sorted_step(lt, eq, a, h, v, ea, eh, ev, rest, hlt_eq, heq_eq, hgt_r, hsr, ih):
  match lt eq:
    case True{} _:
      dup_k(Bool, M.ce_lt(a, h, ea, eh), True{},
        {M.cache_sorted(M.CE{a, h, v} <> M.CE{ea, eh, ev} <> rest) == True{} : Bool}, hlt_eq)(hl1 => hl2 =>
          dup_k(Bool, M.cache_all_gt(rest, ea, eh), True{},
            {M.cache_sorted(M.CE{a, h, v} <> M.CE{ea, eh, ev} <> rest) == True{} : Bool}, hgt_r)(hg1 => hg2 =>
              hgt_ah = Arith.bool_and_intro(M.ce_lt(a, h, ea, eh), M.cache_all_gt(rest, a, h),
                hl1, cache_all_gt_weaken(rest, a, h, ea, eh, hl2, hg1))
              hs_cur = Arith.bool_and_intro(M.cache_all_gt(rest, ea, eh), M.cache_sorted(rest), hg2, hsr)
              Arith.bool_and_intro(
                Bool.and(M.ce_lt(a, h, ea, eh), M.cache_all_gt(rest, a, h)),
                Bool.and(M.cache_all_gt(rest, ea, eh), M.cache_sorted(rest)),
                hgt_ah, hs_cur)))
    case False{} True{}:
      and_k(Nat.is_eq(a, ea), Nat.is_eq(h, eh),
        {M.cache_sorted(M.CE{a, h, v} <> rest) == True{} : Bool}, heq_eq)(eq_a => eq_h =>
          ae = Arith.nat_eq_to_equal(a, ea, eq_a)
          he = Arith.nat_eq_to_equal(h, eh, eq_h)
          hgt_ah = Equal.trans(Bool, M.cache_all_gt(rest, a, h), M.cache_all_gt(rest, ea, eh), True{},
            Equal.trans(Bool, M.cache_all_gt(rest, a, h), M.cache_all_gt(rest, ea, h), M.cache_all_gt(rest, ea, eh),
              cong(Nat, Bool, a, ea, x => M.cache_all_gt(rest, x, h), ae),
              cong(Nat, Bool, h, eh, y => M.cache_all_gt(rest, ea, y), he)),
            hgt_r)
          Arith.bool_and_intro(M.cache_all_gt(rest, a, h), M.cache_sorted(rest), hgt_ah, hsr))
    case False{} False{}:
      hlt_cur_new = ce_lt_swap(a, h, ea, eh, hlt_eq, heq_eq)
      hgt_ins = cache_upsert_all_gt(rest, a, h, v, ea, eh, hlt_cur_new, hgt_r)
      Arith.bool_and_intro(M.cache_all_gt(M.cache_upsert(rest, a, h, v), ea, eh),
        M.cache_sorted(M.cache_upsert(rest, a, h, v)), hgt_ins, ih)

law cache_upsert_sorted:
  for c: List<&2, M.CacheEntry>
  for +a: Nat
  for +h: Nat
  for +v: M.CacheVal
  for hs: {M.cache_sorted(c) == True{} : Bool}
  {M.cache_sorted(M.cache_upsert(c, a, h, v)) == True{} : Bool}

def cache_upsert_sorted(c, a, h, v, hs):
  match c:
    case Nil{}:
      {==}
    case M.CE{+ea, +eh, +ev} <> +rest:
      and_k(M.cache_all_gt(rest, ea, eh), M.cache_sorted(rest),
        {M.cache_sorted(M.cache_upsert(M.CE{ea, eh, ev} <> rest, a, h, v)) == True{} : Bool}, hs)(hgt_r => hsr =>
          dup_k(Bool, M.cache_sorted(rest), True{},
            {M.cache_sorted(M.cache_upsert(M.CE{ea, eh, ev} <> rest, a, h, v)) == True{} : Bool}, hsr)(hsr1 => hsr2 =>
              cache_upsert_sorted_step(
                M.ce_lt(a, h, ea, eh), Bool.and(Nat.is_eq(a, ea), Nat.is_eq(h, eh)),
                a, h, v, ea, eh, ev, rest, {==}, {==}, hgt_r, hsr1,
                cache_upsert_sorted(rest, a, h, v, hsr2))))

law cache_has_entry_upsert_step:
  for lt: Bool
  for eq: Bool
  for +a: Nat
  for +h: Nat
  for +v: M.CacheVal
  for +ea: Nat
  for +eh: Nat
  for +ev: M.CacheVal
  for +rest: List<&2, M.CacheEntry>
  for ih: {M.cache_has_entry(M.cache_upsert(rest, a, h, v), a, h) == True{} : Bool}
  {M.cache_has_entry(
     M.cache_upsert_step(lt, eq, M.CE{a, h, v}, M.CE{ea, eh, ev}, rest, M.cache_upsert(rest, a, h, v)),
     a, h) == True{} : Bool}

def cache_has_entry_upsert_step(lt, eq, a, h, v, ea, eh, ev, rest, ih):
  match lt eq:
    case True{} _:
      bool_or_intro_l(Bool.and(Nat.is_eq(a, a), Nat.is_eq(h, h)),
        M.cache_has_entry(M.CE{ea, eh, ev} <> rest, a, h),
        Arith.bool_and_intro(Nat.is_eq(a, a), Nat.is_eq(h, h), Arith.nat_eq_refl(a), Arith.nat_eq_refl(h)))
    case False{} True{}:
      bool_or_intro_l(Bool.and(Nat.is_eq(a, a), Nat.is_eq(h, h)),
        M.cache_has_entry(rest, a, h),
        Arith.bool_and_intro(Nat.is_eq(a, a), Nat.is_eq(h, h), Arith.nat_eq_refl(a), Arith.nat_eq_refl(h)))
    case False{} False{}:
      bool_or_intro_r(Bool.and(Nat.is_eq(ea, a), Nat.is_eq(eh, h)),
        M.cache_has_entry(M.cache_upsert(rest, a, h, v), a, h), ih)

law cache_has_entry_upsert:
  for c: List<&2, M.CacheEntry>
  for +a: Nat
  for +h: Nat
  for +v: M.CacheVal
  {M.cache_has_entry(M.cache_upsert(c, a, h, v), a, h) == True{} : Bool}

def cache_has_entry_upsert(c, a, h, v):
  match c:
    case Nil{}:
      bool_or_intro_l(Bool.and(Nat.is_eq(a, a), Nat.is_eq(h, h)), False{},
        Arith.bool_and_intro(Nat.is_eq(a, a), Nat.is_eq(h, h), Arith.nat_eq_refl(a), Arith.nat_eq_refl(h)))
    case M.CE{+ea, +eh, +ev} <> +rest:
      cache_has_entry_upsert_step(
        M.ce_lt(a, h, ea, eh), Bool.and(Nat.is_eq(a, ea), Nat.is_eq(h, eh)),
        a, h, v, ea, eh, ev, rest, cache_has_entry_upsert(rest, a, h, v))

law cache_find_upsert_higher_step:
  for lt: Bool
  for eq: Bool
  for +a: Nat
  for +h2: Nat
  for +v2: M.CacheVal
  for +h1: Nat
  for +ea: Nat
  for +eh: Nat
  for +ev: M.CacheVal
  for +rest: List<&2, M.CacheEntry>
  for acc: Maybe<&2, M.CacheFound>
  for heq_eq: {Bool.and(Nat.is_eq(a, ea), Nat.is_eq(h2, eh)) == eq : Bool}
  for hlt: {Nat.is_lt(h1, h2) == True{} : Bool}
  for ih: (@acc2: Maybe<&2, M.CacheFound> ->
           {M.cache_find_acc(M.cache_upsert(rest, a, h2, v2), a, h1, acc2) ==
            M.cache_find_acc(rest, a, h1, acc2) : Maybe<&2, M.CacheFound>})
  {M.cache_find_acc(
     M.cache_upsert_step(lt, eq, M.CE{a, h2, v2}, M.CE{ea, eh, ev}, rest, M.cache_upsert(rest, a, h2, v2)),
     a, h1, acc) == M.cache_find_acc(M.CE{ea, eh, ev} <> rest, a, h1, acc) : Maybe<&2, M.CacheFound>}

def cache_find_upsert_higher_step(lt, eq, a, h2, v2, h1, ea, eh, ev, rest, acc, heq_eq, hlt, ih):
  match lt eq:
    case True{} _:
      htf = bool_and_false_r(Nat.is_eq(a, a), Nat.is_le(h2, h1), Arith.nat_le_false_of_lt(h1, h2, hlt))
      %sym_f(Bool.and(Nat.is_eq(a, a), Nat.is_le(h2, h1)), htf) : {M.cache_find_acc(M.CE{ea, eh, ev} <> rest, a, h1, M.cache_find_step(_, h2, v2, acc)) ==
              M.cache_find_acc(M.CE{ea, eh, ev} <> rest, a, h1, acc) : Maybe<&2, M.CacheFound>}
      {==}
    case False{} True{}:
      eq_h = Arith.bool_and_elim_r(Nat.is_eq(a, ea), Nat.is_eq(h2, eh), heq_eq)
      h2_eh = Arith.nat_eq_to_equal(h2, eh, eq_h)
      dup_k(Bool, Nat.is_lt(h1, h2), True{},
        {M.cache_find_acc(M.CE{a, h2, v2} <> rest, a, h1, acc) ==
         M.cache_find_acc(M.CE{ea, eh, ev} <> rest, a, h1, acc) : Maybe<&2, M.CacheFound>}, hlt)(hl1 => hl2 =>
          htf_new = bool_and_false_r(Nat.is_eq(a, a), Nat.is_le(h2, h1), Arith.nat_le_false_of_lt(h1, h2, hl1))
          hlt_eh = Equal.trans(Bool, Nat.is_lt(h1, eh), Nat.is_lt(h1, h2), True{},
            cong(Nat, Bool, eh, h2, x => Nat.is_lt(h1, x), Equal.sym(Nat, h2, eh, h2_eh)), hl2)
          htf_cur = bool_and_false_r(Nat.is_eq(ea, a), Nat.is_le(eh, h1), Arith.nat_le_false_of_lt(h1, eh, hlt_eh))
          %sym_f(Bool.and(Nat.is_eq(a, a), Nat.is_le(h2, h1)), htf_new) : {M.cache_find_acc(rest, a, h1, M.cache_find_step(_, h2, v2, acc)) ==
                      M.cache_find_acc(rest, a, h1, M.cache_find_step(Bool.and(Nat.is_eq(ea, a), Nat.is_le(eh, h1)), eh, ev, acc)) : Maybe<&2, M.CacheFound>}
          %sym_f(Bool.and(Nat.is_eq(ea, a), Nat.is_le(eh, h1)), htf_cur) : {M.cache_find_acc(rest, a, h1, acc) ==
                      M.cache_find_acc(rest, a, h1, M.cache_find_step(_, eh, ev, acc)) : Maybe<&2, M.CacheFound>}
          {==})
    case False{} False{}:
      ih(M.cache_find_step(Bool.and(Nat.is_eq(ea, a), M.cache_height_ok(eh, h1)), eh, ev, acc))

law cache_find_upsert_higher:
  for c: List<&2, M.CacheEntry>
  for +a: Nat
  for +h2: Nat
  for +v2: M.CacheVal
  for +h1: Nat
  for acc: Maybe<&2, M.CacheFound>
  for hlt: {Nat.is_lt(h1, h2) == True{} : Bool}
  {M.cache_find_acc(M.cache_upsert(c, a, h2, v2), a, h1, acc) ==
   M.cache_find_acc(c, a, h1, acc) : Maybe<&2, M.CacheFound>}

def cache_find_upsert_higher(c, a, h2, v2, h1, acc, hlt):
  match c:
    case Nil{}:
      htf = bool_and_false_r(Nat.is_eq(a, a), Nat.is_le(h2, h1), Arith.nat_le_false_of_lt(h1, h2, hlt))
      %sym_f(Bool.and(Nat.is_eq(a, a), Nat.is_le(h2, h1)), htf) : {M.cache_find_step(_, h2, v2, acc) == acc : Maybe<&2, M.CacheFound>}
      {==}
    case M.CE{+ea, +eh, +ev} <> +rest:
      dup_k(Bool, Nat.is_lt(h1, h2), True{},
        {M.cache_find_acc(M.cache_upsert(M.CE{ea, eh, ev} <> rest, a, h2, v2), a, h1, acc) ==
         M.cache_find_acc(M.CE{ea, eh, ev} <> rest, a, h1, acc) : Maybe<&2, M.CacheFound>}, hlt)(hl1 => hl2 =>
          cache_find_upsert_higher_step(
            M.ce_lt(a, h2, ea, eh), Bool.and(Nat.is_eq(a, ea), Nat.is_eq(h2, eh)),
            a, h2, v2, h1, ea, eh, ev, rest, acc, {==}, hl1,
            acc2 => cache_find_upsert_higher(rest, a, h2, v2, h1, acc2, hl2)))

def Laws.cache_delete_writes_zero_marker_not_tombstone(c, a, h1, v1, h2, hs, hlt):
  +c1 = M.cache_put(c, a, h1, v1)
  dup_k(Bool, M.cache_sorted(c), True{},
    {M.cache_has_entry(M.cache_delete(c1, a, h2), a, h2) == True{} : Bool}
    & {M.cache_find_value(M.cache_delete(c1, a, h2), a, h2) == Some{M.CZero{}} : Maybe<&2, M.CacheVal>}
    & {M.cache_find_value(M.cache_delete(c1, a, h2), a, h1) == Some{M.CVal{v1}} : Maybe<&2, M.CacheVal>},
    hs)(hs1 => hs2 =>
      p1 = cache_has_entry_upsert(c1, a, h2, M.CZero{})
      p2 = cong(Maybe<&2, M.CacheFound>, Maybe<&2, M.CacheVal>,
        M.cache_find_found(M.cache_upsert(c1, a, h2, M.CZero{}), a, h2), Some{M.CF{h2, M.CZero{}}},
        mf => M.cf_val(mf), cache_find_upsert_exact(c1, a, h2, M.CZero{}, None{}, cache_upsert_sorted(c, a, h1, M.CVal{v1}, hs1)))
      p3 = cong(Maybe<&2, M.CacheFound>, Maybe<&2, M.CacheVal>,
        M.cache_find_found(M.cache_upsert(c1, a, h2, M.CZero{}), a, h1), Some{M.CF{h1, M.CVal{v1}}},
        mf => M.cf_val(mf),
        Equal.trans(Maybe<&2, M.CacheFound>,
          M.cache_find_found(M.cache_upsert(c1, a, h2, M.CZero{}), a, h1),
          M.cache_find_found(c1, a, h1),
          Some{M.CF{h1, M.CVal{v1}}},
          cache_find_upsert_higher(c1, a, h2, M.CZero{}, h1, None{}, hlt),
          cache_find_upsert_exact(c, a, h1, M.CVal{v1}, None{}, hs2)))
      (p1, (p2, p3)))

# Law 22: cache_prune_preserves_ack_baseline
law has_later_le_mono_step:
  for hit: Bool
  for +ea: Nat
  for +eh: Nat
  for +a: Nat
  for +ack: Nat
  for +target: Nat
  for rest: List<&2, M.CacheEntry>
  for hle: {Nat.is_le(ack, target) == True{} : Bool}
  for hhit: {Bool.and(Nat.is_eq(ea, a), Nat.is_le(eh, ack)) == hit : Bool}
  for hhas: {Bool.or(hit, M.has_later_le(rest, a, ack)) == True{} : Bool}
  for ih: ({M.has_later_le(rest, a, ack) == True{} : Bool} ->
           {M.has_later_le(rest, a, target) == True{} : Bool})
  {Bool.or(Bool.and(Nat.is_eq(ea, a), Nat.is_le(eh, target)), M.has_later_le(rest, a, target)) == True{} : Bool}

def has_later_le_mono_step(hit, ea, eh, a, ack, target, rest, hle, hhit, hhas, ih):
  match hit:
    case True{}:
      and_k(Nat.is_eq(ea, a), Nat.is_le(eh, ack),
        {Bool.or(Bool.and(Nat.is_eq(ea, a), Nat.is_le(eh, target)), M.has_later_le(rest, a, target)) == True{} : Bool},
        hhit)(eq_a => le_eh =>
          bool_or_intro_l(Bool.and(Nat.is_eq(ea, a), Nat.is_le(eh, target)), M.has_later_le(rest, a, target),
            Arith.bool_and_intro(Nat.is_eq(ea, a), Nat.is_le(eh, target), eq_a,
              Arith.nat_le_trans(eh, ack, target, le_eh, hle))))
    case False{}:
      bool_or_intro_r(Bool.and(Nat.is_eq(ea, a), Nat.is_le(eh, target)), M.has_later_le(rest, a, target),
        ih(hhas))

law has_later_le_mono:
  for c: List<&2, M.CacheEntry>
  for +a: Nat
  for +ack: Nat
  for +target: Nat
  for hle: {Nat.is_le(ack, target) == True{} : Bool}
  for hhas: {M.has_later_le(c, a, ack) == True{} : Bool}
  {M.has_later_le(c, a, target) == True{} : Bool}

def has_later_le_mono(c, a, ack, target, hle, hhas):
  match c:
    case Nil{}:
      Arith.absurd({False{} == True{} : Bool}, Arith.bool_false_ne_true(hhas))
    case M.CE{+ea, +eh, ev} <> +rest:
      dup_k(Bool, Nat.is_le(ack, target), True{},
        {M.has_later_le(M.CE{ea, eh, ev} <> rest, a, target) == True{} : Bool}, hle)(hl1 => hl2 =>
          has_later_le_mono_step(Bool.and(Nat.is_eq(ea, a), Nat.is_le(eh, ack)),
            ea, eh, a, ack, target, rest, hl1, {==}, hhas,
            hr => has_later_le_mono(rest, a, ack, target, hl2, hr)))

law cache_find_acc_overwrite_step:
  for take: Bool
  for +ea: Nat
  for +eh: Nat
  for +ev: M.CacheVal
  for +a: Nat
  for +target: Nat
  for rest: List<&2, M.CacheEntry>
  for acc1: Maybe<&2, M.CacheFound>
  for acc2: Maybe<&2, M.CacheFound>
  for htake: {Bool.and(Nat.is_eq(ea, a), Nat.is_le(eh, target)) == take : Bool}
  for hhas: {Bool.or(take, M.has_later_le(rest, a, target)) == True{} : Bool}
  for ih: ({M.has_later_le(rest, a, target) == True{} : Bool} ->
           {M.cache_find_acc(rest, a, target, acc1) == M.cache_find_acc(rest, a, target, acc2) : Maybe<&2, M.CacheFound>})
  {M.cache_find_acc(rest, a, target, M.cache_find_step(take, eh, ev, acc1)) ==
   M.cache_find_acc(rest, a, target, M.cache_find_step(take, eh, ev, acc2)) : Maybe<&2, M.CacheFound>}

def cache_find_acc_overwrite_step(take, ea, eh, ev, a, target, rest, acc1, acc2, htake, hhas, ih):
  match take:
    case True{}:
      {==}
    case False{}:
      ih(hhas)

law cache_find_acc_overwrite:
  for c: List<&2, M.CacheEntry>
  for +a: Nat
  for +target: Nat
  for +acc1: Maybe<&2, M.CacheFound>
  for +acc2: Maybe<&2, M.CacheFound>
  for hhas: {M.has_later_le(c, a, target) == True{} : Bool}
  {M.cache_find_acc(c, a, target, acc1) == M.cache_find_acc(c, a, target, acc2) : Maybe<&2, M.CacheFound>}

def cache_find_acc_overwrite(c, a, target, acc1, acc2, hhas):
  match c:
    case Nil{}:
      Arith.absurd({acc1 == acc2 : Maybe<&2, M.CacheFound>}, Arith.bool_false_ne_true(hhas))
    case M.CE{+ea, +eh, +ev} <> +rest:
      cache_find_acc_overwrite_step(Bool.and(Nat.is_eq(ea, a), Nat.is_le(eh, target)),
        ea, eh, ev, a, target, rest, acc1, acc2, {==}, hhas,
        hr => cache_find_acc_overwrite(rest, a, target, acc1, acc2, hr))

law cache_prune_find_acc_step:
  for drop: Bool
  for +ea: Nat
  for +eh: Nat
  for +ev: M.CacheVal
  for +rest: List<&2, M.CacheEntry>
  for +a: Nat
  for +ack: Nat
  for +target: Nat
  for +acc: Maybe<&2, M.CacheFound>
  for hle: {Nat.is_le(ack, target) == True{} : Bool}
  for hdrop: {Bool.and(Bool.and(Nat.is_eq(ea, a), Nat.is_le(eh, ack)),
                M.prune_should_drop(M.has_later_le(rest, a, ack))) == drop : Bool}
  for ih: (@+acc2: Maybe<&2, M.CacheFound> ->
           {M.cache_find_acc(M.cache_prune(rest, a, ack), a, target, acc2) ==
            M.cache_find_acc(rest, a, target, acc2) : Maybe<&2, M.CacheFound>})
  {M.cache_find_acc(M.cache_prune_keep(drop, M.CE{ea, eh, ev}, M.cache_prune(rest, a, ack)), a, target, acc) ==
   M.cache_find_acc(M.CE{ea, eh, ev} <> rest, a, target, acc) : Maybe<&2, M.CacheFound>}

def cache_prune_find_acc_step(drop, ea, eh, ev, rest, a, ack, target, acc, hle, hdrop, ih):
  match drop:
    case False{}:
      ih(M.cache_find_step(Bool.and(Nat.is_eq(ea, a), M.cache_height_ok(eh, target)), eh, ev, acc))
    case True{}:
      hlater_ack = Arith.bool_and_elim_r(
        Bool.and(Nat.is_eq(ea, a), Nat.is_le(eh, ack)),
        M.has_later_le(rest, a, ack), hdrop)
      hlater_tgt = has_later_le_mono(rest, a, ack, target, hle, hlater_ack)
      Equal.trans(Maybe<&2, M.CacheFound>,
        M.cache_find_acc(M.cache_prune(rest, a, ack), a, target, acc),
        M.cache_find_acc(rest, a, target, acc),
        M.cache_find_acc(rest, a, target, M.cache_find_step(Bool.and(Nat.is_eq(ea, a), M.cache_height_ok(eh, target)), eh, ev, acc)),
        ih(acc),
        cache_find_acc_overwrite(rest, a, target, acc,
          M.cache_find_step(Bool.and(Nat.is_eq(ea, a), M.cache_height_ok(eh, target)), eh, ev, acc),
          hlater_tgt))

law cache_prune_find_acc:
  for c: List<&2, M.CacheEntry>
  for +a: Nat
  for +ack: Nat
  for +target: Nat
  for +acc: Maybe<&2, M.CacheFound>
  for hle: {Nat.is_le(ack, target) == True{} : Bool}
  {M.cache_find_acc(M.cache_prune(c, a, ack), a, target, acc) ==
   M.cache_find_acc(c, a, target, acc) : Maybe<&2, M.CacheFound>}

def cache_prune_find_acc(c, a, ack, target, acc, hle):
  match c:
    case Nil{}:
      {==}
    case M.CE{+ea, +eh, +ev} <> +rest:
      dup_k(Bool, Nat.is_le(ack, target), True{},
        {M.cache_find_acc(M.cache_prune(M.CE{ea, eh, ev} <> rest, a, ack), a, target, acc) ==
         M.cache_find_acc(M.CE{ea, eh, ev} <> rest, a, target, acc) : Maybe<&2, M.CacheFound>}, hle)(hl1 => hl2 =>
          cache_prune_find_acc_step(
            Bool.and(Bool.and(Nat.is_eq(ea, a), Nat.is_le(eh, ack)),
              M.prune_should_drop(M.has_later_le(rest, a, ack))),
            ea, eh, ev, rest, a, ack, target, acc, hl1, {==},
            acc2 => cache_prune_find_acc(rest, a, ack, target, acc2, hl2)))

def Laws.cache_prune_preserves_ack_baseline(c, a, ack, target, hle):
  cong(Maybe<&2, M.CacheFound>, Maybe<&2, M.CacheVal>,
    M.cache_find_found(M.cache_prune(c, a, ack), a, target),
    M.cache_find_found(c, a, target),
    mf => M.cf_val(mf),
    cache_prune_find_acc(c, a, ack, target, None{}, hle))

# Law 23: cache_prune_never_affects_older_unpruned_beneficiary
law cache_prune_other_step:
  for drop: Bool
  for +ea: Nat
  for +eh: Nat
  for +ev: M.CacheVal
  for +rest: List<&2, M.CacheEntry>
  for +a1: Nat
  for +a2: Nat
  for +ack: Nat
  for +target: Nat
  for +acc: Maybe<&2, M.CacheFound>
  for hne: {Nat.is_eq(a1, a2) == False{} : Bool}
  for hdrop: {Bool.and(Bool.and(Nat.is_eq(ea, a1), Nat.is_le(eh, ack)),
                M.prune_should_drop(M.has_later_le(rest, a1, ack))) == drop : Bool}
  for ih: (@+acc2: Maybe<&2, M.CacheFound> ->
           {M.cache_find_acc(M.cache_prune(rest, a1, ack), a2, target, acc2) ==
            M.cache_find_acc(rest, a2, target, acc2) : Maybe<&2, M.CacheFound>})
  {M.cache_find_acc(M.cache_prune_keep(drop, M.CE{ea, eh, ev}, M.cache_prune(rest, a1, ack)), a2, target, acc) ==
   M.cache_find_acc(M.CE{ea, eh, ev} <> rest, a2, target, acc) : Maybe<&2, M.CacheFound>}

def cache_prune_other_step(drop, ea, eh, ev, rest, a1, a2, ack, target, acc, hne, hdrop, ih):
  match drop:
    case False{}:
      ih(M.cache_find_step(Bool.and(Nat.is_eq(ea, a2), M.cache_height_ok(eh, target)), eh, ev, acc))
    case True{}:
      helig = Arith.bool_and_elim_l(
        Bool.and(Nat.is_eq(ea, a1), Nat.is_le(eh, ack)),
        M.prune_should_drop(M.has_later_le(rest, a1, ack)), hdrop)
      eq_ea_a1 = Arith.bool_and_elim_l(Nat.is_eq(ea, a1), Nat.is_le(eh, ack), helig)
      ea_a1 = Arith.nat_eq_to_equal(ea, a1, eq_ea_a1)
      ne_ea_a2 = Equal.trans(Bool, Nat.is_eq(ea, a2), Nat.is_eq(a1, a2), False{},
        cong(Nat, Bool, ea, a1, x => Nat.is_eq(x, a2), ea_a1), hne)
      htf = bool_and_false_l(Nat.is_eq(ea, a2), M.cache_height_ok(eh, target), ne_ea_a2)
      %sym_f(Bool.and(Nat.is_eq(ea, a2), M.cache_height_ok(eh, target)), htf) : {M.cache_find_acc(M.cache_prune(rest, a1, ack), a2, target, acc) ==
              M.cache_find_acc(rest, a2, target, M.cache_find_step(_, eh, ev, acc)) : Maybe<&2, M.CacheFound>}
      ih(acc)

law cache_prune_other_find_acc:
  for c: List<&2, M.CacheEntry>
  for +a1: Nat
  for +a2: Nat
  for +ack: Nat
  for +target: Nat
  for +acc: Maybe<&2, M.CacheFound>
  for hne: {Nat.is_eq(a1, a2) == False{} : Bool}
  {M.cache_find_acc(M.cache_prune(c, a1, ack), a2, target, acc) ==
   M.cache_find_acc(c, a2, target, acc) : Maybe<&2, M.CacheFound>}

def cache_prune_other_find_acc(c, a1, a2, ack, target, acc, hne):
  match c:
    case Nil{}:
      {==}
    case M.CE{+ea, +eh, +ev} <> +rest:
      dup_k(Bool, Nat.is_eq(a1, a2), False{},
        {M.cache_find_acc(M.cache_prune(M.CE{ea, eh, ev} <> rest, a1, ack), a2, target, acc) ==
         M.cache_find_acc(M.CE{ea, eh, ev} <> rest, a2, target, acc) : Maybe<&2, M.CacheFound>}, hne)(hn1 => hn2 =>
          cache_prune_other_step(
            Bool.and(Bool.and(Nat.is_eq(ea, a1), Nat.is_le(eh, ack)),
              M.prune_should_drop(M.has_later_le(rest, a1, ack))),
            ea, eh, ev, rest, a1, a2, ack, target, acc, hn1, {==},
            acc2 => cache_prune_other_find_acc(rest, a1, a2, ack, target, acc2, hn2)))

def Laws.cache_prune_never_affects_older_unpruned_beneficiary(c, a1, a2, ack, target, hne):
  cong(Maybe<&2, M.CacheFound>, Maybe<&2, M.CacheVal>,
    M.cache_find_found(M.cache_prune(c, a1, ack), a2, target),
    M.cache_find_found(c, a2, target),
    mf => M.cf_val(mf),
    cache_prune_other_find_acc(c, a1, a2, ack, target, None{}, hne))

# Law 24: BatchCommitter bit-equivalence + end-to-end Phase 1 story
law batch_stage_eq_add_many:
  for ps: List<&2, List<&2, M.PatchEntry>>
  for h: Nat
  for fin: Nat
  for fr: List<&2, M.KVEntry>
  for hot: List<&2, M.KVEntry>
  for fwds: List<&2, M.HeightPatch>
  for rbs: List<&2, M.HeightPatch>
  {M.batch_stage_finish(fin, M.batch_stage_go(ps, M.BStage{h, fr, hot, fwds, rbs})) ==
   M.vs_add_many(ps, M.VS{h, fin, fr, hot, fwds, rbs}) : M.VersionedStore}

def batch_stage_eq_add_many(ps, h, fin, fr, hot, fwds, rbs):
  match ps:
    case Nil{}:
      {==}
    case +p <> rest:
      +h1 = {1n+h : Nat}
      +fr0 = fr
      rb = M.compute_rollback(p, fr0)
      fwds1 = {M.HP{h1, p} <> M.hp_remove(fwds, h1) : List<&2, M.HeightPatch>}
      rbs1 = {M.HP{h1, rb} <> M.hp_remove(rbs, h1) : List<&2, M.HeightPatch>}
      batch_stage_eq_add_many(rest, h1, fin, M.apply_patch(p, fr0), M.apply_patch(p, hot), fwds1, rbs1)

def Laws.storage_overlay_end_to_end_story(vs, ps):
  match vs:
    case M.VS{h, fin, fr, hot, fwds, rbs}:
      (batch_stage_eq_add_many(ps, h, fin, fr, hot, fwds, rbs), {==})
