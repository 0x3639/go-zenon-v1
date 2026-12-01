import Base
import ../common/arith.bend as Arith
import ./model.bend as M
import ./LAWS.bend as Laws

# Phase 4B Constructive Proofs (`test/bend/rewards/PROOF.bend`)
#
# Complete constructive proofs for all 53 universal laws in LAWS.bend.
# Pure terminating proofs: zero escape hatches, zero holes, zero mutual recursion.

# =============================================================================
# Section 0: Core Equality, Boolean & Peano Division/Inequality Helpers
# =============================================================================

law cong:
  for -A: Type
  for -B: Type
  for -a: A
  for -b: A
  for -f: A -> B
  for  e: {a == b : A}
  {f(a) == f(b) : B}

def cong(A, B, a, b, f, e):
  %e : {f(a) == f(_) : B}
  {==}

law sym_t:
  for -x: Bool
  for  e: {x == True{} : Bool}
  {True{} == x : Bool}

def sym_t(x, e):
  Equal.sym(Bool, x, True{}, e)

law sym_f:
  for -x: Bool
  for  e: {x == False{} : Bool}
  {False{} == x : Bool}

def sym_f(x, e):
  Equal.sym(Bool, x, False{}, e)

law pair_k:
  for -A: Type
  for -B: Type
  for -R: Type
  for  p: A & B
  for  k: A -> B -> R
  R

def pair_k(A, B, R, p, k):
  (a, b) = p
  k(a, b)

law dup_k:
  for -A: Type
  for -x: A
  for -y: A
  for -R: Type
  for  e: {x == y : A}
  ({x == y : A} -> {x == y : A} -> R) -> R

def dup_k(A, x, y, R, e):
  %e : ({x == _ : A} -> {x == _ : A} -> R) -> R
  k => k({==}, {==})

law and_k:
  for a: Bool
  for b: Bool
  for -R: Type
  for h: {Bool.and(a, b) == True{} : Bool}
  ({a == True{} : Bool} -> {b == True{} : Bool} -> R) -> R

def and_k(a, b, R, h):
  match a:
    case False{}:
      k => Arith.absurd(R, Arith.bool_false_ne_true(h))
    case True{}:
      k => k({==}, h)

law or_false_k:
  for a: Bool
  for b: Bool
  for -R: Type
  for h: {Bool.or(a, b) == False{} : Bool}
  ({a == False{} : Bool} -> {b == False{} : Bool} -> R) -> R

def or_false_k(a, b, R, h):
  match a:
    case True{}:
      k => Arith.absurd(R, Arith.bool_true_ne_false(h))
    case False{}:
      k => k({==}, h)

law bool_or_true_l:
  for a: Bool
  for b: Bool
  for h: {a == True{} : Bool}
  {Bool.or(a, b) == True{} : Bool}

def bool_or_true_l(a, b, h):
  match a:
    case True{}:
      {==}
    case False{}:
      Arith.absurd({Bool.or(False{}, b) == True{} : Bool}, Arith.bool_false_ne_true(h))

law bool_or_true_r:
  for a: Bool
  for b: Bool
  for h: {b == True{} : Bool}
  {Bool.or(a, b) == True{} : Bool}

def bool_or_true_r(a, b, h):
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      Arith.absurd({False{} == True{} : Bool}, Arith.bool_false_ne_true(h))

law bool_and_false_l:
  for a: Bool
  for b: Bool
  for h: {a == False{} : Bool}
  {Bool.and(a, b) == False{} : Bool}

def bool_and_false_l(a, b, h):
  match a:
    case False{}:
      {==}
    case True{}:
      Arith.absurd({Bool.and(True{}, b) == False{} : Bool}, Arith.bool_true_ne_false(h))

law bool_and_false_r:
  for a: Bool
  for b: Bool
  for h: {b == False{} : Bool}
  {Bool.and(a, b) == False{} : Bool}

def bool_and_false_r(a, b, h):
  match a b:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      Arith.absurd({True{} == False{} : Bool}, Arith.bool_true_ne_false(h))

law nat_eq_sym_bool:
  for a: Nat
  for b: Nat
  {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}

def nat_eq_sym_bool(a, b):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+ap 1n+bp:
      nat_eq_sym_bool(ap, bp)

law nat_eq_false_sym:
  for +a: Nat
  for +b: Nat
  for h: {Nat.is_eq(a, b) == False{} : Bool}
  {Nat.is_eq(b, a) == False{} : Bool}

def nat_eq_false_sym(a, b, h):
  Equal.trans(Bool, Nat.is_eq(b, a), Nat.is_eq(a, b), False{}, nat_eq_sym_bool(b, a), h)

law nat_eq_of_equal:
  for +a: Nat
  for +b: Nat
  for e: {a == b : Nat}
  {Nat.is_eq(a, b) == True{} : Bool}

def nat_eq_of_equal(a, b, e):
  %e : {Nat.is_eq(a, _) == True{} : Bool}
  Arith.nat_eq_refl(a)

law nat_le_add_l:
  for +a: Nat
  for +b: Nat
  {Nat.is_le(b, Nat.add(a, b)) == True{} : Bool}

def nat_le_add_l(a, b):
  %Arith.add_comm(b, a) : {Nat.is_le(b, _) == True{} : Bool}
  Arith.nat_le_add_r(b, a)

law nat_le_antisym:
  for +a: Nat
  for +b: Nat
  for h1: {Nat.is_le(a, b) == True{} : Bool}
  for h2: {Nat.is_le(b, a) == True{} : Bool}
  {a == b : Nat}

def nat_le_antisym(a, b, h1, h2):
  match a b h1 h2:
    case 0n 0n _ _:
      {==}
    case 0n 1n+bp _ e:
      Arith.absurd({0n == 1n+bp : Nat}, Arith.bool_false_ne_true(e))
    case 1n+ap 0n e _:
      Arith.absurd({1n+ap == 0n : Nat}, Arith.bool_false_ne_true(e))
    case 1n+ap 1n+bp h1p h2p:
      cong(Nat, Nat, ap, bp, k => 1n+k, nat_le_antisym(ap, bp, h1p, h2p))

law nat_lt_trans:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for h1: {Nat.is_lt(a, b) == True{} : Bool}
  for h2: {Nat.is_lt(b, c) == True{} : Bool}
  {Nat.is_lt(a, c) == True{} : Bool}

def nat_lt_trans(a, b, c, h1, h2):
  Arith.nat_lt_trans_le(a, b, c, h1, Arith.nat_lt_implies_le(b, c, h2))

law nat_lt_ne_false:
  for +a: Nat
  for +b: Nat
  for h: {Nat.is_lt(a, b) == True{} : Bool}
  {Nat.is_eq(a, b) == False{} : Bool}

def nat_lt_ne_false(a, b, h):
  match a b h:
    case 0n 0n e:
      Arith.absurd({True{} == False{} : Bool}, Arith.bool_false_ne_true(e))
    case 0n 1n+_ _:
      {==}
    case 1n+_ 0n e:
      Arith.absurd({False{} == False{} : Bool}, Arith.bool_false_ne_true(e))
    case 1n+ap 1n+bp hp:
      nat_lt_ne_false(ap, bp, hp)

law nat_sub_zero_of_le:
  for +a: Nat
  for +b: Nat
  for h: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.sub(a, b) == 0n : Nat}

def nat_sub_zero_of_le(a, b, h):
  match a b h:
    case 0n _ _:
      {==}
    case 1n+ap 0n e:
      Arith.absurd({Nat.sub(1n+ap, 0n) == 0n : Nat}, Arith.bool_false_ne_true(e))
    case 1n+ap 1n+bp hp:
      nat_sub_zero_of_le(ap, bp, hp)

law nat_sub_monotone_l:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for h: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(Nat.sub(a, c), Nat.sub(b, c)) == True{} : Bool}

def nat_sub_monotone_l(a, b, c, h):
  match a b c h:
    case 0n b0 c0 _:
      Arith.nat_le_zero(Nat.sub(b0, c0))
    case 1n+ap 0n c0 e:
      Arith.absurd({Nat.is_le(Nat.sub(1n+ap, c0), Nat.sub(0n, c0)) == True{} : Bool}, Arith.bool_false_ne_true(e))
    case 1n+ap 1n+bp 0n hp:
      hp
    case 1n+ap 1n+bp 1n+cp hp:
      nat_sub_monotone_l(ap, bp, cp, hp)

law nat_min_le_l_step:
  for le: Bool
  for +a: Nat
  for +b: Nat
  for hle: {Nat.is_le(a, b) == le : Bool}
  {Nat.is_le(M.nat_min_step(le, a, b), a) == True{} : Bool}

def nat_min_le_l_step(le, a, b, hle):
  match le hle:
    case True{} _:
      Arith.nat_le_refl(a)
    case False{} hf:
      Arith.nat_lt_implies_le(b, a, Arith.nat_le_false_implies_lt(a, b, hf))

law nat_min_le_l:
  for +a: Nat
  for +b: Nat
  {Nat.is_le(M.nat_min(a, b), a) == True{} : Bool}

def nat_min_le_l(a, b):
  nat_min_le_l_step(Nat.is_le(a, b), a, b, {==})

law nat_min_le_r_step:
  for le: Bool
  for +a: Nat
  for +b: Nat
  for hle: {Nat.is_le(a, b) == le : Bool}
  {Nat.is_le(M.nat_min_step(le, a, b), b) == True{} : Bool}

def nat_min_le_r_step(le, a, b, hle):
  match le hle:
    case True{} ht:
      ht
    case False{} _:
      Arith.nat_le_refl(b)

law nat_min_le_r:
  for +a: Nat
  for +b: Nat
  {Nat.is_le(M.nat_min(a, b), b) == True{} : Bool}

def nat_min_le_r(a, b):
  nat_min_le_r_step(Nat.is_le(a, b), a, b, {==})

law nat_max_ge_l_step:
  for le: Bool
  for +a: Nat
  for +b: Nat
  for hle: {Nat.is_le(a, b) == le : Bool}
  {Nat.is_le(a, M.nat_max_step(le, a, b)) == True{} : Bool}

def nat_max_ge_l_step(le, a, b, hle):
  match le hle:
    case True{} ht:
      ht
    case False{} _:
      Arith.nat_le_refl(a)

law nat_max_ge_l:
  for +a: Nat
  for +b: Nat
  {Nat.is_le(a, M.nat_max(a, b)) == True{} : Bool}

def nat_max_ge_l(a, b):
  nat_max_ge_l_step(Nat.is_le(a, b), a, b, {==})

law nat_min_eq_r_of_ge:
  for +a: Nat
  for +b: Nat
  for h: {Nat.is_le(b, a) == True{} : Bool}
  {M.nat_min(a, b) == b : Nat}

def nat_min_eq_r_of_ge_step(le: Bool, +a: Nat, +b: Nat, hle: {Nat.is_le(a, b) == le : Bool}, hge: {Nat.is_le(b, a) == True{} : Bool}) -> {M.nat_min_step(le, a, b) == b : Nat}:
  match le hle:
    case False{} _:
      {==}
    case True{} ht:
      nat_le_antisym(a, b, ht, hge)

def nat_min_eq_r_of_ge(a, b, h):
  nat_min_eq_r_of_ge_step(Nat.is_le(a, b), a, b, {==}, h)

# Core Peano Division Powerhouse Lemmas

law nat_div_mul_le:
  for +a: Nat
  for +dp: Nat
  {Nat.is_le(Nat.mul(Nat.div(a, 1n+dp), 1n+dp), a) == True{} : Bool}

def nat_div_mul_le(a, dp):
  e_eucl = Arith.divmod_euclid(a, dp)
  %e_eucl : {Nat.is_le(Nat.mul(Nat.div(a, 1n+dp), 1n+dp), _) == True{} : Bool}
  Arith.nat_le_add_r(Nat.mul(Nat.div(a, 1n+dp), 1n+dp), Nat.mod(a, 1n+dp))

law nat_lt_add_compat_l:
  for k: Nat
  for +a: Nat
  for +b: Nat
  for h: {Nat.is_lt(a, b) == True{} : Bool}
  {Nat.is_lt(Nat.add(k, a), Nat.add(k, b)) == True{} : Bool}

def nat_lt_add_compat_l(k, a, b, h):
  match k:
    case 0n:
      h
    case 1n+kp:
      nat_lt_add_compat_l(kp, a, b, h)

law nat_lt_succ_div_mul:
  for +a: Nat
  for +dp: Nat
  {Nat.is_lt(a, Nat.mul(1n+Nat.div(a, 1n+dp), 1n+dp)) == True{} : Bool}

def nat_lt_succ_div_mul(a, dp):
  +d = {1n+dp : Nat}
  +q = Nat.div(a, d)
  +r = Nat.mod(a, d)
  h_r_lt = Arith.divmod_rem_lt(a, dp)
  # Prove q*d + r < q*d + d == (1+q)*d
  e_rhs = Equal.trans(Nat,
    Nat.add(Nat.mul(q, d), d),
    Nat.add(d, Nat.mul(q, d)),
    Nat.mul(1n+q, d),
    Arith.add_comm(Nat.mul(q, d), d),
    {==})
  h_step = nat_lt_add_compat_l(Nat.mul(q, d), r, d, h_r_lt)
  e_eucl = Arith.divmod_euclid(a, dp)
  %e_eucl : {Nat.is_lt(_, Nat.mul(1n+q, d)) == True{} : Bool}
  %e_rhs : {Nat.is_lt(Nat.add(Nat.mul(q, d), r), _) == True{} : Bool}
  h_step

law nat_mul_lt_cancel_r_step:
  for lt: Bool
  for +a: Nat
  for +b: Nat
  for +dp: Nat
  for hlt: {Nat.is_lt(a, b) == lt : Bool}
  for hmul: {Nat.is_lt(Nat.mul(a, 1n+dp), Nat.mul(b, 1n+dp)) == True{} : Bool}
  {Nat.is_lt(a, b) == True{} : Bool}

def nat_mul_lt_cancel_r_step(lt, a, b, dp, hlt, hmul):
  match lt hlt:
    case True{} ht:
      ht
    case False{} hf:
      hba = Arith.nat_lt_false_implies_le(a, b, hf)
      hm_ge = Arith.nat_mul_le_compat_r(b, a, 1n+dp, hba)
      Arith.absurd({Nat.is_lt(a, b) == True{} : Bool},
        Arith.nat_lt_not_le(Nat.mul(a, 1n+dp), Nat.mul(b, 1n+dp), hmul, hm_ge))

law nat_mul_lt_cancel_r:
  for +a: Nat
  for +b: Nat
  for +dp: Nat
  for hmul: {Nat.is_lt(Nat.mul(a, 1n+dp), Nat.mul(b, 1n+dp)) == True{} : Bool}
  {Nat.is_lt(a, b) == True{} : Bool}

def nat_mul_lt_cancel_r(a, b, dp, hmul):
  nat_mul_lt_cancel_r_step(Nat.is_lt(a, b), a, b, dp, {==}, hmul)

law nat_le_div_of_mul_le:
  for +m: Nat
  for +x: Nat
  for +dp: Nat
  for h: {Nat.is_le(Nat.mul(m, 1n+dp), x) == True{} : Bool}
  {Nat.is_le(m, Nat.div(x, 1n+dp)) == True{} : Bool}

def nat_le_div_of_mul_le(m, x, dp, h):
  h_lt_mul = Arith.nat_le_trans_lt(Nat.mul(m, 1n+dp), x, Nat.mul(1n+Nat.div(x, 1n+dp), 1n+dp), h, nat_lt_succ_div_mul(x, dp))
  Equal.trans(Bool,
    Nat.is_le(m, Nat.div(x, 1n+dp)),
    Nat.is_lt(m, 1n+Nat.div(x, 1n+dp)),
    True{},
    Equal.sym(Bool, Nat.is_lt(m, 1n+Nat.div(x, 1n+dp)), Nat.is_le(m, Nat.div(x, 1n+dp)), Arith.nat_lt_succ_le(m, Nat.div(x, 1n+dp))),
    nat_mul_lt_cancel_r(m, 1n+Nat.div(x, 1n+dp), dp, h_lt_mul))

law nat_div_le_of_le_mul_step:
  for le: Bool
  for +a: Nat
  for +b: Nat
  for +dp: Nat
  for hle: {Nat.is_le(Nat.div(a, 1n+dp), b) == le : Bool}
  for hmul: {Nat.is_le(a, Nat.mul(b, 1n+dp)) == True{} : Bool}
  {Nat.is_le(Nat.div(a, 1n+dp), b) == True{} : Bool}

def nat_div_le_of_le_mul_step(le, a, b, dp, hle, hmul):
  match le hle:
    case True{} ht:
      ht
    case False{} hf:
      +d = {1n+dp : Nat}
      +q = Nat.div(a, d)
      h_b_lt_q = Arith.nat_le_false_implies_lt(q, b, hf)
      h_sb_le_q = Equal.trans(Bool, Nat.is_le(1n+b, q), Nat.is_lt(b, q), True{},
        Equal.sym(Bool, Nat.is_lt(b, q), Nat.is_le(1n+b, q), Arith.nat_lt_to_succ_le(b, q)), h_b_lt_q)
      h_sb_d_le_qd = Arith.nat_mul_le_compat_r(1n+b, q, d, h_sb_le_q)
      h_sb_d_le_a = Arith.nat_le_trans(Nat.mul(1n+b, d), Nat.mul(q, d), a, h_sb_d_le_qd, nat_div_mul_le(a, dp))
      h_sb_d_le_bd = Arith.nat_le_trans(Nat.mul(1n+b, d), a, Nat.mul(b, d), h_sb_d_le_a, hmul)
      h_bd_lt_sbd = Arith.nat_lt_add_r(Nat.mul(b, d), dp)
      Arith.absurd({Nat.is_le(q, b) == True{} : Bool},
        Arith.nat_lt_not_le(Nat.mul(b, d), Nat.mul(1n+b, d), h_bd_lt_sbd, h_sb_d_le_bd))

law nat_div_le_of_le_mul:
  for +a: Nat
  for +b: Nat
  for +dp: Nat
  for h: {Nat.is_le(a, Nat.mul(b, 1n+dp)) == True{} : Bool}
  {Nat.is_le(Nat.div(a, 1n+dp), b) == True{} : Bool}

def nat_div_le_of_le_mul(a, b, dp, h):
  nat_div_le_of_le_mul_step(Nat.is_le(Nat.div(a, 1n+dp), b), a, b, dp, {==}, h)

law nat_div_monotone:
  for +a: Nat
  for +b: Nat
  for +dp: Nat
  for h: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(Nat.div(a, 1n+dp), Nat.div(b, 1n+dp)) == True{} : Bool}

def nat_div_monotone(a, b, dp, h):
  nat_le_div_of_mul_le(Nat.div(a, 1n+dp), b, dp,
    Arith.nat_le_trans(Nat.mul(Nat.div(a, 1n+dp), 1n+dp), a, b, nat_div_mul_le(a, dp), h))

law nat_div_add_le:
  for +a: Nat
  for +b: Nat
  for +dp: Nat
  {Nat.is_le(Nat.add(Nat.div(a, 1n+dp), Nat.div(b, 1n+dp)), Nat.div(Nat.add(a, b), 1n+dp)) == True{} : Bool}

def nat_div_add_le(a, b, dp):
  +d = {1n+dp : Nat}
  e_dist = Arith.mul_add_distr_r(Nat.div(a, d), Nat.div(b, d), d)
  h_sum = Arith.nat_add_le_compat(
    Nat.mul(Nat.div(a, d), d), a,
    Nat.mul(Nat.div(b, d), d), b,
    nat_div_mul_le(a, dp), nat_div_mul_le(b, dp))
  h_mul = Equal.trans(Bool,
    Nat.is_le(Nat.mul(Nat.add(Nat.div(a, d), Nat.div(b, d)), d), Nat.add(a, b)),
    Nat.is_le(Nat.add(Nat.mul(Nat.div(a, d), d), Nat.mul(Nat.div(b, d), d)), Nat.add(a, b)),
    True{},
    cong(Nat, Bool, Nat.mul(Nat.add(Nat.div(a, d), Nat.div(b, d)), d),
      Nat.add(Nat.mul(Nat.div(a, d), d), Nat.mul(Nat.div(b, d), d)),
      x => Nat.is_le(x, Nat.add(a, b)), e_dist),
    h_sum)
  nat_le_div_of_mul_le(Nat.add(Nat.div(a, d), Nat.div(b, d)), Nat.add(a, b), dp, h_mul)

law nat_div_mul_cancel_r:
  for +k: Nat
  for +dp: Nat
  {Nat.div(Nat.mul(k, 1n+dp), 1n+dp) == k : Nat}

def nat_div_mul_cancel_r(k, dp):
  Equal.trans(Nat,
    Nat.div(Nat.mul(k, 1n+dp), 1n+dp),
    Nat.div(Nat.add(Nat.mul(k, 1n+dp), 0n), 1n+dp),
    k,
    cong(Nat, Nat, Nat.mul(k, 1n+dp), Nat.add(Nat.mul(k, 1n+dp), 0n), x => Nat.div(x, 1n+dp),
      Equal.sym(Nat, Nat.add(Nat.mul(k, 1n+dp), 0n), Nat.mul(k, 1n+dp), Arith.add_zero_r(Nat.mul(k, 1n+dp)))),
    Arith.div_add_mul(k, 0n, dp, {==}))

law nat_div_add_mul_gen:
  for +a: Nat
  for +k: Nat
  for +dp: Nat
  {Nat.div(Nat.add(Nat.mul(k, 1n+dp), a), 1n+dp) == Nat.add(k, Nat.div(a, 1n+dp)) : Nat}

def nat_div_add_mul_gen(a, k, dp):
  +d = {1n+dp : Nat}
  +qa = Nat.div(a, d)
  +ra = Nat.mod(a, d)
  e_eucl = Arith.divmod_euclid(a, dp)
  e_eq = Equal.trans(Nat,
    Nat.add(Nat.mul(k, d), a),
    Nat.add(Nat.mul(k, d), Nat.add(Nat.mul(qa, d), ra)),
    Nat.add(Nat.mul(Nat.add(k, qa), d), ra),
    cong(Nat, Nat, a, Nat.add(Nat.mul(qa, d), ra), x => Nat.add(Nat.mul(k, d), x),
      Equal.sym(Nat, Nat.add(Nat.mul(qa, d), ra), a, e_eucl)),
    Equal.trans(Nat,
      Nat.add(Nat.mul(k, d), Nat.add(Nat.mul(qa, d), ra)),
      Nat.add(Nat.add(Nat.mul(k, d), Nat.mul(qa, d)), ra),
      Nat.add(Nat.mul(Nat.add(k, qa), d), ra),
      Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(k, d), Nat.mul(qa, d)), ra),
        Nat.add(Nat.mul(k, d), Nat.add(Nat.mul(qa, d), ra)),
        Arith.add_assoc(Nat.mul(k, d), Nat.mul(qa, d), ra)),
      cong(Nat, Nat, Nat.add(Nat.mul(k, d), Nat.mul(qa, d)), Nat.mul(Nat.add(k, qa), d),
        x => Nat.add(x, ra),
        Equal.sym(Nat, Nat.mul(Nat.add(k, qa), d), Nat.add(Nat.mul(k, d), Nat.mul(qa, d)), Arith.mul_add_distr_r(k, qa, d)))))
  Equal.trans(Nat,
    Nat.div(Nat.add(Nat.mul(k, d), a), d),
    Nat.div(Nat.add(Nat.mul(Nat.add(k, qa), d), ra), d),
    Nat.add(k, qa),
    cong(Nat, Nat, Nat.add(Nat.mul(k, d), a), Nat.add(Nat.mul(Nat.add(k, qa), d), ra), x => Nat.div(x, d), e_eq),
    Arith.div_add_mul(Nat.add(k, qa), ra, dp, Arith.divmod_rem_lt(a, dp)))

law nat_div_mul_cancel_l:
  for +dp: Nat
  for +k: Nat
  {Nat.div(Nat.mul(1n+dp, k), 1n+dp) == k : Nat}

def nat_div_mul_cancel_l(dp, k):
  Equal.trans(Nat,
    Nat.div(Nat.mul(1n+dp, k), 1n+dp),
    Nat.div(Nat.mul(k, 1n+dp), 1n+dp),
    k,
    cong(Nat, Nat, Nat.mul(1n+dp, k), Nat.mul(k, 1n+dp), x => Nat.div(x, 1n+dp), Arith.mul_comm(1n+dp, k)),
    nat_div_mul_cancel_r(k, dp))

law nat_div_zero_l:
  for +dp: Nat
  {Nat.div(0n, 1n+dp) == 0n : Nat}

def nat_div_zero_l(dp):
  Arith.div_small(0n, dp, {==})

# Reusable proportional distribution conservation:
# sum_i floor(factor * w_i / (1+dp)) <= floor(factor * sum_nats(ws) / (1+dp))
law sum_prop_div_le:
  for ws: List<&2, Nat>
  for +factor: Nat
  for +dp: Nat
  {Nat.is_le(M.sum_nats(M.backer_payouts_go(ws, factor, 1n+dp)),
     Nat.div(Nat.mul(factor, M.sum_nats(ws)), 1n+dp)) == True{} : Bool}

def sum_prop_div_le(ws, factor, dp):
  match ws:
    case Nil{}:
      Arith.nat_le_zero(Nat.div(Nat.mul(factor, 0n), 1n+dp))
    case +w <> +rest:
      +d = {1n+dp : Nat}
      ih = sum_prop_div_le(rest, factor, dp)
      h_step = Arith.nat_add_le_compat_l(Nat.div(Nat.mul(factor, w), d),
        M.sum_nats(M.backer_payouts_go(rest, factor, d)),
        Nat.div(Nat.mul(factor, M.sum_nats(rest)), d), ih)
      h_comb = Arith.nat_le_trans(
        Nat.add(Nat.div(Nat.mul(factor, w), d), M.sum_nats(M.backer_payouts_go(rest, factor, d))),
        Nat.add(Nat.div(Nat.mul(factor, w), d), Nat.div(Nat.mul(factor, M.sum_nats(rest)), d)),
        Nat.div(Nat.add(Nat.mul(factor, w), Nat.mul(factor, M.sum_nats(rest))), d),
        h_step,
        nat_div_add_le(Nat.mul(factor, w), Nat.mul(factor, M.sum_nats(rest)), dp))
      e_dist = Arith.mul_add_distr_l(factor, w, M.sum_nats(rest))
      Equal.trans(Bool,
        Nat.is_le(Nat.add(Nat.div(Nat.mul(factor, w), d), M.sum_nats(M.backer_payouts_go(rest, factor, d))),
          Nat.div(Nat.mul(factor, Nat.add(w, M.sum_nats(rest))), d)),
        Nat.is_le(Nat.add(Nat.div(Nat.mul(factor, w), d), M.sum_nats(M.backer_payouts_go(rest, factor, d))),
          Nat.div(Nat.add(Nat.mul(factor, w), Nat.mul(factor, M.sum_nats(rest))), d)),
        True{},
        cong(Nat, Bool, Nat.mul(factor, Nat.add(w, M.sum_nats(rest))),
          Nat.add(Nat.mul(factor, w), Nat.mul(factor, M.sum_nats(rest))),
          x => Nat.is_le(Nat.add(Nat.div(Nat.mul(factor, w), d), M.sum_nats(M.backer_payouts_go(rest, factor, d))), Nat.div(x, d)),
          e_dist),
        h_comb)

law sum_stake_div_le:
  for ws: List<&2, Nat>
  for +q_tot: Nat
  for +dp: Nat
  {Nat.is_le(M.sum_nats(M.stake_payouts_go(ws, q_tot, 1n+dp)),
     Nat.div(Nat.mul(q_tot, M.sum_nats(ws)), 1n+dp)) == True{} : Bool}

def sum_stake_div_le(ws, q_tot, dp):
  match ws:
    case Nil{}:
      Arith.nat_le_zero(Nat.div(Nat.mul(q_tot, 0n), 1n+dp))
    case +w <> +rest:
      +d = {1n+dp : Nat}
      ih = sum_stake_div_le(rest, q_tot, dp)
      h_step = Arith.nat_add_le_compat_l(Nat.div(Nat.mul(q_tot, w), d),
        M.sum_nats(M.stake_payouts_go(rest, q_tot, d)),
        Nat.div(Nat.mul(q_tot, M.sum_nats(rest)), d), ih)
      h_comb = Arith.nat_le_trans(
        Nat.add(Nat.div(Nat.mul(q_tot, w), d), M.sum_nats(M.stake_payouts_go(rest, q_tot, d))),
        Nat.add(Nat.div(Nat.mul(q_tot, w), d), Nat.div(Nat.mul(q_tot, M.sum_nats(rest)), d)),
        Nat.div(Nat.add(Nat.mul(q_tot, w), Nat.mul(q_tot, M.sum_nats(rest))), d),
        h_step,
        nat_div_add_le(Nat.mul(q_tot, w), Nat.mul(q_tot, M.sum_nats(rest)), dp))
      e_dist = Arith.mul_add_distr_l(q_tot, w, M.sum_nats(rest))
      Equal.trans(Bool,
        Nat.is_le(Nat.add(Nat.div(Nat.mul(q_tot, w), d), M.sum_nats(M.stake_payouts_go(rest, q_tot, d))),
          Nat.div(Nat.mul(q_tot, Nat.add(w, M.sum_nats(rest))), d)),
        Nat.is_le(Nat.add(Nat.div(Nat.mul(q_tot, w), d), M.sum_nats(M.stake_payouts_go(rest, q_tot, d))),
          Nat.div(Nat.add(Nat.mul(q_tot, w), Nat.mul(q_tot, M.sum_nats(rest))), d)),
        True{},
        cong(Nat, Bool, Nat.mul(q_tot, Nat.add(w, M.sum_nats(rest))),
          Nat.add(Nat.mul(q_tot, w), Nat.mul(q_tot, M.sum_nats(rest))),
          x => Nat.is_le(Nat.add(Nat.div(Nat.mul(q_tot, w), d), M.sum_nats(M.stake_payouts_go(rest, q_tot, d))), Nat.div(x, d)),
          e_dist),
        h_comb)

# =============================================================================
# Section 1 Proofs: Emission Schedules & Pool Conservation (Laws 1-7)
# =============================================================================

# Law 1: znn_emission_schedule_bounds
law znn_units_at_tick_bounds:
  for t: Nat
  {Nat.is_le(3n, M.znn_units_at_tick(t)) == True{} : Bool}
  & {Nat.is_le(M.znn_units_at_tick(t), 10n) == True{} : Bool}

def znn_units_at_tick_bounds(t):
  match t:
    case 0n:
      ({==}, {==})
    case 1n:
      ({==}, {==})
    case 2n:
      ({==}, {==})
    case 3n:
      ({==}, {==})
    case 4n:
      ({==}, {==})
    case 5n:
      ({==}, {==})
    case 6n:
      ({==}, {==})
    case 7n:
      ({==}, {==})
    case 8n:
      ({==}, {==})
    case 9n:
      ({==}, {==})
    case 10n+_:
      ({==}, {==})

def Laws.znn_emission_schedule_bounds(e, k):
  e_tick10 = nat_div_add_mul_gen(k, 10n, 29n)
  p3 = cong(Nat, Nat, Nat.div(Nat.add(300n, k), 30n), Nat.add(10n, Nat.div(k, 30n)), x => M.znn_units_at_tick(x), e_tick10)
  pair_k(
    {Nat.is_le(3n, M.znn_epoch_units(e)) == True{} : Bool},
    {Nat.is_le(M.znn_epoch_units(e), 10n) == True{} : Bool},
    {Nat.is_le(3n, M.znn_epoch_units(e)) == True{} : Bool}
    & {Nat.is_le(M.znn_epoch_units(e), 10n) == True{} : Bool}
    & {M.znn_epoch_units(300n+k) == 3n : Nat}
    & ({Nat.is_lt(e, 30n) == True{} : Bool} -> {M.znn_epoch_units(e) == 10n : Nat}),
    znn_units_at_tick_bounds(M.epoch_to_reward_tick(e)),
    b1 => b2 => (b1, (b2, (p3, hlt => cong(Nat, Nat, Nat.div(e, 30n), 0n, x => M.znn_units_at_tick(x), Arith.div_small(e, 29n, hlt))))))

# Law 2: qsr_emission_schedule_bounds
law qsr_units_at_tick_bounds:
  for t: Nat
  {Nat.is_le(1n, M.qsr_units_at_tick(t)) == True{} : Bool}
  & {Nat.is_le(M.qsr_units_at_tick(t), 4n) == True{} : Bool}

def qsr_units_at_tick_bounds(t):
  match t:
    case 0n:
      ({==}, {==})
    case 1n:
      ({==}, {==})
    case 2n:
      ({==}, {==})
    case 3n:
      ({==}, {==})
    case 4n:
      ({==}, {==})
    case 5n:
      ({==}, {==})
    case 6n:
      ({==}, {==})
    case 7n+_:
      ({==}, {==})

law qsr_units_lt4_is_4:
  for +t: Nat
  for h: {Nat.is_lt(t, 4n) == True{} : Bool}
  {M.qsr_units_at_tick(t) == 4n : Nat}

def qsr_units_lt4_is_4(t, h):
  match t h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n+tp e:
      Arith.absurd({M.qsr_units_at_tick(4n+tp) == 4n : Nat},
        Arith.nat_lt_not_le(tp, 0n, e, Arith.nat_le_zero(tp)))

def Laws.qsr_emission_schedule_bounds(e, k):
  e_tick7 = nat_div_add_mul_gen(k, 7n, 29n)
  p3 = cong(Nat, Nat, Nat.div(Nat.add(210n, k), 30n), Nat.add(7n, Nat.div(k, 30n)), x => M.qsr_units_at_tick(x), e_tick7)
  pair_k(
    {Nat.is_le(1n, M.qsr_epoch_units(e)) == True{} : Bool},
    {Nat.is_le(M.qsr_epoch_units(e), 4n) == True{} : Bool},
    {Nat.is_le(1n, M.qsr_epoch_units(e)) == True{} : Bool}
    & {Nat.is_le(M.qsr_epoch_units(e), 4n) == True{} : Bool}
    & {M.qsr_epoch_units(210n+k) == 1n : Nat}
    & ({Nat.is_lt(e, 120n) == True{} : Bool} -> {M.qsr_epoch_units(e) == 4n : Nat}),
    qsr_units_at_tick_bounds(M.epoch_to_reward_tick(e)),
    b1 => b2 => (b1, (b2, (p3, hlt => qsr_units_lt4_is_4(Nat.div(e, 30n), Arith.div_lt_of_lt_mul(e, 29n, 4n, hlt))))))

# Law 3: znn_pool_shares_conserve_budget
def Laws.znn_pool_shares_conserve_budget(z):
  +a = Nat.mul(z, 50n)
  +b = Nat.mul(z, 24n)
  +c = Nat.mul(z, 13n)
  +d = Nat.mul(z, 13n)
  h1 = nat_div_add_le(c, d, 99n)
  h2 = Arith.nat_le_trans(
    Nat.add(Nat.div(b, 100n), Nat.add(Nat.div(c, 100n), Nat.div(d, 100n))),
    Nat.add(Nat.div(b, 100n), Nat.div(Nat.add(c, d), 100n)),
    Nat.div(Nat.add(b, Nat.add(c, d)), 100n),
    Arith.nat_add_le_compat_l(Nat.div(b, 100n), Nat.add(Nat.div(c, 100n), Nat.div(d, 100n)), Nat.div(Nat.add(c, d), 100n), h1),
    nat_div_add_le(b, Nat.add(c, d), 99n))
  h3 = Arith.nat_le_trans(
    Nat.add(Nat.div(a, 100n), Nat.add(Nat.div(b, 100n), Nat.add(Nat.div(c, 100n), Nat.div(d, 100n)))),
    Nat.add(Nat.div(a, 100n), Nat.div(Nat.add(b, Nat.add(c, d)), 100n)),
    Nat.div(Nat.add(a, Nat.add(b, Nat.add(c, d))), 100n),
    Arith.nat_add_le_compat_l(Nat.div(a, 100n),
      Nat.add(Nat.div(b, 100n), Nat.add(Nat.div(c, 100n), Nat.div(d, 100n))),
      Nat.div(Nat.add(b, Nat.add(c, d)), 100n), h2),
    nat_div_add_le(a, Nat.add(b, Nat.add(c, d)), 99n))
  # Show a + (b + (c + d)) == z * 100
  e_cd = Equal.sym(Nat, Nat.mul(z, 26n), Nat.add(c, d), Arith.mul_add_distr_l(z, 13n, 13n))
  e_bcd = Equal.trans(Nat,
    Nat.add(b, Nat.add(c, d)),
    Nat.add(b, Nat.mul(z, 26n)),
    Nat.mul(z, 50n),
    cong(Nat, Nat, Nat.add(c, d), Nat.mul(z, 26n), x => Nat.add(b, x), e_cd),
    Equal.sym(Nat, Nat.mul(z, 50n), Nat.add(b, Nat.mul(z, 26n)), Arith.mul_add_distr_l(z, 24n, 26n)))
  e_all = Equal.trans(Nat,
    Nat.add(a, Nat.add(b, Nat.add(c, d))),
    Nat.add(a, Nat.mul(z, 50n)),
    Nat.mul(z, 100n),
    cong(Nat, Nat, Nat.add(b, Nat.add(c, d)), Nat.mul(z, 50n), x => Nat.add(a, x), e_bcd),
    Equal.sym(Nat, Nat.mul(z, 100n), Nat.add(a, Nat.mul(z, 50n)), Arith.mul_add_distr_l(z, 50n, 50n)))
  e_div = Equal.trans(Nat,
    Nat.div(Nat.add(a, Nat.add(b, Nat.add(c, d))), 100n),
    Nat.div(Nat.mul(z, 100n), 100n),
    z,
    cong(Nat, Nat, Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.mul(z, 100n), x => Nat.div(x, 100n), e_all),
    nat_div_mul_cancel_r(z, 99n))
  %e_div : {Nat.is_le(Nat.add(Nat.div(a, 100n), Nat.add(Nat.div(b, 100n), Nat.add(Nat.div(c, 100n), Nat.div(d, 100n)))), _) == True{} : Bool}
  h3

# Law 4: znn_pool_shares_exact_on_hundreds
law pct_on_hundred_mul:
  for +p: Nat
  for +k: Nat
  {Nat.div(Nat.mul(Nat.mul(100n, k), p), 100n) == Nat.mul(p, k) : Nat}

def pct_on_hundred_mul(p, k):
  e_rearr = Equal.trans(Nat,
    Nat.mul(Nat.mul(100n, k), p),
    Nat.mul(100n, Nat.mul(k, p)),
    Nat.mul(100n, Nat.mul(p, k)),
    Arith.mul_assoc(100n, k, p),
    cong(Nat, Nat, Nat.mul(k, p), Nat.mul(p, k), x => Nat.mul(100n, x), Arith.mul_comm(k, p)))
  Equal.trans(Nat,
    Nat.div(Nat.mul(Nat.mul(100n, k), p), 100n),
    Nat.div(Nat.mul(100n, Nat.mul(p, k)), 100n),
    Nat.mul(p, k),
    cong(Nat, Nat, Nat.mul(Nat.mul(100n, k), p), Nat.mul(100n, Nat.mul(p, k)), x => Nat.div(x, 100n), e_rearr),
    nat_div_mul_cancel_l(99n, Nat.mul(p, k)))

def Laws.znn_pool_shares_exact_on_hundreds(k):
  (pct_on_hundred_mul(50n, k),
   (pct_on_hundred_mul(24n, k),
    (pct_on_hundred_mul(13n, k),
     pct_on_hundred_mul(13n, k))))

# Law 5: qsr_pool_shares_conserve_budget
def Laws.qsr_pool_shares_conserve_budget(q):
  +a = Nat.mul(q, 25n)
  +b = Nat.mul(q, 25n)
  +c = Nat.mul(q, 50n)
  h1 = nat_div_add_le(b, c, 99n)
  h2 = Arith.nat_le_trans(
    Nat.add(Nat.div(a, 100n), Nat.add(Nat.div(b, 100n), Nat.div(c, 100n))),
    Nat.add(Nat.div(a, 100n), Nat.div(Nat.add(b, c), 100n)),
    Nat.div(Nat.add(a, Nat.add(b, c)), 100n),
    Arith.nat_add_le_compat_l(Nat.div(a, 100n), Nat.add(Nat.div(b, 100n), Nat.div(c, 100n)), Nat.div(Nat.add(b, c), 100n), h1),
    nat_div_add_le(a, Nat.add(b, c), 99n))
  e_bc = Equal.sym(Nat, Nat.mul(q, 75n), Nat.add(b, c), Arith.mul_add_distr_l(q, 25n, 50n))
  e_all = Equal.trans(Nat,
    Nat.add(a, Nat.add(b, c)),
    Nat.add(a, Nat.mul(q, 75n)),
    Nat.mul(q, 100n),
    cong(Nat, Nat, Nat.add(b, c), Nat.mul(q, 75n), x => Nat.add(a, x), e_bc),
    Equal.sym(Nat, Nat.mul(q, 100n), Nat.add(a, Nat.mul(q, 75n)), Arith.mul_add_distr_l(q, 25n, 75n)))
  e_div = Equal.trans(Nat,
    Nat.div(Nat.add(a, Nat.add(b, c)), 100n),
    Nat.div(Nat.mul(q, 100n), 100n),
    q,
    cong(Nat, Nat, Nat.add(a, Nat.add(b, c)), Nat.mul(q, 100n), x => Nat.div(x, 100n), e_all),
    nat_div_mul_cancel_r(q, 99n))
  %e_div : {Nat.is_le(Nat.add(Nat.div(a, 100n), Nat.add(Nat.div(b, 100n), Nat.div(c, 100n))), _) == True{} : Bool}
  h2

# Law 6: qsr_pool_shares_exact_on_hundreds
def Laws.qsr_pool_shares_exact_on_hundreds(k):
  (pct_on_hundred_mul(25n, k),
   (pct_on_hundred_mul(25n, k),
    pct_on_hundred_mul(50n, k)))

# Law 7: pillar_per_momentum_pool_bounded
def Laws.pillar_per_momentum_pool_bounded(z, mp):
  (nat_div_mul_le(M.znn_pillar_prod_pool(z), mp),
   nat_div_mul_le(M.znn_pillar_deleg_pool(z), mp))

# =============================================================================
# Section 2 Proofs: Zero-Lock Delegation & 288-Tick Snapshot Isolation (Laws 8-14)
# =============================================================================

# Law 8: delegation_zero_lock_preserves_balance
law delegate_acct_bal_eq:
  for accts: List<&2, M.DelegAcct>
  for +a: Nat
  for +p: Nat
  for +q: Nat
  {M.acct_bal(M.delegate_acct(accts, a, p), q) == M.acct_bal(accts, q) : Nat}

law delegate_step_bal:
  for hit: Bool
  for +k: Nat
  for +z: Nat
  for old_d: Maybe<&2, Nat>
  for p: Nat
  for +q: Nat
  for +rest1: List<&2, M.DelegAcct>
  for +rest2: List<&2, M.DelegAcct>
  for ih: {M.acct_bal(rest1, q) == M.acct_bal(rest2, q) : Nat}
  {M.acct_bal(M.delegate_acct_step(hit, k, z, old_d, p) <> rest1, q) ==
   M.acct_bal(M.DAcct{k, z, old_d} <> rest2, q) : Nat}

def delegate_step_bal(hit, k, z, old_d, p, q, rest1, rest2, ih):
  match hit:
    case True{}:
      cong(Nat, Nat, M.acct_bal(rest1, q), M.acct_bal(rest2, q), x => M.pick_nat(Nat.is_eq(k, q), z, x), ih)
    case False{}:
      cong(Nat, Nat, M.acct_bal(rest1, q), M.acct_bal(rest2, q), x => M.pick_nat(Nat.is_eq(k, q), z, x), ih)

def delegate_acct_bal_eq(accts, a, p, q):
  match accts:
    case Nil{}:
      {==}
    case M.DAcct{+k, +z, +d} <> +rest:
      delegate_step_bal(Nat.is_eq(k, a), k, z, d, p, q, M.delegate_acct(rest, a, p), rest, delegate_acct_bal_eq(rest, a, p, q))

law undelegate_step_bal:
  for hit: Bool
  for +k: Nat
  for +z: Nat
  for old_d: Maybe<&2, Nat>
  for +q: Nat
  for +rest1: List<&2, M.DelegAcct>
  for +rest2: List<&2, M.DelegAcct>
  for ih: {M.acct_bal(rest1, q) == M.acct_bal(rest2, q) : Nat}
  {M.acct_bal(M.undelegate_acct_step(hit, k, z, old_d) <> rest1, q) ==
   M.acct_bal(M.DAcct{k, z, old_d} <> rest2, q) : Nat}

def undelegate_step_bal(hit, k, z, old_d, q, rest1, rest2, ih):
  match hit:
    case True{}:
      cong(Nat, Nat, M.acct_bal(rest1, q), M.acct_bal(rest2, q), x => M.pick_nat(Nat.is_eq(k, q), z, x), ih)
    case False{}:
      cong(Nat, Nat, M.acct_bal(rest1, q), M.acct_bal(rest2, q), x => M.pick_nat(Nat.is_eq(k, q), z, x), ih)

law undelegate_acct_bal_eq:
  for accts: List<&2, M.DelegAcct>
  for +a: Nat
  for +q: Nat
  {M.acct_bal(M.undelegate_acct(accts, a), q) == M.acct_bal(accts, q) : Nat}

def undelegate_acct_bal_eq(accts, a, q):
  match accts:
    case Nil{}:
      {==}
    case M.DAcct{+k, +z, +d} <> +rest:
      undelegate_step_bal(Nat.is_eq(k, a), k, z, d, q, M.undelegate_acct(rest, a), rest, undelegate_acct_bal_eq(rest, a, q))

law delegate_step_supply:
  for hit: Bool
  for k: Nat
  for +z: Nat
  for old_d: Maybe<&2, Nat>
  for p: Nat
  for +rest1: List<&2, M.DelegAcct>
  for +rest2: List<&2, M.DelegAcct>
  for ih: {M.total_znn_supply(rest1) == M.total_znn_supply(rest2) : Nat}
  {M.total_znn_supply(M.delegate_acct_step(hit, k, z, old_d, p) <> rest1) ==
   M.total_znn_supply(M.DAcct{k, z, old_d} <> rest2) : Nat}

def delegate_step_supply(hit, k, z, old_d, p, rest1, rest2, ih):
  match hit:
    case True{}:
      cong(Nat, Nat, M.total_znn_supply(rest1), M.total_znn_supply(rest2), x => Nat.add(z, x), ih)
    case False{}:
      cong(Nat, Nat, M.total_znn_supply(rest1), M.total_znn_supply(rest2), x => Nat.add(z, x), ih)

law delegate_acct_supply_eq:
  for accts: List<&2, M.DelegAcct>
  for +a: Nat
  for +p: Nat
  {M.total_znn_supply(M.delegate_acct(accts, a, p)) == M.total_znn_supply(accts) : Nat}

def delegate_acct_supply_eq(accts, a, p):
  match accts:
    case Nil{}:
      {==}
    case M.DAcct{+k, +z, +d} <> +rest:
      delegate_step_supply(Nat.is_eq(k, a), k, z, d, p, M.delegate_acct(rest, a, p), rest, delegate_acct_supply_eq(rest, a, p))

law undelegate_step_supply:
  for hit: Bool
  for k: Nat
  for +z: Nat
  for old_d: Maybe<&2, Nat>
  for +rest1: List<&2, M.DelegAcct>
  for +rest2: List<&2, M.DelegAcct>
  for ih: {M.total_znn_supply(rest1) == M.total_znn_supply(rest2) : Nat}
  {M.total_znn_supply(M.undelegate_acct_step(hit, k, z, old_d) <> rest1) ==
   M.total_znn_supply(M.DAcct{k, z, old_d} <> rest2) : Nat}

def undelegate_step_supply(hit, k, z, old_d, rest1, rest2, ih):
  match hit:
    case True{}:
      cong(Nat, Nat, M.total_znn_supply(rest1), M.total_znn_supply(rest2), x => Nat.add(z, x), ih)
    case False{}:
      cong(Nat, Nat, M.total_znn_supply(rest1), M.total_znn_supply(rest2), x => Nat.add(z, x), ih)

law undelegate_acct_supply_eq:
  for accts: List<&2, M.DelegAcct>
  for +a: Nat
  {M.total_znn_supply(M.undelegate_acct(accts, a)) == M.total_znn_supply(accts) : Nat}

def undelegate_acct_supply_eq(accts, a):
  match accts:
    case Nil{}:
      {==}
    case M.DAcct{+k, +z, +d} <> +rest:
      undelegate_step_supply(Nat.is_eq(k, a), k, z, d, M.undelegate_acct(rest, a), rest, undelegate_acct_supply_eq(rest, a))

def Laws.delegation_zero_lock_preserves_balance(accts, a, p, q):
  (delegate_acct_bal_eq(accts, a, p, q),
   (undelegate_acct_bal_eq(accts, a, q),
    (delegate_acct_supply_eq(accts, a, p),
     undelegate_acct_supply_eq(accts, a))))

# Law 9: delegation_total_weight_le_total_znn
law deleg_amt_if_some_le:
  for d: Maybe<&2, Nat>
  for +z: Nat
  {Nat.is_le(M.deleg_amt_if_some(d, z), z) == True{} : Bool}

def deleg_amt_if_some_le(d, z):
  match d:
    case None{}:
      Arith.nat_le_zero(z)
    case Some{_}:
      Arith.nat_le_refl(z)

def Laws.delegation_total_weight_le_total_znn(accts):
  match accts:
    case Nil{}:
      {==}
    case M.DAcct{_, +z, +d} <> +rest:
      Arith.nat_add_le_compat(
        M.deleg_amt_if_some(d, z), z,
        M.total_delegated_weight(rest), M.total_znn_supply(rest),
        deleg_amt_if_some_le(d, z),
        Laws.delegation_total_weight_le_total_znn(rest))

# Law 10: delegation_single_pillar_weight_le_total_delegated
law pick_nat_zero_le:
  for b: Bool
  for +z: Nat
  {Nat.is_le(M.pick_nat(b, z, 0n), z) == True{} : Bool}

def pick_nat_zero_le(b, z):
  match b:
    case True{}:
      Arith.nat_le_refl(z)
    case False{}:
      Arith.nat_le_zero(z)

law deleg_amt_for_pillar_le:
  for d: Maybe<&2, Nat>
  for +z: Nat
  for p: Nat
  {Nat.is_le(M.deleg_amt_for_pillar(d, z, p), M.deleg_amt_if_some(d, z)) == True{} : Bool}

def deleg_amt_for_pillar_le(d, z, p):
  match d:
    case None{}:
      {==}
    case Some{dp}:
      pick_nat_zero_le(Nat.is_eq(dp, p), z)

law pillar_weight_le_total_deleg:
  for accts: List<&2, M.DelegAcct>
  for +p: Nat
  {Nat.is_le(M.pillar_deleg_weight(accts, p), M.total_delegated_weight(accts)) == True{} : Bool}

def pillar_weight_le_total_deleg(accts, p):
  match accts:
    case Nil{}:
      {==}
    case M.DAcct{_, +z, +d} <> +rest:
      Arith.nat_add_le_compat(
        M.deleg_amt_for_pillar(d, z, p), M.deleg_amt_if_some(d, z),
        M.pillar_deleg_weight(rest, p), M.total_delegated_weight(rest),
        deleg_amt_for_pillar_le(d, z, p),
        pillar_weight_le_total_deleg(rest, p))

def Laws.delegation_single_pillar_weight_le_total_delegated(accts, p):
  h1 = pillar_weight_le_total_deleg(accts, p)
  (h1,
   Arith.nat_le_trans(M.pillar_deleg_weight(accts, p), M.total_delegated_weight(accts), M.total_znn_supply(accts),
     pillar_weight_le_total_deleg(accts, p),
     Laws.delegation_total_weight_le_total_znn(accts)))

# Law 11: delegation_disjoint_pillars_sum_le_total_znn
law disjoint_pick_sum_step:
  for b1: Bool
  for +dp: Nat
  for +z: Nat
  for +p1: Nat
  for +p2: Nat
  for hb1: {Nat.is_eq(dp, p1) == b1 : Bool}
  for hne: {Nat.is_eq(p1, p2) == False{} : Bool}
  {Nat.is_le(Nat.add(M.pick_nat(b1, z, 0n), M.pick_nat(Nat.is_eq(dp, p2), z, 0n)), z) == True{} : Bool}

def disjoint_pick_sum_step(b1, dp, z, p1, p2, hb1, hne):
  match b1 hb1:
    case False{} _:
      pick_nat_zero_le(Nat.is_eq(dp, p2), z)
    case True{} ht:
      eq_dp_p1 = Arith.nat_eq_to_equal(dp, p1, ht)
      h_ne_dp_p2 = Equal.trans(Bool, Nat.is_eq(dp, p2), Nat.is_eq(p1, p2), False{},
        cong(Nat, Bool, dp, p1, x => Nat.is_eq(x, p2), eq_dp_p1), hne)
      %sym_f(Nat.is_eq(dp, p2), h_ne_dp_p2) : {Nat.is_le(Nat.add(z, M.pick_nat(_, z, 0n)), z) == True{} : Bool}
      %Equal.sym(Nat, Nat.add(z, 0n), z, Arith.add_zero_r(z)) : {Nat.is_le(_, z) == True{} : Bool}
      Arith.nat_le_refl(z)

law disjoint_deleg_amt_le:
  for d: Maybe<&2, Nat>
  for +z: Nat
  for +p1: Nat
  for +p2: Nat
  for hne: {Nat.is_eq(p1, p2) == False{} : Bool}
  {Nat.is_le(Nat.add(M.deleg_amt_for_pillar(d, z, p1), M.deleg_amt_for_pillar(d, z, p2)),
     M.deleg_amt_if_some(d, z)) == True{} : Bool}

def disjoint_deleg_amt_le(d, z, p1, p2, hne):
  match d:
    case None{}:
      {==}
    case Some{+dp}:
      disjoint_pick_sum_step(Nat.is_eq(dp, p1), dp, z, p1, p2, {==}, hne)

law add_four_swap:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for +d: Nat
  {Nat.add(Nat.add(a, b), Nat.add(c, d)) == Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat}

def add_four_swap(a, b, c, d):
  Equal.trans(Nat,
    Nat.add(Nat.add(a, b), Nat.add(c, d)),
    Nat.add(a, Nat.add(b, Nat.add(c, d))),
    Nat.add(Nat.add(a, c), Nat.add(b, d)),
    Arith.add_assoc(a, b, Nat.add(c, d)),
    Equal.trans(Nat,
      Nat.add(a, Nat.add(b, Nat.add(c, d))),
      Nat.add(a, Nat.add(c, Nat.add(b, d))),
      Nat.add(Nat.add(a, c), Nat.add(b, d)),
      cong(Nat, Nat, Nat.add(b, Nat.add(c, d)), Nat.add(c, Nat.add(b, d)), x => Nat.add(a, x),
        Equal.trans(Nat,
          Nat.add(b, Nat.add(c, d)),
          Nat.add(Nat.add(b, c), d),
          Nat.add(c, Nat.add(b, d)),
          Equal.sym(Nat, Nat.add(Nat.add(b, c), d), Nat.add(b, Nat.add(c, d)), Arith.add_assoc(b, c, d)),
          Equal.trans(Nat,
            Nat.add(Nat.add(b, c), d),
            Nat.add(Nat.add(c, b), d),
            Nat.add(c, Nat.add(b, d)),
            cong(Nat, Nat, Nat.add(b, c), Nat.add(c, b), y => Nat.add(y, d), Arith.add_comm(b, c)),
            Arith.add_assoc(c, b, d)))),
      Equal.sym(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)), Nat.add(a, Nat.add(c, Nat.add(b, d))), Arith.add_assoc(a, c, Nat.add(b, d)))))

def Laws.delegation_disjoint_pillars_sum_le_total_znn(accts, p1, p2, hne):
  match accts:
    case Nil{}:
      {==}
    case M.DAcct{_, +z, +d} <> +rest:
      dup_k(Bool, Nat.is_eq(p1, p2), False{},
        {Nat.is_le(Nat.add(Nat.add(M.deleg_amt_for_pillar(d, z, p1), M.pillar_deleg_weight(rest, p1)),
           Nat.add(M.deleg_amt_for_pillar(d, z, p2), M.pillar_deleg_weight(rest, p2))),
           Nat.add(M.deleg_amt_if_some(d, z), M.total_delegated_weight(rest))) == True{} : Bool}, hne)(h1 => h2 =>
          e_sw = add_four_swap(
            M.deleg_amt_for_pillar(d, z, p1), M.pillar_deleg_weight(rest, p1),
            M.deleg_amt_for_pillar(d, z, p2), M.pillar_deleg_weight(rest, p2))
          Equal.trans(Bool,
            Nat.is_le(Nat.add(Nat.add(M.deleg_amt_for_pillar(d, z, p1), M.pillar_deleg_weight(rest, p1)),
              Nat.add(M.deleg_amt_for_pillar(d, z, p2), M.pillar_deleg_weight(rest, p2))),
              Nat.add(M.deleg_amt_if_some(d, z), M.total_delegated_weight(rest))),
            Nat.is_le(Nat.add(Nat.add(M.deleg_amt_for_pillar(d, z, p1), M.deleg_amt_for_pillar(d, z, p2)),
              Nat.add(M.pillar_deleg_weight(rest, p1), M.pillar_deleg_weight(rest, p2))),
              Nat.add(M.deleg_amt_if_some(d, z), M.total_delegated_weight(rest))),
            True{},
            cong(Nat, Bool,
              Nat.add(Nat.add(M.deleg_amt_for_pillar(d, z, p1), M.pillar_deleg_weight(rest, p1)),
                Nat.add(M.deleg_amt_for_pillar(d, z, p2), M.pillar_deleg_weight(rest, p2))),
              Nat.add(Nat.add(M.deleg_amt_for_pillar(d, z, p1), M.deleg_amt_for_pillar(d, z, p2)),
                Nat.add(M.pillar_deleg_weight(rest, p1), M.pillar_deleg_weight(rest, p2))),
              x => Nat.is_le(x, Nat.add(M.deleg_amt_if_some(d, z), M.total_delegated_weight(rest))), e_sw),
            Arith.nat_add_le_compat(
              Nat.add(M.deleg_amt_for_pillar(d, z, p1), M.deleg_amt_for_pillar(d, z, p2)),
              M.deleg_amt_if_some(d, z),
              Nat.add(M.pillar_deleg_weight(rest, p1), M.pillar_deleg_weight(rest, p2)),
              M.total_delegated_weight(rest),
              disjoint_deleg_amt_le(d, z, p1, p2, h1),
              Laws.delegation_disjoint_pillars_sum_le_total_znn(rest, p1, p2, h2))))

# Law 12: epoch_snapshot_isolated_across_undelegate
def Laws.epoch_snapshot_isolated_across_undelegate(ds, a, bk, nt):
  match ds:
    case M.DState{live, snap}:
      ({==}, {==})

# Law 13: epoch_backer_avg_bounded_by_max_tick
law sum_nats_le_cap_mul_len:
  for ws: List<&2, Nat>
  for +cap: Nat
  for hall: {M.all_le_nat(ws, cap) == True{} : Bool}
  {Nat.is_le(M.sum_nats(ws), Nat.mul(cap, List.length(&2, Nat, ws))) == True{} : Bool}

def sum_nats_le_cap_mul_len(ws, cap, hall):
  match ws:
    case Nil{}:
      Arith.nat_le_zero(Nat.mul(cap, 0n))
    case +w <> +rest:
      and_k(Nat.is_le(w, cap), M.all_le_nat(rest, cap),
        {Nat.is_le(Nat.add(w, M.sum_nats(rest)), Nat.mul(cap, 1n+List.length(&2, Nat, rest))) == True{} : Bool}, hall)(hw => hr =>
          h_step = Arith.nat_add_le_compat(w, cap, M.sum_nats(rest), Nat.mul(cap, List.length(&2, Nat, rest)),
            hw, sum_nats_le_cap_mul_len(rest, cap, hr))
          e_rhs = Equal.sym(Nat,
            Nat.mul(cap, 1n+List.length(&2, Nat, rest)),
            Nat.add(cap, Nat.mul(cap, List.length(&2, Nat, rest))),
            Arith.mul_succ_r(cap, List.length(&2, Nat, rest)))
          %e_rhs : {Nat.is_le(Nat.add(w, M.sum_nats(rest)), _) == True{} : Bool}
          h_step)

def Laws.epoch_backer_avg_bounded_by_max_tick(ws, cap, ntp, hall, hlen):
  h1 = sum_nats_le_cap_mul_len(ws, cap, hall)
  h2 = Arith.nat_mul_le_compat_l(cap, List.length(&2, Nat, ws), 1n+ntp, hlen)
  nat_div_le_of_le_mul(M.sum_nats(ws), cap, ntp,
    Arith.nat_le_trans(M.sum_nats(ws), Nat.mul(cap, List.length(&2, Nat, ws)), Nat.mul(cap, 1n+ntp), h1, h2))

# Law 14: epoch_backer_avg_sum_conserves_tick_total
def Laws.epoch_backer_avg_sum_conserves_tick_total(rows, ntp):
  match rows:
    case Nil{}:
      Arith.nat_le_zero(Nat.div(0n, 1n+ntp))
    case +ws <> +rest:
      +d = {1n+ntp : Nat}
      ih = Laws.epoch_backer_avg_sum_conserves_tick_total(rest, ntp)
      Arith.nat_le_trans(
        Nat.add(Nat.div(M.sum_nats(ws), d), M.sum_backer_avgs(rest, d)),
        Nat.add(Nat.div(M.sum_nats(ws), d), Nat.div(M.sum_all_rows(rest), d)),
        Nat.div(Nat.add(M.sum_nats(ws), M.sum_all_rows(rest)), d),
        Arith.nat_add_le_compat_l(Nat.div(M.sum_nats(ws), d), M.sum_backer_avgs(rest, d), Nat.div(M.sum_all_rows(rest), d), ih),
        nat_div_add_le(M.sum_nats(ws), M.sum_all_rows(rest), ntp))

# =============================================================================
# Section 3 Proofs: EpochRewardTermsSpork (Laws 15-21)
# =============================================================================

# Law 15: terms_spork_inactive_uses_live_terms
def Laws.terms_spork_inactive_uses_live_terms(recs, cur, e):
  {==}

# Helper lemmas for strictly sorted TermRec lists, upsert, scan, and prune
law cmp_lt_to_is_lt:
  for +a: Nat
  for +b: Nat
  for h: {Nat.cmp(a, b) == LT{} : Cmp}
  {Nat.is_lt(a, b) == True{} : Bool}

def cmp_lt_to_is_lt(a, b, h):
  cong(Cmp, Bool, Nat.cmp(a, b), LT{}, c => Cmp.is_lt(c), h)

law cmp_gt_to_is_lt_rev:
  for a: Nat
  for b: Nat
  for h: {Nat.cmp(a, b) == GT{} : Cmp}
  {Nat.is_lt(b, a) == True{} : Bool}

def cmp_gt_to_is_lt_rev(a, b, h):
  match a b h:
    case 0n _ e:
      match b e:
        case 0n e2:
          Arith.absurd({False{} == True{} : Bool}, Arith.bool_false_ne_true(cong(Cmp, Bool, EQ{}, GT{}, c => Cmp.is_gt(c), e2)))
        case 1n+_ e2:
          Arith.absurd({False{} == True{} : Bool}, Arith.bool_false_ne_true(cong(Cmp, Bool, LT{}, GT{}, c => Cmp.is_gt(c), e2)))
    case 1n+_ 0n _:
      {==}
    case 1n+ap 1n+bp hp:
      cmp_gt_to_is_lt_rev(ap, bp, hp)

law cmp_eq_to_equal:
  for a: Nat
  for b: Nat
  for h: {Nat.cmp(a, b) == EQ{} : Cmp}
  {a == b : Nat}

def cmp_eq_to_equal(a, b, h):
  Arith.nat_eq_to_equal(a, b, cong(Cmp, Bool, Nat.cmp(a, b), EQ{}, c => Cmp.is_eq(c), h))

law terms_sorted_from_weaken:
  for recs: List<&2, M.TermRec>
  for +p1: Nat
  for +p2: Nat
  for hle: {Nat.is_le(p1, p2) == True{} : Bool}
  for hs: {M.terms_sorted_from(recs, p2) == True{} : Bool}
  {M.terms_sorted_from(recs, p1) == True{} : Bool}

def terms_sorted_from_weaken(recs, p1, p2, hle, hs):
  match recs:
    case Nil{}:
      {==}
    case M.TRec{+e, _} <> +rest:
      and_k(Nat.is_lt(p2, e), M.terms_sorted_from(rest, e),
        {Bool.and(Nat.is_lt(p1, e), M.terms_sorted_from(rest, e)) == True{} : Bool}, hs)(hlt => hr =>
          Arith.bool_and_intro(Nat.is_lt(p1, e), M.terms_sorted_from(rest, e),
            Arith.nat_le_trans_lt(p1, p2, e, hle, hlt), hr))

law terms_upsert_sorted_from_step:
  for c: Cmp
  for +e: Nat
  for +t: M.TermsPair
  for +re: Nat
  for +rt: M.TermsPair
  for +rest: List<&2, M.TermRec>
  for +prev: Nat
  for hc: {Nat.cmp(e, re) == c : Cmp}
  for hpe: {Nat.is_lt(prev, e) == True{} : Bool}
  for hpre: {Nat.is_lt(prev, re) == True{} : Bool}
  for hsrest: {M.terms_sorted_from(rest, re) == True{} : Bool}
  for ih: ({Nat.is_lt(re, e) == True{} : Bool} -> {M.terms_sorted_from(M.terms_upsert(rest, e, t), re) == True{} : Bool})
  {M.terms_sorted_from(M.terms_upsert_step(c, e, t, re, rt, rest, M.terms_upsert(rest, e, t)), prev) == True{} : Bool}

def terms_upsert_sorted_from_step(c, e, t, re, rt, rest, prev, hc, hpe, hpre, hsrest, ih):
  match c hc:
    case LT{} hlt:
      Arith.bool_and_intro(Nat.is_lt(prev, e),
        Bool.and(Nat.is_lt(e, re), M.terms_sorted_from(rest, re)),
        hpe, Arith.bool_and_intro(Nat.is_lt(e, re), M.terms_sorted_from(rest, re), cmp_lt_to_is_lt(e, re, hlt), hsrest))
    case EQ{} heq:
      eq_ere = cmp_eq_to_equal(e, re, heq)
      Arith.bool_and_intro(Nat.is_lt(prev, e), M.terms_sorted_from(rest, e),
        hpe,
        Equal.trans(Bool, M.terms_sorted_from(rest, e), M.terms_sorted_from(rest, re), True{},
          cong(Nat, Bool, e, re, x => M.terms_sorted_from(rest, x), eq_ere), hsrest))
    case GT{} hgt:
      Arith.bool_and_intro(Nat.is_lt(prev, re), M.terms_sorted_from(M.terms_upsert(rest, e, t), re),
        hpre, ih(cmp_gt_to_is_lt_rev(e, re, hgt)))

law terms_upsert_sorted_from:
  for recs: List<&2, M.TermRec>
  for +e: Nat
  for +t: M.TermsPair
  for +prev: Nat
  for hpe: {Nat.is_lt(prev, e) == True{} : Bool}
  for hs: {M.terms_sorted_from(recs, prev) == True{} : Bool}
  {M.terms_sorted_from(M.terms_upsert(recs, e, t), prev) == True{} : Bool}

def terms_upsert_sorted_from(recs, e, t, prev, hpe, hs):
  match recs:
    case Nil{}:
      Arith.bool_and_intro(Nat.is_lt(prev, e), True{}, hpe, {==})
    case M.TRec{+re, +rt} <> +rest:
      and_k(Nat.is_lt(prev, re), M.terms_sorted_from(rest, re),
        {M.terms_sorted_from(M.terms_upsert_step(Nat.cmp(e, re), e, t, re, rt, rest, M.terms_upsert(rest, e, t)), prev) == True{} : Bool}, hs)(hpre => hsr =>
          dup_k(Bool, M.terms_sorted_from(rest, re), True{},
            {M.terms_sorted_from(M.terms_upsert_step(Nat.cmp(e, re), e, t, re, rt, rest, M.terms_upsert(rest, e, t)), prev) == True{} : Bool}, hsr)(hsr1 => hsr2 =>
              terms_upsert_sorted_from_step(Nat.cmp(e, re), e, t, re, rt, rest, prev, {==}, hpe, hpre, hsr1,
                hree => terms_upsert_sorted_from(rest, e, t, re, hree, hsr2))))

law terms_upsert_sorted_step:
  for c: Cmp
  for +e: Nat
  for +t: M.TermsPair
  for +re: Nat
  for +rt: M.TermsPair
  for +rest: List<&2, M.TermRec>
  for hc: {Nat.cmp(e, re) == c : Cmp}
  for hsrest: {M.terms_sorted_from(rest, re) == True{} : Bool}
  {M.terms_strictly_sorted(M.terms_upsert_step(c, e, t, re, rt, rest, M.terms_upsert(rest, e, t))) == True{} : Bool}

def terms_upsert_sorted_step(c, e, t, re, rt, rest, hc, hsrest):
  match c hc:
    case LT{} hlt:
      Arith.bool_and_intro(Nat.is_lt(e, re), M.terms_sorted_from(rest, re), cmp_lt_to_is_lt(e, re, hlt), hsrest)
    case EQ{} heq:
      eq_ere = cmp_eq_to_equal(e, re, heq)
      Equal.trans(Bool, M.terms_sorted_from(rest, e), M.terms_sorted_from(rest, re), True{},
        cong(Nat, Bool, e, re, x => M.terms_sorted_from(rest, x), eq_ere), hsrest)
    case GT{} hgt:
      terms_upsert_sorted_from(rest, e, t, re, cmp_gt_to_is_lt_rev(e, re, hgt), hsrest)

law terms_upsert_sorted:
  for recs: List<&2, M.TermRec>
  for +e: Nat
  for +t: M.TermsPair
  for hs: {M.terms_strictly_sorted(recs) == True{} : Bool}
  {M.terms_strictly_sorted(M.terms_upsert(recs, e, t)) == True{} : Bool}

def terms_upsert_sorted(recs, e, t, hs):
  match recs:
    case Nil{}:
      {==}
    case M.TRec{+re, +rt} <> +rest:
      terms_upsert_sorted_step(Nat.cmp(e, re), e, t, re, rt, rest, {==}, hs)

law prune_below_sorted_from_step:
  for keep: Bool
  for +e: Nat
  for +t: M.TermsPair
  for +rest: List<&2, M.TermRec>
  for +gov: Nat
  for +prev: Nat
  for hpe: {Nat.is_lt(prev, e) == True{} : Bool}
  for ih_e: {M.terms_sorted_from(M.prune_below_gov(rest, gov), e) == True{} : Bool}
  for ih_p: {M.terms_sorted_from(M.prune_below_gov(rest, gov), prev) == True{} : Bool}
  {M.terms_sorted_from(M.keep_rec_if(keep, M.TRec{e, t}, M.prune_below_gov(rest, gov)), prev) == True{} : Bool}

def prune_below_sorted_from_step(keep, e, t, rest, gov, prev, hpe, ih_e, ih_p):
  match keep:
    case True{}:
      Arith.bool_and_intro(Nat.is_lt(prev, e), M.terms_sorted_from(M.prune_below_gov(rest, gov), e), hpe, ih_e)
    case False{}:
      ih_p

law prune_below_sorted_from:
  for recs: List<&2, M.TermRec>
  for +gov: Nat
  for +prev: Nat
  for hs: {M.terms_sorted_from(recs, prev) == True{} : Bool}
  {M.terms_sorted_from(M.prune_below_gov(recs, gov), prev) == True{} : Bool}

def prune_below_sorted_from(recs, gov, prev, hs):
  match recs:
    case Nil{}:
      {==}
    case M.TRec{+e, +t} <> +rest:
      and_k(Nat.is_lt(prev, e), M.terms_sorted_from(rest, e),
        {M.terms_sorted_from(M.keep_rec_if(M.terms_prune_keep(e, gov), M.TRec{e, t}, M.prune_below_gov(rest, gov)), prev) == True{} : Bool}, hs)(hpe => hsr =>
          dup_k(Bool, M.terms_sorted_from(rest, e), True{},
            {M.terms_sorted_from(M.keep_rec_if(M.terms_prune_keep(e, gov), M.TRec{e, t}, M.prune_below_gov(rest, gov)), prev) == True{} : Bool}, hsr)(hsr1 => hsr2 =>
              dup_k(Bool, Nat.is_lt(prev, e), True{},
                {M.terms_sorted_from(M.keep_rec_if(M.terms_prune_keep(e, gov), M.TRec{e, t}, M.prune_below_gov(rest, gov)), prev) == True{} : Bool}, hpe)(hp1 => hp2 =>
                  prune_below_sorted_from_step(M.terms_prune_keep(e, gov), e, t, rest, gov, prev, hp1,
                    prune_below_sorted_from(rest, gov, e, hsr1),
                    prune_below_sorted_from(rest, gov, prev,
                      terms_sorted_from_weaken(rest, prev, e, Arith.nat_lt_implies_le(prev, e, hp2), hsr2))))))

law prune_below_sorted_step:
  for keep: Bool
  for +e: Nat
  for +t: M.TermsPair
  for +rest: List<&2, M.TermRec>
  for +gov: Nat
  for ih_from: {M.terms_sorted_from(M.prune_below_gov(rest, gov), e) == True{} : Bool}
  for ih_str: {M.terms_strictly_sorted(M.prune_below_gov(rest, gov)) == True{} : Bool}
  {M.terms_strictly_sorted(M.keep_rec_if(keep, M.TRec{e, t}, M.prune_below_gov(rest, gov))) == True{} : Bool}

def prune_below_sorted_step(keep, e, t, rest, gov, ih_from, ih_str):
  match keep:
    case True{}:
      ih_from
    case False{}:
      ih_str

law terms_sorted_from_implies_strict:
  for recs: List<&2, M.TermRec>
  for +prev: Nat
  for hs: {M.terms_sorted_from(recs, prev) == True{} : Bool}
  {M.terms_strictly_sorted(recs) == True{} : Bool}

def terms_sorted_from_implies_strict(recs, prev, hs):
  match recs:
    case Nil{}:
      {==}
    case M.TRec{+e, _} <> +rest:
      Arith.bool_and_elim_r(Nat.is_lt(prev, e), M.terms_sorted_from(rest, e), hs)

law prune_below_sorted:
  for recs: List<&2, M.TermRec>
  for +gov: Nat
  for hs: {M.terms_strictly_sorted(recs) == True{} : Bool}
  {M.terms_strictly_sorted(M.prune_below_gov(recs, gov)) == True{} : Bool}

def prune_below_sorted(recs, gov, hs):
  match recs:
    case Nil{}:
      {==}
    case M.TRec{+e, +t} <> +rest:
      dup_k(Bool, M.terms_sorted_from(rest, e), True{},
        {M.terms_strictly_sorted(M.keep_rec_if(M.terms_prune_keep(e, gov), M.TRec{e, t}, M.prune_below_gov(rest, gov))) == True{} : Bool}, hs)(h1 => h2 =>
          prune_below_sorted_step(M.terms_prune_keep(e, gov), e, t, rest, gov,
            prune_below_sorted_from(rest, gov, e, h1),
            prune_below_sorted(rest, gov, terms_sorted_from_implies_strict(rest, e, h2))))

law prune_opt_sorted:
  for gov_opt: Maybe<&2, Nat>
  for +recs: List<&2, M.TermRec>
  for hs: {M.terms_strictly_sorted(recs) == True{} : Bool}
  {M.terms_strictly_sorted(M.prune_with_opt(gov_opt, recs)) == True{} : Bool}

def prune_opt_sorted(gov_opt, recs, hs):
  match gov_opt:
    case None{}:
      hs
    case Some{g}:
      prune_below_sorted(recs, g, hs)

# Law 16: terms_update_sets_effective_next_epoch
law update_nonempty_sorted:
  for recs: List<&2, M.TermRec>
  for +old_t: M.TermsPair
  for +new_t: M.TermsPair
  for +cur_e: Nat
  for +u: Nat
  for hs: {M.terms_strictly_sorted(recs) == True{} : Bool}
  {M.terms_strictly_sorted(M.update_terms_nonempty(recs, old_t, new_t, cur_e, u)) == True{} : Bool}

def update_nonempty_sorted(recs, old_t, new_t, cur_e, u, hs):
  match recs:
    case Nil{}:
      {==}
    case +r <> +rest:
      terms_upsert_sorted(M.prune_terms_for_epoch(r <> rest, u), 1n+cur_e, new_t,
        prune_opt_sorted(M.governing_eff_scan(r <> rest, u, None{}), r <> rest, hs))

def Laws.terms_update_sets_effective_next_epoch(recs, old_t, new_t, cur_e, u, hs, hle_all):
  %sym_t(Nat.is_le(1n+cur_e, 1n+cur_e), Arith.nat_le_refl(1n+cur_e)) :
    {M.pick_terms_step(_, new_t, old_t) == new_t : M.TermsPair}
    & {M.terms_strictly_sorted(M.update_terms_nonempty(recs, old_t, new_t, cur_e, u)) == True{} : Bool}
  ({==}, update_nonempty_sorted(recs, old_t, new_t, cur_e, u, hs))

# Law 17: terms_update_first_change_protects_unsettled_epochs
def Laws.terms_update_first_change_protects_unsettled_epochs(old_t, new_t, cur_e, u, e, hle):
  hlt = Arith.nat_le_trans_lt(e, cur_e, 1n+cur_e, hle, Arith.nat_lt_succ_self(cur_e))
  hf = Arith.nat_le_false_of_lt(e, 1n+cur_e, hlt)
  %sym_t(Nat.is_le(0n, e), Arith.nat_le_zero(e)) :
    {M.pick_terms_step(Nat.is_le(1n+cur_e, e), new_t, M.pick_terms_step(_, old_t, new_t)) == old_t : M.TermsPair}
  %sym_f(Nat.is_le(1n+cur_e, e), hf) : {M.pick_terms_step(_, new_t, old_t) == old_t : M.TermsPair}
  {==}

# Law 19 (proven BEFORE Law 18 so Law 18 can reuse it directly!)
# Key lemma: in a strictly sorted list, if every element is > target, scan returns best unchanged.
law resolve_scan_all_gt:
  for recs: List<&2, M.TermRec>
  for +target: Nat
  for +best: M.TermsPair
  for hs: {M.terms_sorted_from(recs, target) == True{} : Bool}
  {M.resolve_terms_scan(recs, target, best) == best : M.TermsPair}

def resolve_scan_all_gt(recs, target, best, hs):
  match recs:
    case Nil{}:
      {==}
    case M.TRec{+e, t} <> +rest:
      and_k(Nat.is_lt(target, e), M.terms_sorted_from(rest, e),
        {M.resolve_terms_scan(rest, target, M.pick_terms_step(Nat.is_le(e, target), t, best)) == best : M.TermsPair}, hs)(hlt => hsr =>
          dup_k(Bool, Nat.is_lt(target, e), True{},
            {M.resolve_terms_scan(rest, target, M.pick_terms_step(Nat.is_le(e, target), t, best)) == best : M.TermsPair}, hlt)(h1 => h2 =>
              hf = Arith.nat_le_false_of_lt(target, e, h1)
              %sym_f(Nat.is_le(e, target), hf) : {M.resolve_terms_scan(rest, target, M.pick_terms_step(_, t, best)) == best : M.TermsPair}
              resolve_scan_all_gt(rest, target, best, terms_sorted_from_weaken(rest, target, e, Arith.nat_lt_implies_le(target, e, h2), hsr))))

# Key lemma: if gov_eff is present in recs and gov_eff <= e, then prune_below_gov preserves resolve_terms_scan(recs, e, best)
# Specifically: whenever EVERY element dropped has eff < gov <= e AND recs contains an element >= gov with eff <= e,
# actually even simpler: ANY prefix of elements < gov only updates `best` before we hit gov (at which point best is overwritten by gov's terms,
# because gov <= e!). So we prove TWO crisp helper lemmas:
# (a) If gov_eff is in recs and gov_eff <= target, then resolve_terms_scan(recs, target, b1) == resolve_terms_scan(recs, target, b2) (independent of initial `best`!).
# (b) If gov_eff is in recs and gov_eff <= target, then resolve_terms_scan(prune_below_gov(recs, gov_eff), target, b1) == resolve_terms_scan(recs, target, b2)!

def terms_has_eff(recs: List<&2, M.TermRec>, +g: Nat) -> Bool:
  match recs:
    case Nil{}:
      False{}
    case M.TRec{e, _} <> rest:
      Bool.or(Nat.is_eq(e, g), terms_has_eff(rest, g))

law governing_scan_some_has_and_le:
  for recs: List<&2, M.TermRec>
  for +target: Nat
  for +best: Maybe<&2, Nat>
  for +g: Nat
  for hb: (@+x: Nat -> {best == Some{x} : Maybe<&2, Nat>} -> {Nat.is_le(x, target) == True{} : Bool})
  for heq: {M.governing_eff_scan(recs, target, best) == Some{g} : Maybe<&2, Nat>}
  {Nat.is_le(g, target) == True{} : Bool}

law pick_maybe_nat_le_step:
  for le: Bool
  for +e: Nat
  for +best: Maybe<&2, Nat>
  for +target: Nat
  for +x: Nat
  for hle: {Nat.is_le(e, target) == le : Bool}
  for hb: (@+y: Nat -> {best == Some{y} : Maybe<&2, Nat>} -> {Nat.is_le(y, target) == True{} : Bool})
  for hx: {M.pick_maybe_nat_step(le, e, best) == Some{x} : Maybe<&2, Nat>}
  {Nat.is_le(x, target) == True{} : Bool}

def maybe_nat_val(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case None{}:
      0n
    case Some{v}:
      v

def maybe_nat_is_some(m: Maybe<&2, Nat>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

law some_nat_inj:
  for a: Nat
  for b: Nat
  for e: {Some{a} == Some{b} : Maybe<&2, Nat>}
  {a == b : Nat}

def some_nat_inj(a, b, e):
  cong(Maybe<&2, Nat>, Nat, Some{a}, Some{b}, m => maybe_nat_val(m), e)

def pick_maybe_nat_le_step(le, e, best, target, x, hle, hb, hx):
  match le hle hx:
    case True{} ht hs:
      ex = some_nat_inj(e, x, hs)
      %ex : {Nat.is_le(_, target) == True{} : Bool}
      ht
    case False{} _ hs:
      hb(x, hs)

def governing_scan_some_has_and_le(recs, target, best, g, hb, heq):
  match recs:
    case Nil{}:
      hb(g, heq)
    case M.TRec{+e, _} <> rest:
      governing_scan_some_has_and_le(rest, target, M.pick_maybe_nat_step(Nat.is_le(e, target), e, best), g,
        x => hx => pick_maybe_nat_le_step(Nat.is_le(e, target), e, best, target, x, {==}, hb, hx), heq)

def maybe_eq_nat(m: Maybe<&2, Nat>, g: Nat) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{v}:
      Nat.is_eq(v, g)

law governing_scan_mem_or_best:
  for recs: List<&2, M.TermRec>
  for +target: Nat
  for +best: Maybe<&2, Nat>
  for +g: Nat
  for heq: {M.governing_eff_scan(recs, target, best) == Some{g} : Maybe<&2, Nat>}
  {Bool.or(maybe_eq_nat(best, g), terms_has_eff(recs, g)) == True{} : Bool}

law pick_maybe_mem_false_step:
  for mb: Bool
  for +e: Nat
  for +rest: List<&2, M.TermRec>
  for +g: Nat
  for h: {Bool.or(mb, terms_has_eff(rest, g)) == True{} : Bool}
  {Bool.or(mb, Bool.or(Nat.is_eq(e, g), terms_has_eff(rest, g))) == True{} : Bool}

def pick_maybe_mem_false_step(mb, e, rest, g, h):
  match mb h:
    case True{} _:
      {==}
    case False{} hr:
      bool_or_true_r(Nat.is_eq(e, g), terms_has_eff(rest, g), hr)

law pick_maybe_mem_step:
  for le: Bool
  for +e: Nat
  for +best: Maybe<&2, Nat>
  for +rest: List<&2, M.TermRec>
  for +g: Nat
  for h: {Bool.or(maybe_eq_nat(M.pick_maybe_nat_step(le, e, best), g), terms_has_eff(rest, g)) == True{} : Bool}
  {Bool.or(maybe_eq_nat(best, g), Bool.or(Nat.is_eq(e, g), terms_has_eff(rest, g))) == True{} : Bool}

def pick_maybe_mem_step(le, e, best, rest, g, h):
  match le h:
    case True{} ht:
      bool_or_true_r(maybe_eq_nat(best, g), Bool.or(Nat.is_eq(e, g), terms_has_eff(rest, g)), ht)
    case False{} hf:
      pick_maybe_mem_false_step(maybe_eq_nat(best, g), e, rest, g, hf)

def governing_scan_mem_or_best(recs, target, best, g, heq):
  match recs:
    case Nil{}:
      match best heq:
        case None{} e_abs:
          Arith.absurd({False{} == True{} : Bool},
            Arith.bool_false_ne_true(cong(Maybe<&2, Nat>, Bool, None{}, Some{g}, m => maybe_nat_is_some(m), e_abs)))
        case Some{+v} es:
          bool_or_true_l(Nat.is_eq(v, g), False{}, nat_eq_of_equal(v, g, some_nat_inj(v, g, es)))
    case M.TRec{+e, _} <> +rest:
      ih = governing_scan_mem_or_best(rest, target, M.pick_maybe_nat_step(Nat.is_le(e, target), e, best), g, heq)
      pick_maybe_mem_step(Nat.is_le(e, target), e, best, rest, g, ih)

law prune_below_scan_eq_step:
  for eqg: Bool
  for keep: Bool
  for +e: Nat
  for +t: M.TermsPair
  for +rest: List<&2, M.TermRec>
  for +gov: Nat
  for +target: Nat
  for +b1: M.TermsPair
  for +b2: M.TermsPair
  for heqg: {Nat.is_eq(e, gov) == eqg : Bool}
  for hkeep: {M.terms_prune_keep(e, gov) == keep : Bool}
  for hgle: {Nat.is_le(gov, target) == True{} : Bool}
  for hmem: {Bool.or(eqg, terms_has_eff(rest, gov)) == True{} : Bool}
  for ih: (@+x1: M.TermsPair -> @+x2: M.TermsPair -> {terms_has_eff(rest, gov) == True{} : Bool} ->
           {M.resolve_terms_scan(M.prune_below_gov(rest, gov), target, x1) == M.resolve_terms_scan(rest, target, x2) : M.TermsPair})
  for h_same: (@+x: M.TermsPair -> {e == gov : Nat} -> {M.resolve_terms_scan(M.prune_below_gov(rest, gov), target, x) == M.resolve_terms_scan(rest, target, x) : M.TermsPair})
  {M.resolve_terms_scan(M.keep_rec_if(keep, M.TRec{e, t}, M.prune_below_gov(rest, gov)), target, b1) ==
   M.resolve_terms_scan(rest, target, M.pick_terms_step(Nat.is_le(e, target), t, b2)) : M.TermsPair}

def prune_below_scan_eq_step(eqg, keep, e, t, rest, gov, target, b1, b2, heqg, hkeep, hgle, hmem, ih, h_same):
  match eqg keep heqg hkeep:
    case True{} True{} ht _:
      eq_eg = Arith.nat_eq_to_equal(e, gov, ht)
      dup_k(Nat, e, gov,
        {M.resolve_terms_scan(M.prune_below_gov(rest, gov), target, M.pick_terms_step(Nat.is_le(e, target), t, b1)) ==
         M.resolve_terms_scan(rest, target, M.pick_terms_step(Nat.is_le(e, target), t, b2)) : M.TermsPair}, eq_eg)(eq1 => eq2 =>
          he_le = Equal.trans(Bool, Nat.is_le(e, target), Nat.is_le(gov, target), True{},
            cong(Nat, Bool, e, gov, x => Nat.is_le(x, target), eq1), hgle)
          %sym_t(Nat.is_le(e, target), he_le) : {
            M.resolve_terms_scan(M.prune_below_gov(rest, gov), target, M.pick_terms_step(_, t, b1)) ==
            M.resolve_terms_scan(rest, target, M.pick_terms_step(_, t, b2)) : M.TermsPair}
          h_same(t, eq2))
    case True{} False{} ht hf:
      eq_eg = Arith.nat_eq_to_equal(e, gov, ht)
      h_ge_t = Equal.trans(Bool, Nat.is_le(gov, e), Nat.is_le(gov, gov), True{},
        cong(Nat, Bool, e, gov, x => Nat.is_le(gov, x), eq_eg), Arith.nat_le_refl(gov))
      Arith.absurd({M.resolve_terms_scan(M.prune_below_gov(rest, gov), target, b1) ==
        M.resolve_terms_scan(rest, target, M.pick_terms_step(Nat.is_le(e, target), t, b2)) : M.TermsPair},
        Arith.bool_true_ne_false(Equal.trans(Bool, True{}, Nat.is_le(gov, e), False{}, Equal.sym(Bool, Nat.is_le(gov, e), True{}, h_ge_t), hf)))
    case False{} True{} _ _:
      ih(M.pick_terms_step(Nat.is_le(e, target), t, b1), M.pick_terms_step(Nat.is_le(e, target), t, b2), hmem)
    case False{} False{} _ _:
      ih(b1, M.pick_terms_step(Nat.is_le(e, target), t, b2), hmem)

law prune_below_all_ge_id:
  for recs: List<&2, M.TermRec>
  for +gov: Nat
  for hs: {M.terms_sorted_from(recs, gov) == True{} : Bool}
  {M.prune_below_gov(recs, gov) == recs : List<&2, M.TermRec>}

def prune_below_all_ge_id(recs, gov, hs):
  match recs:
    case Nil{}:
      {==}
    case M.TRec{+e, +t} <> +rest:
      and_k(Nat.is_lt(gov, e), M.terms_sorted_from(rest, e),
        {M.keep_rec_if(M.terms_prune_keep(e, gov), M.TRec{e, t}, M.prune_below_gov(rest, gov)) == M.TRec{e, t} <> rest : List<&2, M.TermRec>}, hs)(hlt => hsr =>
          dup_k(Bool, Nat.is_lt(gov, e), True{},
            {M.keep_rec_if(M.terms_prune_keep(e, gov), M.TRec{e, t}, M.prune_below_gov(rest, gov)) == M.TRec{e, t} <> rest : List<&2, M.TermRec>}, hlt)(h1 => h2 =>
              hle = Arith.nat_lt_implies_le(gov, e, h1)
              %sym_t(Nat.is_le(gov, e), hle) : {M.keep_rec_if(_, M.TRec{e, t}, M.prune_below_gov(rest, gov)) == M.TRec{e, t} <> rest : List<&2, M.TermRec>}
              cong(List<&2, M.TermRec>, List<&2, M.TermRec>, M.prune_below_gov(rest, gov), rest, rs => M.TRec{e, t} <> rs,
                prune_below_all_ge_id(rest, gov, terms_sorted_from_weaken(rest, gov, e, Arith.nat_lt_implies_le(gov, e, h2), hsr)))))

law prune_below_scan_eq:
  for recs: List<&2, M.TermRec>
  for +gov: Nat
  for +target: Nat
  for +b1: M.TermsPair
  for +b2: M.TermsPair
  for hs: {M.terms_strictly_sorted(recs) == True{} : Bool}
  for hgle: {Nat.is_le(gov, target) == True{} : Bool}
  for hmem: {terms_has_eff(recs, gov) == True{} : Bool}
  {M.resolve_terms_scan(M.prune_below_gov(recs, gov), target, b1) == M.resolve_terms_scan(recs, target, b2) : M.TermsPair}

def prune_below_scan_eq(recs, gov, target, b1, b2, hs, hgle, hmem):
  match recs:
    case Nil{}:
      Arith.absurd({b1 == b2 : M.TermsPair}, Arith.bool_false_ne_true(hmem))
    case M.TRec{+e, +t} <> +rest:
      dup_k(Bool, M.terms_sorted_from(rest, e), True{},
        {M.resolve_terms_scan(M.keep_rec_if(M.terms_prune_keep(e, gov), M.TRec{e, t}, M.prune_below_gov(rest, gov)), target, b1) ==
         M.resolve_terms_scan(rest, target, M.pick_terms_step(Nat.is_le(e, target), t, b2)) : M.TermsPair}, hs)(hs1 => hs2 =>
          dup_k(Bool, Nat.is_le(gov, target), True{},
            {M.resolve_terms_scan(M.keep_rec_if(M.terms_prune_keep(e, gov), M.TRec{e, t}, M.prune_below_gov(rest, gov)), target, b1) ==
             M.resolve_terms_scan(rest, target, M.pick_terms_step(Nat.is_le(e, target), t, b2)) : M.TermsPair}, hgle)(hg1 => hg2 =>
              prune_below_scan_eq_step(Nat.is_eq(e, gov), M.terms_prune_keep(e, gov), e, t, rest, gov, target, b1, b2, {==}, {==}, hg1, hmem,
                x1 => x2 => hm => prune_below_scan_eq(rest, gov, target, x1, x2, terms_sorted_from_implies_strict(rest, e, hs1), hg2, hm),
                x => eq_eg =>
                  hs_gov = Equal.trans(Bool, M.terms_sorted_from(rest, gov), M.terms_sorted_from(rest, e), True{},
                    cong(Nat, Bool, gov, e, k => M.terms_sorted_from(rest, k), Equal.sym(Nat, e, gov, eq_eg)), hs2)
                  cong(List<&2, M.TermRec>, M.TermsPair, M.prune_below_gov(rest, gov), rest, rs => M.resolve_terms_scan(rs, target, x),
                    prune_below_all_ge_id(rest, gov, hs_gov)))))

law none_ne_some_nat_le:
  for +x: Nat
  for +target: Nat
  for e: {None{} == Some{x} : Maybe<&2, Nat>}
  {Nat.is_le(x, target) == True{} : Bool}

def none_ne_some_nat_le(x, target, e):
  Arith.absurd({Nat.is_le(x, target) == True{} : Bool},
    Arith.bool_false_ne_true(cong(Maybe<&2, Nat>, Bool, None{}, Some{x}, m => maybe_nat_is_some(m), e)))

law prune_with_opt_scan_eq:
  for gov_opt: Maybe<&2, Nat>
  for +recs: List<&2, M.TermRec>
  for +cur: M.TermsPair
  for +target: Nat
  for +e: Nat
  for hgov: {M.governing_eff_scan(recs, target, None{}) == gov_opt : Maybe<&2, Nat>}
  for hs: {M.terms_strictly_sorted(recs) == True{} : Bool}
  for hge: {Nat.is_le(target, e) == True{} : Bool}
  {M.resolve_terms_scan(M.prune_with_opt(gov_opt, recs), e, cur) == M.resolve_terms_scan(recs, e, cur) : M.TermsPair}

def prune_with_opt_scan_eq(gov_opt, recs, cur, target, e, hgov, hs, hge):
  match gov_opt hgov:
    case None{} _:
      {==}
    case Some{+g} hg:
      dup_k(Maybe<&2, Nat>, M.governing_eff_scan(recs, target, None{}), Some{g},
        {M.resolve_terms_scan(M.prune_below_gov(recs, g), e, cur) == M.resolve_terms_scan(recs, e, cur) : M.TermsPair}, hg)(hg1 => hg2 =>
          h_g_le_t = governing_scan_some_has_and_le(recs, target, None{}, g, x => hx => none_ne_some_nat_le(x, target, hx), hg1)
          h_g_le_e = Arith.nat_le_trans(g, target, e, h_g_le_t, hge)
          h_mem = governing_scan_mem_or_best(recs, target, None{}, g, hg2)
          prune_below_scan_eq(recs, g, e, cur, cur, hs, h_g_le_e, h_mem))

# Law 19: terms_prune_preserves_governing_and_future
def Laws.terms_prune_preserves_governing_and_future(recs, cur, target, e, hs, hge):
  dup_k(Bool, M.terms_strictly_sorted(recs), True{},
    {M.resolve_terms(True{}, M.prune_terms_for_epoch(recs, target), cur, e) == M.resolve_terms(True{}, recs, cur, e) : M.TermsPair}
    & {M.terms_strictly_sorted(M.prune_terms_for_epoch(recs, target)) == True{} : Bool}, hs)(hs1 => hs2 =>
      (prune_with_opt_scan_eq(M.governing_eff_scan(recs, target, None{}), recs, cur, target, e, {==}, hs1, hge),
       prune_opt_sorted(M.governing_eff_scan(recs, target, None{}), recs, hs2)))

# Helper for Law 18: upserting an entry at eff > target does NOT change resolve_terms_scan(..., target, best)!
law upsert_gt_scan_unchanged_step:
  for c: Cmp
  for +ins_e: Nat
  for +ins_t: M.TermsPair
  for +re: Nat
  for +rt: M.TermsPair
  for +rest: List<&2, M.TermRec>
  for +target: Nat
  for +best: M.TermsPair
  for hc: {Nat.cmp(ins_e, re) == c : Cmp}
  for hgt: {Nat.is_lt(target, ins_e) == True{} : Bool}
  for ih: (@+b: M.TermsPair -> {M.resolve_terms_scan(M.terms_upsert(rest, ins_e, ins_t), target, b) == M.resolve_terms_scan(rest, target, b) : M.TermsPair})
  {M.resolve_terms_scan(M.terms_upsert_step(c, ins_e, ins_t, re, rt, rest, M.terms_upsert(rest, ins_e, ins_t)), target, best) ==
   M.resolve_terms_scan(rest, target, M.pick_terms_step(Nat.is_le(re, target), rt, best)) : M.TermsPair}

def upsert_gt_scan_unchanged_step(c, ins_e, ins_t, re, rt, rest, target, best, hc, hgt, ih):
  match c hc:
    case LT{} _:
      hf = Arith.nat_le_false_of_lt(target, ins_e, hgt)
      %sym_f(Nat.is_le(ins_e, target), hf) : {
        M.resolve_terms_scan(rest, target, M.pick_terms_step(Nat.is_le(re, target), rt, M.pick_terms_step(_, ins_t, best))) ==
        M.resolve_terms_scan(rest, target, M.pick_terms_step(Nat.is_le(re, target), rt, best)) : M.TermsPair}
      {==}
    case EQ{} heq:
      eq_ir = cmp_eq_to_equal(ins_e, re, heq)
      hf_i = Arith.nat_le_false_of_lt(target, ins_e, hgt)
      dup_k(Bool, Nat.is_le(ins_e, target), False{},
        {M.resolve_terms_scan(rest, target, M.pick_terms_step(Nat.is_le(ins_e, target), ins_t, best)) ==
         M.resolve_terms_scan(rest, target, M.pick_terms_step(Nat.is_le(re, target), rt, best)) : M.TermsPair}, hf_i)(hfi1 => hfi2 =>
          hf_r = Equal.trans(Bool, Nat.is_le(re, target), Nat.is_le(ins_e, target), False{},
            cong(Nat, Bool, re, ins_e, x => Nat.is_le(x, target), Equal.sym(Nat, ins_e, re, eq_ir)), hfi1)
          %sym_f(Nat.is_le(ins_e, target), hfi2) : {
            M.resolve_terms_scan(rest, target, M.pick_terms_step(_, ins_t, best)) ==
            M.resolve_terms_scan(rest, target, M.pick_terms_step(Nat.is_le(re, target), rt, best)) : M.TermsPair}
          %sym_f(Nat.is_le(re, target), hf_r) : {
            M.resolve_terms_scan(rest, target, best) ==
            M.resolve_terms_scan(rest, target, M.pick_terms_step(_, rt, best)) : M.TermsPair}
          {==})
    case GT{} _:
      ih(M.pick_terms_step(Nat.is_le(re, target), rt, best))

law upsert_gt_scan_unchanged:
  for recs: List<&2, M.TermRec>
  for +ins_e: Nat
  for +ins_t: M.TermsPair
  for +target: Nat
  for +best: M.TermsPair
  for hgt: {Nat.is_lt(target, ins_e) == True{} : Bool}
  {M.resolve_terms_scan(M.terms_upsert(recs, ins_e, ins_t), target, best) == M.resolve_terms_scan(recs, target, best) : M.TermsPair}

def upsert_gt_scan_unchanged(recs, ins_e, ins_t, target, best, hgt):
  match recs:
    case Nil{}:
      hf = Arith.nat_le_false_of_lt(target, ins_e, hgt)
      %sym_f(Nat.is_le(ins_e, target), hf) : {M.pick_terms_step(_, ins_t, best) == best : M.TermsPair}
      {==}
    case M.TRec{+re, +rt} <> +rest:
      dup_k(Bool, Nat.is_lt(target, ins_e), True{},
        {M.resolve_terms_scan(M.terms_upsert_step(Nat.cmp(ins_e, re), ins_e, ins_t, re, rt, rest, M.terms_upsert(rest, ins_e, ins_t)), target, best) ==
         M.resolve_terms_scan(rest, target, M.pick_terms_step(Nat.is_le(re, target), rt, best)) : M.TermsPair}, hgt)(h1 => h2 =>
          upsert_gt_scan_unchanged_step(Nat.cmp(ins_e, re), ins_e, ins_t, re, rt, rest, target, best, {==}, h1,
            b => upsert_gt_scan_unchanged(rest, ins_e, ins_t, target, b, h2)))

# Helper: when head of recs has e0 <= target, resolve_terms_scan(recs, target, b1) == resolve_terms_scan(recs, target, b2)
law scan_indep_of_best_when_head_le:
  for +e0: Nat
  for +t0: M.TermsPair
  for +rest: List<&2, M.TermRec>
  for +target: Nat
  for +b1: M.TermsPair
  for +b2: M.TermsPair
  for hle: {Nat.is_le(e0, target) == True{} : Bool}
  {M.resolve_terms_scan(M.TRec{e0, t0} <> rest, target, b1) == M.resolve_terms_scan(M.TRec{e0, t0} <> rest, target, b2) : M.TermsPair}

def scan_indep_of_best_when_head_le(e0, t0, rest, target, b1, b2, hle):
  %sym_t(Nat.is_le(e0, target), hle) : {
    M.resolve_terms_scan(rest, target, M.pick_terms_step(_, t0, b1)) ==
    M.resolve_terms_scan(rest, target, M.pick_terms_step(_, t0, b2)) : M.TermsPair}
  {==}

# Law 18: terms_update_preserves_existing_unsettled_epoch
def Laws.terms_update_preserves_existing_unsettled_epoch(recs, old_t, new_t, cur_e, u, e, hs, hcov, hue, hec):
  match recs hs hcov:
    case Nil{} _ _:
      Laws.terms_update_first_change_protects_unsettled_epochs(old_t, new_t, cur_e, u, e, hec)
    case M.TRec{+e0, +t0} <> +rest hs0 hle0:
      +rs = {M.TRec{e0, t0} <> rest : List<&2, M.TermRec>}
      +pruned = M.prune_terms_for_epoch(rs, u)
      h_lt = Arith.nat_le_trans_lt(e, cur_e, 1n+cur_e, hec, Arith.nat_lt_succ_self(cur_e))
      dup_k(Bool, Nat.is_le(u, e), True{},
        {M.resolve_terms_scan(M.terms_upsert(pruned, 1n+cur_e, new_t), e, new_t) ==
         M.resolve_terms_scan(rs, e, old_t) : M.TermsPair}, hue)(hue1 => hue2 =>
          e1 = upsert_gt_scan_unchanged(pruned, 1n+cur_e, new_t, e, new_t, h_lt)
          e2 = prune_with_opt_scan_eq(M.governing_eff_scan(rs, u, None{}), rs, new_t, u, e, {==}, hs0, hue1)
          e3 = scan_indep_of_best_when_head_le(e0, t0, rest, e, new_t, old_t, Arith.nat_le_trans(e0, u, e, hle0, hue2))
          Equal.trans(M.TermsPair,
            M.resolve_terms_scan(M.terms_upsert(pruned, 1n+cur_e, new_t), e, new_t),
            M.resolve_terms_scan(pruned, e, new_t),
            M.resolve_terms_scan(rs, e, old_t),
            e1, Equal.trans(M.TermsPair, M.resolve_terms_scan(pruned, e, new_t), M.resolve_terms_scan(rs, e, new_t), M.resolve_terms_scan(rs, e, old_t), e2, e3)))

# Law 20: terms_update_same_epoch_overwrites_next
def Laws.terms_update_same_epoch_overwrites_next(old_t, mid_t, fin_t, cur_e, u, hu):
  +nxt = {1n+cur_e : Nat}
  h_lt_u = Arith.nat_le_trans_lt(u, cur_e, nxt, hu, Arith.nat_lt_succ_self(cur_e))
  hf_nxt_u = Arith.nat_le_false_of_lt(u, nxt, h_lt_u)
  h_cmp_refl = Arith.cmp_refl(nxt)
  h_le_refl = Arith.nat_le_refl(nxt)
  hf_nxt_cur = Arith.nat_le_false_of_lt(cur_e, nxt, Arith.nat_lt_succ_self(cur_e))
  dup_k(Bool, Nat.is_le(nxt, u), False{},
    {M.resolve_terms(True{}, M.update_pillar_terms(True{}, M.update_pillar_terms(True{}, Nil{}, old_t, mid_t, cur_e, u), mid_t, fin_t, cur_e, u), fin_t, nxt) == fin_t : M.TermsPair}
    & {M.resolve_terms(True{}, M.update_pillar_terms(True{}, M.update_pillar_terms(True{}, Nil{}, old_t, mid_t, cur_e, u), mid_t, fin_t, cur_e, u), fin_t, cur_e) == old_t : M.TermsPair},
    hf_nxt_u)(hfu1 => hfu2 =>
      dup_k(Cmp, Nat.cmp(nxt, nxt), EQ{},
        {M.resolve_terms(True{}, M.update_pillar_terms(True{}, M.update_pillar_terms(True{}, Nil{}, old_t, mid_t, cur_e, u), mid_t, fin_t, cur_e, u), fin_t, nxt) == fin_t : M.TermsPair}
        & {M.resolve_terms(True{}, M.update_pillar_terms(True{}, M.update_pillar_terms(True{}, Nil{}, old_t, mid_t, cur_e, u), mid_t, fin_t, cur_e, u), fin_t, cur_e) == old_t : M.TermsPair},
        h_cmp_refl)(hcr1 => hcr2 =>
          ((%sym_t(Nat.is_le(0n, u), Arith.nat_le_zero(u)) : {
              M.resolve_terms_scan(
                M.terms_upsert(M.prune_with_opt(M.pick_maybe_nat_step(Nat.is_le(nxt, u), nxt, M.pick_maybe_nat_step(_, 0n, None{})), [M.TRec{0n, old_t}, M.TRec{nxt, mid_t}]), nxt, fin_t),
                nxt, fin_t) == fin_t : M.TermsPair}
            %sym_f(Nat.is_le(nxt, u), hfu1) : {
              M.resolve_terms_scan(
                M.terms_upsert(M.prune_with_opt(M.pick_maybe_nat_step(_, nxt, Some{0n}), [M.TRec{0n, old_t}, M.TRec{nxt, mid_t}]), nxt, fin_t),
                nxt, fin_t) == fin_t : M.TermsPair}
            %Equal.sym(Cmp, Nat.cmp(nxt, nxt), EQ{}, hcr1) : {
              M.resolve_terms_scan(
                M.TRec{0n, old_t} <> M.terms_upsert_step(_, nxt, fin_t, nxt, mid_t, Nil{}, [M.TRec{nxt, fin_t}]),
                nxt, fin_t) == fin_t : M.TermsPair}
            %sym_t(Nat.is_le(nxt, nxt), h_le_refl) : {M.pick_terms_step(_, fin_t, old_t) == fin_t : M.TermsPair}
            {==}),
           (%sym_t(Nat.is_le(0n, u), Arith.nat_le_zero(u)) : {
              M.resolve_terms_scan(
                M.terms_upsert(M.prune_with_opt(M.pick_maybe_nat_step(Nat.is_le(nxt, u), nxt, M.pick_maybe_nat_step(_, 0n, None{})), [M.TRec{0n, old_t}, M.TRec{nxt, mid_t}]), nxt, fin_t),
                cur_e, fin_t) == old_t : M.TermsPair}
            %sym_f(Nat.is_le(nxt, u), hfu2) : {
              M.resolve_terms_scan(
                M.terms_upsert(M.prune_with_opt(M.pick_maybe_nat_step(_, nxt, Some{0n}), [M.TRec{0n, old_t}, M.TRec{nxt, mid_t}]), nxt, fin_t),
                cur_e, fin_t) == old_t : M.TermsPair}
            %Equal.sym(Cmp, Nat.cmp(nxt, nxt), EQ{}, hcr2) : {
              M.resolve_terms_scan(
                M.TRec{0n, old_t} <> M.terms_upsert_step(_, nxt, fin_t, nxt, mid_t, Nil{}, [M.TRec{nxt, fin_t}]),
                cur_e, fin_t) == old_t : M.TermsPair}
            %sym_t(Nat.is_le(0n, cur_e), Arith.nat_le_zero(cur_e)) : {
              M.pick_terms_step(Nat.is_le(nxt, cur_e), fin_t, M.pick_terms_step(_, old_t, fin_t)) == old_t : M.TermsPair}
            %sym_f(Nat.is_le(nxt, cur_e), hf_nxt_cur) : {M.pick_terms_step(_, fin_t, old_t) == old_t : M.TermsPair}
            {==}))))

# Law 21: terms_percentages_bounded_by_100
def Laws.terms_percentages_bounded_by_100(gb, gd, hv):
  and_k(Nat.is_le(gb, 100n), Nat.is_le(gd, 100n),
    {Nat.is_le(gb, 100n) == True{} : Bool} & {Nat.is_le(gd, 100n) == True{} : Bool}, hv)(h1 => h2 => (h1, h2))

# =============================================================================
# Section 4 Proofs: Pillar Two-Pool Split & Zero-Backer Fallback (Laws 22-31)
# =============================================================================

# Law 22: pillar_zero_expected_earns_zero
def Laws.pillar_zero_expected_earns_zero(p_mom, d_mom, prod, w_p, b_exp, w_tot):
  match w_tot:
    case 0n:
      ({==}, {==})
    case 1n+_:
      ({==}, {==})

# Law 23: pillar_zero_total_weight_deleg_reward_zero
def Laws.pillar_zero_total_weight_deleg_reward_zero(d_mom, prod, exp_n, w_p, b_exp):
  match exp_n:
    case 0n:
      {==}
    case 1n+_:
      {==}

# Law 24: pillar_to_give_le_total_reward
def Laws.pillar_to_give_le_total_reward(br, dr, gb, gd, hgb, hgd):
  h1 = Arith.nat_mul_le_compat_r(gb, 100n, br, hgb)
  h2 = Arith.nat_mul_le_compat_r(gd, 100n, dr, hgd)
  h_sum = Arith.nat_add_le_compat(Nat.mul(gb, br), Nat.mul(100n, br), Nat.mul(gd, dr), Nat.mul(100n, dr), h1, h2)
  e_rhs = Equal.trans(Nat,
    Nat.add(Nat.mul(100n, br), Nat.mul(100n, dr)),
    Nat.mul(100n, Nat.add(br, dr)),
    Nat.mul(Nat.add(br, dr), 100n),
    Equal.sym(Nat, Nat.mul(100n, Nat.add(br, dr)), Nat.add(Nat.mul(100n, br), Nat.mul(100n, dr)), Arith.mul_add_distr_l(100n, br, dr)),
    Arith.mul_comm(100n, Nat.add(br, dr)))
  h_bound = Equal.trans(Bool,
    Nat.is_le(Nat.add(Nat.mul(gb, br), Nat.mul(gd, dr)), Nat.mul(Nat.add(br, dr), 100n)),
    Nat.is_le(Nat.add(Nat.mul(gb, br), Nat.mul(gd, dr)), Nat.add(Nat.mul(100n, br), Nat.mul(100n, dr))),
    True{},
    cong(Nat, Bool, Nat.mul(Nat.add(br, dr), 100n), Nat.add(Nat.mul(100n, br), Nat.mul(100n, dr)),
      x => Nat.is_le(Nat.add(Nat.mul(gb, br), Nat.mul(gd, dr)), x),
      Equal.sym(Nat, Nat.add(Nat.mul(100n, br), Nat.mul(100n, dr)), Nat.mul(Nat.add(br, dr), 100n), e_rhs)),
    h_sum)
  nat_div_le_of_le_mul(Nat.add(Nat.mul(gb, br), Nat.mul(gd, dr)), Nat.add(br, dr), 99n, h_bound)

# Law 25: pillar_owner_plus_to_give_equals_total
def Laws.pillar_owner_plus_to_give_equals_total(br, dr, gb, gd, hgb, hgd):
  +tg = M.pillar_to_give(br, dr, gb, gd)
  +tot = Nat.add(br, dr)
  hle = Laws.pillar_to_give_le_total_reward(br, dr, gb, gd, hgb, hgd)
  Equal.trans(Nat,
    Nat.add(Nat.sub(tot, tg), tg),
    Nat.add(tg, Nat.sub(tot, tg)),
    tot,
    Arith.add_comm(Nat.sub(tot, tg), tg),
    Arith.nat_le_add_sub(tot, tg, hle))

# Law 26: pillar_give_boundary_splits_exact
def Laws.pillar_give_boundary_splits_exact(br, dr):
  p1 = nat_div_zero_l(99n)
  p2 = Equal.trans(Nat,
    Nat.div(Nat.add(Nat.mul(100n, br), 0n), 100n),
    Nat.div(Nat.mul(100n, br), 100n),
    br,
    cong(Nat, Nat, Nat.add(Nat.mul(100n, br), 0n), Nat.mul(100n, br), x => Nat.div(x, 100n), Arith.add_zero_r(Nat.mul(100n, br))),
    nat_div_mul_cancel_l(99n, br))
  p3 = nat_div_mul_cancel_l(99n, dr)
  (p1, (p2, p3))

# Law 27: pillar_give_100_gives_all_to_delegators
def Laws.pillar_give_100_gives_all_to_delegators(br, dr):
  e_sum = Equal.sym(Nat, Nat.mul(100n, Nat.add(br, dr)), Nat.add(Nat.mul(100n, br), Nat.mul(100n, dr)),
    Arith.mul_add_distr_l(100n, br, dr))
  p1 = Equal.trans(Nat,
    Nat.div(Nat.add(Nat.mul(100n, br), Nat.mul(100n, dr)), 100n),
    Nat.div(Nat.mul(100n, Nat.add(br, dr)), 100n),
    Nat.add(br, dr),
    cong(Nat, Nat, Nat.add(Nat.mul(100n, br), Nat.mul(100n, dr)), Nat.mul(100n, Nat.add(br, dr)), x => Nat.div(x, 100n), e_sum),
    nat_div_mul_cancel_l(99n, Nat.add(br, dr)))
  dup_k(Nat, M.pillar_to_give(br, dr, 100n, 100n), Nat.add(br, dr),
    {M.pillar_to_give(br, dr, 100n, 100n) == Nat.add(br, dr) : Nat}
    & {Nat.sub(Nat.add(br, dr), M.pillar_to_give(br, dr, 100n, 100n)) == 0n : Nat}, p1)(e1 => e2 =>
      (e1,
       Equal.trans(Nat,
         Nat.sub(Nat.add(br, dr), M.pillar_to_give(br, dr, 100n, 100n)),
         Nat.sub(Nat.add(br, dr), Nat.add(br, dr)),
         0n,
         cong(Nat, Nat, M.pillar_to_give(br, dr, 100n, 100n), Nat.add(br, dr), x => Nat.sub(Nat.add(br, dr), x), e2),
         Arith.sub_self(Nat.add(br, dr)))))

# Law 28: pillar_zero_backer_fallback_pays_withdraw_addr
def Laws.pillar_zero_backer_fallback_pays_withdraw_addr(br, dr, gb, gd, ws, hgb, hgd):
  (Laws.pillar_owner_plus_to_give_equals_total(br, dr, gb, gd, hgb, hgd), {==})

# Law 29: pillar_backer_distribution_conserves_to_give
def Laws.pillar_backer_distribution_conserves_to_give(br, dr, gb, gd, total_w, ws, hgb, hgd, hws):
  match total_w hws:
    case 0n _:
      +tot = Nat.add(br, dr)
      +tg = M.pillar_to_give(br, dr, gb, gd)
      +ob = Nat.sub(tot, tg)
      e_own = Laws.pillar_owner_plus_to_give_equals_total(br, dr, gb, gd, hgb, hgd)
      Equal.trans(Bool,
        Nat.is_le(Nat.add(Nat.add(ob, tg), 0n), tot),
        Nat.is_le(tot, tot),
        True{},
        cong(Nat, Bool, Nat.add(Nat.add(ob, tg), 0n), tot, x => Nat.is_le(x, tot),
          Equal.trans(Nat, Nat.add(Nat.add(ob, tg), 0n), Nat.add(ob, tg), tot, Arith.add_zero_r(Nat.add(ob, tg)), e_own)),
        Arith.nat_le_refl(tot))
    case 1n+tw hws1:
      +tot = Nat.add(br, dr)
      +tg = M.pillar_to_give(br, dr, gb, gd)
      +ob = Nat.sub(tot, tg)
      +d = {1n+tw : Nat}
      h_sum_le_div = sum_prop_div_le(ws, tg, tw)
      h_mul_le = Arith.nat_mul_le_compat_l(tg, M.sum_nats(ws), d, hws1)
      h_div_le_tg = nat_div_le_of_le_mul(Nat.mul(tg, M.sum_nats(ws)), tg, tw, h_mul_le)
      h_backers_le_tg = Arith.nat_le_trans(
        M.sum_nats(M.backer_payouts_go(ws, tg, d)),
        Nat.div(Nat.mul(tg, M.sum_nats(ws)), d),
        tg, h_sum_le_div, h_div_le_tg)
      h_add = Arith.nat_add_le_compat_l(ob, M.sum_nats(M.backer_payouts_go(ws, tg, d)), tg, h_backers_le_tg)
      e_tot = Laws.pillar_owner_plus_to_give_equals_total(br, dr, gb, gd, hgb, hgd)
      %e_tot : {Nat.is_le(Nat.add(ob, M.sum_nats(M.backer_payouts_go(ws, tg, d))), _) == True{} : Bool}
      h_add

# Law 30: pillar_deleg_reward_monotone_in_produced
def Laws.pillar_deleg_reward_monotone_in_produced(d_mom, p1, p2, exp_n, w_p, b_exp, w_tot, hle):
  match exp_n w_tot:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+ep 1n+wp:
      +k = Nat.mul(w_p, b_exp)
      h_inner = Arith.nat_mul_le_compat_r(p1, p2, k, hle)
      h_num = Arith.nat_mul_le_compat_l(d_mom, Nat.mul(p1, k), Nat.mul(p2, k), h_inner)
      h_div1 = nat_div_monotone(Nat.mul(d_mom, Nat.mul(p1, k)), Nat.mul(d_mom, Nat.mul(p2, k)), ep, h_num)
      nat_div_monotone(
        Nat.div(Nat.mul(d_mom, Nat.mul(p1, k)), 1n+ep),
        Nat.div(Nat.mul(d_mom, Nat.mul(p2, k)), 1n+ep),
        wp, h_div1)

# Law 31: pillar_full_production_bounded_by_epoch_deleg_pool
def Laws.pillar_full_production_bounded_by_epoch_deleg_pool(d_mom, prod, ep, w_p, b_exp, wp, hpe, hww):
  +e = {1n+ep : Nat}
  +wt = {1n+wp : Nat}
  +pool = Nat.mul(d_mom, b_exp)
  +num = Nat.mul(d_mom, Nat.mul(prod, Nat.mul(w_p, b_exp)))
  # Step 1: num = prod * (d_mom * (w_p * b_exp)) <= e * (d_mom * (w_p * b_exp))
  # So num / e <= d_mom * (w_p * b_exp) = w_p * (d_mom * b_exp) <= wt * (d_mom * b_exp)
  # So (num / e) / wt <= d_mom * b_exp!
  +mid = Nat.mul(d_mom, Nat.mul(w_p, b_exp))
  h1 = Arith.nat_mul_le_compat_l(d_mom, Nat.mul(prod, Nat.mul(w_p, b_exp)), Nat.mul(e, Nat.mul(w_p, b_exp)),
    Arith.nat_mul_le_compat_r(prod, e, Nat.mul(w_p, b_exp), hpe))
  e_rearr1 = Equal.trans(Nat,
    Nat.mul(d_mom, Nat.mul(e, Nat.mul(w_p, b_exp))),
    Nat.mul(Nat.mul(d_mom, e), Nat.mul(w_p, b_exp)),
    Nat.mul(mid, e),
    Equal.sym(Nat, Nat.mul(Nat.mul(d_mom, e), Nat.mul(w_p, b_exp)), Nat.mul(d_mom, Nat.mul(e, Nat.mul(w_p, b_exp))),
      Arith.mul_assoc(d_mom, e, Nat.mul(w_p, b_exp))),
    Equal.trans(Nat,
      Nat.mul(Nat.mul(d_mom, e), Nat.mul(w_p, b_exp)),
      Nat.mul(Nat.mul(e, d_mom), Nat.mul(w_p, b_exp)),
      Nat.mul(mid, e),
      cong(Nat, Nat, Nat.mul(d_mom, e), Nat.mul(e, d_mom), x => Nat.mul(x, Nat.mul(w_p, b_exp)), Arith.mul_comm(d_mom, e)),
      Equal.trans(Nat,
        Nat.mul(Nat.mul(e, d_mom), Nat.mul(w_p, b_exp)),
        Nat.mul(e, mid),
        Nat.mul(mid, e),
        Arith.mul_assoc(e, d_mom, Nat.mul(w_p, b_exp)),
        Arith.mul_comm(e, mid))))
  h1_m = Equal.trans(Bool, Nat.is_le(num, Nat.mul(mid, e)), Nat.is_le(num, Nat.mul(d_mom, Nat.mul(e, Nat.mul(w_p, b_exp)))), True{},
    cong(Nat, Bool, Nat.mul(mid, e), Nat.mul(d_mom, Nat.mul(e, Nat.mul(w_p, b_exp))), x => Nat.is_le(num, x),
      Equal.sym(Nat, Nat.mul(d_mom, Nat.mul(e, Nat.mul(w_p, b_exp))), Nat.mul(mid, e), e_rearr1)), h1)
  h_div_e = nat_div_le_of_le_mul(num, mid, ep, h1_m)
  # Now mid = d_mom * (w_p * b_exp) == pool * w_p <= pool * wt
  e_mid = Equal.trans(Nat,
    mid,
    Nat.mul(d_mom, Nat.mul(b_exp, w_p)),
    Nat.mul(pool, w_p),
    cong(Nat, Nat, Nat.mul(w_p, b_exp), Nat.mul(b_exp, w_p), x => Nat.mul(d_mom, x), Arith.mul_comm(w_p, b_exp)),
    Equal.sym(Nat, Nat.mul(pool, w_p), Nat.mul(d_mom, Nat.mul(b_exp, w_p)), Arith.mul_assoc(d_mom, b_exp, w_p)))
  h_mid_le = Equal.trans(Bool,
    Nat.is_le(mid, Nat.mul(pool, wt)),
    Nat.is_le(Nat.mul(pool, w_p), Nat.mul(pool, wt)),
    True{},
    cong(Nat, Bool, mid, Nat.mul(pool, w_p), x => Nat.is_le(x, Nat.mul(pool, wt)), e_mid),
    Arith.nat_mul_le_compat_l(pool, w_p, wt, hww))
  nat_div_le_of_le_mul(Nat.div(num, e), pool, wp, Arith.nat_le_trans(Nat.div(num, e), mid, Nat.mul(pool, wt), h_div_e, h_mid_le))

# =============================================================================
# Section 5 Proofs: Sentinel Strict `> 90%` Uptime & Distribution (Laws 32-37)
# =============================================================================

law pick_bool_false_r:
  for a: Bool
  for b: Bool
  for hb: {b == False{} : Bool}
  {M.pick_bool(a, b, False{}) == False{} : Bool}

def pick_bool_false_r(a, b, hb):
  match a:
    case True{}:
      hb
    case False{}:
      {==}

# Law 32: sentinel_exact_90pct_not_eligible
def Laws.sentinel_exact_90pct_not_eligible(k, start_t):
  e_sub = Arith.add_sub_cancel_l(start_t, Nat.mul(9n, k))
  e_lhs = Equal.trans(Nat,
    Nat.mul(Nat.mul(10n, k), 90n),
    Nat.mul(10n, Nat.mul(k, 90n)),
    Nat.mul(900n, k),
    Arith.mul_assoc(10n, k, 90n),
    Equal.trans(Nat,
      Nat.mul(10n, Nat.mul(k, 90n)),
      Nat.mul(10n, Nat.mul(90n, k)),
      Nat.mul(900n, k),
      cong(Nat, Nat, Nat.mul(k, 90n), Nat.mul(90n, k), x => Nat.mul(10n, x), Arith.mul_comm(k, 90n)),
      Equal.sym(Nat, Nat.mul(900n, k), Nat.mul(10n, Nat.mul(90n, k)), Arith.mul_assoc(10n, 90n, k))))
  e_rhs = Equal.trans(Nat,
    Nat.mul(Nat.sub(Nat.add(start_t, Nat.mul(9n, k)), start_t), 100n),
    Nat.mul(Nat.mul(9n, k), 100n),
    Nat.mul(900n, k),
    cong(Nat, Nat, Nat.sub(Nat.add(start_t, Nat.mul(9n, k)), start_t), Nat.mul(9n, k), x => Nat.mul(x, 100n), e_sub),
    Equal.trans(Nat,
      Nat.mul(Nat.mul(9n, k), 100n),
      Nat.mul(9n, Nat.mul(k, 100n)),
      Nat.mul(900n, k),
      Arith.mul_assoc(9n, k, 100n),
      Equal.trans(Nat,
        Nat.mul(9n, Nat.mul(k, 100n)),
        Nat.mul(9n, Nat.mul(100n, k)),
        Nat.mul(900n, k),
        cong(Nat, Nat, Nat.mul(k, 100n), Nat.mul(100n, k), x => Nat.mul(9n, x), Arith.mul_comm(k, 100n)),
        Equal.sym(Nat, Nat.mul(900n, k), Nat.mul(9n, Nat.mul(100n, k)), Arith.mul_assoc(9n, 100n, k)))))
  h_lt_f = Equal.trans(Bool,
    Nat.is_lt(Nat.mul(Nat.mul(10n, k), 90n), Nat.mul(Nat.sub(Nat.add(start_t, Nat.mul(9n, k)), start_t), 100n)),
    Nat.is_lt(Nat.mul(900n, k), Nat.mul(900n, k)),
    False{},
    Equal.trans(Bool,
      Nat.is_lt(Nat.mul(Nat.mul(10n, k), 90n), Nat.mul(Nat.sub(Nat.add(start_t, Nat.mul(9n, k)), start_t), 100n)),
      Nat.is_lt(Nat.mul(900n, k), Nat.mul(Nat.sub(Nat.add(start_t, Nat.mul(9n, k)), start_t), 100n)),
      Nat.is_lt(Nat.mul(900n, k), Nat.mul(900n, k)),
      cong(Nat, Bool, Nat.mul(Nat.mul(10n, k), 90n), Nat.mul(900n, k),
        x => Nat.is_lt(x, Nat.mul(Nat.sub(Nat.add(start_t, Nat.mul(9n, k)), start_t), 100n)), e_lhs),
      cong(Nat, Bool, Nat.mul(Nat.sub(Nat.add(start_t, Nat.mul(9n, k)), start_t), 100n), Nat.mul(900n, k),
        y => Nat.is_lt(Nat.mul(900n, k), y), e_rhs)),
    Arith.nat_lt_irrefl(Nat.mul(900n, k)))
  pick_bool_false_r(
    Nat.is_lt(start_t, Nat.add(start_t, Nat.mul(9n, k))),
    Nat.is_lt(Nat.mul(Nat.mul(10n, k), 90n), Nat.mul(Nat.sub(Nat.add(start_t, Nat.mul(9n, k)), start_t), 100n)),
    h_lt_f)

# Law 33: sentinel_above_90pct_is_eligible
def Laws.sentinel_above_90pct_is_eligible(k, start_t, extra):
  +delta = Nat.add(Nat.mul(9n, k), 1n+extra)
  +end_t = Nat.add(start_t, delta)
  # 1. start_t < end_t (since delta = 9k + (1+extra) = 1 + (9k + extra))
  +m0 = Nat.add(Nat.mul(9n, k), extra)
  e_end_comm = Equal.trans(Nat,
    end_t,
    Nat.add(start_t, 1n+m0),
    Nat.add(1n+m0, start_t),
    cong(Nat, Nat, delta, 1n+m0, x => Nat.add(start_t, x), Arith.add_succ_r(Nat.mul(9n, k), extra)),
    Arith.add_comm(start_t, 1n+m0))
  h_pos = Equal.trans(Bool,
    Nat.is_lt(start_t, end_t),
    Nat.is_lt(start_t, Nat.add(1n+m0, start_t)),
    True{},
    cong(Nat, Bool, end_t, Nat.add(1n+m0, start_t), x => Nat.is_lt(start_t, x), e_end_comm),
    Arith.nat_lt_add_r(start_t, m0))
  # 2. (10*k)*90 = 900*k < (end_t - start_t)*100 = (1 + (99 + extra*100)) + 900*k
  e_sub = Arith.add_sub_cancel_l(start_t, delta)
  e_lhs = Equal.trans(Nat,
    Nat.mul(Nat.mul(10n, k), 90n),
    Nat.mul(10n, Nat.mul(k, 90n)),
    Nat.mul(900n, k),
    Arith.mul_assoc(10n, k, 90n),
    Equal.trans(Nat,
      Nat.mul(10n, Nat.mul(k, 90n)),
      Nat.mul(10n, Nat.mul(90n, k)),
      Nat.mul(900n, k),
      cong(Nat, Nat, Nat.mul(k, 90n), Nat.mul(90n, k), x => Nat.mul(10n, x), Arith.mul_comm(k, 90n)),
      Equal.sym(Nat, Nat.mul(900n, k), Nat.mul(10n, Nat.mul(90n, k)), Arith.mul_assoc(10n, 90n, k))))
  e_9k100 = Equal.trans(Nat,
    Nat.mul(Nat.mul(9n, k), 100n),
    Nat.mul(9n, Nat.mul(k, 100n)),
    Nat.mul(900n, k),
    Arith.mul_assoc(9n, k, 100n),
    Equal.trans(Nat,
      Nat.mul(9n, Nat.mul(k, 100n)),
      Nat.mul(9n, Nat.mul(100n, k)),
      Nat.mul(900n, k),
      cong(Nat, Nat, Nat.mul(k, 100n), Nat.mul(100n, k), x => Nat.mul(9n, x), Arith.mul_comm(k, 100n)),
      Equal.sym(Nat, Nat.mul(900n, k), Nat.mul(9n, Nat.mul(100n, k)), Arith.mul_assoc(9n, 100n, k))))
  +m1 = Nat.add(99n, Nat.mul(extra, 100n))
  e_rhs = Equal.trans(Nat,
    Nat.mul(Nat.sub(end_t, start_t), 100n),
    Nat.add(Nat.mul(900n, k), 1n+m1),
    Nat.add(1n+m1, Nat.mul(900n, k)),
    Equal.trans(Nat,
      Nat.mul(Nat.sub(end_t, start_t), 100n),
      Nat.mul(delta, 100n),
      Nat.add(Nat.mul(900n, k), 1n+m1),
      cong(Nat, Nat, Nat.sub(end_t, start_t), delta, x => Nat.mul(x, 100n), e_sub),
      Equal.trans(Nat,
        Nat.mul(delta, 100n),
        Nat.add(Nat.mul(Nat.mul(9n, k), 100n), Nat.mul(1n+extra, 100n)),
        Nat.add(Nat.mul(900n, k), 1n+m1),
        Arith.mul_add_distr_r(Nat.mul(9n, k), 1n+extra, 100n),
        cong(Nat, Nat, Nat.mul(Nat.mul(9n, k), 100n), Nat.mul(900n, k), x => Nat.add(x, Nat.mul(1n+extra, 100n)), e_9k100))),
    Arith.add_comm(Nat.mul(900n, k), 1n+m1))
  h_gt90 = Equal.trans(Bool,
    Nat.is_lt(Nat.mul(Nat.mul(10n, k), 90n), Nat.mul(Nat.sub(end_t, start_t), 100n)),
    Nat.is_lt(Nat.mul(900n, k), Nat.add(1n+m1, Nat.mul(900n, k))),
    True{},
    Equal.trans(Bool,
      Nat.is_lt(Nat.mul(Nat.mul(10n, k), 90n), Nat.mul(Nat.sub(end_t, start_t), 100n)),
      Nat.is_lt(Nat.mul(900n, k), Nat.mul(Nat.sub(end_t, start_t), 100n)),
      Nat.is_lt(Nat.mul(900n, k), Nat.add(1n+m1, Nat.mul(900n, k))),
      cong(Nat, Bool, Nat.mul(Nat.mul(10n, k), 90n), Nat.mul(900n, k),
        x => Nat.is_lt(x, Nat.mul(Nat.sub(end_t, start_t), 100n)), e_lhs),
      cong(Nat, Bool, Nat.mul(Nat.sub(end_t, start_t), 100n), Nat.add(1n+m1, Nat.mul(900n, k)),
        y => Nat.is_lt(Nat.mul(900n, k), y), e_rhs)),
    Arith.nat_lt_add_r(Nat.mul(900n, k), m1))
  %sym_t(Nat.is_lt(start_t, end_t), h_pos) :
    {M.pick_bool(_, Nat.is_lt(Nat.mul(Nat.mul(10n, k), 90n), Nat.mul(Nat.sub(end_t, start_t), 100n)), M.sentinel_nonpos_result()) == True{} : Bool}
  h_gt90

# Law 34: sentinel_nonpositive_interval_not_eligible
def Laws.sentinel_nonpositive_interval_not_eligible(day_secs, start_t, end_t, hle):
  %sym_f(Nat.is_lt(start_t, end_t), Arith.nat_lt_false_of_le(start_t, end_t, hle)) :
    {M.pick_bool(_, Nat.is_lt(Nat.mul(day_secs, 90n), Nat.mul(Nat.sub(end_t, start_t), 100n)), M.sentinel_nonpos_result()) == False{} : Bool}
  {==}

law pick_bool_true_elim:
  for a: Bool
  for b: Bool
  for -R: Type
  for h: {M.pick_bool(a, b, False{}) == True{} : Bool}
  ({a == True{} : Bool} -> {b == True{} : Bool} -> R) -> R

def pick_bool_true_elim(a, b, R, h):
  match a:
    case False{}:
      k => Arith.absurd(R, Arith.bool_false_ne_true(h))
    case True{}:
      k => k({==}, h)

# Law 35: sentinel_uptime_monotone_in_end
def Laws.sentinel_uptime_monotone_in_end(day_secs, start_t, e1, e2, hle, helig):
  dup_k(Bool, Nat.is_le(e1, e2), True{},
    {M.sentinel_uptime_eligible(day_secs, start_t, e2) == True{} : Bool}, hle)(h1 => h2 =>
      pick_bool_true_elim(Nat.is_lt(start_t, e1), Nat.is_lt(Nat.mul(day_secs, 90n), Nat.mul(Nat.sub(e1, start_t), 100n)),
        {M.sentinel_uptime_eligible(day_secs, start_t, e2) == True{} : Bool}, helig)(hpos1 => hgt1 =>
          hpos2 = Arith.nat_lt_trans_le(start_t, e1, e2, hpos1, h1)
          hsub = nat_sub_monotone_l(e1, e2, start_t, h2)
          hmul = Arith.nat_mul_le_compat_r(Nat.sub(e1, start_t), Nat.sub(e2, start_t), 100n, hsub)
          hgt2 = Arith.nat_lt_trans_le(Nat.mul(day_secs, 90n), Nat.mul(Nat.sub(e1, start_t), 100n), Nat.mul(Nat.sub(e2, start_t), 100n), hgt1, hmul)
          %sym_t(Nat.is_lt(start_t, e2), hpos2) :
            {M.pick_bool(_, Nat.is_lt(Nat.mul(day_secs, 90n), Nat.mul(Nat.sub(e2, start_t), 100n)), M.sentinel_nonpos_result()) == True{} : Bool}
          hgt2))

# Law 36: sentinel_equal_distribution_conserves_pools
def Laws.sentinel_equal_distribution_conserves_pools(z_tot, q_tot, c):
  match c:
    case 0n:
      (Arith.nat_le_zero(z_tot), (Arith.nat_le_zero(q_tot), ({==}, {==})))
    case 1n+cp:
      (nat_div_mul_le(z_tot, cp),
       (nat_div_mul_le(q_tot, cp),
        ({==}, {==})))

# Law 37: sentinel_revoked_address_cannot_reregister
def Laws.sentinel_revoked_address_cannot_reregister(znn_amt, req_znn):
  {==}

# =============================================================================
# Section 6 Proofs: Stake Duration Weighting & Epoch Share Distribution (Laws 38-43)
# =============================================================================

# Law 38: stake_1_month_weight_equals_amount
def Laws.stake_1_month_weight_equals_amount(amt):
  nat_div_mul_cancel_l(9n, amt)

# Law 39: stake_12_month_weight_21_tenths
def Laws.stake_12_month_weight_21_tenths(amt, k):
  e_rearr = Equal.trans(Nat,
    Nat.mul(21n, Nat.mul(10n, k)),
    Nat.mul(Nat.mul(21n, 10n), k),
    Nat.mul(10n, Nat.mul(21n, k)),
    Equal.sym(Nat, Nat.mul(Nat.mul(21n, 10n), k), Nat.mul(21n, Nat.mul(10n, k)), Arith.mul_assoc(21n, 10n, k)),
    Equal.trans(Nat,
      Nat.mul(Nat.mul(21n, 10n), k),
      Nat.mul(Nat.mul(10n, 21n), k),
      Nat.mul(10n, Nat.mul(21n, k)),
      cong(Nat, Nat, Nat.mul(21n, 10n), Nat.mul(10n, 21n), x => Nat.mul(x, k), Arith.mul_comm(21n, 10n)),
      Arith.mul_assoc(10n, 21n, k)))
  p2 = Equal.trans(Nat,
    Nat.div(Nat.mul(21n, Nat.mul(10n, k)), 10n),
    Nat.div(Nat.mul(10n, Nat.mul(21n, k)), 10n),
    Nat.mul(21n, k),
    cong(Nat, Nat, Nat.mul(21n, Nat.mul(10n, k)), Nat.mul(10n, Nat.mul(21n, k)), x => Nat.div(x, 10n), e_rearr),
    nat_div_mul_cancel_l(9n, Nat.mul(21n, k)))
  ({==}, p2)

# Law 40: stake_weight_monotone_in_months_and_amount
def Laws.stake_weight_monotone_in_months_and_amount(a1, a2, m1, m2, ha, hm):
  h_m = Arith.nat_add_le_compat_l(9n, m1, m2, hm)
  h_mul1 = Arith.nat_mul_le_compat_r(Nat.add(9n, m1), Nat.add(9n, m2), a1, h_m)
  h_mul2 = Arith.nat_mul_le_compat_l(Nat.add(9n, m2), a1, a2, ha)
  nat_div_monotone(
    Nat.mul(Nat.add(9n, m1), a1),
    Nat.mul(Nat.add(9n, m2), a2),
    9n,
    Arith.nat_le_trans(Nat.mul(Nat.add(9n, m1), a1), Nat.mul(Nat.add(9n, m2), a1), Nat.mul(Nat.add(9n, m2), a2), h_mul1, h_mul2))

# Law 41: stake_distribution_conserves_qsr_pool
def Laws.stake_distribution_conserves_qsr_pool(q_tot, ws, sum_w, hws):
  match sum_w hws:
    case 0n _:
      (Arith.nat_le_zero(q_tot), {==})
    case 1n+sp hws1:
      h_sum = sum_stake_div_le(ws, q_tot, sp)
      h_mul = Arith.nat_mul_le_compat_l(q_tot, M.sum_nats(ws), 1n+sp, hws1)
      h_div = nat_div_le_of_le_mul(Nat.mul(q_tot, M.sum_nats(ws)), q_tot, sp, h_mul)
      (Arith.nat_le_trans(M.sum_nats(M.stake_payouts_go(ws, q_tot, 1n+sp)), Nat.div(Nat.mul(q_tot, M.sum_nats(ws)), 1n+sp), q_tot, h_sum, h_div),
       {==})

# Law 42: stake_revoked_before_epoch_earns_zero
def Laws.stake_revoked_before_epoch_earns_zero(w, st, rp, s_ep, e_ep, hle):
  +hi = M.nat_min(e_ep, 1n+rp)
  +lo = M.nat_max(s_ep, st)
  h_hi_le_rev = nat_min_le_r(e_ep, 1n+rp)
  h_hi_le_s = Arith.nat_le_trans(hi, 1n+rp, s_ep, h_hi_le_rev, hle)
  h_hi_le_lo = Arith.nat_le_trans(hi, s_ep, lo, h_hi_le_s, nat_max_ge_l(s_ep, st))
  e_sub0 = nat_sub_zero_of_le(hi, lo, h_hi_le_lo)
  cong(Nat, Nat, Nat.sub(hi, lo), 0n, x => Nat.mul(x, w), e_sub0)

# Law 43: stake_prune_post_dp_vs_pre_dp_when_zero_sum
def Laws.stake_prune_post_dp_vs_pre_dp_when_zero_sum(rp, e_ep, hlt):
  (Arith.bool_and_intro(Nat.is_lt(1n+rp, e_ep), True{}, hlt, {==}),
   (bool_and_false_r(Nat.is_lt(1n+rp, e_ep), False{}, {==}),
    {==}))

# =============================================================================
# Section 7 Proofs: MaxRewardEpochsPerCall = 50 Cap & Update Delays (Laws 44-47)
# =============================================================================

# Law 44: update_height_gap_enforced
def Laws.update_height_gap_enforced(lh, fh, gap):
  (hlt => Arith.nat_le_false_of_lt(fh, Nat.add(lh, gap), hlt),
   hle => hle)

# Law 45: update_epoch_settle_delay_enforced
def Laws.update_epoch_settle_delay_enforced(fts, ets, delay):
  (hlt => Arith.nat_le_false_of_lt(fts, Nat.add(ets, delay), hlt),
   hle => hle)

# Law 46: update_post_dp_capped_at_50_epochs
def Laws.update_post_dp_capped_at_50_epochs(pre_lim, due):
  (nat_min_le_r(due, 50n),
   (nat_min_le_l(due, 50n),
    hge => nat_min_eq_r_of_ge(due, 50n, hge)))

# Law 47: update_progresses_monotonically_without_overshoot
def Laws.update_progresses_monotonically_without_overshoot(lp1, is_dp, pre_lim, due):
  +lim = M.max_epochs_per_call(is_dp, pre_lim)
  (Arith.nat_le_add_r(lp1, M.epochs_settled_in_call(is_dp, pre_lim, due)),
   (Arith.nat_add_le_compat_l(lp1, M.epochs_settled_in_call(is_dp, pre_lim, due), due,
      nat_min_le_l(due, lim)),
    (%sym_t(Nat.is_le(0n, lim), Arith.nat_le_zero(lim)) : {Nat.add(lp1, M.nat_min_step(_, 0n, lim)) == lp1 : Nat}
     Arith.add_zero_r(lp1))))

# =============================================================================
# Section 8 Proofs: Isolated Per-Contract CollectReward & History (Laws 48-53)
# =============================================================================

# Map lemmas for DepRec and HistRec
law dep_get_znn_remove_eq:
  for ds: List<&2, M.DepRec>
  for +a: Nat
  {M.dep_get_znn(M.dep_remove(ds, a), a) == 0n : Nat}

law dep_get_znn_remove_step:
  for hit: Bool
  for +k: Nat
  for z: Nat
  for q: Nat
  for +rest: List<&2, M.DepRec>
  for +a: Nat
  for hhit: {Nat.is_eq(k, a) == hit : Bool}
  for ih: {M.dep_get_znn(M.dep_remove(rest, a), a) == 0n : Nat}
  {M.dep_get_znn(M.dep_remove_keep(hit, M.DRec{k, z, q}, M.dep_remove(rest, a)), a) == 0n : Nat}

def dep_get_znn_remove_step(hit, k, z, q, rest, a, hhit, ih):
  match hit hhit:
    case True{} _:
      ih
    case False{} hf:
      %sym_f(Nat.is_eq(k, a), hf) : {M.pick_nat(_, z, M.dep_get_znn(M.dep_remove(rest, a), a)) == 0n : Nat}
      ih

def dep_get_znn_remove_eq(ds, a):
  match ds:
    case Nil{}:
      {==}
    case M.DRec{+k, +z, +q} <> +rest:
      dep_get_znn_remove_step(Nat.is_eq(k, a), k, z, q, rest, a, {==}, dep_get_znn_remove_eq(rest, a))

law dep_get_qsr_remove_eq:
  for ds: List<&2, M.DepRec>
  for +a: Nat
  {M.dep_get_qsr(M.dep_remove(ds, a), a) == 0n : Nat}

law dep_get_qsr_remove_step:
  for hit: Bool
  for +k: Nat
  for z: Nat
  for q: Nat
  for +rest: List<&2, M.DepRec>
  for +a: Nat
  for hhit: {Nat.is_eq(k, a) == hit : Bool}
  for ih: {M.dep_get_qsr(M.dep_remove(rest, a), a) == 0n : Nat}
  {M.dep_get_qsr(M.dep_remove_keep(hit, M.DRec{k, z, q}, M.dep_remove(rest, a)), a) == 0n : Nat}

def dep_get_qsr_remove_step(hit, k, z, q, rest, a, hhit, ih):
  match hit hhit:
    case True{} _:
      ih
    case False{} hf:
      %sym_f(Nat.is_eq(k, a), hf) : {M.pick_nat(_, q, M.dep_get_qsr(M.dep_remove(rest, a), a)) == 0n : Nat}
      ih

def dep_get_qsr_remove_eq(ds, a):
  match ds:
    case Nil{}:
      {==}
    case M.DRec{+k, +z, +q} <> +rest:
      dep_get_qsr_remove_step(Nat.is_eq(k, a), k, z, q, rest, a, {==}, dep_get_qsr_remove_eq(rest, a))

law dep_get_znn_remove_ne:
  for ds: List<&2, M.DepRec>
  for +a1: Nat
  for +a2: Nat
  for hne: {Nat.is_eq(a1, a2) == False{} : Bool}
  {M.dep_get_znn(M.dep_remove(ds, a1), a2) == M.dep_get_znn(ds, a2) : Nat}

law dep_get_znn_remove_ne_step:
  for hit: Bool
  for +k: Nat
  for +z: Nat
  for q: Nat
  for +rest: List<&2, M.DepRec>
  for +a1: Nat
  for +a2: Nat
  for hhit: {Nat.is_eq(k, a1) == hit : Bool}
  for hne: {Nat.is_eq(a1, a2) == False{} : Bool}
  for ih: {M.dep_get_znn(M.dep_remove(rest, a1), a2) == M.dep_get_znn(rest, a2) : Nat}
  {M.dep_get_znn(M.dep_remove_keep(hit, M.DRec{k, z, q}, M.dep_remove(rest, a1)), a2) ==
   M.pick_nat(Nat.is_eq(k, a2), z, M.dep_get_znn(rest, a2)) : Nat}

def dep_get_znn_remove_ne_step(hit, k, z, q, rest, a1, a2, hhit, hne, ih):
  match hit hhit:
    case True{} ht:
      eq_ka1 = Arith.nat_eq_to_equal(k, a1, ht)
      hne_k = Equal.trans(Bool, Nat.is_eq(k, a2), Nat.is_eq(a1, a2), False{},
        cong(Nat, Bool, k, a1, x => Nat.is_eq(x, a2), eq_ka1), hne)
      %sym_f(Nat.is_eq(k, a2), hne_k) : {M.dep_get_znn(M.dep_remove(rest, a1), a2) == M.pick_nat(_, z, M.dep_get_znn(rest, a2)) : Nat}
      ih
    case False{} _:
      cong(Nat, Nat, M.dep_get_znn(M.dep_remove(rest, a1), a2), M.dep_get_znn(rest, a2), x => M.pick_nat(Nat.is_eq(k, a2), z, x), ih)

def dep_get_znn_remove_ne(ds, a1, a2, hne):
  match ds:
    case Nil{}:
      {==}
    case M.DRec{+k, +z, +q} <> +rest:
      dup_k(Bool, Nat.is_eq(a1, a2), False{},
        {M.dep_get_znn(M.dep_remove_keep(Nat.is_eq(k, a1), M.DRec{k, z, q}, M.dep_remove(rest, a1)), a2) ==
         M.pick_nat(Nat.is_eq(k, a2), z, M.dep_get_znn(rest, a2)) : Nat}, hne)(h1 => h2 =>
          dep_get_znn_remove_ne_step(Nat.is_eq(k, a1), k, z, q, rest, a1, a2, {==}, h1, dep_get_znn_remove_ne(rest, a1, a2, h2)))

law dep_get_qsr_remove_ne:
  for ds: List<&2, M.DepRec>
  for +a1: Nat
  for +a2: Nat
  for hne: {Nat.is_eq(a1, a2) == False{} : Bool}
  {M.dep_get_qsr(M.dep_remove(ds, a1), a2) == M.dep_get_qsr(ds, a2) : Nat}

law dep_get_qsr_remove_ne_step:
  for hit: Bool
  for +k: Nat
  for z: Nat
  for +q: Nat
  for +rest: List<&2, M.DepRec>
  for +a1: Nat
  for +a2: Nat
  for hhit: {Nat.is_eq(k, a1) == hit : Bool}
  for hne: {Nat.is_eq(a1, a2) == False{} : Bool}
  for ih: {M.dep_get_qsr(M.dep_remove(rest, a1), a2) == M.dep_get_qsr(rest, a2) : Nat}
  {M.dep_get_qsr(M.dep_remove_keep(hit, M.DRec{k, z, q}, M.dep_remove(rest, a1)), a2) ==
   M.pick_nat(Nat.is_eq(k, a2), q, M.dep_get_qsr(rest, a2)) : Nat}

def dep_get_qsr_remove_ne_step(hit, k, z, q, rest, a1, a2, hhit, hne, ih):
  match hit hhit:
    case True{} ht:
      eq_ka1 = Arith.nat_eq_to_equal(k, a1, ht)
      hne_k = Equal.trans(Bool, Nat.is_eq(k, a2), Nat.is_eq(a1, a2), False{},
        cong(Nat, Bool, k, a1, x => Nat.is_eq(x, a2), eq_ka1), hne)
      %sym_f(Nat.is_eq(k, a2), hne_k) : {M.dep_get_qsr(M.dep_remove(rest, a1), a2) == M.pick_nat(_, q, M.dep_get_qsr(rest, a2)) : Nat}
      ih
    case False{} _:
      cong(Nat, Nat, M.dep_get_qsr(M.dep_remove(rest, a1), a2), M.dep_get_qsr(rest, a2), x => M.pick_nat(Nat.is_eq(k, a2), q, x), ih)

def dep_get_qsr_remove_ne(ds, a1, a2, hne):
  match ds:
    case Nil{}:
      {==}
    case M.DRec{+k, +z, +q} <> +rest:
      dup_k(Bool, Nat.is_eq(a1, a2), False{},
        {M.dep_get_qsr(M.dep_remove_keep(Nat.is_eq(k, a1), M.DRec{k, z, q}, M.dep_remove(rest, a1)), a2) ==
         M.pick_nat(Nat.is_eq(k, a2), q, M.dep_get_qsr(rest, a2)) : Nat}, hne)(h1 => h2 =>
          dep_get_qsr_remove_ne_step(Nat.is_eq(k, a1), k, z, q, rest, a1, a2, {==}, h1, dep_get_qsr_remove_ne(rest, a1, a2, h2)))

law get_set_ledger_eq:
  for sys: M.RewardsSys
  for cid: M.ContractId
  for led: M.ContractLedger
  {M.get_ledger(M.set_ledger(sys, cid, led), cid) == led : M.ContractLedger}

def get_set_ledger_eq(sys, cid, led):
  match sys cid:
    case M.RSys{_, _, _} M.CPillar{}:
      {==}
    case M.RSys{_, _, _} M.CSentinel{}:
      {==}
    case M.RSys{_, _, _} M.CStake{}:
      {==}

law get_set_ledger_ne:
  for sys: M.RewardsSys
  for c1: M.ContractId
  for c2: M.ContractId
  for led: M.ContractLedger
  for hne: {M.cid_eq(c1, c2) == False{} : Bool}
  {M.get_ledger(M.set_ledger(sys, c1, led), c2) == M.get_ledger(sys, c2) : M.ContractLedger}

def get_set_ledger_ne(sys, c1, c2, led, hne):
  match sys c1 c2 hne:
    case M.RSys{_, _, _} M.CPillar{} M.CPillar{} e:
      Arith.absurd({led == M.get_ledger(sys, M.CPillar{}) : M.ContractLedger}, Arith.bool_true_ne_false(e))
    case M.RSys{_, _, _} M.CPillar{} M.CSentinel{} _:
      {==}
    case M.RSys{_, _, _} M.CPillar{} M.CStake{} _:
      {==}
    case M.RSys{_, _, _} M.CSentinel{} M.CPillar{} _:
      {==}
    case M.RSys{_, _, _} M.CSentinel{} M.CSentinel{} e:
      Arith.absurd({led == M.get_ledger(sys, M.CSentinel{}) : M.ContractLedger}, Arith.bool_true_ne_false(e))
    case M.RSys{_, _, _} M.CSentinel{} M.CStake{} _:
      {==}
    case M.RSys{_, _, _} M.CStake{} M.CPillar{} _:
      {==}
    case M.RSys{_, _, _} M.CStake{} M.CSentinel{} _:
      {==}
    case M.RSys{_, _, _} M.CStake{} M.CStake{} e:
      Arith.absurd({led == M.get_ledger(sys, M.CStake{}) : M.ContractLedger}, Arith.bool_true_ne_false(e))

# Law 48: collect_reward_pays_once_then_refuses
law collect_twice_step:
  for has_any: Bool
  for +sys: M.RewardsSys
  for +cid: M.ContractId
  for +ds: List<&2, M.DepRec>
  for +hs: List<&2, M.HistRec>
  for +addr: Nat
  for +z: Nat
  for +q: Nat
  for h_led: {M.get_ledger(sys, cid) == M.CLed{ds, hs} : M.ContractLedger}
  for h_z: {M.dep_get_znn(ds, addr) == z : Nat}
  for h_q: {M.dep_get_qsr(ds, addr) == q : Nat}
  for h_any: {Bool.or(Nat.is_gt(z, 0n), Nat.is_gt(q, 0n)) == has_any : Bool}
  {M.cres_ok(M.collect_reward(M.cres_sys(M.collect_step(has_any, sys, cid, ds, hs, addr, z, q)), cid, addr)) == False{} : Bool}
  & {M.cres_znn(M.collect_reward(M.cres_sys(M.collect_step(has_any, sys, cid, ds, hs, addr, z, q)), cid, addr)) == 0n : Nat}
  & {M.cres_qsr(M.collect_reward(M.cres_sys(M.collect_step(has_any, sys, cid, ds, hs, addr, z, q)), cid, addr)) == 0n : Nat}

def collect_twice_step(has_any, sys, cid, ds, hs, addr, z, q, h_led, h_z, h_q, h_any):
  match has_any h_any:
    case False{} hf:
      +sys1 = sys
      e_l = h_led
      %Equal.sym(M.ContractLedger, M.get_ledger(sys, cid), M.CLed{ds, hs}, e_l) : {
        M.cres_ok(M.collect_step(Bool.or(Nat.is_gt(M.dep_get_znn(M.led_deps(_), addr), 0n), Nat.is_gt(M.dep_get_qsr(M.led_deps(_), addr), 0n)),
          sys, cid, M.led_deps(_), M.led_hist(_), addr, M.dep_get_znn(M.led_deps(_), addr), M.dep_get_qsr(M.led_deps(_), addr))) == False{} : Bool}
        & {M.cres_znn(M.collect_step(Bool.or(Nat.is_gt(M.dep_get_znn(M.led_deps(_), addr), 0n), Nat.is_gt(M.dep_get_qsr(M.led_deps(_), addr), 0n)),
          sys, cid, M.led_deps(_), M.led_hist(_), addr, M.dep_get_znn(M.led_deps(_), addr), M.dep_get_qsr(M.led_deps(_), addr))) == 0n : Nat}
        & {M.cres_qsr(M.collect_step(Bool.or(Nat.is_gt(M.dep_get_znn(M.led_deps(_), addr), 0n), Nat.is_gt(M.dep_get_qsr(M.led_deps(_), addr), 0n)),
          sys, cid, M.led_deps(_), M.led_hist(_), addr, M.dep_get_znn(M.led_deps(_), addr), M.dep_get_qsr(M.led_deps(_), addr))) == 0n : Nat}
      %Equal.sym(Nat, M.dep_get_znn(ds, addr), z, h_z) : {
        M.cres_ok(M.collect_step(Bool.or(Nat.is_gt(_, 0n), Nat.is_gt(M.dep_get_qsr(ds, addr), 0n)), sys, cid, ds, hs, addr, _, M.dep_get_qsr(ds, addr))) == False{} : Bool}
        & {M.cres_znn(M.collect_step(Bool.or(Nat.is_gt(_, 0n), Nat.is_gt(M.dep_get_qsr(ds, addr), 0n)), sys, cid, ds, hs, addr, _, M.dep_get_qsr(ds, addr))) == 0n : Nat}
        & {M.cres_qsr(M.collect_step(Bool.or(Nat.is_gt(_, 0n), Nat.is_gt(M.dep_get_qsr(ds, addr), 0n)), sys, cid, ds, hs, addr, _, M.dep_get_qsr(ds, addr))) == 0n : Nat}
      %Equal.sym(Nat, M.dep_get_qsr(ds, addr), q, h_q) : {
        M.cres_ok(M.collect_step(Bool.or(Nat.is_gt(z, 0n), Nat.is_gt(_, 0n)), sys, cid, ds, hs, addr, z, _)) == False{} : Bool}
        & {M.cres_znn(M.collect_step(Bool.or(Nat.is_gt(z, 0n), Nat.is_gt(_, 0n)), sys, cid, ds, hs, addr, z, _)) == 0n : Nat}
        & {M.cres_qsr(M.collect_step(Bool.or(Nat.is_gt(z, 0n), Nat.is_gt(_, 0n)), sys, cid, ds, hs, addr, z, _)) == 0n : Nat}
      %sym_f(Bool.or(Nat.is_gt(z, 0n), Nat.is_gt(q, 0n)), hf) : {
        M.cres_ok(M.collect_step(_, sys, cid, ds, hs, addr, z, q)) == False{} : Bool}
        & {M.cres_znn(M.collect_step(_, sys, cid, ds, hs, addr, z, q)) == 0n : Nat}
        & {M.cres_qsr(M.collect_step(_, sys, cid, ds, hs, addr, z, q)) == 0n : Nat}
      ({==}, ({==}, {==}))
    case True{} _:
      +ds1 = M.dep_remove(ds, addr)
      +led1 = {M.CLed{ds1, hs} : M.ContractLedger}
      +sys1 = M.set_ledger(sys, cid, led1)
      e_gl = get_set_ledger_eq(sys, cid, led1)
      e_z0 = dep_get_znn_remove_eq(ds, addr)
      e_q0 = dep_get_qsr_remove_eq(ds, addr)
      %Equal.sym(M.ContractLedger, M.get_ledger(sys1, cid), led1, e_gl) : {
        M.cres_ok(M.collect_step(Bool.or(Nat.is_gt(M.dep_get_znn(M.led_deps(_), addr), 0n), Nat.is_gt(M.dep_get_qsr(M.led_deps(_), addr), 0n)),
          sys1, cid, M.led_deps(_), M.led_hist(_), addr, M.dep_get_znn(M.led_deps(_), addr), M.dep_get_qsr(M.led_deps(_), addr))) == False{} : Bool}
        & {M.cres_znn(M.collect_step(Bool.or(Nat.is_gt(M.dep_get_znn(M.led_deps(_), addr), 0n), Nat.is_gt(M.dep_get_qsr(M.led_deps(_), addr), 0n)),
          sys1, cid, M.led_deps(_), M.led_hist(_), addr, M.dep_get_znn(M.led_deps(_), addr), M.dep_get_qsr(M.led_deps(_), addr))) == 0n : Nat}
        & {M.cres_qsr(M.collect_step(Bool.or(Nat.is_gt(M.dep_get_znn(M.led_deps(_), addr), 0n), Nat.is_gt(M.dep_get_qsr(M.led_deps(_), addr), 0n)),
          sys1, cid, M.led_deps(_), M.led_hist(_), addr, M.dep_get_znn(M.led_deps(_), addr), M.dep_get_qsr(M.led_deps(_), addr))) == 0n : Nat}
      %Equal.sym(Nat, M.dep_get_znn(ds1, addr), 0n, e_z0) : {
        M.cres_ok(M.collect_step(Bool.or(Nat.is_gt(_, 0n), Nat.is_gt(M.dep_get_qsr(ds1, addr), 0n)), sys1, cid, ds1, hs, addr, _, M.dep_get_qsr(ds1, addr))) == False{} : Bool}
        & {M.cres_znn(M.collect_step(Bool.or(Nat.is_gt(_, 0n), Nat.is_gt(M.dep_get_qsr(ds1, addr), 0n)), sys1, cid, ds1, hs, addr, _, M.dep_get_qsr(ds1, addr))) == 0n : Nat}
        & {M.cres_qsr(M.collect_step(Bool.or(Nat.is_gt(_, 0n), Nat.is_gt(M.dep_get_qsr(ds1, addr), 0n)), sys1, cid, ds1, hs, addr, _, M.dep_get_qsr(ds1, addr))) == 0n : Nat}
      %Equal.sym(Nat, M.dep_get_qsr(ds1, addr), 0n, e_q0) : {
        M.cres_ok(M.collect_step(Bool.or(False{}, Nat.is_gt(_, 0n)), sys1, cid, ds1, hs, addr, 0n, _)) == False{} : Bool}
        & {M.cres_znn(M.collect_step(Bool.or(False{}, Nat.is_gt(_, 0n)), sys1, cid, ds1, hs, addr, 0n, _)) == 0n : Nat}
        & {M.cres_qsr(M.collect_step(Bool.or(False{}, Nat.is_gt(_, 0n)), sys1, cid, ds1, hs, addr, 0n, _)) == 0n : Nat}
      ({==}, ({==}, {==}))

law ledger_eta:
  for l: M.ContractLedger
  {l == M.CLed{M.led_deps(l), M.led_hist(l)} : M.ContractLedger}

def ledger_eta(l):
  match l:
    case M.CLed{_, _}:
      {==}

def Laws.collect_reward_pays_once_then_refuses(sys, cid, addr):
  +led = M.get_ledger(sys, cid)
  +ds = M.led_deps(led)
  +hs = M.led_hist(led)
  +z = M.dep_get_znn(ds, addr)
  +q = M.dep_get_qsr(ds, addr)
  collect_twice_step(Bool.or(Nat.is_gt(z, 0n), Nat.is_gt(q, 0n)), sys, cid, ds, hs, addr, z, q,
    ledger_eta(led), {==}, {==}, {==})

# Law 49: collect_reward_empty_refused
def Laws.collect_reward_empty_refused(sys, cid, addr, hz, hq):
  +led = M.get_ledger(sys, cid)
  +ds = M.led_deps(led)
  +hs = M.led_hist(led)
  %Equal.sym(Nat, M.dep_get_znn(ds, addr), 0n, hz) : {
    M.cres_ok(M.collect_step(Bool.or(Nat.is_gt(_, 0n), Nat.is_gt(M.dep_get_qsr(ds, addr), 0n)), sys, cid, ds, hs, addr, _, M.dep_get_qsr(ds, addr))) == False{} : Bool}
    & {M.cres_sys(M.collect_step(Bool.or(Nat.is_gt(_, 0n), Nat.is_gt(M.dep_get_qsr(ds, addr), 0n)), sys, cid, ds, hs, addr, _, M.dep_get_qsr(ds, addr))) == sys : M.RewardsSys}
  %Equal.sym(Nat, M.dep_get_qsr(ds, addr), 0n, hq) : {
    M.cres_ok(M.collect_step(Bool.or(False{}, Nat.is_gt(_, 0n)), sys, cid, ds, hs, addr, 0n, _)) == False{} : Bool}
    & {M.cres_sys(M.collect_step(Bool.or(False{}, Nat.is_gt(_, 0n)), sys, cid, ds, hs, addr, 0n, _)) == sys : M.RewardsSys}
  ({==}, {==})

# Law 50: collect_reward_isolated_across_contracts
law collect_iso_c_step:
  for has_any: Bool
  for +sys: M.RewardsSys
  for +c1: M.ContractId
  for +c2: M.ContractId
  for +ds: List<&2, M.DepRec>
  for +hs: List<&2, M.HistRec>
  for +a1: Nat
  for +z: Nat
  for +q: Nat
  for hne: {M.cid_eq(c1, c2) == False{} : Bool}
  {M.get_ledger(M.cres_sys(M.collect_step(has_any, sys, c1, ds, hs, a1, z, q)), c2) == M.get_ledger(sys, c2) : M.ContractLedger}

def collect_iso_c_step(has_any, sys, c1, c2, ds, hs, a1, z, q, hne):
  match has_any:
    case False{}:
      {==}
    case True{}:
      get_set_ledger_ne(sys, c1, c2, M.CLed{M.collect_remove_if(M.collect_deletes_deposit(), ds, a1), hs}, hne)

law collect_iso_az_step:
  for has_any: Bool
  for +sys: M.RewardsSys
  for +c1: M.ContractId
  for +ds: List<&2, M.DepRec>
  for +hs: List<&2, M.HistRec>
  for +a1: Nat
  for +a2: Nat
  for +z: Nat
  for +q: Nat
  for h_ds: {M.led_deps(M.get_ledger(sys, c1)) == ds : List<&2, M.DepRec>}
  for hne: {Nat.is_eq(a1, a2) == False{} : Bool}
  {M.dep_get_znn(M.led_deps(M.get_ledger(M.cres_sys(M.collect_step(has_any, sys, c1, ds, hs, a1, z, q)), c1)), a2) ==
   M.dep_get_znn(M.led_deps(M.get_ledger(sys, c1)), a2) : Nat}

def collect_iso_az_step(has_any, sys, c1, ds, hs, a1, a2, z, q, h_ds, hne):
  match has_any:
    case False{}:
      {==}
    case True{}:
      +led1 = {M.CLed{M.dep_remove(ds, a1), hs} : M.ContractLedger}
      Equal.trans(Nat,
        M.dep_get_znn(M.led_deps(M.get_ledger(M.set_ledger(sys, c1, led1), c1)), a2),
        M.dep_get_znn(M.dep_remove(ds, a1), a2),
        M.dep_get_znn(M.led_deps(M.get_ledger(sys, c1)), a2),
        cong(M.ContractLedger, Nat, M.get_ledger(M.set_ledger(sys, c1, led1), c1), led1, l => M.dep_get_znn(M.led_deps(l), a2),
          get_set_ledger_eq(sys, c1, led1)),
        Equal.trans(Nat,
          M.dep_get_znn(M.dep_remove(ds, a1), a2),
          M.dep_get_znn(ds, a2),
          M.dep_get_znn(M.led_deps(M.get_ledger(sys, c1)), a2),
          dep_get_znn_remove_ne(ds, a1, a2, hne),
          cong(List<&2, M.DepRec>, Nat, ds, M.led_deps(M.get_ledger(sys, c1)), d => M.dep_get_znn(d, a2),
            Equal.sym(List<&2, M.DepRec>, M.led_deps(M.get_ledger(sys, c1)), ds, h_ds))))

law collect_iso_aq_step:
  for has_any: Bool
  for +sys: M.RewardsSys
  for +c1: M.ContractId
  for +ds: List<&2, M.DepRec>
  for +hs: List<&2, M.HistRec>
  for +a1: Nat
  for +a2: Nat
  for +z: Nat
  for +q: Nat
  for h_ds: {M.led_deps(M.get_ledger(sys, c1)) == ds : List<&2, M.DepRec>}
  for hne: {Nat.is_eq(a1, a2) == False{} : Bool}
  {M.dep_get_qsr(M.led_deps(M.get_ledger(M.cres_sys(M.collect_step(has_any, sys, c1, ds, hs, a1, z, q)), c1)), a2) ==
   M.dep_get_qsr(M.led_deps(M.get_ledger(sys, c1)), a2) : Nat}

def collect_iso_aq_step(has_any, sys, c1, ds, hs, a1, a2, z, q, h_ds, hne):
  match has_any:
    case False{}:
      {==}
    case True{}:
      +led1 = {M.CLed{M.dep_remove(ds, a1), hs} : M.ContractLedger}
      Equal.trans(Nat,
        M.dep_get_qsr(M.led_deps(M.get_ledger(M.set_ledger(sys, c1, led1), c1)), a2),
        M.dep_get_qsr(M.dep_remove(ds, a1), a2),
        M.dep_get_qsr(M.led_deps(M.get_ledger(sys, c1)), a2),
        cong(M.ContractLedger, Nat, M.get_ledger(M.set_ledger(sys, c1, led1), c1), led1, l => M.dep_get_qsr(M.led_deps(l), a2),
          get_set_ledger_eq(sys, c1, led1)),
        Equal.trans(Nat,
          M.dep_get_qsr(M.dep_remove(ds, a1), a2),
          M.dep_get_qsr(ds, a2),
          M.dep_get_qsr(M.led_deps(M.get_ledger(sys, c1)), a2),
          dep_get_qsr_remove_ne(ds, a1, a2, hne),
          cong(List<&2, M.DepRec>, Nat, ds, M.led_deps(M.get_ledger(sys, c1)), d => M.dep_get_qsr(d, a2),
            Equal.sym(List<&2, M.DepRec>, M.led_deps(M.get_ledger(sys, c1)), ds, h_ds))))

def Laws.collect_reward_isolated_across_contracts(sys, c1, c2, a1, a2):
  +led = M.get_ledger(sys, c1)
  +ds = M.led_deps(led)
  +hs = M.led_hist(led)
  +z = M.dep_get_znn(ds, a1)
  +q = M.dep_get_qsr(ds, a1)
  +ha = Bool.or(Nat.is_gt(z, 0n), Nat.is_gt(q, 0n))
  (hne => collect_iso_c_step(ha, sys, c1, c2, ds, hs, a1, z, q, hne),
   (hne => collect_iso_az_step(ha, sys, c1, ds, hs, a1, a2, z, q, {==}, hne),
    hne => collect_iso_aq_step(ha, sys, c1, ds, hs, a1, a2, z, q, {==}, hne)))

# Law 51: add_reward_isolated_and_accumulates_exact
law pick_bool_same_true:
  for b: Bool
  {M.pick_bool(b, True{}, True{}) == True{} : Bool}

def pick_bool_same_true(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

law ledger_add_has:
  for led: M.ContractLedger
  for +ep: Nat
  for +addr: Nat
  for +z: Nat
  for +q: Nat
  {M.dep_has(M.led_deps(M.ledger_add_reward(led, ep, addr, z, q)), addr) == True{} : Bool}

def ledger_add_has(led, ep, addr, z, q):
  match led:
    case M.CLed{+ds, hs}:
      +nz = Nat.add(M.dep_get_znn(ds, addr), z)
      +nq = Nat.add(M.dep_get_qsr(ds, addr), q)
      +isz = Bool.and(Nat.is_eq(z, 0n), Nat.is_eq(q, 0n))
      %sym_t(M.pick_bool(isz, M.add_reward_writes_zero_entry(), True{}), pick_bool_same_true(isz)) :
        {M.dep_has(M.dep_add_step(_, ds, addr, nz, nq), addr) == True{} : Bool}
      bool_or_true_l(Nat.is_eq(addr, addr), M.dep_has(M.dep_remove(ds, addr), addr), Arith.nat_eq_refl(addr))

law ledger_add_znn:
  for led: M.ContractLedger
  for +ep: Nat
  for +addr: Nat
  for +z: Nat
  for +q: Nat
  {M.dep_get_znn(M.led_deps(M.ledger_add_reward(led, ep, addr, z, q)), addr) == Nat.add(M.dep_get_znn(M.led_deps(led), addr), z) : Nat}

def ledger_add_znn(led, ep, addr, z, q):
  match led:
    case M.CLed{+ds, hs}:
      +nz = Nat.add(M.dep_get_znn(ds, addr), z)
      +nq = Nat.add(M.dep_get_qsr(ds, addr), q)
      +isz = Bool.and(Nat.is_eq(z, 0n), Nat.is_eq(q, 0n))
      %sym_t(M.pick_bool(isz, M.add_reward_writes_zero_entry(), True{}), pick_bool_same_true(isz)) :
        {M.dep_get_znn(M.dep_add_step(_, ds, addr, nz, nq), addr) == nz : Nat}
      %sym_t(Nat.is_eq(addr, addr), Arith.nat_eq_refl(addr)) :
        {M.pick_nat(_, nz, M.dep_get_znn(M.dep_remove(ds, addr), addr)) == nz : Nat}
      {==}

law ledger_add_qsr:
  for led: M.ContractLedger
  for +ep: Nat
  for +addr: Nat
  for +z: Nat
  for +q: Nat
  {M.dep_get_qsr(M.led_deps(M.ledger_add_reward(led, ep, addr, z, q)), addr) == Nat.add(M.dep_get_qsr(M.led_deps(led), addr), q) : Nat}

def ledger_add_qsr(led, ep, addr, z, q):
  match led:
    case M.CLed{+ds, hs}:
      +nz = Nat.add(M.dep_get_znn(ds, addr), z)
      +nq = Nat.add(M.dep_get_qsr(ds, addr), q)
      +isz = Bool.and(Nat.is_eq(z, 0n), Nat.is_eq(q, 0n))
      %sym_t(M.pick_bool(isz, M.add_reward_writes_zero_entry(), True{}), pick_bool_same_true(isz)) :
        {M.dep_get_qsr(M.dep_add_step(_, ds, addr, nz, nq), addr) == nq : Nat}
      %sym_t(Nat.is_eq(addr, addr), Arith.nat_eq_refl(addr)) :
        {M.pick_nat(_, nq, M.dep_get_qsr(M.dep_remove(ds, addr), addr)) == nq : Nat}
      {==}

law ledger_add_hznn:
  for led: M.ContractLedger
  for +ep: Nat
  for +addr: Nat
  for +z: Nat
  for +q: Nat
  {M.hist_get_znn(M.led_hist(M.ledger_add_reward(led, ep, addr, z, q)), addr, ep) == Nat.add(M.hist_get_znn(M.led_hist(led), addr, ep), z) : Nat}

def ledger_add_hznn(led, ep, addr, z, q):
  match led:
    case M.CLed{ds, +hs}:
      +hz = Nat.add(M.hist_get_znn(hs, addr, ep), z)
      e_he = Arith.bool_and_intro(Nat.is_eq(addr, addr), Nat.is_eq(ep, ep), Arith.nat_eq_refl(addr), Arith.nat_eq_refl(ep))
      %sym_t(M.hist_key_eq(addr, ep, addr, ep), e_he) :
        {M.pick_nat(_, hz, M.hist_get_znn(M.hist_remove(hs, addr, ep), addr, ep)) == hz : Nat}
      {==}

law ledger_add_hqsr:
  for led: M.ContractLedger
  for +ep: Nat
  for +addr: Nat
  for +z: Nat
  for +q: Nat
  {M.hist_get_qsr(M.led_hist(M.ledger_add_reward(led, ep, addr, z, q)), addr, ep) == Nat.add(M.hist_get_qsr(M.led_hist(led), addr, ep), q) : Nat}

def ledger_add_hqsr(led, ep, addr, z, q):
  match led:
    case M.CLed{ds, +hs}:
      +hq = Nat.add(M.hist_get_qsr(hs, addr, ep), q)
      e_he = Arith.bool_and_intro(Nat.is_eq(addr, addr), Nat.is_eq(ep, ep), Arith.nat_eq_refl(addr), Arith.nat_eq_refl(ep))
      %sym_t(M.hist_key_eq(addr, ep, addr, ep), e_he) :
        {M.pick_nat(_, hq, M.hist_get_qsr(M.hist_remove(hs, addr, ep), addr, ep)) == hq : Nat}
      {==}

def Laws.add_reward_isolated_and_accumulates_exact(sys, cid, c2, ep, addr, z, q):
  +led1 = M.ledger_add_reward(M.get_ledger(sys, cid), ep, addr, z, q)
  +sys1 = M.set_ledger(sys, cid, led1)
  (Equal.trans(Bool, M.dep_has(M.led_deps(M.get_ledger(sys1, cid)), addr), M.dep_has(M.led_deps(led1), addr), True{},
     cong(M.ContractLedger, Bool, M.get_ledger(sys1, cid), led1, l => M.dep_has(M.led_deps(l), addr), get_set_ledger_eq(sys, cid, led1)),
     ledger_add_has(M.get_ledger(sys, cid), ep, addr, z, q)),
   (Equal.trans(Nat, M.dep_get_znn(M.led_deps(M.get_ledger(sys1, cid)), addr), M.dep_get_znn(M.led_deps(led1), addr),
      Nat.add(M.dep_get_znn(M.led_deps(M.get_ledger(sys, cid)), addr), z),
      cong(M.ContractLedger, Nat, M.get_ledger(sys1, cid), led1, l => M.dep_get_znn(M.led_deps(l), addr), get_set_ledger_eq(sys, cid, led1)),
      ledger_add_znn(M.get_ledger(sys, cid), ep, addr, z, q)),
    (Equal.trans(Nat, M.dep_get_qsr(M.led_deps(M.get_ledger(sys1, cid)), addr), M.dep_get_qsr(M.led_deps(led1), addr),
       Nat.add(M.dep_get_qsr(M.led_deps(M.get_ledger(sys, cid)), addr), q),
       cong(M.ContractLedger, Nat, M.get_ledger(sys1, cid), led1, l => M.dep_get_qsr(M.led_deps(l), addr), get_set_ledger_eq(sys, cid, led1)),
       ledger_add_qsr(M.get_ledger(sys, cid), ep, addr, z, q)),
     (Equal.trans(Nat, M.hist_get_znn(M.led_hist(M.get_ledger(sys1, cid)), addr, ep), M.hist_get_znn(M.led_hist(led1), addr, ep),
        Nat.add(M.hist_get_znn(M.led_hist(M.get_ledger(sys, cid)), addr, ep), z),
        cong(M.ContractLedger, Nat, M.get_ledger(sys1, cid), led1, l => M.hist_get_znn(M.led_hist(l), addr, ep), get_set_ledger_eq(sys, cid, led1)),
        ledger_add_hznn(M.get_ledger(sys, cid), ep, addr, z, q)),
      (Equal.trans(Nat, M.hist_get_qsr(M.led_hist(M.get_ledger(sys1, cid)), addr, ep), M.hist_get_qsr(M.led_hist(led1), addr, ep),
         Nat.add(M.hist_get_qsr(M.led_hist(M.get_ledger(sys, cid)), addr, ep), q),
         cong(M.ContractLedger, Nat, M.get_ledger(sys1, cid), led1, l => M.hist_get_qsr(M.led_hist(l), addr, ep), get_set_ledger_eq(sys, cid, led1)),
         ledger_add_hqsr(M.get_ledger(sys, cid), ep, addr, z, q)),
       hne => get_set_ledger_ne(sys, cid, c2, led1, hne))))))

# Law 52: collect_reward_preserves_history_and_conserves_total
law dep_remove_absent_id:
  for ds: List<&2, M.DepRec>
  for +a: Nat
  for habs: {M.dep_has(ds, a) == False{} : Bool}
  {M.dep_remove(ds, a) == ds : List<&2, M.DepRec>}

def dep_remove_absent_id(ds, a, habs):
  match ds:
    case Nil{}:
      {==}
    case M.DRec{+k, +z, +q} <> +rest:
      or_false_k(Nat.is_eq(k, a), M.dep_has(rest, a),
        {M.dep_remove_keep(Nat.is_eq(k, a), M.DRec{k, z, q}, M.dep_remove(rest, a)) == M.DRec{k, z, q} <> rest : List<&2, M.DepRec>}, habs)(hne => hr =>
          %sym_f(Nat.is_eq(k, a), hne) : {M.dep_remove_keep(_, M.DRec{k, z, q}, M.dep_remove(rest, a)) == M.DRec{k, z, q} <> rest : List<&2, M.DepRec>}
          cong(List<&2, M.DepRec>, List<&2, M.DepRec>, M.dep_remove(rest, a), rest, rs => M.DRec{k, z, q} <> rs, dep_remove_absent_id(rest, a, hr)))

law bool_not_true_to_false:
  for b: Bool
  for h: {Bool.not(b) == True{} : Bool}
  {b == False{} : Bool}

def bool_not_true_to_false(b, h):
  match b h:
    case False{} _:
      {==}
    case True{} e:
      Arith.absurd({True{} == False{} : Bool}, Arith.bool_false_ne_true(e))

law dep_total_znn_remove_step:
  for hit: Bool
  for +k: Nat
  for +z: Nat
  for +q: Nat
  for +rest: List<&2, M.DepRec>
  for +a: Nat
  for hhit: {Nat.is_eq(k, a) == hit : Bool}
  for habs_k: {M.dep_has(rest, k) == False{} : Bool}
  for ih: {Nat.add(M.dep_get_znn(rest, a), M.dep_total_znn(M.dep_remove(rest, a))) == M.dep_total_znn(rest) : Nat}
  {Nat.add(M.pick_nat(hit, z, M.dep_get_znn(rest, a)),
     M.dep_total_znn(M.dep_remove_keep(hit, M.DRec{k, z, q}, M.dep_remove(rest, a)))) ==
   Nat.add(z, M.dep_total_znn(rest)) : Nat}

def dep_total_znn_remove_step(hit, k, z, q, rest, a, hhit, habs_k, ih):
  match hit hhit:
    case True{} ht:
      eq_ka = Arith.nat_eq_to_equal(k, a, ht)
      habs_a = Equal.trans(Bool, M.dep_has(rest, a), M.dep_has(rest, k), False{},
        cong(Nat, Bool, a, k, x => M.dep_has(rest, x), Equal.sym(Nat, k, a, eq_ka)), habs_k)
      cong(List<&2, M.DepRec>, Nat, M.dep_remove(rest, a), rest, rs => Nat.add(z, M.dep_total_znn(rs)), dep_remove_absent_id(rest, a, habs_a))
    case False{} _:
      Equal.trans(Nat,
        Nat.add(M.dep_get_znn(rest, a), Nat.add(z, M.dep_total_znn(M.dep_remove(rest, a)))),
        Nat.add(z, Nat.add(M.dep_get_znn(rest, a), M.dep_total_znn(M.dep_remove(rest, a)))),
        Nat.add(z, M.dep_total_znn(rest)),
        Equal.trans(Nat,
          Nat.add(M.dep_get_znn(rest, a), Nat.add(z, M.dep_total_znn(M.dep_remove(rest, a)))),
          Nat.add(Nat.add(M.dep_get_znn(rest, a), z), M.dep_total_znn(M.dep_remove(rest, a))),
          Nat.add(z, Nat.add(M.dep_get_znn(rest, a), M.dep_total_znn(M.dep_remove(rest, a)))),
          Equal.sym(Nat, Nat.add(Nat.add(M.dep_get_znn(rest, a), z), M.dep_total_znn(M.dep_remove(rest, a))),
            Nat.add(M.dep_get_znn(rest, a), Nat.add(z, M.dep_total_znn(M.dep_remove(rest, a)))),
            Arith.add_assoc(M.dep_get_znn(rest, a), z, M.dep_total_znn(M.dep_remove(rest, a)))),
          Equal.trans(Nat,
            Nat.add(Nat.add(M.dep_get_znn(rest, a), z), M.dep_total_znn(M.dep_remove(rest, a))),
            Nat.add(Nat.add(z, M.dep_get_znn(rest, a)), M.dep_total_znn(M.dep_remove(rest, a))),
            Nat.add(z, Nat.add(M.dep_get_znn(rest, a), M.dep_total_znn(M.dep_remove(rest, a)))),
            cong(Nat, Nat, Nat.add(M.dep_get_znn(rest, a), z), Nat.add(z, M.dep_get_znn(rest, a)),
              x => Nat.add(x, M.dep_total_znn(M.dep_remove(rest, a))), Arith.add_comm(M.dep_get_znn(rest, a), z)),
            Arith.add_assoc(z, M.dep_get_znn(rest, a), M.dep_total_znn(M.dep_remove(rest, a))))),
        cong(Nat, Nat, Nat.add(M.dep_get_znn(rest, a), M.dep_total_znn(M.dep_remove(rest, a))), M.dep_total_znn(rest),
          x => Nat.add(z, x), ih))

law dep_total_znn_remove:
  for ds: List<&2, M.DepRec>
  for +a: Nat
  for hnd: {M.deps_no_dups(ds) == True{} : Bool}
  {Nat.add(M.dep_get_znn(ds, a), M.dep_total_znn(M.dep_remove(ds, a))) == M.dep_total_znn(ds) : Nat}

def dep_total_znn_remove(ds, a, hnd):
  match ds:
    case Nil{}:
      {==}
    case M.DRec{+k, +z, +q} <> +rest:
      and_k(Bool.not(M.dep_has(rest, k)), M.deps_no_dups(rest),
        {Nat.add(M.pick_nat(Nat.is_eq(k, a), z, M.dep_get_znn(rest, a)),
           M.dep_total_znn(M.dep_remove_keep(Nat.is_eq(k, a), M.DRec{k, z, q}, M.dep_remove(rest, a)))) ==
         Nat.add(z, M.dep_total_znn(rest)) : Nat}, hnd)(hnot => hnr =>
          dep_total_znn_remove_step(Nat.is_eq(k, a), k, z, q, rest, a, {==},
            bool_not_true_to_false(M.dep_has(rest, k), hnot),
            dep_total_znn_remove(rest, a, hnr)))

law dep_total_qsr_remove_step:
  for hit: Bool
  for +k: Nat
  for +z: Nat
  for +q: Nat
  for +rest: List<&2, M.DepRec>
  for +a: Nat
  for hhit: {Nat.is_eq(k, a) == hit : Bool}
  for habs_k: {M.dep_has(rest, k) == False{} : Bool}
  for ih: {Nat.add(M.dep_get_qsr(rest, a), M.dep_total_qsr(M.dep_remove(rest, a))) == M.dep_total_qsr(rest) : Nat}
  {Nat.add(M.pick_nat(hit, q, M.dep_get_qsr(rest, a)),
     M.dep_total_qsr(M.dep_remove_keep(hit, M.DRec{k, z, q}, M.dep_remove(rest, a)))) ==
   Nat.add(q, M.dep_total_qsr(rest)) : Nat}

def dep_total_qsr_remove_step(hit, k, z, q, rest, a, hhit, habs_k, ih):
  match hit hhit:
    case True{} ht:
      eq_ka = Arith.nat_eq_to_equal(k, a, ht)
      habs_a = Equal.trans(Bool, M.dep_has(rest, a), M.dep_has(rest, k), False{},
        cong(Nat, Bool, a, k, x => M.dep_has(rest, x), Equal.sym(Nat, k, a, eq_ka)), habs_k)
      cong(List<&2, M.DepRec>, Nat, M.dep_remove(rest, a), rest, rs => Nat.add(q, M.dep_total_qsr(rs)), dep_remove_absent_id(rest, a, habs_a))
    case False{} _:
      Equal.trans(Nat,
        Nat.add(M.dep_get_qsr(rest, a), Nat.add(q, M.dep_total_qsr(M.dep_remove(rest, a)))),
        Nat.add(q, Nat.add(M.dep_get_qsr(rest, a), M.dep_total_qsr(M.dep_remove(rest, a)))),
        Nat.add(q, M.dep_total_qsr(rest)),
        Equal.trans(Nat,
          Nat.add(M.dep_get_qsr(rest, a), Nat.add(q, M.dep_total_qsr(M.dep_remove(rest, a)))),
          Nat.add(Nat.add(M.dep_get_qsr(rest, a), q), M.dep_total_qsr(M.dep_remove(rest, a))),
          Nat.add(q, Nat.add(M.dep_get_qsr(rest, a), M.dep_total_qsr(M.dep_remove(rest, a)))),
          Equal.sym(Nat, Nat.add(Nat.add(M.dep_get_qsr(rest, a), q), M.dep_total_qsr(M.dep_remove(rest, a))),
            Nat.add(M.dep_get_qsr(rest, a), Nat.add(q, M.dep_total_qsr(M.dep_remove(rest, a)))),
            Arith.add_assoc(M.dep_get_qsr(rest, a), q, M.dep_total_qsr(M.dep_remove(rest, a)))),
          Equal.trans(Nat,
            Nat.add(Nat.add(M.dep_get_qsr(rest, a), q), M.dep_total_qsr(M.dep_remove(rest, a))),
            Nat.add(Nat.add(q, M.dep_get_qsr(rest, a)), M.dep_total_qsr(M.dep_remove(rest, a))),
            Nat.add(q, Nat.add(M.dep_get_qsr(rest, a), M.dep_total_qsr(M.dep_remove(rest, a)))),
            cong(Nat, Nat, Nat.add(M.dep_get_qsr(rest, a), q), Nat.add(q, M.dep_get_qsr(rest, a)),
              x => Nat.add(x, M.dep_total_qsr(M.dep_remove(rest, a))), Arith.add_comm(M.dep_get_qsr(rest, a), q)),
            Arith.add_assoc(q, M.dep_get_qsr(rest, a), M.dep_total_qsr(M.dep_remove(rest, a))))),
        cong(Nat, Nat, Nat.add(M.dep_get_qsr(rest, a), M.dep_total_qsr(M.dep_remove(rest, a))), M.dep_total_qsr(rest),
          x => Nat.add(q, x), ih))

law dep_total_qsr_remove:
  for ds: List<&2, M.DepRec>
  for +a: Nat
  for hnd: {M.deps_no_dups(ds) == True{} : Bool}
  {Nat.add(M.dep_get_qsr(ds, a), M.dep_total_qsr(M.dep_remove(ds, a))) == M.dep_total_qsr(ds) : Nat}

def dep_total_qsr_remove(ds, a, hnd):
  match ds:
    case Nil{}:
      {==}
    case M.DRec{+k, +z, +q} <> +rest:
      and_k(Bool.not(M.dep_has(rest, k)), M.deps_no_dups(rest),
        {Nat.add(M.pick_nat(Nat.is_eq(k, a), q, M.dep_get_qsr(rest, a)),
           M.dep_total_qsr(M.dep_remove_keep(Nat.is_eq(k, a), M.DRec{k, z, q}, M.dep_remove(rest, a)))) ==
         Nat.add(q, M.dep_total_qsr(rest)) : Nat}, hnd)(hnot => hnr =>
          dep_total_qsr_remove_step(Nat.is_eq(k, a), k, z, q, rest, a, {==},
            bool_not_true_to_false(M.dep_has(rest, k), hnot),
            dep_total_qsr_remove(rest, a, hnr)))

law collect_preserves_hist_step:
  for has_any: Bool
  for +sys: M.RewardsSys
  for +cid: M.ContractId
  for +ds: List<&2, M.DepRec>
  for +hs: List<&2, M.HistRec>
  for +addr: Nat
  for +z: Nat
  for +q: Nat
  for h_led: {M.get_ledger(sys, cid) == M.CLed{ds, hs} : M.ContractLedger}
  {M.led_hist(M.get_ledger(M.cres_sys(M.collect_step(has_any, sys, cid, ds, hs, addr, z, q)), cid)) ==
   M.led_hist(M.get_ledger(sys, cid)) : List<&2, M.HistRec>}

def collect_preserves_hist_step(has_any, sys, cid, ds, hs, addr, z, q, h_led):
  match has_any:
    case False{}:
      {==}
    case True{}:
      +led1 = {M.CLed{M.dep_remove(ds, addr), hs} : M.ContractLedger}
      +sys1 = M.set_ledger(sys, cid, led1)
      Equal.trans(List<&2, M.HistRec>,
        M.led_hist(M.get_ledger(sys1, cid)),
        hs,
        M.led_hist(M.get_ledger(sys, cid)),
        cong(M.ContractLedger, List<&2, M.HistRec>, M.get_ledger(sys1, cid), led1, l => M.led_hist(l), get_set_ledger_eq(sys, cid, led1)),
        cong(M.ContractLedger, List<&2, M.HistRec>, M.CLed{ds, hs}, M.get_ledger(sys, cid), l => M.led_hist(l),
          Equal.sym(M.ContractLedger, M.get_ledger(sys, cid), M.CLed{ds, hs}, h_led)))

law collect_conserves_znn_step:
  for has_any: Bool
  for +sys: M.RewardsSys
  for +cid: M.ContractId
  for +ds: List<&2, M.DepRec>
  for +hs: List<&2, M.HistRec>
  for +addr: Nat
  for +z: Nat
  for +q: Nat
  for h_led: {M.get_ledger(sys, cid) == M.CLed{ds, hs} : M.ContractLedger}
  for h_z: {M.dep_get_znn(ds, addr) == z : Nat}
  for hnd: {M.deps_no_dups(ds) == True{} : Bool}
  {Nat.add(M.cres_znn(M.collect_step(has_any, sys, cid, ds, hs, addr, z, q)),
     M.dep_total_znn(M.led_deps(M.get_ledger(M.cres_sys(M.collect_step(has_any, sys, cid, ds, hs, addr, z, q)), cid)))) ==
   M.dep_total_znn(M.led_deps(M.get_ledger(sys, cid))) : Nat}

def collect_conserves_znn_step(has_any, sys, cid, ds, hs, addr, z, q, h_led, h_z, hnd):
  match has_any:
    case False{}:
      {==}
    case True{}:
      +led1 = {M.CLed{M.dep_remove(ds, addr), hs} : M.ContractLedger}
      +sys1 = M.set_ledger(sys, cid, led1)
      Equal.trans(Nat,
        Nat.add(z, M.dep_total_znn(M.led_deps(M.get_ledger(sys1, cid)))),
        Nat.add(M.dep_get_znn(ds, addr), M.dep_total_znn(M.dep_remove(ds, addr))),
        M.dep_total_znn(M.led_deps(M.get_ledger(sys, cid))),
        Equal.trans(Nat,
          Nat.add(z, M.dep_total_znn(M.led_deps(M.get_ledger(sys1, cid)))),
          Nat.add(z, M.dep_total_znn(M.dep_remove(ds, addr))),
          Nat.add(M.dep_get_znn(ds, addr), M.dep_total_znn(M.dep_remove(ds, addr))),
          cong(M.ContractLedger, Nat, M.get_ledger(sys1, cid), led1, l => Nat.add(z, M.dep_total_znn(M.led_deps(l))), get_set_ledger_eq(sys, cid, led1)),
          cong(Nat, Nat, z, M.dep_get_znn(ds, addr), x => Nat.add(x, M.dep_total_znn(M.dep_remove(ds, addr))),
            Equal.sym(Nat, M.dep_get_znn(ds, addr), z, h_z))),
        Equal.trans(Nat,
          Nat.add(M.dep_get_znn(ds, addr), M.dep_total_znn(M.dep_remove(ds, addr))),
          M.dep_total_znn(ds),
          M.dep_total_znn(M.led_deps(M.get_ledger(sys, cid))),
          dep_total_znn_remove(ds, addr, hnd),
          cong(M.ContractLedger, Nat, M.CLed{ds, hs}, M.get_ledger(sys, cid), l => M.dep_total_znn(M.led_deps(l)),
            Equal.sym(M.ContractLedger, M.get_ledger(sys, cid), M.CLed{ds, hs}, h_led))))

law collect_conserves_qsr_step:
  for has_any: Bool
  for +sys: M.RewardsSys
  for +cid: M.ContractId
  for +ds: List<&2, M.DepRec>
  for +hs: List<&2, M.HistRec>
  for +addr: Nat
  for +z: Nat
  for +q: Nat
  for h_led: {M.get_ledger(sys, cid) == M.CLed{ds, hs} : M.ContractLedger}
  for h_q: {M.dep_get_qsr(ds, addr) == q : Nat}
  for hnd: {M.deps_no_dups(ds) == True{} : Bool}
  {Nat.add(M.cres_qsr(M.collect_step(has_any, sys, cid, ds, hs, addr, z, q)),
     M.dep_total_qsr(M.led_deps(M.get_ledger(M.cres_sys(M.collect_step(has_any, sys, cid, ds, hs, addr, z, q)), cid)))) ==
   M.dep_total_qsr(M.led_deps(M.get_ledger(sys, cid))) : Nat}

def collect_conserves_qsr_step(has_any, sys, cid, ds, hs, addr, z, q, h_led, h_q, hnd):
  match has_any:
    case False{}:
      {==}
    case True{}:
      +led1 = {M.CLed{M.dep_remove(ds, addr), hs} : M.ContractLedger}
      +sys1 = M.set_ledger(sys, cid, led1)
      Equal.trans(Nat,
        Nat.add(q, M.dep_total_qsr(M.led_deps(M.get_ledger(sys1, cid)))),
        Nat.add(M.dep_get_qsr(ds, addr), M.dep_total_qsr(M.dep_remove(ds, addr))),
        M.dep_total_qsr(M.led_deps(M.get_ledger(sys, cid))),
        Equal.trans(Nat,
          Nat.add(q, M.dep_total_qsr(M.led_deps(M.get_ledger(sys1, cid)))),
          Nat.add(q, M.dep_total_qsr(M.dep_remove(ds, addr))),
          Nat.add(M.dep_get_qsr(ds, addr), M.dep_total_qsr(M.dep_remove(ds, addr))),
          cong(M.ContractLedger, Nat, M.get_ledger(sys1, cid), led1, l => Nat.add(q, M.dep_total_qsr(M.led_deps(l))), get_set_ledger_eq(sys, cid, led1)),
          cong(Nat, Nat, q, M.dep_get_qsr(ds, addr), x => Nat.add(x, M.dep_total_qsr(M.dep_remove(ds, addr))),
            Equal.sym(Nat, M.dep_get_qsr(ds, addr), q, h_q))),
        Equal.trans(Nat,
          Nat.add(M.dep_get_qsr(ds, addr), M.dep_total_qsr(M.dep_remove(ds, addr))),
          M.dep_total_qsr(ds),
          M.dep_total_qsr(M.led_deps(M.get_ledger(sys, cid))),
          dep_total_qsr_remove(ds, addr, hnd),
          cong(M.ContractLedger, Nat, M.CLed{ds, hs}, M.get_ledger(sys, cid), l => M.dep_total_qsr(M.led_deps(l)),
            Equal.sym(M.ContractLedger, M.get_ledger(sys, cid), M.CLed{ds, hs}, h_led))))

def Laws.collect_reward_preserves_history_and_conserves_total(sys, cid, addr, hnd):
  +led = M.get_ledger(sys, cid)
  +ds = M.led_deps(led)
  +hs = M.led_hist(led)
  +z = M.dep_get_znn(ds, addr)
  +q = M.dep_get_qsr(ds, addr)
  +ha = Bool.or(Nat.is_gt(z, 0n), Nat.is_gt(q, 0n))
  dup_k(Bool, M.deps_no_dups(ds), True{},
    {M.led_hist(M.get_ledger(M.cres_sys(M.collect_reward(sys, cid, addr)), cid)) == M.led_hist(M.get_ledger(sys, cid)) : List<&2, M.HistRec>}
    & {Nat.add(M.cres_znn(M.collect_reward(sys, cid, addr)),
         M.dep_total_znn(M.led_deps(M.get_ledger(M.cres_sys(M.collect_reward(sys, cid, addr)), cid)))) ==
       M.dep_total_znn(M.led_deps(M.get_ledger(sys, cid))) : Nat}
    & {Nat.add(M.cres_qsr(M.collect_reward(sys, cid, addr)),
         M.dep_total_qsr(M.led_deps(M.get_ledger(M.cres_sys(M.collect_reward(sys, cid, addr)), cid)))) ==
       M.dep_total_qsr(M.led_deps(M.get_ledger(sys, cid))) : Nat}, hnd)(hn1 => hn2 =>
      (collect_preserves_hist_step(ha, sys, cid, ds, hs, addr, z, q, ledger_eta(led)),
       (collect_conserves_znn_step(ha, sys, cid, ds, hs, addr, z, q, ledger_eta(led), {==}, hn1),
        collect_conserves_qsr_step(ha, sys, cid, ds, hs, addr, z, q, ledger_eta(led), {==}, hn2))))

# Law 53: rewards_end_to_end_story_and_conservation
def Laws.rewards_end_to_end_story_and_conservation(cid, ep, addr, zp, q):
  match cid:
    case M.CPillar{}:
      %sym_t(Nat.is_eq(addr, addr), Arith.nat_eq_refl(addr)) :
        {M.cres_ok(M.collect_step(Bool.or(Nat.is_gt(M.pick_nat(_, 1n+zp, 0n), 0n), Nat.is_gt(M.pick_nat(_, q, 0n), 0n)),
          M.add_reward(M.empty_rewards_sys(), M.CPillar{}, ep, addr, 1n+zp, q), M.CPillar{}, [M.DRec{addr, 1n+zp, q}], [M.HRec{addr, ep, 1n+zp, q}], addr, M.pick_nat(_, 1n+zp, 0n), M.pick_nat(_, q, 0n))) == True{} : Bool}
        & {M.cres_znn(M.collect_step(Bool.or(Nat.is_gt(M.pick_nat(_, 1n+zp, 0n), 0n), Nat.is_gt(M.pick_nat(_, q, 0n), 0n)),
          M.add_reward(M.empty_rewards_sys(), M.CPillar{}, ep, addr, 1n+zp, q), M.CPillar{}, [M.DRec{addr, 1n+zp, q}], [M.HRec{addr, ep, 1n+zp, q}], addr, M.pick_nat(_, 1n+zp, 0n), M.pick_nat(_, q, 0n))) == 1n+zp : Nat}
        & {M.cres_qsr(M.collect_step(Bool.or(Nat.is_gt(M.pick_nat(_, 1n+zp, 0n), 0n), Nat.is_gt(M.pick_nat(_, q, 0n), 0n)),
          M.add_reward(M.empty_rewards_sys(), M.CPillar{}, ep, addr, 1n+zp, q), M.CPillar{}, [M.DRec{addr, 1n+zp, q}], [M.HRec{addr, ep, 1n+zp, q}], addr, M.pick_nat(_, 1n+zp, 0n), M.pick_nat(_, q, 0n))) == q : Nat}
        & {M.dep_get_znn(M.led_deps(M.get_ledger(M.cres_sys(M.collect_step(Bool.or(Nat.is_gt(M.pick_nat(_, 1n+zp, 0n), 0n), Nat.is_gt(M.pick_nat(_, q, 0n), 0n)),
          M.add_reward(M.empty_rewards_sys(), M.CPillar{}, ep, addr, 1n+zp, q), M.CPillar{}, [M.DRec{addr, 1n+zp, q}], [M.HRec{addr, ep, 1n+zp, q}], addr, M.pick_nat(_, 1n+zp, 0n), M.pick_nat(_, q, 0n))), M.CPillar{})), addr) == 0n : Nat}
        & {M.story_rewards() == True{} : Bool}
      ({==}, ({==}, ({==}, (dep_get_znn_remove_eq([M.DRec{addr, 1n+zp, q}], addr), {==}))))
    case M.CSentinel{}:
      %sym_t(Nat.is_eq(addr, addr), Arith.nat_eq_refl(addr)) :
        {M.cres_ok(M.collect_step(Bool.or(Nat.is_gt(M.pick_nat(_, 1n+zp, 0n), 0n), Nat.is_gt(M.pick_nat(_, q, 0n), 0n)),
          M.add_reward(M.empty_rewards_sys(), M.CSentinel{}, ep, addr, 1n+zp, q), M.CSentinel{}, [M.DRec{addr, 1n+zp, q}], [M.HRec{addr, ep, 1n+zp, q}], addr, M.pick_nat(_, 1n+zp, 0n), M.pick_nat(_, q, 0n))) == True{} : Bool}
        & {M.cres_znn(M.collect_step(Bool.or(Nat.is_gt(M.pick_nat(_, 1n+zp, 0n), 0n), Nat.is_gt(M.pick_nat(_, q, 0n), 0n)),
          M.add_reward(M.empty_rewards_sys(), M.CSentinel{}, ep, addr, 1n+zp, q), M.CSentinel{}, [M.DRec{addr, 1n+zp, q}], [M.HRec{addr, ep, 1n+zp, q}], addr, M.pick_nat(_, 1n+zp, 0n), M.pick_nat(_, q, 0n))) == 1n+zp : Nat}
        & {M.cres_qsr(M.collect_step(Bool.or(Nat.is_gt(M.pick_nat(_, 1n+zp, 0n), 0n), Nat.is_gt(M.pick_nat(_, q, 0n), 0n)),
          M.add_reward(M.empty_rewards_sys(), M.CSentinel{}, ep, addr, 1n+zp, q), M.CSentinel{}, [M.DRec{addr, 1n+zp, q}], [M.HRec{addr, ep, 1n+zp, q}], addr, M.pick_nat(_, 1n+zp, 0n), M.pick_nat(_, q, 0n))) == q : Nat}
        & {M.dep_get_znn(M.led_deps(M.get_ledger(M.cres_sys(M.collect_step(Bool.or(Nat.is_gt(M.pick_nat(_, 1n+zp, 0n), 0n), Nat.is_gt(M.pick_nat(_, q, 0n), 0n)),
          M.add_reward(M.empty_rewards_sys(), M.CSentinel{}, ep, addr, 1n+zp, q), M.CSentinel{}, [M.DRec{addr, 1n+zp, q}], [M.HRec{addr, ep, 1n+zp, q}], addr, M.pick_nat(_, 1n+zp, 0n), M.pick_nat(_, q, 0n))), M.CSentinel{})), addr) == 0n : Nat}
        & {M.story_rewards() == True{} : Bool}
      ({==}, ({==}, ({==}, (dep_get_znn_remove_eq([M.DRec{addr, 1n+zp, q}], addr), {==}))))
    case M.CStake{}:
      %sym_t(Nat.is_eq(addr, addr), Arith.nat_eq_refl(addr)) :
        {M.cres_ok(M.collect_step(Bool.or(Nat.is_gt(M.pick_nat(_, 1n+zp, 0n), 0n), Nat.is_gt(M.pick_nat(_, q, 0n), 0n)),
          M.add_reward(M.empty_rewards_sys(), M.CStake{}, ep, addr, 1n+zp, q), M.CStake{}, [M.DRec{addr, 1n+zp, q}], [M.HRec{addr, ep, 1n+zp, q}], addr, M.pick_nat(_, 1n+zp, 0n), M.pick_nat(_, q, 0n))) == True{} : Bool}
        & {M.cres_znn(M.collect_step(Bool.or(Nat.is_gt(M.pick_nat(_, 1n+zp, 0n), 0n), Nat.is_gt(M.pick_nat(_, q, 0n), 0n)),
          M.add_reward(M.empty_rewards_sys(), M.CStake{}, ep, addr, 1n+zp, q), M.CStake{}, [M.DRec{addr, 1n+zp, q}], [M.HRec{addr, ep, 1n+zp, q}], addr, M.pick_nat(_, 1n+zp, 0n), M.pick_nat(_, q, 0n))) == 1n+zp : Nat}
        & {M.cres_qsr(M.collect_step(Bool.or(Nat.is_gt(M.pick_nat(_, 1n+zp, 0n), 0n), Nat.is_gt(M.pick_nat(_, q, 0n), 0n)),
          M.add_reward(M.empty_rewards_sys(), M.CStake{}, ep, addr, 1n+zp, q), M.CStake{}, [M.DRec{addr, 1n+zp, q}], [M.HRec{addr, ep, 1n+zp, q}], addr, M.pick_nat(_, 1n+zp, 0n), M.pick_nat(_, q, 0n))) == q : Nat}
        & {M.dep_get_znn(M.led_deps(M.get_ledger(M.cres_sys(M.collect_step(Bool.or(Nat.is_gt(M.pick_nat(_, 1n+zp, 0n), 0n), Nat.is_gt(M.pick_nat(_, q, 0n), 0n)),
          M.add_reward(M.empty_rewards_sys(), M.CStake{}, ep, addr, 1n+zp, q), M.CStake{}, [M.DRec{addr, 1n+zp, q}], [M.HRec{addr, ep, 1n+zp, q}], addr, M.pick_nat(_, 1n+zp, 0n), M.pick_nat(_, q, 0n))), M.CStake{})), addr) == 0n : Nat}
        & {M.story_rewards() == True{} : Bool}
      ({==}, ({==}, ({==}, (dep_get_znn_remove_eq([M.DRec{addr, 1n+zp, q}], addr), {==}))))
