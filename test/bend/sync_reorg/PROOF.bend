import Base
import ../common/arith.bend as Arith
import ./model.bend as M
import ./LAWS.bend as Laws

# Constructive proofs for all 18 Phase 6 laws in test/bend/sync_reorg/LAWS.bend.
# Zero @unsafe, zero ?TODO, zero mutual recursion, strict left-to-right structural termination.

# =============================================================================
# Section 0: Shared Proof Combinators & Nat/Bool Lemmas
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

law bool_or_false_l:
  for a: Bool
  for b: Bool
  for ha: {a == False{} : Bool}
  {Bool.or(a, b) == b : Bool}

def bool_or_false_l(a, b, ha):
  %Equal.sym(Bool, a, False{}, ha) : {Bool.or(_, b) == b : Bool}
  {==}

law bool_or_idem:
  for a: Bool
  for b: Bool
  {Bool.or(a, Bool.or(a, b)) == Bool.or(a, b) : Bool}

def bool_or_idem(a, b):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

law bool_not_true_is_false:
  for b: Bool
  for h: {Bool.not(b) == True{} : Bool}
  {b == False{} : Bool}

def bool_not_true_is_false(b, h):
  match b:
    case True{}:
      Arith.absurd({True{} == False{} : Bool}, Arith.bool_false_ne_true(h))
    case False{}:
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

law nat_le_lt_trans:
  for a: Nat
  for b: Nat
  for c: Nat
  for hab: {Nat.is_le(a, b) == True{} : Bool}
  for hbc: {Nat.is_lt(b, c) == True{} : Bool}
  {Nat.is_lt(a, c) == True{} : Bool}

def nat_le_lt_trans(a, b, c, hab, hbc):
  match a b c:
    case 0n 0n 0n:
      hbc
    case 0n 0n 1n+_:
      {==}
    case 0n 1n+_ 0n:
      hbc
    case 0n 1n+_ 1n+_:
      {==}
    case 1n+ap 0n _:
      Arith.absurd({Nat.is_lt(1n+ap, c) == True{} : Bool}, Arith.bool_false_ne_true(hab))
    case 1n+ap 1n+bp 0n:
      Arith.absurd({Nat.is_lt(1n+ap, 0n) == True{} : Bool}, Arith.bool_false_ne_true(hbc))
    case 1n+ap 1n+bp 1n+cp:
      nat_le_lt_trans(ap, bp, cp, hab, hbc)

law nat_le_antisym:
  for a: Nat
  for b: Nat
  for hab: {Nat.is_le(a, b) == True{} : Bool}
  for hba: {Nat.is_le(b, a) == True{} : Bool}
  {a == b : Nat}

def nat_le_antisym(a, b, hab, hba):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+bp:
      Arith.absurd({0n == 1n+bp : Nat}, Arith.bool_false_ne_true(hba))
    case 1n+ap 0n:
      Arith.absurd({1n+ap == 0n : Nat}, Arith.bool_false_ne_true(hab))
    case 1n+ap 1n+bp:
      cong(Nat, Nat, ap, bp, x => 1n+x, nat_le_antisym(ap, bp, hab, hba))

law nat_min_le_l_go:
  for c: Bool
  for +a: Nat
  for +b: Nat
  for hc: {Nat.is_le(a, b) == c : Bool}
  {Nat.is_le(M.pick_nat(c, a, b), a) == True{} : Bool}

def nat_min_le_l_go(c, a, b, hc):
  match c:
    case True{}:
      Arith.nat_le_refl(a)
    case False{}:
      Arith.nat_lt_implies_le(b, a, Arith.nat_le_false_implies_lt(a, b, hc))

law nat_min_le_l:
  for +a: Nat
  for +b: Nat
  {Nat.is_le(M.nat_min(a, b), a) == True{} : Bool}

def nat_min_le_l(a, b):
  nat_min_le_l_go(Nat.is_le(a, b), a, b, {==})

law nat_min_le_r_go:
  for c: Bool
  for +a: Nat
  for +b: Nat
  for hc: {Nat.is_le(a, b) == c : Bool}
  {Nat.is_le(M.pick_nat(c, a, b), b) == True{} : Bool}

def nat_min_le_r_go(c, a, b, hc):
  match c:
    case True{}:
      hc
    case False{}:
      Arith.nat_le_refl(b)

law nat_min_le_r:
  for +a: Nat
  for +b: Nat
  {Nat.is_le(M.nat_min(a, b), b) == True{} : Bool}

def nat_min_le_r(a, b):
  nat_min_le_r_go(Nat.is_le(a, b), a, b, {==})

law nat_sub_le:
  for +a: Nat
  for +b: Nat
  {Nat.is_le(Nat.sub(a, b), a) == True{} : Bool}

def nat_sub_le(a, b):
  match a b:
    case 0n _:
      {==}
    case 1n+ap 0n:
      Arith.nat_le_refl(ap)
    case 1n+ap 1n+bp:
      Arith.nat_le_trans(Nat.sub(ap, bp), ap, 1n+ap, nat_sub_le(ap, bp), Arith.nat_lt_implies_le(ap, 1n+ap, Arith.nat_lt_succ_self(ap)))

law nat_sub_anti_r:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for hbc: {Nat.is_le(b, c) == True{} : Bool}
  {Nat.is_le(Nat.sub(a, c), Nat.sub(a, b)) == True{} : Bool}

def nat_sub_anti_r(a, b, c, hbc):
  match a b c:
    case 0n _ _:
      {==}
    case 1n+ap 0n 0n:
      Arith.nat_le_refl(ap)
    case 1n+ap 0n 1n+cp:
      Arith.nat_le_trans(Nat.sub(ap, cp), ap, 1n+ap, nat_sub_le(ap, cp), Arith.nat_lt_implies_le(ap, 1n+ap, Arith.nat_lt_succ_self(ap)))
    case 1n+ap 1n+bp 0n:
      Arith.absurd({Nat.is_le(Nat.sub(1n+ap, 0n), Nat.sub(1n+ap, 1n+bp)) == True{} : Bool}, Arith.bool_false_ne_true(hbc))
    case 1n+ap 1n+bp 1n+cp:
      nat_sub_anti_r(ap, bp, cp, hbc)

law nat_sub_lt_anti_r:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for hbc: {Nat.is_lt(b, c) == True{} : Bool}
  for hca: {Nat.is_le(c, a) == True{} : Bool}
  {Nat.is_lt(Nat.sub(a, c), Nat.sub(a, b)) == True{} : Bool}

def nat_sub_lt_anti_r(a, b, c, hbc, hca):
  match a b c:
    case 0n 0n 0n:
      Arith.absurd({Nat.is_lt(0n, 0n) == True{} : Bool}, Arith.bool_false_ne_true(hbc))
    case 0n 1n+_ 0n:
      Arith.absurd({Nat.is_lt(0n, 0n) == True{} : Bool}, Arith.bool_false_ne_true(hbc))
    case 0n _ 1n+cp:
      Arith.absurd({Nat.is_lt(0n, 0n) == True{} : Bool}, Arith.bool_false_ne_true(hca))
    case 1n+ap 0n 0n:
      Arith.absurd({Nat.is_lt(Nat.sub(1n+ap, 0n), 1n+ap) == True{} : Bool}, Arith.bool_false_ne_true(hbc))
    case 1n+ap 0n 1n+cp:
      e1 = Arith.nat_lt_succ_le(Nat.sub(ap, cp), ap)
      Equal.trans(Bool, Nat.is_lt(Nat.sub(ap, cp), 1n+ap), Nat.is_le(Nat.sub(ap, cp), ap), True{}, e1, nat_sub_le(ap, cp))
    case 1n+ap 1n+bp 0n:
      Arith.absurd({Nat.is_lt(Nat.sub(1n+ap, 0n), Nat.sub(ap, bp)) == True{} : Bool}, Arith.bool_false_ne_true(hbc))
    case 1n+ap 1n+bp 1n+cp:
      nat_sub_lt_anti_r(ap, bp, cp, hbc, hca)

law nat_sub_sub_le:
  for +a: Nat
  for +b: Nat
  for h: {Nat.is_le(b, a) == True{} : Bool}
  {Nat.sub(a, Nat.sub(a, b)) == b : Nat}

def nat_sub_sub_le(a, b, h):
  e1 = Equal.sym(Nat, Nat.add(b, Nat.sub(a, b)), a, Arith.nat_le_add_sub(a, b, h))
  e2 = cong(Nat, Nat, a, Nat.add(b, Nat.sub(a, b)), x => Nat.sub(x, Nat.sub(a, b)), e1)
  Equal.trans(Nat, Nat.sub(a, Nat.sub(a, b)), Nat.sub(Nat.add(b, Nat.sub(a, b)), Nat.sub(a, b)), b, e2, Arith.add_sub_cancel_r(b, Nat.sub(a, b)))

law cmp_gt_to_lt:
  for a: Nat
  for b: Nat
  for h: {Nat.cmp(a, b) == GT{} : Cmp}
  {Nat.is_lt(b, a) == True{} : Bool}

def cmp_gt_to_lt(a, b, h):
  match a b:
    case 0n 0n:
      Arith.absurd({False{} == True{} : Bool}, Arith.bool_false_ne_true(cong(Cmp, Bool, EQ{}, GT{}, Cmp.is_gt, h)))
    case 0n 1n+bp:
      Arith.absurd({Nat.is_lt(1n+bp, 0n) == True{} : Bool}, Arith.bool_false_ne_true(cong(Cmp, Bool, LT{}, GT{}, Cmp.is_gt, h)))
    case 1n+_ 0n:
      {==}
    case 1n+ap 1n+bp:
      cmp_gt_to_lt(ap, bp, h)

# =============================================================================
# Section 1: Laws 1-3 (Stage-2 Parallel Pre-Verification vs Serial Equivalence)
# =============================================================================

law stage4_verify_matches_serial:
  for +m: M.MomItem
  {M.stage4_verify_item(M.stage2_preverify_item(m)) == M.verify_item_serial(m) : M.VerifyErr}

def stage4_verify_matches_serial(m):
  match m:
    case M.MItem{ctx_ok, _, _, _, _}:
      match ctx_ok:
        case False{}:
          {==}
        case True{}:
          {==}

law step_fn_eq:
  for e: M.VerifyErr
  for +idx: Nat
  for f: Nat -> M.VerifyRes
  for g: Nat -> M.VerifyRes
  for hf: {f(1n+idx) == g(1n+idx) : M.VerifyRes}
  {M.stage4_commit_step(e, idx, f) == M.verify_batch_serial_step(e, idx, g) : M.VerifyRes}

def step_fn_eq(e, idx, f, g, hf):
  match e:
    case M.VOk{}:
      hf
    case M.VErrContext{}:
      {==}
    case M.VErrHash{}:
      {==}
    case M.VErrSig{}:
      {==}
    case M.VErrPoW{}:
      {==}
    case M.VErrState{}:
      {==}

law verify_batch_parallel_go_eq:
  for +xs: List<&2, M.MomItem>
  for +idx: Nat
  {M.stage4_commit_batch_go(M.stage2_preverify_batch(xs), idx) == M.verify_batch_serial_go(xs, idx) : M.VerifyRes}

def verify_batch_parallel_go_eq(xs, idx):
  match xs:
    case Nil{}:
      {==}
    case +m <> +rest:
      em = stage4_verify_matches_serial(m)
      e1 = cong(M.VerifyErr, M.VerifyRes,
        M.stage4_verify_item(M.stage2_preverify_item(m)),
        M.verify_item_serial(m),
        ev => M.stage4_commit_step(ev, idx, next_i => M.stage4_commit_batch_go(M.stage2_preverify_batch(rest), next_i)),
        em)
      e2 = step_fn_eq(
        M.verify_item_serial(m),
        idx,
        next_i => M.stage4_commit_batch_go(M.stage2_preverify_batch(rest), next_i),
        next_i => M.verify_batch_serial_go(rest, next_i),
        verify_batch_parallel_go_eq(rest, 1n+idx))
      Equal.trans(M.VerifyRes,
        M.stage4_commit_step(M.stage4_verify_item(M.stage2_preverify_item(m)), idx, next_i => M.stage4_commit_batch_go(M.stage2_preverify_batch(rest), next_i)),
        M.stage4_commit_step(M.verify_item_serial(m), idx, next_i => M.stage4_commit_batch_go(M.stage2_preverify_batch(rest), next_i)),
        M.verify_batch_serial_step(M.verify_item_serial(m), idx, next_i => M.verify_batch_serial_go(rest, next_i)),
        e1, e2)

# Law 1
def Laws.parallel_preverify_matches_serial(xs):
  verify_batch_parallel_go_eq(xs, 0n)

# Law 2
def Laws.parallel_error_precedence_context_before_crypto(h_ok, s_ok, p_ok, st_ok, rest):
  {==}

law verify_serial_all_valid_go:
  for +xs: List<&2, M.MomItem>
  for +idx: Nat
  for hv: {M.all_items_valid(xs) == True{} : Bool}
  {M.verify_batch_serial_go(xs, idx) == M.VRes{Nat.add(idx, List.length(&2, M.MomItem, xs)), M.VOk{}} : M.VerifyRes}

def verify_serial_all_valid_go(xs, idx, hv):
  match xs:
    case Nil{}:
      cong(Nat, M.VerifyRes, idx, Nat.add(idx, 0n), x => M.VRes{x, M.VOk{}}, Equal.sym(Nat, Nat.add(idx, 0n), idx, Arith.add_zero_r(idx)))
    case M.MItem{c, h, s, p, st} <> +rest:
      match c h s p st:
        case True{} True{} True{} True{} True{}:
          ih = verify_serial_all_valid_go(rest, 1n+idx, hv)
          e_add = Equal.sym(Nat, Nat.add(idx, 1n+List.length(&2, M.MomItem, rest)), 1n+Nat.add(idx, List.length(&2, M.MomItem, rest)), Arith.add_succ_r(idx, List.length(&2, M.MomItem, rest)))
          Equal.trans(M.VerifyRes,
            M.verify_batch_serial_go(rest, 1n+idx),
            M.VRes{1n+Nat.add(idx, List.length(&2, M.MomItem, rest)), M.VOk{}},
            M.VRes{Nat.add(idx, 1n+List.length(&2, M.MomItem, rest)), M.VOk{}},
            ih,
            cong(Nat, M.VerifyRes, 1n+Nat.add(idx, List.length(&2, M.MomItem, rest)), Nat.add(idx, 1n+List.length(&2, M.MomItem, rest)), x => M.VRes{x, M.VOk{}}, e_add))
        case False{} _ _ _ _:
          Arith.absurd({M.VRes{idx, M.VErrContext{}} == M.VRes{Nat.add(idx, 1n+List.length(&2, M.MomItem, rest)), M.VOk{}} : M.VerifyRes}, Arith.bool_false_ne_true(hv))
        case True{} False{} _ _ _:
          Arith.absurd({M.VRes{idx, M.VErrHash{}} == M.VRes{Nat.add(idx, 1n+List.length(&2, M.MomItem, rest)), M.VOk{}} : M.VerifyRes}, Arith.bool_false_ne_true(hv))
        case True{} True{} False{} _ _:
          Arith.absurd({M.VRes{idx, M.VErrSig{}} == M.VRes{Nat.add(idx, 1n+List.length(&2, M.MomItem, rest)), M.VOk{}} : M.VerifyRes}, Arith.bool_false_ne_true(hv))
        case True{} True{} True{} False{} _:
          Arith.absurd({M.VRes{idx, M.VErrPoW{}} == M.VRes{Nat.add(idx, 1n+List.length(&2, M.MomItem, rest)), M.VOk{}} : M.VerifyRes}, Arith.bool_false_ne_true(hv))
        case True{} True{} True{} True{} False{}:
          Arith.absurd({M.VRes{idx, M.VErrState{}} == M.VRes{Nat.add(idx, 1n+List.length(&2, M.MomItem, rest)), M.VOk{}} : M.VerifyRes}, Arith.bool_false_ne_true(hv))

# Law 3
def Laws.parallel_batch_all_valid_accepts(xs, hv):
  Equal.trans(M.VerifyRes,
    M.verify_batch_parallel(xs),
    M.verify_batch_serial(xs),
    M.VRes{List.length(&2, M.MomItem, xs), M.VOk{}},
    Laws.parallel_preverify_matches_serial(xs),
    verify_serial_all_valid_go(xs, 0n, hv))

# =============================================================================
# Section 2: Laws 4-8 (30-Block Reorg, FinalityWatermark & Atomic Rollback)
# =============================================================================

# Law 4
def Laws.reorg_above_30_refused(ch, mp, fin, fork_h, side, origin_peer, h_deep):
  +frontier = List.length(&2, Nat, ch)
  +depth = Nat.sub(frontier, fork_h)
  +cap = M.effective_reorg_cap(frontier, fin)
  h_cap_lt = nat_le_lt_trans(cap, 30n, depth, nat_min_le_l(30n, Nat.sub(frontier, fin)), h_deep)
  h_not_le = nat_lt_not_le_bool(cap, depth, h_cap_lt)
  h_ok_f = bool_and_false_r(Nat.is_le(fork_h, frontier), Nat.is_le(depth, cap), h_not_le)
  cong(Bool, M.ReorgRes,
    Bool.and(Nat.is_le(fork_h, frontier), Nat.is_le(depth, cap)),
    False{},
    b => M.reorg_check_depth(b, ch, mp, fin, frontier, fork_h, depth, side, origin_peer),
    h_ok_f)

# Law 5
def Laws.reorg_equal_or_shorter_refused(ch, mp, fin, fork_h, side, origin_peer, h_fork, h_depth, h_short):
  +frontier = List.length(&2, Nat, ch)
  +depth = Nat.sub(frontier, fork_h)
  +cap = M.effective_reorg_cap(frontier, fin)
  +tail_h = Nat.add(fork_h, List.length(&2, M.SideBlock, side))
  h_ok_t = Arith.bool_and_intro(Nat.is_le(fork_h, frontier), Nat.is_le(depth, cap), h_fork, h_depth)
  e1 = cong(Bool, M.ReorgRes,
    Bool.and(Nat.is_le(fork_h, frontier), Nat.is_le(depth, cap)),
    True{},
    b => M.reorg_check_depth(b, ch, mp, fin, frontier, fork_h, depth, side, origin_peer),
    h_ok_t)
  h_not_lt = nat_le_not_lt_bool(tail_h, frontier, h_short)
  e2 = cong(Bool, M.ReorgRes,
    Nat.is_lt(frontier, tail_h),
    False{},
    b => M.reorg_check_longer(b, ch, mp, fin, depth, side, origin_peer),
    h_not_lt)
  Equal.trans(M.ReorgRes,
    M.reorg_import(M.SChain{ch, mp, fin}, fork_h, side, origin_peer),
    M.reorg_check_longer(Nat.is_lt(frontier, tail_h), ch, mp, fin, depth, side, origin_peer),
    M.RRes{M.ReorgErrInconclusive{}, M.SChain{ch, mp, fin}},
    e1, e2)

law apply_side_fail_restores:
  for +side: List<&2, M.SideBlock>
  for +cur_ch: List<&2, Nat>
  for +cur_mp: List<&2, Nat>
  for +orig_ch: List<&2, Nat>
  for +orig_mp: List<&2, Nat>
  for +fin: Nat
  for +origin_peer: Nat
  for h_bad: {M.side_batch_all_valid(side) == False{} : Bool}
  {M.reorg_finish_apply(M.apply_side_batch(side, cur_ch, cur_mp), orig_ch, orig_mp, fin, origin_peer)
   == M.RRes{M.ReorgErrSideInvalid{origin_peer}, M.SChain{orig_ch, orig_mp, fin}} : M.ReorgRes}

def apply_side_fail_restores(side, cur_ch, cur_mp, orig_ch, orig_mp, fin, origin_peer, h_bad):
  match side:
    case Nil{}:
      Arith.absurd(
        {M.RRes{M.ReorgOk{}, M.SChain{cur_ch, cur_mp, fin}} == M.RRes{M.ReorgErrSideInvalid{origin_peer}, M.SChain{orig_ch, orig_mp, fin}} : M.ReorgRes},
        Arith.bool_true_ne_false(h_bad))
    case M.SBlk{bid, valid, tx_c} <> rest:
      match valid:
        case False{}:
          {==}
        case True{}:
          apply_side_fail_restores(rest, bid <> cur_ch, M.nat_list_remove(cur_mp, tx_c), orig_ch, orig_mp, fin, origin_peer, h_bad)

# Law 6
def Laws.reorg_failed_side_batch_restores_canonical_and_mempool(ch, mp, fin, fork_h, side, origin_peer, h_fork, h_depth, h_long, h_bad):
  +frontier = List.length(&2, Nat, ch)
  +depth = Nat.sub(frontier, fork_h)
  +cap = M.effective_reorg_cap(frontier, fin)
  +tail_h = Nat.add(fork_h, List.length(&2, M.SideBlock, side))
  h_ok_t = Arith.bool_and_intro(Nat.is_le(fork_h, frontier), Nat.is_le(depth, cap), h_fork, h_depth)
  e1 = cong(Bool, M.ReorgRes,
    Bool.and(Nat.is_le(fork_h, frontier), Nat.is_le(depth, cap)),
    True{},
    b => M.reorg_check_depth(b, ch, mp, fin, frontier, fork_h, depth, side, origin_peer),
    h_ok_t)
  e2 = cong(Bool, M.ReorgRes,
    Nat.is_lt(frontier, tail_h),
    True{},
    b => M.reorg_check_longer(b, ch, mp, fin, depth, side, origin_peer),
    h_long)
  e3 = apply_side_fail_restores(side, M.nat_list_drop(depth, ch), mp, ch, mp, fin, origin_peer, h_bad)
  Equal.trans(M.ReorgRes,
    M.reorg_import(M.SChain{ch, mp, fin}, fork_h, side, origin_peer),
    M.reorg_finish_apply(M.apply_side_batch(side, M.nat_list_drop(depth, ch), mp), ch, mp, fin, origin_peer),
    M.RRes{M.ReorgErrSideInvalid{origin_peer}, M.SChain{ch, mp, fin}},
    Equal.trans(M.ReorgRes,
      M.reorg_import(M.SChain{ch, mp, fin}, fork_h, side, origin_peer),
      M.reorg_check_longer(Nat.is_lt(frontier, tail_h), ch, mp, fin, depth, side, origin_peer),
      M.reorg_finish_apply(M.apply_side_batch(side, M.nat_list_drop(depth, ch), mp), ch, mp, fin, origin_peer),
      e1, e2),
    e3)

# Law 7
def Laws.reorg_respects_finality_watermark(ch, mp, fin, fork_h, side, origin_peer, h_fin, h_below):
  +frontier = List.length(&2, Nat, ch)
  +depth = Nat.sub(frontier, fork_h)
  +cap = M.effective_reorg_cap(frontier, fin)
  h_sub_lt = nat_sub_lt_anti_r(frontier, fork_h, fin, h_below, h_fin)
  h_cap_lt = nat_le_lt_trans(cap, Nat.sub(frontier, fin), depth, nat_min_le_r(30n, Nat.sub(frontier, fin)), h_sub_lt)
  h_not_le = nat_lt_not_le_bool(cap, depth, h_cap_lt)
  h_ok_f = bool_and_false_r(Nat.is_le(fork_h, frontier), Nat.is_le(depth, cap), h_not_le)
  cong(Bool, M.ReorgRes,
    Bool.and(Nat.is_le(fork_h, frontier), Nat.is_le(depth, cap)),
    False{},
    b => M.reorg_check_depth(b, ch, mp, fin, frontier, fork_h, depth, side, origin_peer),
    h_ok_f)

law len_drop:
  for n: Nat
  for xs: List<&2, Nat>
  {List.length(&2, Nat, M.nat_list_drop(n, xs)) == Nat.sub(List.length(&2, Nat, xs), n) : Nat}

def len_drop(n, xs):
  match n xs:
    case 0n _:
      Equal.sym(Nat, Nat.sub(List.length(&2, Nat, xs), 0n), List.length(&2, Nat, xs), Arith.sub_zero_r(List.length(&2, Nat, xs)))
    case 1n+_ Nil{}:
      {==}
    case 1n+np _ <> rest:
      len_drop(np, rest)

law apply_side_ok_props:
  for +side: List<&2, M.SideBlock>
  for +cur_ch: List<&2, Nat>
  for +cur_mp: List<&2, Nat>
  for +orig_ch: List<&2, Nat>
  for +orig_mp: List<&2, Nat>
  for +fin: Nat
  for +origin_peer: Nat
  for h_good: {M.side_batch_all_valid(side) == True{} : Bool}
  {M.rres_status(M.reorg_finish_apply(M.apply_side_batch(side, cur_ch, cur_mp), orig_ch, orig_mp, fin, origin_peer))
   == M.ReorgOk{} : M.ReorgStatus}
  & {M.schain_height(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(side, cur_ch, cur_mp), orig_ch, orig_mp, fin, origin_peer)))
     == Nat.add(List.length(&2, Nat, cur_ch), List.length(&2, M.SideBlock, side)) : Nat}
  & {M.schain_finalized(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(side, cur_ch, cur_mp), orig_ch, orig_mp, fin, origin_peer)))
     == fin : Nat}

def apply_side_ok_props(side, cur_ch, cur_mp, orig_ch, orig_mp, fin, origin_peer, h_good):
  match side:
    case Nil{}:
      ({==},
       (Equal.sym(Nat, Nat.add(List.length(&2, Nat, cur_ch), 0n), List.length(&2, Nat, cur_ch), Arith.add_zero_r(List.length(&2, Nat, cur_ch))),
        {==}))
    case M.SBlk{bid, valid, tx_c} <> +rest:
      match valid:
        case False{}:
          Arith.absurd(
            {M.ReorgErrSideInvalid{origin_peer} == M.ReorgOk{} : M.ReorgStatus}
            & {M.schain_height(M.SChain{orig_ch, orig_mp, fin}) == Nat.add(List.length(&2, Nat, cur_ch), 1n+List.length(&2, M.SideBlock, rest)) : Nat}
            & {fin == fin : Nat},
            Arith.bool_false_ne_true(h_good))
        case True{}:
          ih = apply_side_ok_props(rest, bid <> cur_ch, M.nat_list_remove(cur_mp, tx_c), orig_ch, orig_mp, fin, origin_peer, h_good)
          pair_elim(
            {M.rres_status(M.reorg_finish_apply(M.apply_side_batch(rest, bid <> cur_ch, M.nat_list_remove(cur_mp, tx_c)), orig_ch, orig_mp, fin, origin_peer)) == M.ReorgOk{} : M.ReorgStatus},
            {M.schain_height(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(rest, bid <> cur_ch, M.nat_list_remove(cur_mp, tx_c)), orig_ch, orig_mp, fin, origin_peer))) == 1n+Nat.add(List.length(&2, Nat, cur_ch), List.length(&2, M.SideBlock, rest)) : Nat}
            & {M.schain_finalized(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(rest, bid <> cur_ch, M.nat_list_remove(cur_mp, tx_c)), orig_ch, orig_mp, fin, origin_peer))) == fin : Nat},
            {M.rres_status(M.reorg_finish_apply(M.apply_side_batch(rest, bid <> cur_ch, M.nat_list_remove(cur_mp, tx_c)), orig_ch, orig_mp, fin, origin_peer)) == M.ReorgOk{} : M.ReorgStatus}
            & {M.schain_height(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(rest, bid <> cur_ch, M.nat_list_remove(cur_mp, tx_c)), orig_ch, orig_mp, fin, origin_peer))) == Nat.add(List.length(&2, Nat, cur_ch), 1n+List.length(&2, M.SideBlock, rest)) : Nat}
            & {M.schain_finalized(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(rest, bid <> cur_ch, M.nat_list_remove(cur_mp, tx_c)), orig_ch, orig_mp, fin, origin_peer))) == fin : Nat},
            ih,
            p_st => rest_p => pair_elim(
              {M.schain_height(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(rest, bid <> cur_ch, M.nat_list_remove(cur_mp, tx_c)), orig_ch, orig_mp, fin, origin_peer))) == 1n+Nat.add(List.length(&2, Nat, cur_ch), List.length(&2, M.SideBlock, rest)) : Nat},
              {M.schain_finalized(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(rest, bid <> cur_ch, M.nat_list_remove(cur_mp, tx_c)), orig_ch, orig_mp, fin, origin_peer))) == fin : Nat},
              {M.rres_status(M.reorg_finish_apply(M.apply_side_batch(rest, bid <> cur_ch, M.nat_list_remove(cur_mp, tx_c)), orig_ch, orig_mp, fin, origin_peer)) == M.ReorgOk{} : M.ReorgStatus}
              & {M.schain_height(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(rest, bid <> cur_ch, M.nat_list_remove(cur_mp, tx_c)), orig_ch, orig_mp, fin, origin_peer))) == Nat.add(List.length(&2, Nat, cur_ch), 1n+List.length(&2, M.SideBlock, rest)) : Nat}
              & {M.schain_finalized(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(rest, bid <> cur_ch, M.nat_list_remove(cur_mp, tx_c)), orig_ch, orig_mp, fin, origin_peer))) == fin : Nat},
              rest_p,
              p_h => p_fin =>
                (p_st,
                 (Equal.trans(Nat,
                    M.schain_height(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(rest, bid <> cur_ch, M.nat_list_remove(cur_mp, tx_c)), orig_ch, orig_mp, fin, origin_peer))),
                    1n+Nat.add(List.length(&2, Nat, cur_ch), List.length(&2, M.SideBlock, rest)),
                    Nat.add(List.length(&2, Nat, cur_ch), 1n+List.length(&2, M.SideBlock, rest)),
                    p_h,
                    Equal.sym(Nat, Nat.add(List.length(&2, Nat, cur_ch), 1n+List.length(&2, M.SideBlock, rest)), 1n+Nat.add(List.length(&2, Nat, cur_ch), List.length(&2, M.SideBlock, rest)), Arith.add_succ_r(List.length(&2, Nat, cur_ch), List.length(&2, M.SideBlock, rest)))),
                  p_fin))))

# Law 8
def Laws.reorg_valid_longer_side_commits_and_advances_height(ch, mp, fin, fork_h, side, origin_peer, h_fork, h_depth, h_long, h_good):
  +frontier = List.length(&2, Nat, ch)
  +depth = Nat.sub(frontier, fork_h)
  +cap = M.effective_reorg_cap(frontier, fin)
  +tail_h = Nat.add(fork_h, List.length(&2, M.SideBlock, side))
  +base_ch = M.nat_list_drop(depth, ch)
  dup_k(Bool, Nat.is_le(fork_h, frontier), True{},
    {M.rres_status(M.reorg_import(M.SChain{ch, mp, fin}, fork_h, side, origin_peer)) == M.ReorgOk{} : M.ReorgStatus}
    & {M.schain_height(M.rres_chain(M.reorg_import(M.SChain{ch, mp, fin}, fork_h, side, origin_peer))) == tail_h : Nat}
    & {M.schain_finalized(M.rres_chain(M.reorg_import(M.SChain{ch, mp, fin}, fork_h, side, origin_peer))) == fin : Nat},
    h_fork,
    hf1 => hf2 =>
      h_ok_t = Arith.bool_and_intro(Nat.is_le(fork_h, frontier), Nat.is_le(depth, cap), hf1, h_depth)
      e1 = cong(Bool, M.ReorgRes,
        Bool.and(Nat.is_le(fork_h, frontier), Nat.is_le(depth, cap)),
        True{},
        b => M.reorg_check_depth(b, ch, mp, fin, frontier, fork_h, depth, side, origin_peer),
        h_ok_t)
      e2 = cong(Bool, M.ReorgRes,
        Nat.is_lt(frontier, tail_h),
        True{},
        b => M.reorg_check_longer(b, ch, mp, fin, depth, side, origin_peer),
        h_long)
      e_res = Equal.trans(M.ReorgRes,
        M.reorg_import(M.SChain{ch, mp, fin}, fork_h, side, origin_peer),
        M.reorg_check_longer(Nat.is_lt(frontier, tail_h), ch, mp, fin, depth, side, origin_peer),
        M.reorg_finish_apply(M.apply_side_batch(side, base_ch, mp), ch, mp, fin, origin_peer),
        e1, e2)
      e_base_len = Equal.trans(Nat,
        List.length(&2, Nat, base_ch),
        Nat.sub(frontier, depth),
        fork_h,
        len_drop(depth, ch),
        nat_sub_sub_le(frontier, fork_h, hf2))
      props = apply_side_ok_props(side, base_ch, mp, ch, mp, fin, origin_peer, h_good)
      %Equal.sym(M.ReorgRes,
        M.reorg_import(M.SChain{ch, mp, fin}, fork_h, side, origin_peer),
        M.reorg_finish_apply(M.apply_side_batch(side, base_ch, mp), ch, mp, fin, origin_peer),
        e_res) : {M.rres_status(_) == M.ReorgOk{} : M.ReorgStatus}
                 & {M.schain_height(M.rres_chain(_)) == tail_h : Nat}
                 & {M.schain_finalized(M.rres_chain(_)) == fin : Nat}
      pair_elim(
        {M.rres_status(M.reorg_finish_apply(M.apply_side_batch(side, base_ch, mp), ch, mp, fin, origin_peer)) == M.ReorgOk{} : M.ReorgStatus},
        {M.schain_height(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(side, base_ch, mp), ch, mp, fin, origin_peer))) == Nat.add(List.length(&2, Nat, base_ch), List.length(&2, M.SideBlock, side)) : Nat}
        & {M.schain_finalized(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(side, base_ch, mp), ch, mp, fin, origin_peer))) == fin : Nat},
        {M.rres_status(M.reorg_finish_apply(M.apply_side_batch(side, base_ch, mp), ch, mp, fin, origin_peer)) == M.ReorgOk{} : M.ReorgStatus}
        & {M.schain_height(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(side, base_ch, mp), ch, mp, fin, origin_peer))) == tail_h : Nat}
        & {M.schain_finalized(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(side, base_ch, mp), ch, mp, fin, origin_peer))) == fin : Nat},
        props,
        p_st => rest_p => pair_elim(
          {M.schain_height(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(side, base_ch, mp), ch, mp, fin, origin_peer))) == Nat.add(List.length(&2, Nat, base_ch), List.length(&2, M.SideBlock, side)) : Nat},
          {M.schain_finalized(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(side, base_ch, mp), ch, mp, fin, origin_peer))) == fin : Nat},
          {M.rres_status(M.reorg_finish_apply(M.apply_side_batch(side, base_ch, mp), ch, mp, fin, origin_peer)) == M.ReorgOk{} : M.ReorgStatus}
          & {M.schain_height(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(side, base_ch, mp), ch, mp, fin, origin_peer))) == tail_h : Nat}
          & {M.schain_finalized(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(side, base_ch, mp), ch, mp, fin, origin_peer))) == fin : Nat},
          rest_p,
          p_h => p_fin =>
            (p_st,
             (Equal.trans(Nat,
                M.schain_height(M.rres_chain(M.reorg_finish_apply(M.apply_side_batch(side, base_ch, mp), ch, mp, fin, origin_peer))),
                Nat.add(List.length(&2, Nat, base_ch), List.length(&2, M.SideBlock, side)),
                tail_h,
                p_h,
                cong(Nat, Nat, List.length(&2, Nat, base_ch), fork_h, x => Nat.add(x, List.length(&2, M.SideBlock, side)), e_base_len)),
              p_fin)))))

# =============================================================================
# Section 3: Laws 9-11 (Peer Quarantine & Session Attribution)
# =============================================================================

# Law 9
def Laws.side_chain_invalid_quarantines_origin_peer_only(qs, origin_peer, other, sc, h_neq):
  p1 = cong(Bool, Bool, Nat.is_eq(origin_peer, origin_peer), True{}, b => Bool.or(b, M.nat_list_mem(qs, origin_peer)), Arith.nat_eq_refl(origin_peer))
  p2 = bool_or_false_l(Nat.is_eq(origin_peer, other), M.nat_list_mem(qs, other), h_neq)
  (p1, p2)

law nat_list_remove_mem_self_step:
  for c: Bool
  for +x: Nat
  for +rest1: List<&2, Nat>
  for +target: Nat
  for hc: {Nat.is_eq(x, target) == c : Bool}
  for hih: {M.nat_list_mem(rest1, target) == False{} : Bool}
  {M.nat_list_mem(M.pick_nat_list(c, rest1, x <> rest1), target) == False{} : Bool}

def nat_list_remove_mem_self_step(c, x, rest1, target, hc, hih):
  match c:
    case True{}:
      hih
    case False{}:
      Equal.trans(Bool, Bool.or(Nat.is_eq(x, target), M.nat_list_mem(rest1, target)), M.nat_list_mem(rest1, target), False{},
        bool_or_false_l(Nat.is_eq(x, target), M.nat_list_mem(rest1, target), hc),
        hih)

law nat_list_remove_mem_self:
  for +cs: List<&2, Nat>
  for +target: Nat
  {M.nat_list_mem(M.nat_list_remove(cs, target), target) == False{} : Bool}

def nat_list_remove_mem_self(cs, target):
  match cs:
    case Nil{}:
      {==}
    case +x <> +rest:
      nat_list_remove_mem_self_step(Nat.is_eq(x, target), x, M.nat_list_remove(rest, target), target, {==}, nat_list_remove_mem_self(rest, target))

law nat_list_remove_mem_other_step:
  for c: Bool
  for +x: Nat
  for +rest: List<&2, Nat>
  for +rest1: List<&2, Nat>
  for +target: Nat
  for +other: Nat
  for hc: {Nat.is_eq(x, target) == c : Bool}
  for h_neq: {Nat.is_eq(target, other) == False{} : Bool}
  for hih: {M.nat_list_mem(rest1, other) == M.nat_list_mem(rest, other) : Bool}
  {M.nat_list_mem(M.pick_nat_list(c, rest1, x <> rest1), other) == Bool.or(Nat.is_eq(x, other), M.nat_list_mem(rest, other)) : Bool}

def nat_list_remove_mem_other_step(c, x, rest, rest1, target, other, hc, h_neq, hih):
  match c:
    case True{}:
      ex = Arith.nat_eq_to_equal(x, target, hc)
      h_xo_f = Equal.trans(Bool, Nat.is_eq(x, other), Nat.is_eq(target, other), False{},
        cong(Nat, Bool, x, target, v => Nat.is_eq(v, other), ex), h_neq)
      Equal.trans(Bool, M.nat_list_mem(rest1, other), M.nat_list_mem(rest, other), Bool.or(Nat.is_eq(x, other), M.nat_list_mem(rest, other)),
        hih,
        Equal.sym(Bool, Bool.or(Nat.is_eq(x, other), M.nat_list_mem(rest, other)), M.nat_list_mem(rest, other),
          bool_or_false_l(Nat.is_eq(x, other), M.nat_list_mem(rest, other), h_xo_f)))
    case False{}:
      cong(Bool, Bool, M.nat_list_mem(rest1, other), M.nat_list_mem(rest, other), b => Bool.or(Nat.is_eq(x, other), b), hih)

law nat_list_remove_mem_other:
  for +cs: List<&2, Nat>
  for +target: Nat
  for +other: Nat
  for h_neq: {Nat.is_eq(target, other) == False{} : Bool}
  {M.nat_list_mem(M.nat_list_remove(cs, target), other) == M.nat_list_mem(cs, other) : Bool}

def nat_list_remove_mem_other(cs, target, other, h_neq):
  match cs:
    case Nil{}:
      {==}
    case +x <> +rest:
      dup_k(Bool, Nat.is_eq(target, other), False{},
        {M.nat_list_mem(M.nat_list_remove(x <> rest, target), other) == M.nat_list_mem(x <> rest, other) : Bool},
        h_neq,
        hn1 => hn2 =>
          nat_list_remove_mem_other_step(Nat.is_eq(x, target), x, rest, M.nat_list_remove(rest, target), target, other, {==}, hn1, nat_list_remove_mem_other(rest, target, other, hn2)))

# Law 10
def Laws.batch_rejected_drops_session_origin(cs, idx, err, session_origin, other, h_fail, h_neq):
  match err:
    case M.VOk{}:
      Arith.absurd(
        {M.nat_list_mem(cs, session_origin) == False{} : Bool}
        & {M.nat_list_mem(cs, other) == M.nat_list_mem(cs, other) : Bool},
        Arith.bool_true_ne_false(h_fail))
    case M.VErrContext{}:
      (nat_list_remove_mem_self(cs, session_origin), nat_list_remove_mem_other(cs, session_origin, other, h_neq))
    case M.VErrHash{}:
      (nat_list_remove_mem_self(cs, session_origin), nat_list_remove_mem_other(cs, session_origin, other, h_neq))
    case M.VErrSig{}:
      (nat_list_remove_mem_self(cs, session_origin), nat_list_remove_mem_other(cs, session_origin, other, h_neq))
    case M.VErrPoW{}:
      (nat_list_remove_mem_self(cs, session_origin), nat_list_remove_mem_other(cs, session_origin, other, h_neq))
    case M.VErrState{}:
      (nat_list_remove_mem_self(cs, session_origin), nat_list_remove_mem_other(cs, session_origin, other, h_neq))

law nat_list_remove_idem_step:
  for c: Bool
  for +x: Nat
  for +rest1: List<&2, Nat>
  for +target: Nat
  for hc: {Nat.is_eq(x, target) == c : Bool}
  for hih: {M.nat_list_remove(rest1, target) == rest1 : List<&2, Nat>}
  {M.nat_list_remove(M.pick_nat_list(c, rest1, x <> rest1), target) == M.pick_nat_list(c, rest1, x <> rest1) : List<&2, Nat>}

def nat_list_remove_idem_step(c, x, rest1, target, hc, hih):
  match c:
    case True{}:
      hih
    case False{}:
      e1 = cong(Bool, List<&2, Nat>, Nat.is_eq(x, target), False{}, b => M.pick_nat_list(b, M.nat_list_remove(rest1, target), x <> M.nat_list_remove(rest1, target)), hc)
      e2 = cong(List<&2, Nat>, List<&2, Nat>, M.nat_list_remove(rest1, target), rest1, r => x <> r, hih)
      Equal.trans(List<&2, Nat>,
        M.pick_nat_list(Nat.is_eq(x, target), M.nat_list_remove(rest1, target), x <> M.nat_list_remove(rest1, target)),
        x <> M.nat_list_remove(rest1, target),
        x <> rest1,
        e1, e2)

law nat_list_remove_idem:
  for +cs: List<&2, Nat>
  for +target: Nat
  {M.nat_list_remove(M.nat_list_remove(cs, target), target) == M.nat_list_remove(cs, target) : List<&2, Nat>}

def nat_list_remove_idem(cs, target):
  match cs:
    case Nil{}:
      {==}
    case +x <> +rest:
      nat_list_remove_idem_step(Nat.is_eq(x, target), x, M.nat_list_remove(rest, target), target, {==}, nat_list_remove_idem(rest, target))

# Law 11
def Laws.quarantine_and_drop_idempotent(qs, cs, p, q, sc, idx):
  ({==},
   ({==},
    (bool_or_idem(Nat.is_eq(p, q), M.nat_list_mem(qs, q)),
     nat_list_remove_idem(cs, p))))

# =============================================================================
# Section 4: Laws 12-18 (RequestBudget, PeerDB Eviction, Fanout & Story)
# =============================================================================

law budget_charge_go:
  for c: Bool
  for +new_debt: Nat
  for +burst: Nat
  for hc: {Nat.is_lt(burst, new_debt) == c : Bool}
  {Nat.is_le(M.bres_debt(M.budget_charge_step(c, new_debt, burst)), burst) == True{} : Bool}
  & {M.bres_allowed(M.budget_charge_step(c, new_debt, burst)) == Nat.is_le(new_debt, burst) : Bool}

def budget_charge_go(c, new_debt, burst, hc):
  match c:
    case True{}:
      (Arith.nat_le_refl(burst),
       Equal.sym(Bool, Nat.is_le(new_debt, burst), False{}, nat_lt_not_le_bool(burst, new_debt, hc)))
    case False{}:
      h_le = Arith.nat_lt_false_implies_le(burst, new_debt, hc)
      dup_k(Bool, Nat.is_le(new_debt, burst), True{},
        {Nat.is_le(new_debt, burst) == True{} : Bool} & {True{} == Nat.is_le(new_debt, burst) : Bool},
        h_le,
        h1 => h2 => (h1, Equal.sym(Bool, Nat.is_le(new_debt, burst), True{}, h2)))

# Law 12
def Laws.request_budget_bounded_debt_and_burst_disconnect(debt, base_cost, misses, burst):
  +new_debt = Nat.add(debt, Nat.add(base_cost, Nat.mul(8n, misses)))
  budget_charge_go(Nat.is_lt(burst, new_debt), new_debt, burst, {==})

# Law 13
def Laws.request_budget_miss_penalty_8x_and_refill_monotone(base_cost, misses, debt, elapsed, rate):
  +m = Nat.mul(8n, misses)
  e_mul = Arith.mul_succ_r(8n, misses)
  p1 = Equal.trans(Nat,
    Nat.add(base_cost, Nat.mul(8n, 1n+misses)),
    Nat.add(base_cost, Nat.add(8n, m)),
    Nat.add(8n, Nat.add(base_cost, m)),
    cong(Nat, Nat, Nat.mul(8n, 1n+misses), Nat.add(8n, m), x => Nat.add(base_cost, x), e_mul),
    Equal.trans(Nat,
      Nat.add(base_cost, Nat.add(8n, m)),
      Nat.add(Nat.add(base_cost, 8n), m),
      Nat.add(8n, Nat.add(base_cost, m)),
      Equal.sym(Nat, Nat.add(Nat.add(base_cost, 8n), m), Nat.add(base_cost, Nat.add(8n, m)), Arith.add_assoc(base_cost, 8n, m)),
      Equal.trans(Nat,
        Nat.add(Nat.add(base_cost, 8n), m),
        Nat.add(Nat.add(8n, base_cost), m),
        Nat.add(8n, Nat.add(base_cost, m)),
        cong(Nat, Nat, Nat.add(base_cost, 8n), Nat.add(8n, base_cost), x => Nat.add(x, m), Arith.add_comm(base_cost, 8n)),
        Arith.add_assoc(8n, base_cost, m))))
  p2 = nat_sub_le(debt, Nat.mul(elapsed, rate))
  +er = Nat.mul(elapsed, rate)
  h_mul_le = Equal.trans(Bool,
    Nat.is_le(er, Nat.add(rate, er)),
    Nat.is_le(er, Nat.add(er, rate)),
    True{},
    cong(Nat, Bool, Nat.add(rate, er), Nat.add(er, rate), x => Nat.is_le(er, x), Arith.add_comm(rate, er)),
    Arith.nat_le_add_r(er, rate))
  p3 = nat_sub_anti_r(debt, er, Nat.add(rate, er), h_mul_le)
  (p1, (p2, p3))

# --- PeerDB Helpers (Laws 14-16) ---

law prec_eq_to_equal:
  for +a: M.PeerRec
  for +b: M.PeerRec
  for h: {M.prec_eq(a, b) == True{} : Bool}
  {a == b : M.PeerRec}

def prec_eq_to_equal(a, b, h):
  match a b:
    case M.PRec{+i1, +o1, +f1, +l1} M.PRec{+i2, +o2, +f2, +l2}:
      and_k(Nat.is_eq(i1, i2), Bool.and(Nat.is_eq(o1, o2), Bool.and(Nat.is_eq(f1, f2), Nat.is_eq(l1, l2))),
        {M.PRec{i1, o1, f1, l1} == M.PRec{i2, o2, f2, l2} : M.PeerRec}, h,
        hi => hrest1 => and_k(Nat.is_eq(o1, o2), Bool.and(Nat.is_eq(f1, f2), Nat.is_eq(l1, l2)),
          {M.PRec{i1, o1, f1, l1} == M.PRec{i2, o2, f2, l2} : M.PeerRec}, hrest1,
          ho => hrest2 => and_k(Nat.is_eq(f1, f2), Nat.is_eq(l1, l2),
            {M.PRec{i1, o1, f1, l1} == M.PRec{i2, o2, f2, l2} : M.PeerRec}, hrest2,
            hf => hl =>
              %Arith.nat_eq_to_equal(i1, i2, hi) : {M.PRec{i1, o1, f1, l1} == M.PRec{_, o2, f2, l2} : M.PeerRec}
              %Arith.nat_eq_to_equal(o1, o2, ho) : {M.PRec{i1, o1, f1, l1} == M.PRec{i1, _, f2, l2} : M.PeerRec}
              %Arith.nat_eq_to_equal(f1, f2, hf) : {M.PRec{i1, o1, f1, l1} == M.PRec{i1, o1, _, l2} : M.PeerRec}
              %Arith.nat_eq_to_equal(l1, l2, hl) : {M.PRec{i1, o1, f1, l1} == M.PRec{i1, o1, f1, _} : M.PeerRec}
              {==})))

law newcomer_step_preserves:
  for c_new: Bool
  for b_lt_c: Bool
  for +all: List<&2, M.PeerRec>
  for +now: Nat
  for +est_age: Nat
  for +cand: M.PeerRec
  for +best: M.PeerRec
  for hc_new: {M.peer_is_newcomer(now, est_age, cand) == c_new : Bool}
  for hb_new: {M.peer_is_newcomer(now, est_age, best) == True{} : Bool}
  for hlt: {Nat.is_lt(M.prec_first(best), M.prec_first(cand)) == b_lt_c : Bool}
  {M.peer_is_newcomer(now, est_age,
     M.pick_peer(M.peer_better_step(True{}, c_new, True{}, M.prec_first(cand), M.prec_first(best),
       M.origin_count(all, M.prec_origin(cand)), M.origin_count(all, M.prec_origin(best)),
       M.prec_last(cand), M.prec_last(best)), cand, best)) == True{} : Bool}
  & {Nat.is_le(M.prec_first(best), M.prec_first(
       M.pick_peer(M.peer_better_step(True{}, c_new, True{}, M.prec_first(cand), M.prec_first(best),
         M.origin_count(all, M.prec_origin(cand)), M.origin_count(all, M.prec_origin(best)),
         M.prec_last(cand), M.prec_last(best)), cand, best))) == True{} : Bool}

def newcomer_step_preserves(c_new, b_lt_c, all, now, est_age, cand, best, hc_new, hb_new, hlt):
  match c_new:
    case False{}:
      (hb_new, Arith.nat_le_refl(M.prec_first(best)))
    case True{}:
      match b_lt_c:
        case True{}:
          dup_k(Bool, Nat.is_lt(M.prec_first(best), M.prec_first(cand)), True{},
            {M.peer_is_newcomer(now, est_age, M.pick_peer(Nat.is_lt(M.prec_first(best), M.prec_first(cand)), cand, best)) == True{} : Bool}
            & {Nat.is_le(M.prec_first(best), M.prec_first(M.pick_peer(Nat.is_lt(M.prec_first(best), M.prec_first(cand)), cand, best))) == True{} : Bool},
            hlt,
            hlt1 => hlt2 =>
              e_pick = cong(Bool, M.PeerRec, Nat.is_lt(M.prec_first(best), M.prec_first(cand)), True{}, b => M.pick_peer(b, cand, best), hlt1)
              %Equal.sym(M.PeerRec, M.pick_peer(Nat.is_lt(M.prec_first(best), M.prec_first(cand)), cand, best), cand, e_pick) :
                {M.peer_is_newcomer(now, est_age, _) == True{} : Bool} & {Nat.is_le(M.prec_first(best), M.prec_first(_)) == True{} : Bool}
              (hc_new, Arith.nat_lt_implies_le(M.prec_first(best), M.prec_first(cand), hlt2)))
        case False{}:
          e_pick = cong(Bool, M.PeerRec, Nat.is_lt(M.prec_first(best), M.prec_first(cand)), False{}, b => M.pick_peer(b, cand, best), hlt)
          %Equal.sym(M.PeerRec, M.pick_peer(Nat.is_lt(M.prec_first(best), M.prec_first(cand)), cand, best), best, e_pick) :
            {M.peer_is_newcomer(now, est_age, _) == True{} : Bool} & {Nat.is_le(M.prec_first(best), M.prec_first(_)) == True{} : Bool}
          (hb_new, Arith.nat_le_refl(M.prec_first(best)))

law fold_preserves_newcomer:
  for +rest: List<&2, M.PeerRec>
  for +all: List<&2, M.PeerRec>
  for +now: Nat
  for +est_age: Nat
  for +best: M.PeerRec
  for hb: {M.peer_is_newcomer(now, est_age, best) == True{} : Bool}
  {M.peer_is_newcomer(now, est_age, M.peerdb_fold_victim(rest, all, now, est_age, best)) == True{} : Bool}
  & {Nat.is_le(M.prec_first(best), M.prec_first(M.peerdb_fold_victim(rest, all, now, est_age, best))) == True{} : Bool}

def fold_preserves_newcomer(rest, all, now, est_age, best, hb):
  match rest:
    case Nil{}:
      (hb, Arith.nat_le_refl(M.prec_first(best)))
    case +cand <> +tail:
      +nb = M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best)
      +nb_rew = M.pick_peer(M.peer_better_step(True{}, M.peer_is_newcomer(now, est_age, cand), True{}, M.prec_first(cand), M.prec_first(best),
        M.origin_count(all, M.prec_origin(cand)), M.origin_count(all, M.prec_origin(best)),
        M.prec_last(cand), M.prec_last(best)), cand, best)
      dup_k(Bool, M.peer_is_newcomer(now, est_age, best), True{},
        {M.peer_is_newcomer(now, est_age, M.peerdb_fold_victim(tail, all, now, est_age, nb)) == True{} : Bool}
        & {Nat.is_le(M.prec_first(best), M.prec_first(M.peerdb_fold_victim(tail, all, now, est_age, nb))) == True{} : Bool},
        hb,
        hb1 => hb2 =>
          e_nb = cong(Bool, M.PeerRec, M.peer_is_newcomer(now, est_age, best), True{},
            b => M.pick_peer(M.peer_better_step(True{}, M.peer_is_newcomer(now, est_age, cand), b, M.prec_first(cand), M.prec_first(best),
              M.origin_count(all, M.prec_origin(cand)), M.origin_count(all, M.prec_origin(best)),
              M.prec_last(cand), M.prec_last(best)), cand, best),
            hb1)
          step = newcomer_step_preserves(M.peer_is_newcomer(now, est_age, cand), Nat.is_lt(M.prec_first(best), M.prec_first(cand)), all, now, est_age, cand, best, {==}, hb2, {==})
          dup_k(M.PeerRec, nb, nb_rew,
            {M.peer_is_newcomer(now, est_age, M.peerdb_fold_victim(tail, all, now, est_age, nb)) == True{} : Bool}
            & {Nat.is_le(M.prec_first(best), M.prec_first(M.peerdb_fold_victim(tail, all, now, est_age, nb))) == True{} : Bool},
            e_nb,
            en1 => en2 => pair_elim(
              {M.peer_is_newcomer(now, est_age, nb_rew) == True{} : Bool},
              {Nat.is_le(M.prec_first(best), M.prec_first(nb_rew)) == True{} : Bool},
              {M.peer_is_newcomer(now, est_age, M.peerdb_fold_victim(tail, all, now, est_age, nb)) == True{} : Bool}
              & {Nat.is_le(M.prec_first(best), M.prec_first(M.peerdb_fold_victim(tail, all, now, est_age, nb))) == True{} : Bool},
              step,
              h_nb_new_rew => h_nb_le_rew =>
                h_nb_new = Equal.trans(Bool, M.peer_is_newcomer(now, est_age, nb), M.peer_is_newcomer(now, est_age, nb_rew), True{},
                  cong(M.PeerRec, Bool, nb, nb_rew, q => M.peer_is_newcomer(now, est_age, q), en1), h_nb_new_rew)
                h_nb_le = Equal.trans(Bool, Nat.is_le(M.prec_first(best), M.prec_first(nb)), Nat.is_le(M.prec_first(best), M.prec_first(nb_rew)), True{},
                  cong(M.PeerRec, Bool, nb, nb_rew, q => Nat.is_le(M.prec_first(best), M.prec_first(q)), en2), h_nb_le_rew)
                ih = fold_preserves_newcomer(tail, all, now, est_age, nb, h_nb_new)
                pair_elim(
                  {M.peer_is_newcomer(now, est_age, M.peerdb_fold_victim(tail, all, now, est_age, nb)) == True{} : Bool},
                  {Nat.is_le(M.prec_first(nb), M.prec_first(M.peerdb_fold_victim(tail, all, now, est_age, nb))) == True{} : Bool},
                  {M.peer_is_newcomer(now, est_age, M.peerdb_fold_victim(tail, all, now, est_age, nb)) == True{} : Bool}
                  & {Nat.is_le(M.prec_first(best), M.prec_first(M.peerdb_fold_victim(tail, all, now, est_age, nb))) == True{} : Bool},
                  ih,
                  ih_new => ih_le => (ih_new, Arith.nat_le_trans(M.prec_first(best), M.prec_first(nb), M.prec_first(M.peerdb_fold_victim(tail, all, now, est_age, nb)), h_nb_le, ih_le))))))

law newcomer_step_hits_cand:
  for b_new: Bool
  for b_lt_c: Bool
  for +all: List<&2, M.PeerRec>
  for +now: Nat
  for +est_age: Nat
  for +cand: M.PeerRec
  for +best: M.PeerRec
  for hc_new: {M.peer_is_newcomer(now, est_age, cand) == True{} : Bool}
  for hb_new: {M.peer_is_newcomer(now, est_age, best) == b_new : Bool}
  for hlt: {Nat.is_lt(M.prec_first(best), M.prec_first(cand)) == b_lt_c : Bool}
  {M.peer_is_newcomer(now, est_age,
     M.pick_peer(M.peer_better_step(True{}, True{}, b_new, M.prec_first(cand), M.prec_first(best),
       M.origin_count(all, M.prec_origin(cand)), M.origin_count(all, M.prec_origin(best)),
       M.prec_last(cand), M.prec_last(best)), cand, best)) == True{} : Bool}
  & {Nat.is_le(M.prec_first(cand), M.prec_first(
       M.pick_peer(M.peer_better_step(True{}, True{}, b_new, M.prec_first(cand), M.prec_first(best),
         M.origin_count(all, M.prec_origin(cand)), M.origin_count(all, M.prec_origin(best)),
         M.prec_last(cand), M.prec_last(best)), cand, best))) == True{} : Bool}

def newcomer_step_hits_cand(b_new, b_lt_c, all, now, est_age, cand, best, hc_new, hb_new, hlt):
  match b_new:
    case False{}:
      (hc_new, Arith.nat_le_refl(M.prec_first(cand)))
    case True{}:
      match b_lt_c:
        case True{}:
          e_pick = cong(Bool, M.PeerRec, Nat.is_lt(M.prec_first(best), M.prec_first(cand)), True{}, b => M.pick_peer(b, cand, best), hlt)
          %Equal.sym(M.PeerRec, M.pick_peer(Nat.is_lt(M.prec_first(best), M.prec_first(cand)), cand, best), cand, e_pick) :
            {M.peer_is_newcomer(now, est_age, _) == True{} : Bool} & {Nat.is_le(M.prec_first(cand), M.prec_first(_)) == True{} : Bool}
          (hc_new, Arith.nat_le_refl(M.prec_first(cand)))
        case False{}:
          dup_k(Bool, Nat.is_lt(M.prec_first(best), M.prec_first(cand)), False{},
            {M.peer_is_newcomer(now, est_age, M.pick_peer(Nat.is_lt(M.prec_first(best), M.prec_first(cand)), cand, best)) == True{} : Bool}
            & {Nat.is_le(M.prec_first(cand), M.prec_first(M.pick_peer(Nat.is_lt(M.prec_first(best), M.prec_first(cand)), cand, best))) == True{} : Bool},
            hlt,
            hlt1 => hlt2 =>
              e_pick = cong(Bool, M.PeerRec, Nat.is_lt(M.prec_first(best), M.prec_first(cand)), False{}, b => M.pick_peer(b, cand, best), hlt1)
              %Equal.sym(M.PeerRec, M.pick_peer(Nat.is_lt(M.prec_first(best), M.prec_first(cand)), cand, best), best, e_pick) :
                {M.peer_is_newcomer(now, est_age, _) == True{} : Bool} & {Nat.is_le(M.prec_first(cand), M.prec_first(_)) == True{} : Bool}
              (hb_new, Arith.nat_lt_false_implies_le(M.prec_first(best), M.prec_first(cand), hlt2)))

law fold_beats_rest_newcomer_case:
  for eq_cp: Bool
  for +cand: M.PeerRec
  for +tail: List<&2, M.PeerRec>
  for +all: List<&2, M.PeerRec>
  for +now: Nat
  for +est_age: Nat
  for +best: M.PeerRec
  for +p: M.PeerRec
  for heq: {M.prec_eq(cand, p) == eq_cp : Bool}
  for h_mem: {Bool.or(eq_cp, M.peer_mem(tail, p)) == True{} : Bool}
  for h_new: {M.peer_is_newcomer(now, est_age, p) == True{} : Bool}
  for h_rec: ({M.peer_mem(tail, p) == True{} : Bool}
              -> {M.peer_is_newcomer(now, est_age, M.peerdb_fold_victim(tail, all, now, est_age, M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best))) == True{} : Bool}
                 & {Nat.is_le(M.prec_first(p), M.prec_first(M.peerdb_fold_victim(tail, all, now, est_age, M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best)))) == True{} : Bool})
  {M.peer_is_newcomer(now, est_age, M.peerdb_fold_victim(tail, all, now, est_age, M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best))) == True{} : Bool}
  & {Nat.is_le(M.prec_first(p), M.prec_first(M.peerdb_fold_victim(tail, all, now, est_age, M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best)))) == True{} : Bool}

def fold_beats_rest_newcomer_case(eq_cp, cand, tail, all, now, est_age, best, p, heq, h_mem, h_new, h_rec):
  match eq_cp:
    case False{}:
      h_rec(h_mem)
    case True{}:
      e_cp = prec_eq_to_equal(cand, p, heq)
      dup_k(M.PeerRec, cand, p,
        {M.peer_is_newcomer(now, est_age, M.peerdb_fold_victim(tail, all, now, est_age, M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best))) == True{} : Bool}
        & {Nat.is_le(M.prec_first(p), M.prec_first(M.peerdb_fold_victim(tail, all, now, est_age, M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best)))) == True{} : Bool},
        e_cp,
        ecp1 => ecp2 =>
          %ecp1 : {M.peer_is_newcomer(now, est_age, M.peerdb_fold_victim(tail, all, now, est_age, M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best))) == True{} : Bool}
                  & {Nat.is_le(M.prec_first(_), M.prec_first(M.peerdb_fold_victim(tail, all, now, est_age, M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best)))) == True{} : Bool}
          h_cand_new = Equal.trans(Bool, M.peer_is_newcomer(now, est_age, cand), M.peer_is_newcomer(now, est_age, p), True{},
            cong(M.PeerRec, Bool, cand, p, q => M.peer_is_newcomer(now, est_age, q), ecp2), h_new)
          +nb = M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best)
          +nb_rew = M.pick_peer(M.peer_better_step(True{}, True{}, M.peer_is_newcomer(now, est_age, best), M.prec_first(cand), M.prec_first(best),
            M.origin_count(all, M.prec_origin(cand)), M.origin_count(all, M.prec_origin(best)),
            M.prec_last(cand), M.prec_last(best)), cand, best)
          dup_k(Bool, M.peer_is_newcomer(now, est_age, cand), True{},
            {M.peer_is_newcomer(now, est_age, M.peerdb_fold_victim(tail, all, now, est_age, nb)) == True{} : Bool}
            & {Nat.is_le(M.prec_first(cand), M.prec_first(M.peerdb_fold_victim(tail, all, now, est_age, nb))) == True{} : Bool},
            h_cand_new,
            hc1 => hc2 =>
              e_nb = cong(Bool, M.PeerRec, M.peer_is_newcomer(now, est_age, cand), True{},
                b => M.pick_peer(M.peer_better_step(True{}, b, M.peer_is_newcomer(now, est_age, best), M.prec_first(cand), M.prec_first(best),
                  M.origin_count(all, M.prec_origin(cand)), M.origin_count(all, M.prec_origin(best)),
                  M.prec_last(cand), M.prec_last(best)), cand, best),
                hc1)
              step = newcomer_step_hits_cand(M.peer_is_newcomer(now, est_age, best), Nat.is_lt(M.prec_first(best), M.prec_first(cand)), all, now, est_age, cand, best, hc2, {==}, {==})
              dup_k(M.PeerRec, nb, nb_rew,
                {M.peer_is_newcomer(now, est_age, M.peerdb_fold_victim(tail, all, now, est_age, nb)) == True{} : Bool}
                & {Nat.is_le(M.prec_first(cand), M.prec_first(M.peerdb_fold_victim(tail, all, now, est_age, nb))) == True{} : Bool},
                e_nb,
                en1 => en2 => pair_elim(
                  {M.peer_is_newcomer(now, est_age, nb_rew) == True{} : Bool},
                  {Nat.is_le(M.prec_first(cand), M.prec_first(nb_rew)) == True{} : Bool},
                  {M.peer_is_newcomer(now, est_age, M.peerdb_fold_victim(tail, all, now, est_age, nb)) == True{} : Bool}
                  & {Nat.is_le(M.prec_first(cand), M.prec_first(M.peerdb_fold_victim(tail, all, now, est_age, nb))) == True{} : Bool},
                  step,
                  h_nb_new_rew => h_nb_le_rew =>
                    h_nb_new = Equal.trans(Bool, M.peer_is_newcomer(now, est_age, nb), M.peer_is_newcomer(now, est_age, nb_rew), True{},
                      cong(M.PeerRec, Bool, nb, nb_rew, q => M.peer_is_newcomer(now, est_age, q), en1), h_nb_new_rew)
                    h_nb_le = Equal.trans(Bool, Nat.is_le(M.prec_first(cand), M.prec_first(nb)), Nat.is_le(M.prec_first(cand), M.prec_first(nb_rew)), True{},
                      cong(M.PeerRec, Bool, nb, nb_rew, q => Nat.is_le(M.prec_first(cand), M.prec_first(q)), en2), h_nb_le_rew)
                    ih = fold_preserves_newcomer(tail, all, now, est_age, nb, h_nb_new)
                    pair_elim(
                      {M.peer_is_newcomer(now, est_age, M.peerdb_fold_victim(tail, all, now, est_age, nb)) == True{} : Bool},
                      {Nat.is_le(M.prec_first(nb), M.prec_first(M.peerdb_fold_victim(tail, all, now, est_age, nb))) == True{} : Bool},
                      {M.peer_is_newcomer(now, est_age, M.peerdb_fold_victim(tail, all, now, est_age, nb)) == True{} : Bool}
                      & {Nat.is_le(M.prec_first(cand), M.prec_first(M.peerdb_fold_victim(tail, all, now, est_age, nb))) == True{} : Bool},
                      ih,
                      ih_new => ih_le => (ih_new, Arith.nat_le_trans(M.prec_first(cand), M.prec_first(nb), M.prec_first(M.peerdb_fold_victim(tail, all, now, est_age, nb)), h_nb_le, ih_le)))))))

law fold_beats_rest_newcomer:
  for +rest: List<&2, M.PeerRec>
  for +all: List<&2, M.PeerRec>
  for +now: Nat
  for +est_age: Nat
  for +best: M.PeerRec
  for +p: M.PeerRec
  for h_mem: {M.peer_mem(rest, p) == True{} : Bool}
  for h_new: {M.peer_is_newcomer(now, est_age, p) == True{} : Bool}
  {M.peer_is_newcomer(now, est_age, M.peerdb_fold_victim(rest, all, now, est_age, best)) == True{} : Bool}
  & {Nat.is_le(M.prec_first(p), M.prec_first(M.peerdb_fold_victim(rest, all, now, est_age, best))) == True{} : Bool}

def fold_beats_rest_newcomer(rest, all, now, est_age, best, p, h_mem, h_new):
  match rest:
    case Nil{}:
      Arith.absurd(
        {M.peer_is_newcomer(now, est_age, best) == True{} : Bool}
        & {Nat.is_le(M.prec_first(p), M.prec_first(best)) == True{} : Bool},
        Arith.bool_false_ne_true(h_mem))
    case +cand <> +tail:
      +nb = M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best)
      dup_k(Bool, M.peer_is_newcomer(now, est_age, p), True{},
        {M.peer_is_newcomer(now, est_age, M.peerdb_fold_victim(tail, all, now, est_age, nb)) == True{} : Bool}
        & {Nat.is_le(M.prec_first(p), M.prec_first(M.peerdb_fold_victim(tail, all, now, est_age, nb))) == True{} : Bool},
        h_new,
        hn1 => hn2 =>
          fold_beats_rest_newcomer_case(
            M.prec_eq(cand, p), cand, tail, all, now, est_age, best, p,
            {==}, h_mem, hn1,
            hm_tail => fold_beats_rest_newcomer(tail, all, now, est_age, nb, p, hm_tail, hn2)))

law law14_dispatch:
  for eq_hp: Bool
  for +head: M.PeerRec
  for +tail: List<&2, M.PeerRec>
  for +now: Nat
  for +est_age: Nat
  for +p: M.PeerRec
  for heq: {M.prec_eq(head, p) == eq_hp : Bool}
  for h_mem: {Bool.or(eq_hp, M.peer_mem(tail, p)) == True{} : Bool}
  for h_new: {M.peer_is_newcomer(now, est_age, p) == True{} : Bool}
  {M.peer_is_newcomer(now, est_age, M.peerdb_select_victim(head, tail, now, est_age)) == True{} : Bool}
  & {Nat.is_le(M.prec_first(p), M.prec_first(M.peerdb_select_victim(head, tail, now, est_age))) == True{} : Bool}

def law14_dispatch(eq_hp, head, tail, now, est_age, p, heq, h_mem, h_new):
  match eq_hp:
    case False{}:
      fold_beats_rest_newcomer(tail, head <> tail, now, est_age, head, p, h_mem, h_new)
    case True{}:
      e_hp = prec_eq_to_equal(head, p, heq)
      dup_k(M.PeerRec, head, p,
        {M.peer_is_newcomer(now, est_age, M.peerdb_select_victim(head, tail, now, est_age)) == True{} : Bool}
        & {Nat.is_le(M.prec_first(p), M.prec_first(M.peerdb_select_victim(head, tail, now, est_age))) == True{} : Bool},
        e_hp,
        ehp1 => ehp2 =>
          %ehp1 : {M.peer_is_newcomer(now, est_age, M.peerdb_select_victim(head, tail, now, est_age)) == True{} : Bool}
                  & {Nat.is_le(M.prec_first(_), M.prec_first(M.peerdb_select_victim(head, tail, now, est_age))) == True{} : Bool}
          h_head_new = Equal.trans(Bool, M.peer_is_newcomer(now, est_age, head), M.peer_is_newcomer(now, est_age, p), True{},
            cong(M.PeerRec, Bool, head, p, q => M.peer_is_newcomer(now, est_age, q), ehp2), h_new)
          fold_preserves_newcomer(tail, head <> tail, now, est_age, head, h_head_new))

# Law 14
def Laws.peerdb_evicts_youngest_newcomer_before_established(head, tail, now, est_age, p, h_mem, h_new):
  law14_dispatch(M.prec_eq(head, p), head, tail, now, est_age, p, {==}, h_mem, h_new)

# --- Tier-2 Established Eviction Helpers (Law 15) ---

def EstDom(+all: List<&2, M.PeerRec>, +v: M.PeerRec, +p: M.PeerRec) -> Type:
  {Nat.is_le(M.origin_count(all, M.prec_origin(p)), M.origin_count(all, M.prec_origin(v))) == True{} : Bool}
  & ({M.origin_count(all, M.prec_origin(p)) == M.origin_count(all, M.prec_origin(v)) : Nat}
     -> {Nat.is_le(M.prec_last(v), M.prec_last(p)) == True{} : Bool})

law est_dom_refl:
  for +all: List<&2, M.PeerRec>
  for +p: M.PeerRec
  EstDom(all, p, p)

def est_dom_refl(all, p):
  (Arith.nat_le_refl(M.origin_count(all, M.prec_origin(p))), _ => Arith.nat_le_refl(M.prec_last(p)))

law est_dom_trans:
  for +all: List<&2, M.PeerRec>
  for +a: M.PeerRec
  for +b: M.PeerRec
  for +c: M.PeerRec
  for hba: EstDom(all, b, a)
  for hcb: EstDom(all, c, b)
  EstDom(all, c, a)

def est_dom_trans(all, a, b, c, hba, hcb):
  +ca = M.origin_count(all, M.prec_origin(a))
  +cb = M.origin_count(all, M.prec_origin(b))
  +cc = M.origin_count(all, M.prec_origin(c))
  pair_elim(
    {Nat.is_le(ca, cb) == True{} : Bool},
    {ca == cb : Nat} -> {Nat.is_le(M.prec_last(b), M.prec_last(a)) == True{} : Bool},
    EstDom(all, c, a),
    hba,
    le_ab => tie_ab => pair_elim(
      {Nat.is_le(cb, cc) == True{} : Bool},
      {cb == cc : Nat} -> {Nat.is_le(M.prec_last(c), M.prec_last(b)) == True{} : Bool},
      EstDom(all, c, a),
      hcb,
      le_bc => tie_bc =>
        dup_k(Bool, Nat.is_le(ca, cb), True{}, EstDom(all, c, a), le_ab,
          le_ab1 => le_ab2 => dup_k(Bool, Nat.is_le(cb, cc), True{}, EstDom(all, c, a), le_bc,
            le_bc1 => le_bc2 =>
              (Arith.nat_le_trans(ca, cb, cc, le_ab1, le_bc1),
               h_ac =>
                 dup_k(Nat, ca, cc, {Nat.is_le(M.prec_last(c), M.prec_last(a)) == True{} : Bool}, h_ac,
                   h_ac1 => h_ac2 =>
                     le_ba = Equal.trans(Bool, Nat.is_le(cb, ca), Nat.is_le(cb, cc), True{},
                       cong(Nat, Bool, ca, cc, x => Nat.is_le(cb, x), h_ac1), le_bc2)
                     e_ab = nat_le_antisym(ca, cb, le_ab2, le_ba)
                     dup_k(Nat, ca, cb, {Nat.is_le(M.prec_last(c), M.prec_last(a)) == True{} : Bool}, e_ab,
                       e_ab1 => e_ab2 =>
                         e_bc = Equal.trans(Nat, cb, ca, cc, Equal.sym(Nat, ca, cb, e_ab1), h_ac2)
                         Arith.nat_le_trans(M.prec_last(c), M.prec_last(b), M.prec_last(a), tie_bc(e_bc), tie_ab(e_ab2)))))))))

law est_step_both:
  for cmp_res: Cmp
  for lt_last: Bool
  for +all: List<&2, M.PeerRec>
  for +cand: M.PeerRec
  for +best: M.PeerRec
  for hcmp: {Nat.cmp(M.origin_count(all, M.prec_origin(best)), M.origin_count(all, M.prec_origin(cand))) == cmp_res : Cmp}
  for hlt: {Nat.is_lt(M.prec_last(cand), M.prec_last(best)) == lt_last : Bool}
  EstDom(all, M.pick_peer(M.established_better_cmp(cmp_res, M.prec_last(cand), M.prec_last(best)), cand, best), best)
  & EstDom(all, M.pick_peer(M.established_better_cmp(cmp_res, M.prec_last(cand), M.prec_last(best)), cand, best), cand)

def est_step_both(cmp_res, lt_last, all, cand, best, hcmp, hlt):
  match cmp_res:
    case LT{}:
      +bc = M.origin_count(all, M.prec_origin(best))
      +cc = M.origin_count(all, M.prec_origin(cand))
      h_lt = cong(Cmp, Bool, Nat.cmp(bc, cc), LT{}, Cmp.is_lt, hcmp)
      dup_k(Bool, Nat.is_lt(bc, cc), True{}, EstDom(all, cand, best) & EstDom(all, cand, cand), h_lt,
        hlt1 => hlt2 =>
          ((Arith.nat_lt_implies_le(bc, cc, hlt1),
            heq => Arith.absurd({Nat.is_le(M.prec_last(cand), M.prec_last(best)) == True{} : Bool},
              Arith.bool_false_ne_true(Equal.trans(Bool, False{}, Nat.is_lt(bc, bc), True{},
                Equal.sym(Bool, Nat.is_lt(bc, bc), False{}, Arith.nat_lt_irrefl(bc)),
                Equal.trans(Bool, Nat.is_lt(bc, bc), Nat.is_lt(bc, cc), True{},
                  cong(Nat, Bool, bc, cc, x => Nat.is_lt(bc, x), heq), hlt2))))),
           est_dom_refl(all, cand)))
    case GT{}:
      +bc = M.origin_count(all, M.prec_origin(best))
      +cc = M.origin_count(all, M.prec_origin(cand))
      h_lt = cmp_gt_to_lt(bc, cc, hcmp)
      dup_k(Bool, Nat.is_lt(cc, bc), True{}, EstDom(all, best, best) & EstDom(all, best, cand), h_lt,
        hlt1 => hlt2 =>
          (est_dom_refl(all, best),
           (Arith.nat_lt_implies_le(cc, bc, hlt1),
            heq => Arith.absurd({Nat.is_le(M.prec_last(best), M.prec_last(cand)) == True{} : Bool},
              Arith.bool_false_ne_true(Equal.trans(Bool, False{}, Nat.is_lt(cc, cc), True{},
                Equal.sym(Bool, Nat.is_lt(cc, cc), False{}, Arith.nat_lt_irrefl(cc)),
                Equal.trans(Bool, Nat.is_lt(cc, cc), Nat.is_lt(cc, bc), True{},
                  cong(Nat, Bool, cc, bc, x => Nat.is_lt(cc, x), heq), hlt2)))))))
    case EQ{}:
      match lt_last:
        case True{}:
          +bc = M.origin_count(all, M.prec_origin(best))
          +cc = M.origin_count(all, M.prec_origin(cand))
          e_cnt = Arith.nat_eq_to_equal(bc, cc, cong(Cmp, Bool, Nat.cmp(bc, cc), EQ{}, Cmp.is_eq, hcmp))
          dup_k(Bool, Nat.is_lt(M.prec_last(cand), M.prec_last(best)), True{},
            EstDom(all, M.pick_peer(Nat.is_lt(M.prec_last(cand), M.prec_last(best)), cand, best), best)
            & EstDom(all, M.pick_peer(Nat.is_lt(M.prec_last(cand), M.prec_last(best)), cand, best), cand),
            hlt,
            hlt1 => hlt2 =>
              e_pick = cong(Bool, M.PeerRec, Nat.is_lt(M.prec_last(cand), M.prec_last(best)), True{}, b => M.pick_peer(b, cand, best), hlt1)
              %Equal.sym(M.PeerRec, M.pick_peer(Nat.is_lt(M.prec_last(cand), M.prec_last(best)), cand, best), cand, e_pick) : EstDom(all, _, best) & EstDom(all, _, cand)
              le_bc = Equal.trans(Bool, Nat.is_le(bc, cc), Nat.is_le(cc, cc), True{},
                cong(Nat, Bool, bc, cc, x => Nat.is_le(x, cc), e_cnt), Arith.nat_le_refl(cc))
              ((le_bc, _ => Arith.nat_lt_implies_le(M.prec_last(cand), M.prec_last(best), hlt2)),
               est_dom_refl(all, cand)))
        case False{}:
          +bc = M.origin_count(all, M.prec_origin(best))
          +cc = M.origin_count(all, M.prec_origin(cand))
          e_cnt = Arith.nat_eq_to_equal(bc, cc, cong(Cmp, Bool, Nat.cmp(bc, cc), EQ{}, Cmp.is_eq, hcmp))
          dup_k(Bool, Nat.is_lt(M.prec_last(cand), M.prec_last(best)), False{},
            EstDom(all, M.pick_peer(Nat.is_lt(M.prec_last(cand), M.prec_last(best)), cand, best), best)
            & EstDom(all, M.pick_peer(Nat.is_lt(M.prec_last(cand), M.prec_last(best)), cand, best), cand),
            hlt,
            hlt1 => hlt2 =>
              e_pick = cong(Bool, M.PeerRec, Nat.is_lt(M.prec_last(cand), M.prec_last(best)), False{}, b => M.pick_peer(b, cand, best), hlt1)
              %Equal.sym(M.PeerRec, M.pick_peer(Nat.is_lt(M.prec_last(cand), M.prec_last(best)), cand, best), best, e_pick) : EstDom(all, _, best) & EstDom(all, _, cand)
              le_cb = Equal.trans(Bool, Nat.is_le(cc, bc), Nat.is_le(bc, bc), True{},
                cong(Nat, Bool, cc, bc, x => Nat.is_le(x, bc), Equal.sym(Nat, bc, cc, e_cnt)), Arith.nat_le_refl(bc))
              (est_dom_refl(all, best),
               (le_cb, _ => Arith.nat_lt_false_implies_le(M.prec_last(cand), M.prec_last(best), hlt2))))

law est_step_peer_better:
  for +all: List<&2, M.PeerRec>
  for +now: Nat
  for +est_age: Nat
  for +cand: M.PeerRec
  for +best: M.PeerRec
  for hc_est: {M.peer_is_newcomer(now, est_age, cand) == False{} : Bool}
  for hb_est: {M.peer_is_newcomer(now, est_age, best) == False{} : Bool}
  EstDom(all, M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best), best)
  & EstDom(all, M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best), cand)

def est_step_peer_better(all, now, est_age, cand, best, hc_est, hb_est):
  +bc = M.origin_count(all, M.prec_origin(best))
  +cc = M.origin_count(all, M.prec_origin(cand))
  e1 = cong(Bool, M.PeerRec, M.peer_is_newcomer(now, est_age, cand), False{},
    b => M.pick_peer(M.peer_better_step(True{}, b, M.peer_is_newcomer(now, est_age, best), M.prec_first(cand), M.prec_first(best), cc, bc, M.prec_last(cand), M.prec_last(best)), cand, best),
    hc_est)
  e2 = cong(Bool, M.PeerRec, M.peer_is_newcomer(now, est_age, best), False{},
    b => M.pick_peer(M.peer_better_step(True{}, False{}, b, M.prec_first(cand), M.prec_first(best), cc, bc, M.prec_last(cand), M.prec_last(best)), cand, best),
    hb_est)
  e_eq = Equal.trans(M.PeerRec,
    M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best),
    M.pick_peer(M.peer_better_step(True{}, False{}, M.peer_is_newcomer(now, est_age, best), M.prec_first(cand), M.prec_first(best), cc, bc, M.prec_last(cand), M.prec_last(best)), cand, best),
    M.pick_peer(M.established_better_cmp(Nat.cmp(bc, cc), M.prec_last(cand), M.prec_last(best)), cand, best),
    e1, e2)
  %Equal.sym(M.PeerRec,
    M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best),
    M.pick_peer(M.established_better_cmp(Nat.cmp(bc, cc), M.prec_last(cand), M.prec_last(best)), cand, best),
    e_eq) : EstDom(all, _, best) & EstDom(all, _, cand)
  est_step_both(Nat.cmp(bc, cc), Nat.is_lt(M.prec_last(cand), M.prec_last(best)), all, cand, best, {==}, {==})

law pick_peer_est:
  for b: Bool
  for +now: Nat
  for +est_age: Nat
  for +cand: M.PeerRec
  for +best: M.PeerRec
  for hc: {M.peer_is_newcomer(now, est_age, cand) == False{} : Bool}
  for hb: {M.peer_is_newcomer(now, est_age, best) == False{} : Bool}
  {M.peer_is_newcomer(now, est_age, M.pick_peer(b, cand, best)) == False{} : Bool}

def pick_peer_est(b, now, est_age, cand, best, hc, hb):
  match b:
    case True{}:
      hc
    case False{}:
      hb

law fold_est_monotone:
  for +rest: List<&2, M.PeerRec>
  for +all: List<&2, M.PeerRec>
  for +now: Nat
  for +est_age: Nat
  for +best: M.PeerRec
  for hb_est: {M.peer_is_newcomer(now, est_age, best) == False{} : Bool}
  for hr_est: {M.all_established(rest, now, est_age) == True{} : Bool}
  EstDom(all, M.peerdb_fold_victim(rest, all, now, est_age, best), best)

def fold_est_monotone(rest, all, now, est_age, best, hb_est, hr_est):
  match rest:
    case Nil{}:
      est_dom_refl(all, best)
    case +cand <> +tail:
      +nb = M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best)
      and_k(Bool.not(M.peer_is_newcomer(now, est_age, cand)), M.all_established(tail, now, est_age),
        EstDom(all, M.peerdb_fold_victim(tail, all, now, est_age, nb), best),
        hr_est,
        hc_not => ht_est =>
          hc_est = bool_not_true_is_false(M.peer_is_newcomer(now, est_age, cand), hc_not)
          dup_k(Bool, M.peer_is_newcomer(now, est_age, cand), False{},
            EstDom(all, M.peerdb_fold_victim(tail, all, now, est_age, nb), best),
            hc_est,
            hc1 => hc2 => dup_k(Bool, M.peer_is_newcomer(now, est_age, best), False{},
              EstDom(all, M.peerdb_fold_victim(tail, all, now, est_age, nb), best),
              hb_est,
              hb1 => hb2 =>
                h_nb_est = pick_peer_est(M.peer_better_victim(all, now, est_age, cand, best), now, est_age, cand, best, hc1, hb1)
                step = est_step_peer_better(all, now, est_age, cand, best, hc2, hb2)
                pair_elim(EstDom(all, nb, best), EstDom(all, nb, cand),
                  EstDom(all, M.peerdb_fold_victim(tail, all, now, est_age, nb), best),
                  step,
                  dom_b => _ =>
                    est_dom_trans(all, best, nb, M.peerdb_fold_victim(tail, all, now, est_age, nb),
                      dom_b, fold_est_monotone(tail, all, now, est_age, nb, h_nb_est, ht_est))))))

law fold_est_beats_rest_case:
  for eq_cp: Bool
  for +cand: M.PeerRec
  for +tail: List<&2, M.PeerRec>
  for +all: List<&2, M.PeerRec>
  for +now: Nat
  for +est_age: Nat
  for +best: M.PeerRec
  for +p: M.PeerRec
  for heq: {M.prec_eq(cand, p) == eq_cp : Bool}
  for h_mem: {Bool.or(eq_cp, M.peer_mem(tail, p)) == True{} : Bool}
  for hc_est: {M.peer_is_newcomer(now, est_age, cand) == False{} : Bool}
  for hb_est: {M.peer_is_newcomer(now, est_age, best) == False{} : Bool}
  for ht_est: {M.all_established(tail, now, est_age) == True{} : Bool}
  for h_rec: ({M.peer_mem(tail, p) == True{} : Bool}
              -> EstDom(all, M.peerdb_fold_victim(tail, all, now, est_age, M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best)), p))
  EstDom(all, M.peerdb_fold_victim(tail, all, now, est_age, M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best)), p)

def fold_est_beats_rest_case(eq_cp, cand, tail, all, now, est_age, best, p, heq, h_mem, hc_est, hb_est, ht_est, h_rec):
  match eq_cp:
    case False{}:
      h_rec(h_mem)
    case True{}:
      e_cp = prec_eq_to_equal(cand, p, heq)
      %e_cp : EstDom(all, M.peerdb_fold_victim(tail, all, now, est_age, M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best)), _)
      +nb = M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best)
      dup_k(Bool, M.peer_is_newcomer(now, est_age, cand), False{},
        EstDom(all, M.peerdb_fold_victim(tail, all, now, est_age, nb), cand),
        hc_est,
        hc1 => hc2 => dup_k(Bool, M.peer_is_newcomer(now, est_age, best), False{},
          EstDom(all, M.peerdb_fold_victim(tail, all, now, est_age, nb), cand),
          hb_est,
          hb1 => hb2 =>
            h_nb_est = pick_peer_est(M.peer_better_victim(all, now, est_age, cand, best), now, est_age, cand, best, hc1, hb1)
            step = est_step_peer_better(all, now, est_age, cand, best, hc2, hb2)
            pair_elim(EstDom(all, nb, best), EstDom(all, nb, cand),
              EstDom(all, M.peerdb_fold_victim(tail, all, now, est_age, nb), cand),
              step,
              _ => dom_c =>
                est_dom_trans(all, cand, nb, M.peerdb_fold_victim(tail, all, now, est_age, nb),
                  dom_c, fold_est_monotone(tail, all, now, est_age, nb, h_nb_est, ht_est)))))

law fold_est_beats_rest:
  for +rest: List<&2, M.PeerRec>
  for +all: List<&2, M.PeerRec>
  for +now: Nat
  for +est_age: Nat
  for +best: M.PeerRec
  for +p: M.PeerRec
  for hb_est: {M.peer_is_newcomer(now, est_age, best) == False{} : Bool}
  for hr_est: {M.all_established(rest, now, est_age) == True{} : Bool}
  for h_mem: {M.peer_mem(rest, p) == True{} : Bool}
  EstDom(all, M.peerdb_fold_victim(rest, all, now, est_age, best), p)

def fold_est_beats_rest(rest, all, now, est_age, best, p, hb_est, hr_est, h_mem):
  match rest:
    case Nil{}:
      Arith.absurd(EstDom(all, best, p), Arith.bool_false_ne_true(h_mem))
    case +cand <> +tail:
      +nb = M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best)
      and_k(Bool.not(M.peer_is_newcomer(now, est_age, cand)), M.all_established(tail, now, est_age),
        EstDom(all, M.peerdb_fold_victim(tail, all, now, est_age, nb), p),
        hr_est,
        hc_not => ht_est =>
          hc_est = bool_not_true_is_false(M.peer_is_newcomer(now, est_age, cand), hc_not)
          dup_k(Bool, M.peer_is_newcomer(now, est_age, cand), False{},
            EstDom(all, M.peerdb_fold_victim(tail, all, now, est_age, nb), p),
            hc_est,
            hc1 => hc2 => dup_k(Bool, M.peer_is_newcomer(now, est_age, best), False{},
              EstDom(all, M.peerdb_fold_victim(tail, all, now, est_age, nb), p),
              hb_est,
              hb1 => hb2 => dup_k(Bool, M.all_established(tail, now, est_age), True{},
                EstDom(all, M.peerdb_fold_victim(tail, all, now, est_age, nb), p),
                ht_est,
                ht1 => ht2 =>
                  h_nb_est = pick_peer_est(M.peer_better_victim(all, now, est_age, cand, best), now, est_age, cand, best, hc1, hb1)
                  fold_est_beats_rest_case(
                    M.prec_eq(cand, p), cand, tail, all, now, est_age, best, p,
                    {==}, h_mem, hc2, hb2, ht1,
                    hm_tail => fold_est_beats_rest(tail, all, now, est_age, nb, p, h_nb_est, ht2, hm_tail))))))

law law15_dispatch:
  for eq_hp: Bool
  for +head: M.PeerRec
  for +tail: List<&2, M.PeerRec>
  for +now: Nat
  for +est_age: Nat
  for +p: M.PeerRec
  for heq: {M.prec_eq(head, p) == eq_hp : Bool}
  for h_mem: {Bool.or(eq_hp, M.peer_mem(tail, p)) == True{} : Bool}
  for hh_est: {M.peer_is_newcomer(now, est_age, head) == False{} : Bool}
  for ht_est: {M.all_established(tail, now, est_age) == True{} : Bool}
  EstDom(head <> tail, M.peerdb_select_victim(head, tail, now, est_age), p)

def law15_dispatch(eq_hp, head, tail, now, est_age, p, heq, h_mem, hh_est, ht_est):
  match eq_hp:
    case False{}:
      fold_est_beats_rest(tail, head <> tail, now, est_age, head, p, hh_est, ht_est, h_mem)
    case True{}:
      e_hp = prec_eq_to_equal(head, p, heq)
      %e_hp : EstDom(head <> tail, M.peerdb_select_victim(head, tail, now, est_age), _)
      fold_est_monotone(tail, head <> tail, now, est_age, head, hh_est, ht_est)

# Law 15
def Laws.peerdb_established_evicts_largest_origin_group(head, tail, now, est_age, p, h_est, h_mem):
  and_k(Bool.not(M.peer_is_newcomer(now, est_age, head)), M.all_established(tail, now, est_age),
    EstDom(head <> tail, M.peerdb_select_victim(head, tail, now, est_age), p),
    h_est,
    hh_not => ht_est =>
      law15_dispatch(M.prec_eq(head, p), head, tail, now, est_age, p, {==}, h_mem,
        bool_not_true_is_false(M.peer_is_newcomer(now, est_age, head), hh_not), ht_est))

# --- PeerDB Eviction Size & Preservation Helpers (Law 16) ---

def all_ids_in(xs: List<&2, M.PeerRec>, +ps: List<&2, M.PeerRec>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case p <> rest:
      Bool.and(M.peer_id_mem(ps, M.prec_id(p)), all_ids_in(rest, ps))

law peer_id_mem_cons_r_go:
  for c: Bool
  for xs: List<&2, M.PeerRec>
  for pid: Nat
  for hm: {M.peer_id_mem(xs, pid) == True{} : Bool}
  {Bool.or(c, M.peer_id_mem(xs, pid)) == True{} : Bool}

def peer_id_mem_cons_r_go(c, xs, pid, hm):
  match c:
    case True{}:
      {==}
    case False{}:
      hm

law peer_id_mem_cons_r:
  for h: M.PeerRec
  for xs: List<&2, M.PeerRec>
  for +pid: Nat
  for hm: {M.peer_id_mem(xs, pid) == True{} : Bool}
  {M.peer_id_mem(h <> xs, pid) == True{} : Bool}

def peer_id_mem_cons_r(h, xs, pid, hm):
  match h:
    case M.PRec{hi, _, _, _}:
      peer_id_mem_cons_r_go(Nat.is_eq(hi, pid), xs, pid, hm)

law peer_id_mem_head:
  for +h: M.PeerRec
  for xs: List<&2, M.PeerRec>
  {M.peer_id_mem(h <> xs, M.prec_id(h)) == True{} : Bool}

def peer_id_mem_head(h, xs):
  match h:
    case M.PRec{+i, _, _, _}:
      cong(Bool, Bool, Nat.is_eq(i, i), True{}, b => Bool.or(b, M.peer_id_mem(xs, i)), Arith.nat_eq_refl(i))

law all_ids_in_cons:
  for +xs: List<&2, M.PeerRec>
  for +h: M.PeerRec
  for +ps: List<&2, M.PeerRec>
  for ha: {all_ids_in(xs, ps) == True{} : Bool}
  {all_ids_in(xs, h <> ps) == True{} : Bool}

def all_ids_in_cons(xs, h, ps, ha):
  match xs:
    case Nil{}:
      {==}
    case +p <> +rest:
      and_k(M.peer_id_mem(ps, M.prec_id(p)), all_ids_in(rest, ps),
        {Bool.and(M.peer_id_mem(h <> ps, M.prec_id(p)), all_ids_in(rest, h <> ps)) == True{} : Bool},
        ha,
        hp => hr =>
          Arith.bool_and_intro(
            M.peer_id_mem(h <> ps, M.prec_id(p)),
            all_ids_in(rest, h <> ps),
            peer_id_mem_cons_r(h, ps, M.prec_id(p), hp),
            all_ids_in_cons(rest, h, ps, hr)))

law all_ids_in_self:
  for +xs: List<&2, M.PeerRec>
  {all_ids_in(xs, xs) == True{} : Bool}

def all_ids_in_self(xs):
  match xs:
    case Nil{}:
      {==}
    case +p <> +rest:
      Arith.bool_and_intro(
        M.peer_id_mem(p <> rest, M.prec_id(p)),
        all_ids_in(rest, p <> rest),
        peer_id_mem_head(p, rest),
        all_ids_in_cons(rest, p, rest, all_ids_in_self(rest)))

law pick_peer_id_mem:
  for b: Bool
  for +ps: List<&2, M.PeerRec>
  for +cand: M.PeerRec
  for +best: M.PeerRec
  for hc: {M.peer_id_mem(ps, M.prec_id(cand)) == True{} : Bool}
  for hb: {M.peer_id_mem(ps, M.prec_id(best)) == True{} : Bool}
  {M.peer_id_mem(ps, M.prec_id(M.pick_peer(b, cand, best))) == True{} : Bool}

def pick_peer_id_mem(b, ps, cand, best, hc, hb):
  match b:
    case True{}:
      hc
    case False{}:
      hb

law fold_victim_id_mem:
  for +rest: List<&2, M.PeerRec>
  for +all: List<&2, M.PeerRec>
  for +now: Nat
  for +est_age: Nat
  for +best: M.PeerRec
  for +ps: List<&2, M.PeerRec>
  for hb: {M.peer_id_mem(ps, M.prec_id(best)) == True{} : Bool}
  for hr: {all_ids_in(rest, ps) == True{} : Bool}
  {M.peer_id_mem(ps, M.prec_id(M.peerdb_fold_victim(rest, all, now, est_age, best))) == True{} : Bool}

def fold_victim_id_mem(rest, all, now, est_age, best, ps, hb, hr):
  match rest:
    case Nil{}:
      hb
    case +cand <> +tail:
      +nb = M.pick_peer(M.peer_better_victim(all, now, est_age, cand, best), cand, best)
      and_k(M.peer_id_mem(ps, M.prec_id(cand)), all_ids_in(tail, ps),
        {M.peer_id_mem(ps, M.prec_id(M.peerdb_fold_victim(tail, all, now, est_age, nb))) == True{} : Bool},
        hr,
        hc => ht =>
          fold_victim_id_mem(tail, all, now, est_age, nb, ps,
            pick_peer_id_mem(M.peer_better_victim(all, now, est_age, cand, best), ps, cand, best, hc, hb),
            ht))

law victim_id_in_table:
  for +head: M.PeerRec
  for +tail: List<&2, M.PeerRec>
  for +now: Nat
  for +est_age: Nat
  {M.peer_id_mem(head <> tail, M.prec_id(M.peerdb_select_victim(head, tail, now, est_age))) == True{} : Bool}

def victim_id_in_table(head, tail, now, est_age):
  +all = {head <> tail : List<&2, M.PeerRec>}
  fold_victim_id_mem(tail, all, now, est_age, head, all, peer_id_mem_head(head, tail), all_ids_in_cons(tail, head, tail, all_ids_in_self(tail)))

law peer_remove_id_not_mem_step:
  for c: Bool
  for +i: Nat
  for +o: Nat
  for +fs: Nat
  for +ls: Nat
  for +rest1: List<&2, M.PeerRec>
  for +pid: Nat
  for hc: {Nat.is_eq(i, pid) == c : Bool}
  for hih: {M.peer_id_mem(rest1, pid) == False{} : Bool}
  {M.peer_id_mem(M.pick_peer_list(c, rest1, M.PRec{i, o, fs, ls} <> rest1), pid) == False{} : Bool}

def peer_remove_id_not_mem_step(c, i, o, fs, ls, rest1, pid, hc, hih):
  match c:
    case True{}:
      hih
    case False{}:
      Equal.trans(Bool, Bool.or(Nat.is_eq(i, pid), M.peer_id_mem(rest1, pid)), M.peer_id_mem(rest1, pid), False{},
        bool_or_false_l(Nat.is_eq(i, pid), M.peer_id_mem(rest1, pid), hc), hih)

law peer_remove_id_not_mem:
  for +ps: List<&2, M.PeerRec>
  for +pid: Nat
  {M.peer_id_mem(M.peer_remove_id(ps, pid), pid) == False{} : Bool}

def peer_remove_id_not_mem(ps, pid):
  match ps:
    case Nil{}:
      {==}
    case M.PRec{+i, o, fs, ls} <> +rest:
      peer_remove_id_not_mem_step(Nat.is_eq(i, pid), i, o, fs, ls, M.peer_remove_id(rest, pid), pid, {==}, peer_remove_id_not_mem(rest, pid))

law peer_remove_id_len_le_step:
  for c: Bool
  for +p: M.PeerRec
  for +rest: List<&2, M.PeerRec>
  for +rest1: List<&2, M.PeerRec>
  for hih: {Nat.is_le(List.length(&2, M.PeerRec, rest1), List.length(&2, M.PeerRec, rest)) == True{} : Bool}
  {Nat.is_le(List.length(&2, M.PeerRec, M.pick_peer_list(c, rest1, p <> rest1)), 1n+List.length(&2, M.PeerRec, rest)) == True{} : Bool}

def peer_remove_id_len_le_step(c, p, rest, rest1, hih):
  match c:
    case True{}:
      Arith.nat_le_trans(List.length(&2, M.PeerRec, rest1), List.length(&2, M.PeerRec, rest), 1n+List.length(&2, M.PeerRec, rest),
        hih, Arith.nat_lt_implies_le(List.length(&2, M.PeerRec, rest), 1n+List.length(&2, M.PeerRec, rest), Arith.nat_lt_succ_self(List.length(&2, M.PeerRec, rest))))
    case False{}:
      hih

law peer_remove_id_len_le:
  for +ps: List<&2, M.PeerRec>
  for +pid: Nat
  {Nat.is_le(List.length(&2, M.PeerRec, M.peer_remove_id(ps, pid)), List.length(&2, M.PeerRec, ps)) == True{} : Bool}

def peer_remove_id_len_le(ps, pid):
  match ps:
    case Nil{}:
      {==}
    case M.PRec{+i, o, fs, ls} <> +rest:
      peer_remove_id_len_le_step(Nat.is_eq(i, pid), M.PRec{i, o, fs, ls}, rest, M.peer_remove_id(rest, pid), peer_remove_id_len_le(rest, pid))

law peer_remove_id_len_lt_step:
  for c: Bool
  for +p: M.PeerRec
  for +rest: List<&2, M.PeerRec>
  for +rest1: List<&2, M.PeerRec>
  for +pid: Nat
  for hmem: {Bool.or(c, M.peer_id_mem(rest, pid)) == True{} : Bool}
  for hle: {Nat.is_le(List.length(&2, M.PeerRec, rest1), List.length(&2, M.PeerRec, rest)) == True{} : Bool}
  for hrec: ({M.peer_id_mem(rest, pid) == True{} : Bool} -> {Nat.is_lt(List.length(&2, M.PeerRec, rest1), List.length(&2, M.PeerRec, rest)) == True{} : Bool})
  {Nat.is_lt(List.length(&2, M.PeerRec, M.pick_peer_list(c, rest1, p <> rest1)), 1n+List.length(&2, M.PeerRec, rest)) == True{} : Bool}

def peer_remove_id_len_lt_step(c, p, rest, rest1, pid, hmem, hle, hrec):
  match c:
    case True{}:
      Equal.trans(Bool,
        Nat.is_lt(List.length(&2, M.PeerRec, rest1), 1n+List.length(&2, M.PeerRec, rest)),
        Nat.is_le(List.length(&2, M.PeerRec, rest1), List.length(&2, M.PeerRec, rest)),
        True{},
        Arith.nat_lt_succ_le(List.length(&2, M.PeerRec, rest1), List.length(&2, M.PeerRec, rest)),
        hle)
    case False{}:
      hrec(hmem)

law peer_remove_id_len_lt:
  for +ps: List<&2, M.PeerRec>
  for +pid: Nat
  for hmem: {M.peer_id_mem(ps, pid) == True{} : Bool}
  {Nat.is_lt(List.length(&2, M.PeerRec, M.peer_remove_id(ps, pid)), List.length(&2, M.PeerRec, ps)) == True{} : Bool}

def peer_remove_id_len_lt(ps, pid, hmem):
  match ps:
    case Nil{}:
      Arith.absurd({Nat.is_lt(0n, 0n) == True{} : Bool}, Arith.bool_false_ne_true(hmem))
    case M.PRec{+i, o, fs, ls} <> +rest:
      peer_remove_id_len_lt_step(Nat.is_eq(i, pid), M.PRec{i, o, fs, ls}, rest, M.peer_remove_id(rest, pid), pid, hmem,
        peer_remove_id_len_le(rest, pid),
        hm => peer_remove_id_len_lt(rest, pid, hm))

law peer_remove_id_other_step:
  for c: Bool
  for +i: Nat
  for +o: Nat
  for +fs: Nat
  for +ls: Nat
  for +rest: List<&2, M.PeerRec>
  for +rest1: List<&2, M.PeerRec>
  for +pid: Nat
  for +other_id: Nat
  for hc: {Nat.is_eq(i, pid) == c : Bool}
  for hneq: {Nat.is_eq(other_id, pid) == False{} : Bool}
  for hih: {M.peer_id_mem(rest1, other_id) == M.peer_id_mem(rest, other_id) : Bool}
  {M.peer_id_mem(M.pick_peer_list(c, rest1, M.PRec{i, o, fs, ls} <> rest1), other_id) == Bool.or(Nat.is_eq(i, other_id), M.peer_id_mem(rest, other_id)) : Bool}

def peer_remove_id_other_step(c, i, o, fs, ls, rest, rest1, pid, other_id, hc, hneq, hih):
  match c:
    case True{}:
      ei = Arith.nat_eq_to_equal(i, pid, hc)
      h_po_f = Equal.trans(Bool, Nat.is_eq(pid, other_id), Nat.is_eq(other_id, pid), False{}, nat_eq_sym(pid, other_id), hneq)
      h_io_f = Equal.trans(Bool, Nat.is_eq(i, other_id), Nat.is_eq(pid, other_id), False{},
        cong(Nat, Bool, i, pid, v => Nat.is_eq(v, other_id), ei), h_po_f)
      Equal.trans(Bool, M.peer_id_mem(rest1, other_id), M.peer_id_mem(rest, other_id), Bool.or(Nat.is_eq(i, other_id), M.peer_id_mem(rest, other_id)),
        hih,
        Equal.sym(Bool, Bool.or(Nat.is_eq(i, other_id), M.peer_id_mem(rest, other_id)), M.peer_id_mem(rest, other_id),
          bool_or_false_l(Nat.is_eq(i, other_id), M.peer_id_mem(rest, other_id), h_io_f)))
    case False{}:
      cong(Bool, Bool, M.peer_id_mem(rest1, other_id), M.peer_id_mem(rest, other_id), b => Bool.or(Nat.is_eq(i, other_id), b), hih)

law peer_remove_id_other:
  for +ps: List<&2, M.PeerRec>
  for +pid: Nat
  for +other_id: Nat
  for hneq: {Nat.is_eq(other_id, pid) == False{} : Bool}
  {M.peer_id_mem(M.peer_remove_id(ps, pid), other_id) == M.peer_id_mem(ps, other_id) : Bool}

def peer_remove_id_other(ps, pid, other_id, hneq):
  match ps:
    case Nil{}:
      {==}
    case M.PRec{+i, o, fs, ls} <> +rest:
      dup_k(Bool, Nat.is_eq(other_id, pid), False{},
        {M.peer_id_mem(M.peer_remove_id(M.PRec{i, o, fs, ls} <> rest, pid), other_id) == M.peer_id_mem(M.PRec{i, o, fs, ls} <> rest, other_id) : Bool},
        hneq,
        hn1 => hn2 =>
          peer_remove_id_other_step(Nat.is_eq(i, pid), i, o, fs, ls, rest, M.peer_remove_id(rest, pid), pid, other_id, {==}, hn1, peer_remove_id_other(rest, pid, other_id, hn2)))

# Law 16
def Laws.peerdb_eviction_reduces_size_and_preserves_others(head, tail, now, est_age, other_id, h_neq):
  +all = {head <> tail : List<&2, M.PeerRec>}
  +vid = M.prec_id(M.peerdb_select_victim(head, tail, now, est_age))
  (peer_remove_id_not_mem(all, vid),
   (peer_remove_id_len_lt(all, vid, victim_id_in_table(head, tail, now, est_age)),
    peer_remove_id_other(all, vid, other_id, h_neq)))

# --- Broadcast Fanout & Floor-Sqrt Helpers (Law 17) ---

law broadcast_le_go:
  for c: Bool
  for +n: Nat
  {Nat.is_le(M.pick_nat(c, n, M.nat_min(n, Nat.add(10n, M.isqrt(Nat.sub(n, 10n))))), n) == True{} : Bool}

def broadcast_le_go(c, n):
  match c:
    case True{}:
      Arith.nat_le_refl(n)
    case False{}:
      nat_min_le_l(n, Nat.add(10n, M.isqrt(Nat.sub(n, 10n))))

law isqrt_go_lo_step:
  for c: Bool
  for +fp: Nat
  for +k: Nat
  for +n: Nat
  for hc: {Nat.is_le(Nat.mul(1n+k, 1n+k), n) == c : Bool}
  for hk: {Nat.is_le(Nat.mul(k, k), n) == True{} : Bool}
  for hrec: ({Nat.is_le(Nat.mul(1n+k, 1n+k), n) == True{} : Bool}
             -> {Nat.is_le(Nat.mul(M.isqrt_go(fp, 1n+k, n), M.isqrt_go(fp, 1n+k, n)), n) == True{} : Bool})
  {Nat.is_le(Nat.mul(M.pick_nat(c, M.isqrt_go(fp, 1n+k, n), k), M.pick_nat(c, M.isqrt_go(fp, 1n+k, n), k)), n) == True{} : Bool}

def isqrt_go_lo_step(c, fp, k, n, hc, hk, hrec):
  match c:
    case True{}:
      hrec(hc)
    case False{}:
      hk

law isqrt_go_lo:
  for +fuel: Nat
  for +k: Nat
  for +n: Nat
  for hk: {Nat.is_le(Nat.mul(k, k), n) == True{} : Bool}
  {Nat.is_le(Nat.mul(M.isqrt_go(fuel, k, n), M.isqrt_go(fuel, k, n)), n) == True{} : Bool}

def isqrt_go_lo(fuel, k, n, hk):
  match fuel:
    case 0n:
      hk
    case 1n+fp:
      isqrt_go_lo_step(Nat.is_le(Nat.mul(1n+k, 1n+k), n), fp, k, n, {==}, hk, h1 => isqrt_go_lo(fp, 1n+k, n, h1))

law isqrt_go_hi_step:
  for c: Bool
  for +fp: Nat
  for +k: Nat
  for +n: Nat
  for hc: {Nat.is_le(Nat.mul(1n+k, 1n+k), n) == c : Bool}
  for hrec: {Nat.is_lt(n, Nat.mul(1n+M.isqrt_go(fp, 1n+k, n), 1n+M.isqrt_go(fp, 1n+k, n))) == True{} : Bool}
  {Nat.is_lt(n, Nat.mul(1n+M.pick_nat(c, M.isqrt_go(fp, 1n+k, n), k), 1n+M.pick_nat(c, M.isqrt_go(fp, 1n+k, n), k))) == True{} : Bool}

def isqrt_go_hi_step(c, fp, k, n, hc, hrec):
  match c:
    case True{}:
      hrec
    case False{}:
      Arith.nat_le_false_implies_lt(Nat.mul(1n+k, 1n+k), n, hc)

law isqrt_go_hi:
  for +fuel: Nat
  for +k: Nat
  for +n: Nat
  for hk: {Nat.is_lt(n, Nat.mul(1n+Nat.add(k, fuel), 1n+Nat.add(k, fuel))) == True{} : Bool}
  {Nat.is_lt(n, Nat.mul(1n+M.isqrt_go(fuel, k, n), 1n+M.isqrt_go(fuel, k, n))) == True{} : Bool}

def isqrt_go_hi(fuel, k, n, hk):
  match fuel:
    case 0n:
      e_k = Arith.add_zero_r(k)
      Equal.trans(Bool,
        Nat.is_lt(n, Nat.mul(1n+k, 1n+k)),
        Nat.is_lt(n, Nat.mul(1n+Nat.add(k, 0n), 1n+Nat.add(k, 0n))),
        True{},
        Equal.sym(Bool,
          Nat.is_lt(n, Nat.mul(1n+Nat.add(k, 0n), 1n+Nat.add(k, 0n))),
          Nat.is_lt(n, Nat.mul(1n+k, 1n+k)),
          cong(Nat, Bool, Nat.add(k, 0n), k, x => Nat.is_lt(n, Nat.mul(1n+x, 1n+x)), e_k)),
        hk)
    case 1n+fp:
      e_shift = Arith.add_succ_r(k, fp)
      hk_next = Equal.trans(Bool,
        Nat.is_lt(n, Nat.mul(1n+Nat.add(1n+k, fp), 1n+Nat.add(1n+k, fp))),
        Nat.is_lt(n, Nat.mul(1n+Nat.add(k, 1n+fp), 1n+Nat.add(k, 1n+fp))),
        True{},
        Equal.sym(Bool,
          Nat.is_lt(n, Nat.mul(1n+Nat.add(k, 1n+fp), 1n+Nat.add(k, 1n+fp))),
          Nat.is_lt(n, Nat.mul(1n+Nat.add(1n+k, fp), 1n+Nat.add(1n+k, fp))),
          cong(Nat, Bool, Nat.add(k, 1n+fp), 1n+Nat.add(k, fp), x => Nat.is_lt(n, Nat.mul(1n+x, 1n+x)), e_shift)),
        hk)
      isqrt_go_hi_step(Nat.is_le(Nat.mul(1n+k, 1n+k), n), fp, k, n, {==}, isqrt_go_hi(fp, 1n+k, n, hk_next))

# Law 17
def Laws.broadcast_fanout_sqrt_bounded_by_peers(n):
  p1 = broadcast_le_go(Nat.is_le(n, 10n), n)
  p3 = isqrt_go_lo(n, 0n, n, Arith.nat_le_zero(n))
  h_base_hi = Equal.trans(Bool,
    Nat.is_lt(n, 1n+Nat.add(n, Nat.mul(n, 1n+n))),
    Nat.is_le(n, Nat.add(n, Nat.mul(n, 1n+n))),
    True{},
    Arith.nat_lt_succ_le(n, Nat.add(n, Nat.mul(n, 1n+n))),
    Arith.nat_le_add_r(n, Nat.mul(n, 1n+n)))
  p4 = isqrt_go_hi(n, 0n, n, h_base_hi)
  (p1, (hle => cong(Bool, Nat, Nat.is_le(n, 10n), True{}, c => M.pick_nat(c, n, M.nat_min(n, Nat.add(10n, M.isqrt(Nat.sub(n, 10n))))), hle), (p3, p4)))

# Law 18
def Laws.sync_reorg_end_to_end_story_and_invariants(frontier, finalized):
  ({==},
   (nat_min_le_l(30n, Nat.sub(frontier, finalized)),
    nat_min_le_r(30n, Nat.sub(frontier, finalized))))
