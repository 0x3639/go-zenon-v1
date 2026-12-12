import Base
import ../common/arith.bend as Arith
import ./model.bend as M
import ./LAWS.bend as Laws

# Constructive proofs for all 8 Post-Quantum Consensus laws in LAWS.bend.
# Zero @unsafe, zero ?TODO, passing Bend 2.0.40 --check-only and Lean 4.34.0 --verdict.

# =============================================================================
# Section 0: Basic Boolean & Nat Helper Lemmas
# =============================================================================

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

law bool_or_idem_r:
  for a: Bool
  for b: Bool
  {Bool.or(Bool.or(a, b), b) == Bool.or(a, b) : Bool}

def bool_or_idem_r(a, b):
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

law bool_or_false_elim_l:
  for a: Bool
  for b: Bool
  for h: {Bool.or(a, b) == False{} : Bool}
  {a == False{} : Bool}

def bool_or_false_elim_l(a, b, h):
  match a:
    case True{}:
      Arith.absurd({True{} == False{} : Bool}, Arith.bool_true_ne_false(h))
    case False{}:
      {==}

law bool_or_false_elim_r:
  for a: Bool
  for b: Bool
  for h: {Bool.or(a, b) == False{} : Bool}
  {b == False{} : Bool}

def bool_or_false_elim_r(a, b, h):
  match a:
    case True{}:
      Arith.absurd({b == False{} : Bool}, Arith.bool_true_ne_false(h))
    case False{}:
      h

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

law bool_not_true_elim:
  for a: Bool
  for h: {Bool.not(a) == True{} : Bool}
  {a == False{} : Bool}

def bool_not_true_elim(a, h):
  match a:
    case True{}:
      Arith.absurd({True{} == False{} : Bool}, Arith.bool_false_ne_true(h))
    case False{}:
      {==}

law nat_sub_eq_zero_of_le:
  for a: Nat
  for b: Nat
  for h: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.sub(a, b) == 0n : Nat}

def nat_sub_eq_zero_of_le(a, b, h):
  match a b:
    case 0n _:
      {==}
    case 1n+ap 0n:
      Arith.absurd({Nat.sub(1n+ap, 0n) == 0n : Nat}, Arith.bool_false_ne_true(h))
    case 1n+ap 1n+bp:
      nat_sub_eq_zero_of_le(ap, bp, h)

law nat_sub_mono_l:
  for a: Nat
  for b: Nat
  for k: Nat
  for h: {Nat.is_le(a, b) == True{} : Bool}
  {Nat.is_le(Nat.sub(a, k), Nat.sub(b, k)) == True{} : Bool}

def nat_sub_mono_l(a, b, k, h):
  match a b k:
    case 0n _ _:
      Arith.nat_le_zero(Nat.sub(b, k))
    case 1n+ap 0n _:
      Arith.absurd({Nat.is_le(Nat.sub(1n+ap, k), Nat.sub(0n, k)) == True{} : Bool}, Arith.bool_false_ne_true(h))
    case 1n+ap 1n+bp 0n:
      h
    case 1n+ap 1n+bp 1n+kp:
      nat_sub_mono_l(ap, bp, kp, h)

# =============================================================================
# Proof of Law 1: bound_signing_digest_non_strippable_and_anti_splicing
# =============================================================================

def Laws.bound_signing_digest_non_strippable_and_anti_splicing(alg1, alg2, dom1, dom2, pkh1, pkh2, msg):
  (halg =>
     bool_and_false_r(Nat.is_eq(dom1, dom1), Bool.and(Nat.is_eq(alg1, alg2), Bool.and(Nat.is_eq(pkh1, pkh1), Nat.is_eq(msg, msg))),
       bool_and_false_l(Nat.is_eq(alg1, alg2), Bool.and(Nat.is_eq(pkh1, pkh1), Nat.is_eq(msg, msg)), halg)),
   (hpkh =>
      bool_and_false_r(Nat.is_eq(dom1, dom1), Bool.and(Nat.is_eq(alg1, alg1), Bool.and(Nat.is_eq(pkh1, pkh2), Nat.is_eq(msg, msg))),
        bool_and_false_r(Nat.is_eq(alg1, alg1), Bool.and(Nat.is_eq(pkh1, pkh2), Nat.is_eq(msg, msg)),
          bool_and_false_l(Nat.is_eq(pkh1, pkh2), Nat.is_eq(msg, msg), hpkh))),
    hdom =>
      bool_and_false_l(Nat.is_eq(dom1, dom2), Bool.and(Nat.is_eq(alg1, alg1), Bool.and(Nat.is_eq(pkh1, pkh1), Nat.is_eq(msg, msg))), hdom)))

# =============================================================================
# Proof of Law 2: witness_plasma_monotonic_and_phase0_zero
# =============================================================================

def Laws.witness_plasma_monotonic_and_phase0_zero(is_emb, alg, has_stark, w1, w2):
  +fixed = Nat.add(M.sig_verify_plasma(alg), M.stark_verify_plasma(has_stark))
  ({==},
   ({==},
    ({==},
     (hle96 =>
        Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(x, 17n), fixed), Nat.sub(w1, 96n), 0n,
          nat_sub_eq_zero_of_le(w1, 96n, hle96)),
      hle =>
        Arith.nat_add_le_compat_r(Nat.mul(Nat.sub(w1, 96n), 17n), Nat.mul(Nat.sub(w2, 96n), 17n), fixed,
          Arith.nat_mul_le_compat_r(Nat.sub(w1, 96n), Nat.sub(w2, 96n), 17n,
            nat_sub_mono_l(w1, w2, 96n, hle)))))))

# =============================================================================
# Proof of Law 3: spork_mask_downward_closure_idempotent
# =============================================================================

def Laws.spork_mask_downward_closure_idempotent(m):
  match m:
    case M.PQMask{+p0, +sr, +pqa, +mahi, +zeno, +btc, +sunset}:
      +z1 = Bool.or(zeno, btc)
      +pqa1 = Bool.or(pqa, Bool.or(mahi, Bool.or(z1, sunset)))
      +e_zeno_idem = bool_or_idem_r(zeno, btc)
      e_pqa_step1 = Equal.cong(Bool, Bool, z => Bool.or(pqa1, Bool.or(mahi, Bool.or(z, sunset))), Bool.or(z1, btc), z1, e_zeno_idem)
      +e_pqa_idem = Equal.trans(Bool,
        Bool.or(pqa1, Bool.or(mahi, Bool.or(Bool.or(z1, btc), sunset))),
        Bool.or(pqa1, Bool.or(mahi, Bool.or(z1, sunset))),
        pqa1,
        e_pqa_step1,
        bool_or_idem_r(pqa, Bool.or(mahi, Bool.or(z1, sunset))))
      e_sr_step1 = Equal.cong(Bool, Bool, q => Bool.or(Bool.or(sr, pqa1), q),
        Bool.or(pqa1, Bool.or(mahi, Bool.or(Bool.or(z1, btc), sunset))), pqa1, e_pqa_idem)
      e_sr_idem = Equal.trans(Bool,
        Bool.or(Bool.or(sr, pqa1), Bool.or(pqa1, Bool.or(mahi, Bool.or(Bool.or(z1, btc), sunset)))),
        Bool.or(Bool.or(sr, pqa1), pqa1),
        Bool.or(sr, pqa1),
        e_sr_step1,
        bool_or_idem_r(sr, pqa1))
      e_mask1 = Equal.cong(Bool, M.PQSporkFlags,
        s => M.PQMask{p0, s, Bool.or(pqa1, Bool.or(mahi, Bool.or(Bool.or(z1, btc), sunset))), mahi, Bool.or(z1, btc), btc, sunset},
        Bool.or(Bool.or(sr, pqa1), Bool.or(pqa1, Bool.or(mahi, Bool.or(Bool.or(z1, btc), sunset)))),
        Bool.or(sr, pqa1),
        e_sr_idem)
      e_mask2 = Equal.cong(Bool, M.PQSporkFlags,
        q => M.PQMask{p0, Bool.or(sr, pqa1), q, mahi, Bool.or(z1, btc), btc, sunset},
        Bool.or(pqa1, Bool.or(mahi, Bool.or(Bool.or(z1, btc), sunset))),
        pqa1,
        e_pqa_idem)
      e_mask3 = Equal.cong(Bool, M.PQSporkFlags,
        z => M.PQMask{p0, Bool.or(sr, pqa1), pqa1, mahi, z, btc, sunset},
        Bool.or(z1, btc),
        z1,
        e_zeno_idem)
      e_idem = Equal.trans(M.PQSporkFlags,
        M.normalize_pq_mask(M.normalize_pq_mask(M.PQMask{p0, sr, pqa, mahi, zeno, btc, sunset})),
        M.PQMask{p0, Bool.or(sr, pqa1), pqa1, mahi, Bool.or(z1, btc), btc, sunset},
        M.normalize_pq_mask(M.PQMask{p0, sr, pqa, mahi, zeno, btc, sunset}),
        Equal.trans(M.PQSporkFlags,
          M.normalize_pq_mask(M.normalize_pq_mask(M.PQMask{p0, sr, pqa, mahi, zeno, btc, sunset})),
          M.PQMask{p0, Bool.or(sr, pqa1), Bool.or(pqa1, Bool.or(mahi, Bool.or(Bool.or(z1, btc), sunset))), mahi, Bool.or(z1, btc), btc, sunset},
          M.PQMask{p0, Bool.or(sr, pqa1), pqa1, mahi, Bool.or(z1, btc), btc, sunset},
          e_mask1, e_mask2),
        e_mask3)
      ({==},
       (hsun =>
          e_z_sun = bool_or_true_r(z1, sunset, hsun)
          e_m_sun = bool_or_true_r(mahi, Bool.or(z1, sunset), e_z_sun)
          +e_pqa = bool_or_true_r(pqa, Bool.or(mahi, Bool.or(z1, sunset)), e_m_sun)
          e_sr = bool_or_true_r(sr, pqa1, e_pqa)
          (e_pqa, e_sr),
        (hpqa => bool_or_true_r(sr, pqa1, hpqa),
         e_idem)))

# =============================================================================
# Proof of Law 4: h_inc_sunset_rejects_classical_and_hybrid
# =============================================================================

law admit_ed25519_post_false:
  for +is_hyb_upg: Bool
  {M.admit_post_sunset(is_hyb_upg, 0n) == False{} : Bool}

def admit_ed25519_post_false(is_hyb_upg):
  match is_hyb_upg:
    case True{}:
      {==}
    case False{}:
      {==}

law admit_alg_when_sunset_true:
  for +h_sunset: Nat
  for +h_inc: Nat
  for ma_h: Nat
  for +is_hyb_upg: Bool
  for +alg: Nat
  for hle: {Nat.is_le(h_sunset, h_inc) == True{} : Bool}
  {M.admit_alg_at_h_inc(True{}, h_sunset, h_inc, ma_h, is_hyb_upg, alg) == M.admit_post_sunset(is_hyb_upg, alg) : Bool}

def admit_alg_when_sunset_true(h_sunset, h_inc, ma_h, is_hyb_upg, alg, hle):
  Equal.cong(Bool, Bool, b => M.admit_alg_step(b, is_hyb_upg, alg), Nat.is_le(h_sunset, h_inc), True{}, hle)

law h_inc_post_all:
  for +h_sunset: Nat
  for +h_inc: Nat
  for +ma_h: Nat
  for +is_hyb_upg: Bool
  for +hle: {Nat.is_le(h_sunset, h_inc) == True{} : Bool}
  {M.admit_alg_at_h_inc(True{}, h_sunset, h_inc, ma_h, is_hyb_upg, 0n) == False{} : Bool}
  & {M.admit_alg_at_h_inc(True{}, h_sunset, h_inc, ma_h, False{}, 129n) == False{} : Bool}
  & {M.admit_alg_at_h_inc(True{}, h_sunset, h_inc, ma_h, True{}, 129n) == True{} : Bool}
  & {M.admit_alg_at_h_inc(True{}, h_sunset, h_inc, ma_h, False{}, 1n) == True{} : Bool}
  & {M.admit_alg_at_h_inc(True{}, h_sunset, h_inc, ma_h, False{}, 2n) == True{} : Bool}
  & {M.admit_alg_at_h_inc(True{}, h_sunset, h_inc, ma_h, False{}, 3n) == True{} : Bool}

def h_inc_post_all(h_sunset, h_inc, ma_h, is_hyb_upg, hle):
  (Equal.trans(Bool,
     M.admit_alg_at_h_inc(True{}, h_sunset, h_inc, ma_h, is_hyb_upg, 0n),
     M.admit_post_sunset(is_hyb_upg, 0n),
     False{},
     admit_alg_when_sunset_true(h_sunset, h_inc, ma_h, is_hyb_upg, 0n, hle),
     admit_ed25519_post_false(is_hyb_upg)),
   (admit_alg_when_sunset_true(h_sunset, h_inc, ma_h, False{}, 129n, hle),
    (admit_alg_when_sunset_true(h_sunset, h_inc, ma_h, True{}, 129n, hle),
     (admit_alg_when_sunset_true(h_sunset, h_inc, ma_h, False{}, 1n, hle),
      (admit_alg_when_sunset_true(h_sunset, h_inc, ma_h, False{}, 2n, hle),
       admit_alg_when_sunset_true(h_sunset, h_inc, ma_h, False{}, 3n, hle))))))

def Laws.h_inc_sunset_rejects_classical_and_hybrid(h_sunset, h_inc, ma_h1, ma_h2, is_hyb_upg, alg):
  ({==}, hle => h_inc_post_all(h_sunset, h_inc, ma_h1, is_hyb_upg, hle))

# =============================================================================
# Proof of Law 5: stake_address_unique_active_pillar_d0
# =============================================================================

law revoke_step_no_active_stake:
  for hit: Bool
  for nid: Nat
  for +pst: Nat
  for act: Bool
  for +rest_rev: List<&2, M.PillarEntry>
  for +st: Nat
  for hhead: {Bool.and(act, Nat.is_eq(pst, st)) == False{} : Bool}
  for htail: {M.has_active_stake(rest_rev, st) == False{} : Bool}
  {M.has_active_stake(M.pillar_revoke_step(hit, nid, pst, act, rest_rev), st) == False{} : Bool}

def revoke_step_no_active_stake(hit, nid, pst, act, rest_rev, st, hhead, htail):
  match hit:
    case True{}:
      htail
    case False{}:
      bool_or_false_intro(Bool.and(act, Nat.is_eq(pst, st)), M.has_active_stake(rest_rev, st), hhead, htail)

law revoke_never_adds_active_stake:
  for ps: List<&2, M.PillarEntry>
  for +name_id: Nat
  for +st: Nat
  for h: {M.has_active_stake(ps, st) == False{} : Bool}
  {M.has_active_stake(M.pillar_revoke_list(ps, name_id), st) == False{} : Bool}

def revoke_never_adds_active_stake(ps, name_id, st, h):
  match ps:
    case Nil{}:
      {==}
    case M.PEnt{+nid, +pst, +act} <> +rest:
      +h0 = h
      hhead = bool_or_false_elim_l(Bool.and(act, Nat.is_eq(pst, st)), M.has_active_stake(rest, st), h0)
      htail = bool_or_false_elim_r(Bool.and(act, Nat.is_eq(pst, st)), M.has_active_stake(rest, st), h0)
      ih = revoke_never_adds_active_stake(rest, name_id, st, htail)
      revoke_step_no_active_stake(Nat.is_eq(nid, name_id), nid, pst, act, M.pillar_revoke_list(rest, name_id), st, hhead, ih)

law revoke_step_unique:
  for hit: Bool
  for nid: Nat
  for +st: Nat
  for +rest_rev: List<&2, M.PillarEntry>
  for hno: {M.has_active_stake(rest_rev, st) == False{} : Bool}
  for huniq: {M.unique_active_stakes(rest_rev) == True{} : Bool}
  {M.unique_active_stakes(M.pillar_revoke_step(hit, nid, st, True{}, rest_rev)) == True{} : Bool}

def revoke_step_unique(hit, nid, st, rest_rev, hno, huniq):
  match hit:
    case True{}:
      huniq
    case False{}:
      Arith.bool_and_intro(
        Bool.not(M.has_active_stake(rest_rev, st)),
        M.unique_active_stakes(rest_rev),
        Equal.cong(Bool, Bool, Bool.not, M.has_active_stake(rest_rev, st), False{}, hno),
        huniq)

law revoke_step_unique_inactive:
  for hit: Bool
  for nid: Nat
  for st: Nat
  for +rest_rev: List<&2, M.PillarEntry>
  for huniq: {M.unique_active_stakes(rest_rev) == True{} : Bool}
  {M.unique_active_stakes(M.pillar_revoke_step(hit, nid, st, False{}, rest_rev)) == True{} : Bool}

def revoke_step_unique_inactive(hit, nid, st, rest_rev, huniq):
  match hit:
    case True{}:
      huniq
    case False{}:
      huniq

law revoke_preserves_unique_active_stakes:
  for ps: List<&2, M.PillarEntry>
  for +name_id: Nat
  for huniq: {M.unique_active_stakes(ps) == True{} : Bool}
  {M.unique_active_stakes(M.pillar_revoke_list(ps, name_id)) == True{} : Bool}

def revoke_preserves_unique_active_stakes(ps, name_id, huniq):
  match ps:
    case Nil{}:
      {==}
    case M.PEnt{+nid, +st, act} <> +rest:
      match act:
        case False{}:
          ih = revoke_preserves_unique_active_stakes(rest, name_id, huniq)
          revoke_step_unique_inactive(Nat.is_eq(nid, name_id), nid, st, M.pillar_revoke_list(rest, name_id), ih)
        case True{}:
          +hu = huniq
          h_not_has = Arith.bool_and_elim_l(Bool.not(M.has_active_stake(rest, st)), M.unique_active_stakes(rest), hu)
          h_rest_u = Arith.bool_and_elim_r(Bool.not(M.has_active_stake(rest, st)), M.unique_active_stakes(rest), hu)
          h_no = bool_not_true_elim(M.has_active_stake(rest, st), h_not_has)
          e_rev_no = revoke_never_adds_active_stake(rest, name_id, st, h_no)
          ih = revoke_preserves_unique_active_stakes(rest, name_id, h_rest_u)
          revoke_step_unique(Nat.is_eq(nid, name_id), nid, st, M.pillar_revoke_list(rest, name_id), e_rev_no, ih)

law register_preserves_unique_step:
  for has_name: Bool
  for has_st: Bool
  for +ps: List<&2, M.PillarEntry>
  for name_id: Nat
  for +stake: Nat
  for hst: {M.has_active_stake(ps, stake) == has_st : Bool}
  for huniq: {M.unique_active_stakes(ps) == True{} : Bool}
  {M.unique_active_stakes(M.pres_pillars(M.pillar_register_step(Bool.and(Bool.not(has_name), Bool.not(has_st)), ps, name_id, stake))) == True{} : Bool}

def register_preserves_unique_step(has_name, has_st, ps, name_id, stake, hst, huniq):
  match has_name has_st:
    case True{} _:
      huniq
    case False{} True{}:
      huniq
    case False{} False{}:
      Arith.bool_and_intro(
        Bool.not(M.has_active_stake(ps, stake)),
        M.unique_active_stakes(ps),
        Equal.cong(Bool, Bool, Bool.not, M.has_active_stake(ps, stake), False{}, hst),
        huniq)

law register_preserves_unique_active_stakes:
  for +ps: List<&2, M.PillarEntry>
  for +name_id: Nat
  for +stake: Nat
  for huniq: {M.unique_active_stakes(ps) == True{} : Bool}
  {M.unique_active_stakes(M.pres_pillars(M.pillar_register_d0(ps, name_id, stake))) == True{} : Bool}

def register_preserves_unique_active_stakes(ps, name_id, stake, huniq):
  register_preserves_unique_step(M.has_pillar_name(ps, name_id), M.has_active_stake(ps, stake), ps, name_id, stake, {==}, huniq)

law register_rejects_active_stake:
  for +ps: List<&2, M.PillarEntry>
  for +name_id: Nat
  for +stake: Nat
  for hact: {M.has_active_stake(ps, stake) == True{} : Bool}
  {M.pres_ok(M.pillar_register_d0(ps, name_id, stake)) == False{} : Bool}
  & {M.pres_pillars(M.pillar_register_d0(ps, name_id, stake)) == ps : List<&2, M.PillarEntry>}

def register_rejects_active_stake(ps, name_id, stake, hact):
  e_not = Equal.cong(Bool, Bool, Bool.not, M.has_active_stake(ps, stake), True{}, hact)
  +e_can = bool_and_false_r(Bool.not(M.has_pillar_name(ps, name_id)), Bool.not(M.has_active_stake(ps, stake)), e_not)
  e_ok = Equal.cong(Bool, Bool, b => M.pres_ok(M.pillar_register_step(b, ps, name_id, stake)),
    Bool.and(Bool.not(M.has_pillar_name(ps, name_id)), M.check_stake_free_d0(ps, stake)), False{}, e_can)
  e_ps = Equal.cong(Bool, List<&2, M.PillarEntry>, b => M.pres_pillars(M.pillar_register_step(b, ps, name_id, stake)),
    Bool.and(Bool.not(M.has_pillar_name(ps, name_id)), M.check_stake_free_d0(ps, stake)), False{}, e_can)
  (e_ok, e_ps)

def Laws.stake_address_unique_active_pillar_d0(ps, name_id, stake, huniq):
  (register_preserves_unique_active_stakes(ps, name_id, stake, huniq),
   (revoke_preserves_unique_active_stakes(ps, name_id, huniq),
    hact => register_rejects_active_stake(ps, name_id, stake, hact)))

# =============================================================================
# Proof of Law 6: readiness_85pct_two_epoch_spork_gate_d2
# =============================================================================

def Laws.readiness_85pct_two_epoch_spork_gate_d2(is_sunset, gov_pq, a2, t2, a1, t1, al, tl):
  ({==},
   ({==},
    hok =>
      +h_rest = Arith.bool_and_elim_r(M.sunset_gov_ok(is_sunset, gov_pq),
        Bool.and(M.meets_85pct_bps(a2, t2), Bool.and(M.meets_85pct_bps(a1, t1), M.meets_85pct_bps(al, tl))), hok)
      h_e2 = Arith.bool_and_elim_l(M.meets_85pct_bps(a2, t2), Bool.and(M.meets_85pct_bps(a1, t1), M.meets_85pct_bps(al, tl)), h_rest)
      +h_1l = Arith.bool_and_elim_r(M.meets_85pct_bps(a2, t2), Bool.and(M.meets_85pct_bps(a1, t1), M.meets_85pct_bps(al, tl)), h_rest)
      h_e1 = Arith.bool_and_elim_l(M.meets_85pct_bps(a1, t1), M.meets_85pct_bps(al, tl), h_1l)
      h_live = Arith.bool_and_elim_r(M.meets_85pct_bps(a1, t1), M.meets_85pct_bps(al, tl), h_1l)
      (Arith.bool_and_elim_r(Nat.is_lt(0n, t2), Nat.is_le(Nat.mul(t2, 8500n), Nat.mul(a2, 10000n)), h_e2),
       (Arith.bool_and_elim_r(Nat.is_lt(0n, t1), Nat.is_le(Nat.mul(t1, 8500n), Nat.mul(a1, 10000n)), h_e1),
        Arith.bool_and_elim_r(Nat.is_lt(0n, tl), Nat.is_le(Nat.mul(tl, 8500n), Nat.mul(al, 10000n)), h_live)))))

# =============================================================================
# Proof of Law 7: smt_v1_leaf_internal_domain_separation_and_excluded_keys
# =============================================================================

def Laws.smt_v1_leaf_internal_domain_separation_and_excluded_keys(path, val_h, left_h, right_h, top_p, has_sub, sub):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))

# =============================================================================
# Proof of Law 8: auth_rotation_h_inc_plus_1_promotion_and_nonce_monotonic
# =============================================================================

law not_due_at_h_inc:
  for +h_inc: Nat
  {M.auth_promotion_due(h_inc, Nat.add(h_inc, 1n)) == False{} : Bool}

def not_due_at_h_inc(h_inc):
  e_add = Arith.add_comm(h_inc, 1n)
  e_lt = Arith.nat_lt_succ_self(h_inc)
  e_le_f = Arith.nat_le_false_of_lt(h_inc, 1n+h_inc, e_lt)
  e_le_add = Equal.trans(Bool,
    Nat.is_le(Nat.add(h_inc, 1n), h_inc),
    Nat.is_le(1n+h_inc, h_inc),
    False{},
    Equal.cong(Nat, Bool, x => Nat.is_le(x, h_inc), Nat.add(h_inc, 1n), 1n+h_inc, e_add),
    e_le_f)
  bool_and_false_r(Nat.is_lt(0n, Nat.add(h_inc, 1n)), Nat.is_le(Nat.add(h_inc, 1n), h_inc), e_le_add)

law due_at_h_inc_plus_1:
  for +h_inc: Nat
  {M.auth_promotion_due(Nat.add(h_inc, 1n), Nat.add(h_inc, 1n)) == True{} : Bool}

def due_at_h_inc_plus_1(h_inc):
  e_add = Arith.add_comm(h_inc, 1n)
  e_gt0 = Equal.trans(Bool,
    Nat.is_lt(0n, Nat.add(h_inc, 1n)),
    Nat.is_lt(0n, 1n+h_inc),
    True{},
    Equal.cong(Nat, Bool, x => Nat.is_lt(0n, x), Nat.add(h_inc, 1n), 1n+h_inc, e_add),
    {==})
  Arith.bool_and_intro(
    Nat.is_lt(0n, Nat.add(h_inc, 1n)),
    Nat.is_le(Nat.add(h_inc, 1n), Nat.add(h_inc, 1n)),
    e_gt0,
    Arith.nat_le_refl(Nat.add(h_inc, 1n)))

law auth_rotation_nonce_step:
  for eff_r: M.AuthRec
  for h_inc: Nat
  for new_alg: Nat
  for new_key: Nat
  {M.auth_nonce(M.auth_schedule_step(eff_r, h_inc, new_alg, new_key)) == 1n+M.auth_nonce(eff_r) : Nat}

def auth_rotation_nonce_step(eff_r, h_inc, new_alg, new_key):
  match eff_r:
    case M.ARec{_, _, _, _, _, _}:
      {==}

law auth_rotation_rest_step:
  for eff_r: M.AuthRec
  for +h_inc: Nat
  for +new_alg: Nat
  for +new_key: Nat
  {M.auth_active_key(M.auth_effective_at(h_inc, M.auth_schedule_step(eff_r, h_inc, new_alg, new_key))) ==
   M.auth_active_key(eff_r) : Nat}
  & {M.auth_active_alg(M.auth_effective_at(Nat.add(h_inc, 1n), M.auth_schedule_step(eff_r, h_inc, new_alg, new_key))) ==
     new_alg : Nat}
  & {M.auth_active_key(M.auth_effective_at(Nat.add(h_inc, 1n), M.auth_schedule_step(eff_r, h_inc, new_alg, new_key))) ==
     new_key : Nat}
  & {M.auth_pending_eff_h(M.auth_effective_at(Nat.add(h_inc, 1n), M.auth_schedule_step(eff_r, h_inc, new_alg, new_key))) ==
     0n : Nat}

def auth_rotation_rest_step(eff_r, h_inc, new_alg, new_key):
  match eff_r:
    case M.ARec{+aa, +ak, _, _, _, +n}:
      e_not_due = not_due_at_h_inc(h_inc)
      +e_due = due_at_h_inc_plus_1(h_inc)
      p_same = Equal.cong(Bool, Nat,
        b => M.auth_active_key(M.auth_effective_step(b, aa, ak, new_alg, new_key, Nat.add(h_inc, 1n), 1n+n)),
        M.auth_promotion_due(h_inc, Nat.add(h_inc, 1n)), False{}, e_not_due)
      p_alg = Equal.cong(Bool, Nat,
        b => M.auth_active_alg(M.auth_effective_step(b, aa, ak, new_alg, new_key, Nat.add(h_inc, 1n), 1n+n)),
        M.auth_promotion_due(Nat.add(h_inc, 1n), Nat.add(h_inc, 1n)), True{}, e_due)
      p_key = Equal.cong(Bool, Nat,
        b => M.auth_active_key(M.auth_effective_step(b, aa, ak, new_alg, new_key, Nat.add(h_inc, 1n), 1n+n)),
        M.auth_promotion_due(Nat.add(h_inc, 1n), Nat.add(h_inc, 1n)), True{}, e_due)
      p_eff = Equal.cong(Bool, Nat,
        b => M.auth_pending_eff_h(M.auth_effective_step(b, aa, ak, new_alg, new_key, Nat.add(h_inc, 1n), 1n+n)),
        M.auth_promotion_due(Nat.add(h_inc, 1n), Nat.add(h_inc, 1n)), True{}, e_due)
      (p_same, (p_alg, (p_key, p_eff)))

law auth_effective_preserves_nonce_step:
  for due: Bool
  for aa: Nat
  for ak: Nat
  for pa: Nat
  for pk: Nat
  for pe: Nat
  for n: Nat
  {M.auth_nonce(M.auth_effective_step(due, aa, ak, pa, pk, pe, n)) == n : Nat}

def auth_effective_preserves_nonce_step(due, aa, ak, pa, pk, pe, n):
  match due:
    case True{}:
      {==}
    case False{}:
      {==}

law auth_effective_preserves_nonce:
  for h: Nat
  for +r: M.AuthRec
  {M.auth_nonce(M.auth_effective_at(h, r)) == M.auth_nonce(r) : Nat}

def auth_effective_preserves_nonce(h, r):
  match r:
    case M.ARec{aa, ak, pa, pk, +pe, +n}:
      auth_effective_preserves_nonce_step(M.auth_promotion_due(h, pe), aa, ak, pa, pk, pe, n)

def Laws.auth_rotation_h_inc_plus_1_promotion_and_nonce_monotonic(h_inc, new_alg, new_key, rec):
  p_n0 = auth_rotation_nonce_step(M.auth_effective_at(h_inc, rec), h_inc, new_alg, new_key)
  rest = auth_rotation_rest_step(M.auth_effective_at(h_inc, rec), h_inc, new_alg, new_key)
  e_neff = auth_effective_preserves_nonce(h_inc, rec)
  p_n = Equal.trans(Nat,
    M.auth_nonce(M.auth_schedule_rotation(h_inc, new_alg, new_key, rec)),
    1n+M.auth_nonce(M.auth_effective_at(h_inc, rec)),
    1n+M.auth_nonce(rec),
    p_n0,
    Equal.cong(Nat, Nat, x => 1n+x, M.auth_nonce(M.auth_effective_at(h_inc, rec)), M.auth_nonce(rec), e_neff))
  (p_n, rest)
