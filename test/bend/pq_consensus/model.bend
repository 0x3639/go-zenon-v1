import Base

# Formal Bend 2.0.40 specification model for Zenon Phase 1A-1E Post-Quantum
# consensus, cryptography binding, WitnessPlasma, SporkMask downward closure,
# H_inc sunset, D-0 Pillar stake uniqueness, D-1 smt-v1 keyset & node domain
# separation, D-2 >=85% 2-epoch readiness gate, and AuthRegistry H_inc+1 promotion.
# Zero @unsafe, zero ?TODO, strict left-to-right structural recursion.

# =============================================================================
# 1. BoundSigningDigest Preimage Model (Non-Strippability & Anti-Splicing)
# =============================================================================

type BoundPreimage is Data:
  BPre{
    domain_tag: Nat,
    alg_id: Nat,
    pub_key_hash: Nat,
    msg_hash: Nat
  }

def bound_alg_tag(alg: Nat) -> Nat:
  alg

def bound_pkh_tag(pkh: Nat) -> Nat:
  pkh

def bound_dom_tag(dom: Nat) -> Nat:
  dom

def bound_preimage(alg: Nat, dom: Nat, pkh: Nat, msg: Nat) -> BoundPreimage:
  BPre{bound_dom_tag(dom), bound_alg_tag(alg), bound_pkh_tag(pkh), msg}

def bound_preimage_eq(a: BoundPreimage, b: BoundPreimage) -> Bool:
  match a b:
    case BPre{da, aa, pa, ma} BPre{db, ab, pb, mb}:
      Bool.and(Nat.is_eq(da, db),
        Bool.and(Nat.is_eq(aa, ab),
          Bool.and(Nat.is_eq(pa, pb), Nat.is_eq(ma, mb))))

# =============================================================================
# 2. Stateless WitnessPlasma Surcharge Model (internal/pow/plasma.go)
# =============================================================================

def witness_free_bytes() -> Nat:
  96n

def witness_byte_plasma() -> Nat:
  17n

def sig_verify_pick129(is129: Bool) -> Nat:
  match is129:
    case True{}:
      3150n
    case False{}:
      0n

def sig_verify_plasma(alg: Nat) -> Nat:
  match alg:
    case 0n:
      0n
    case 1n+0n:
      2100n
    case 1n+1n+0n:
      1050n
    case 1n+1n+1n+0n:
      42000n
    case 1n+1n+1n+1n+rest:
      sig_verify_pick129(Nat.is_eq(rest, 125n))

def stark_verify_plasma(has_stark: Bool) -> Nat:
  match has_stark:
    case True{}:
      52500n
    case False{}:
      0n

def witness_excess_plasma(total_bytes: Nat) -> Nat:
  Nat.mul(Nat.sub(total_bytes, witness_free_bytes()), witness_byte_plasma())

def wire_pub_pick129(is129: Bool) -> Nat:
  match is129:
    case True{}:
      1345n
    case False{}:
      0n

def wire_pub_size(alg: Nat) -> Nat:
  match alg:
    case 0n:
      33n
    case 1n+0n:
      1313n
    case 1n+1n+0n:
      898n
    case 1n+1n+1n+0n:
      33n
    case 1n+1n+1n+1n+rest:
      wire_pub_pick129(Nat.is_eq(rest, 125n))

def wire_sig_pick129(is129: Bool) -> Nat:
  match is129:
    case True{}:
      2485n
    case False{}:
      0n

def wire_sig_size(alg: Nat) -> Nat:
  match alg:
    case 0n:
      65n
    case 1n+0n:
      2421n
    case 1n+1n+0n:
      667n
    case 1n+1n+1n+0n:
      7857n
    case 1n+1n+1n+1n+rest:
      wire_sig_pick129(Nat.is_eq(rest, 125n))

def opt_bytes(flag: Bool, sz: Nat) -> Nat:
  match flag:
    case True{}:
      sz
    case False{}:
      0n

def total_witness_bytes(+alg: Nat, has_pk: Bool, has_equix: Bool, stark_bytes: Nat) -> Nat:
  Nat.add(opt_bytes(has_pk, wire_pub_size(alg)),
    Nat.add(wire_sig_size(alg),
      Nat.add(opt_bytes(has_equix, 16n), stark_bytes)))

def witness_plasma(is_v2: Bool, is_embedded: Bool, alg: Nat, has_stark: Bool, total_bytes: Nat) -> Nat:
  match is_v2 is_embedded:
    case True{} False{}:
      Nat.add(witness_excess_plasma(total_bytes), Nat.add(sig_verify_plasma(alg), stark_verify_plasma(has_stark)))
    case _ _:
      0n

# =============================================================================
# 3. 64-Bit SporkMask Downward Implication Closure (common.NormalizeSporkMask64)
# =============================================================================

type PQSporkFlags is Data:
  PQMask{
    phase0_bits: Nat,
    state_root: Bool,
    pq_accounts: Bool,
    mahi_pq: Bool,
    zeno_pq: Bool,
    btc_edge: Bool,
    sunset: Bool
  }

def pq_phase0_bits(m: PQSporkFlags) -> Nat:
  match m:
    case PQMask{p0, _, _, _, _, _, _}:
      p0

def pq_state_root(m: PQSporkFlags) -> Bool:
  match m:
    case PQMask{_, sr, _, _, _, _, _}:
      sr

def pq_accounts_bit(m: PQSporkFlags) -> Bool:
  match m:
    case PQMask{_, _, pqa, _, _, _, _}:
      pqa

def pq_mahi_bit(m: PQSporkFlags) -> Bool:
  match m:
    case PQMask{_, _, _, ma, _, _, _}:
      ma

def pq_zeno_bit(m: PQSporkFlags) -> Bool:
  match m:
    case PQMask{_, _, _, _, z, _, _}:
      z

def pq_btc_bit(m: PQSporkFlags) -> Bool:
  match m:
    case PQMask{_, _, _, _, _, b, _}:
      b

def pq_sunset_bit(m: PQSporkFlags) -> Bool:
  match m:
    case PQMask{_, _, _, _, _, _, s}:
      s

def close_state_root(sr: Bool, pqa: Bool) -> Bool:
  Bool.or(sr, pqa)

def close_pq_accounts(pqa: Bool, mahi: Bool, zeno: Bool, sunset: Bool) -> Bool:
  Bool.or(pqa, Bool.or(mahi, Bool.or(zeno, sunset)))

def normalize_pq_mask(m: PQSporkFlags) -> PQSporkFlags:
  match m:
    case PQMask{p0, sr, pqa, +mahi, zeno, +btc, +sunset}:
      +zeno1 = Bool.or(zeno, btc)
      +pqa1 = close_pq_accounts(pqa, mahi, zeno1, sunset)
      +sr1 = close_state_root(sr, pqa1)
      PQMask{p0, sr1, pqa1, mahi, zeno1, btc, sunset}

def bool_eq(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case _ _:
      False{}

def pq_mask_eq(a: PQSporkFlags, b: PQSporkFlags) -> Bool:
  match a b:
    case PQMask{p0a, sra, pqaa, ma, za, ba, sua} PQMask{p0b, srb, pqab, mb, zb, bb, sub}:
      Bool.and(Nat.is_eq(p0a, p0b),
        Bool.and(bool_eq(sra, srb),
          Bool.and(bool_eq(pqaa, pqab),
            Bool.and(bool_eq(ma, mb),
              Bool.and(bool_eq(za, zb),
                Bool.and(bool_eq(ba, bb), bool_eq(sua, sub)))))))

# =============================================================================
# 4. H_inc Classical & Hybrid Sunset Enforcement (Landmine #2)
# =============================================================================

def is_pure_pq_alg(+alg: Nat) -> Bool:
  Bool.or(Nat.is_eq(alg, 1n), Bool.or(Nat.is_eq(alg, 2n), Nat.is_eq(alg, 3n)))

def is_supported_pq_era_alg(+alg: Nat) -> Bool:
  Bool.or(Nat.is_eq(alg, 0n), Bool.or(is_pure_pq_alg(alg), Nat.is_eq(alg, 129n)))

def sunset_enforced_at(sunset_enabled: Bool, h_sunset: Nat, h_inc: Nat, _ma_h: Nat) -> Bool:
  Bool.and(sunset_enabled, Nat.is_le(h_sunset, h_inc))

def admit_post_sunset(is_hyb_upgrade: Bool, +alg: Nat) -> Bool:
  Bool.or(is_pure_pq_alg(alg), Bool.and(is_hyb_upgrade, Nat.is_eq(alg, 129n)))

def admit_alg_step(enforced: Bool, is_hyb_upgrade: Bool, +alg: Nat) -> Bool:
  match enforced:
    case True{}:
      admit_post_sunset(is_hyb_upgrade, alg)
    case False{}:
      is_supported_pq_era_alg(alg)

def admit_alg_at_h_inc(sunset_enabled: Bool, h_sunset: Nat, h_inc: Nat, ma_h: Nat, is_hyb_upgrade: Bool, +alg: Nat) -> Bool:
  admit_alg_step(sunset_enforced_at(sunset_enabled, h_sunset, h_inc, ma_h), is_hyb_upgrade, alg)

# =============================================================================
# 5. D-0: 1 StakeAddress = At Most 1 Active Pillar (H_inc >= H_spork9)
# =============================================================================

type PillarEntry is Data:
  PEnt{
    name_id: Nat,
    stake_addr: Nat,
    active: Bool
  }

type PillarRes is Data:
  PRes{
    ok: Bool,
    pillars: List<&2, PillarEntry>
  }

def pres_ok(r: PillarRes) -> Bool:
  match r:
    case PRes{ok, _}:
      ok

def pres_pillars(r: PillarRes) -> List<&2, PillarEntry>:
  match r:
    case PRes{_, ps}:
      ps

def has_pillar_name(ps: List<&2, PillarEntry>, +name_id: Nat) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case PEnt{nid, _, _} <> rest:
      Bool.or(Nat.is_eq(nid, name_id), has_pillar_name(rest, name_id))

def has_active_stake(ps: List<&2, PillarEntry>, +stake: Nat) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case PEnt{_, st, act} <> rest:
      Bool.or(Bool.and(act, Nat.is_eq(st, stake)), has_active_stake(rest, stake))

def unique_active_step(act: Bool, st: Nat, +rest: List<&2, PillarEntry>, rest_uniq: Bool) -> Bool:
  match act:
    case True{}:
      Bool.and(Bool.not(has_active_stake(rest, st)), rest_uniq)
    case False{}:
      rest_uniq

def unique_active_stakes(ps: List<&2, PillarEntry>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case PEnt{_, st, act} <> +rest:
      unique_active_step(act, st, rest, unique_active_stakes(rest))

def check_stake_free_d0(ps: List<&2, PillarEntry>, +stake: Nat) -> Bool:
  Bool.not(has_active_stake(ps, stake))

def pillar_register_step(can_reg: Bool, ps: List<&2, PillarEntry>, name_id: Nat, stake: Nat) -> PillarRes:
  match can_reg:
    case True{}:
      PRes{True{}, PEnt{name_id, stake, True{}} <> ps}
    case False{}:
      PRes{False{}, ps}

def pillar_register_d0(+ps: List<&2, PillarEntry>, +name_id: Nat, +stake: Nat) -> PillarRes:
  can_reg = Bool.and(Bool.not(has_pillar_name(ps, name_id)), check_stake_free_d0(ps, stake))
  pillar_register_step(can_reg, ps, name_id, stake)

def pillar_revoke_step(hit: Bool, nid: Nat, st: Nat, act: Bool, rest_rev: List<&2, PillarEntry>) -> List<&2, PillarEntry>:
  match hit:
    case True{}:
      PEnt{nid, st, False{}} <> rest_rev
    case False{}:
      PEnt{nid, st, act} <> rest_rev

def pillar_revoke_list(ps: List<&2, PillarEntry>, +name_id: Nat) -> List<&2, PillarEntry>:
  match ps:
    case Nil{}:
      Nil{}
    case PEnt{+nid, st, act} <> rest:
      pillar_revoke_step(Nat.is_eq(nid, name_id), nid, st, act, pillar_revoke_list(rest, name_id))

# =============================================================================
# 6. D-2: >= 85% (8,500 bps) 2-Full-Epoch + Live Frontier Readiness Gate
# =============================================================================

def readiness_threshold_bps() -> Nat:
  8500n

def meets_85pct_bps(attested: Nat, +total: Nat) -> Bool:
  Bool.and(Nat.is_lt(0n, total),
    Nat.is_le(Nat.mul(total, readiness_threshold_bps()), Nat.mul(attested, 10000n)))

def sunset_gov_ok(is_sunset_spork: Bool, gov_pure_pq: Bool) -> Bool:
  match is_sunset_spork:
    case True{}:
      gov_pure_pq
    case False{}:
      True{}

def can_activate_pq_spork(
  is_sunset_spork: Bool,
  gov_pure_pq: Bool,
  att_e2: Nat,
  +tot_e2: Nat,
  att_e1: Nat,
  +tot_e1: Nat,
  att_live: Nat,
  +tot_live: Nat
) -> Bool:
  Bool.and(sunset_gov_ok(is_sunset_spork, gov_pure_pq),
    Bool.and(meets_85pct_bps(att_e2, tot_e2),
      Bool.and(meets_85pct_bps(att_e1, tot_e1), meets_85pct_bps(att_live, tot_live))))

# =============================================================================
# 7. D-1: smt-v1 [0x00]/[0x01] Node Domain Separation & Committed Keyset
# =============================================================================

type SMTNodePreimage is Data:
  SMTNode{
    tag: Nat,
    a: Nat,
    b: Nat
  }

def smt_leaf_tag() -> Nat:
  0n

def smt_internal_tag() -> Nat:
  1n

def smt_leaf_preimage(path: Nat, val_hash: Nat) -> SMTNodePreimage:
  SMTNode{smt_leaf_tag(), path, val_hash}

def smt_internal_preimage(left_hash: Nat, right_hash: Nat) -> SMTNodePreimage:
  SMTNode{smt_internal_tag(), left_hash, right_hash}

def smt_node_eq(x: SMTNodePreimage, y: SMTNodePreimage) -> Bool:
  match x y:
    case SMTNode{tx, ax, bx} SMTNode{ty, ay, by}:
      Bool.and(Nat.is_eq(tx, ty), Bool.and(Nat.is_eq(ax, ay), Nat.is_eq(bx, by)))

def is_smt_v1_committed_key(is_sidecar: Bool, +top_prefix: Nat, has_acct_sub: Bool, +acct_sub: Nat) -> Bool:
  is_top_frontier = Bool.or(Nat.is_eq(top_prefix, 0n), Bool.or(Nat.is_eq(top_prefix, 1n), Nat.is_eq(top_prefix, 2n)))
  is_acct_frontier = Bool.and(Nat.is_eq(top_prefix, 3n),
    Bool.and(has_acct_sub, Bool.or(Nat.is_eq(acct_sub, 1n), Nat.is_eq(acct_sub, 2n))))
  Bool.not(Bool.or(is_sidecar, Bool.or(is_top_frontier, is_acct_frontier)))

# =============================================================================
# 8. AuthRegistry H_inc + 1 Delayed Key Promotion & Monotonic Nonce
# =============================================================================

type AuthRec is Data:
  ARec{
    active_alg: Nat,
    active_key: Nat,
    pending_alg: Nat,
    pending_key: Nat,
    pending_eff_h: Nat,
    nonce: Nat
  }

def auth_active_alg(r: AuthRec) -> Nat:
  match r:
    case ARec{a, _, _, _, _, _}:
      a

def auth_active_key(r: AuthRec) -> Nat:
  match r:
    case ARec{_, k, _, _, _, _}:
      k

def auth_pending_alg(r: AuthRec) -> Nat:
  match r:
    case ARec{_, _, pa, _, _, _}:
      pa

def auth_pending_key(r: AuthRec) -> Nat:
  match r:
    case ARec{_, _, _, pk, _, _}:
      pk

def auth_pending_eff_h(r: AuthRec) -> Nat:
  match r:
    case ARec{_, _, _, _, eh, _}:
      eh

def auth_nonce(r: AuthRec) -> Nat:
  match r:
    case ARec{_, _, _, _, _, n}:
      n

def auth_rec_eq(x: AuthRec, y: AuthRec) -> Bool:
  match x y:
    case ARec{aa, ak, pa, pk, pe, n1} ARec{ba, bk, qa, qk, qe, n2}:
      Bool.and(Nat.is_eq(aa, ba),
        Bool.and(Nat.is_eq(ak, bk),
          Bool.and(Nat.is_eq(pa, qa),
            Bool.and(Nat.is_eq(pk, qk),
              Bool.and(Nat.is_eq(pe, qe), Nat.is_eq(n1, n2))))))

def auth_promotion_due(h: Nat, +eff_h: Nat) -> Bool:
  Bool.and(Nat.is_lt(0n, eff_h), Nat.is_le(eff_h, h))

def auth_effective_step(due: Bool, aa: Nat, ak: Nat, pa: Nat, pk: Nat, pe: Nat, n: Nat) -> AuthRec:
  match due:
    case True{}:
      ARec{pa, pk, 0n, 0n, 0n, n}
    case False{}:
      ARec{aa, ak, pa, pk, pe, n}

def auth_effective_at(h: Nat, r: AuthRec) -> AuthRec:
  match r:
    case ARec{aa, ak, pa, pk, +pe, n}:
      auth_effective_step(auth_promotion_due(h, pe), aa, ak, pa, pk, pe, n)

def auth_schedule_offset() -> Nat:
  1n

def auth_schedule_step(eff_r: AuthRec, h_inc: Nat, new_alg: Nat, new_key: Nat) -> AuthRec:
  match eff_r:
    case ARec{aa, ak, _, _, _, n}:
      ARec{aa, ak, new_alg, new_key, Nat.add(h_inc, auth_schedule_offset()), 1n+n}

def auth_schedule_rotation(+h_inc: Nat, new_alg: Nat, new_key: Nat, r: AuthRec) -> AuthRec:
  auth_schedule_step(auth_effective_at(h_inc, r), h_inc, new_alg, new_key)
