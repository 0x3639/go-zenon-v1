import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Phase 1A-1E Post-Quantum Formal Consensus Laws (`test/bend/pq_consensus/`).
# 8 open universal non-vacuous laws constructively proven in PROOF.bend with
# zero @unsafe and zero ?TODO, checked by Bend 2.0.40 and Lean 4.34.0 --verdict.

# Law 1: BoundSigningDigest preimage binds (algId, domain, pubKeyHash, msgHash)
# injectively: algorithm stripping (e.g. 0x81 -> 0x00/0x01), key splicing
# (pkh1 != pkh2), and cross-domain replay (dom1 != dom2) always produce distinct preimages.
law bound_signing_digest_non_strippable_and_anti_splicing:
  for +alg1: Nat
  for +alg2: Nat
  for +dom1: Nat
  for +dom2: Nat
  for +pkh1: Nat
  for +pkh2: Nat
  for +msg: Nat
  ({Nat.is_eq(alg1, alg2) == False{} : Bool} ->
   {M.bound_preimage_eq(M.bound_preimage(alg1, dom1, pkh1, msg), M.bound_preimage(alg2, dom1, pkh1, msg)) == False{} : Bool})
  & ({Nat.is_eq(pkh1, pkh2) == False{} : Bool} ->
     {M.bound_preimage_eq(M.bound_preimage(alg1, dom1, pkh1, msg), M.bound_preimage(alg1, dom1, pkh2, msg)) == False{} : Bool})
  & ({Nat.is_eq(dom1, dom2) == False{} : Bool} ->
     {M.bound_preimage_eq(M.bound_preimage(alg1, dom1, pkh1, msg), M.bound_preimage(alg1, dom2, pkh1, msg)) == False{} : Bool})

# Law 2: WitnessPlasma is zero on all v1 and embedded blocks (100% Phase-0 parity),
# equals sigVerifyPlasma + starkVerifyPlasma below or at the 96-byte free baseline,
# and is monotonically non-decreasing in witness byte length across all suites.
law witness_plasma_monotonic_and_phase0_zero:
  for +is_emb: Bool
  for +alg: Nat
  for +has_stark: Bool
  for +w1: Nat
  for +w2: Nat
  {M.witness_plasma(False{}, is_emb, alg, has_stark, w1) == 0n : Nat}
  & {M.witness_plasma(True{}, True{}, alg, has_stark, w1) == 0n : Nat}
  & {M.witness_plasma(True{}, False{}, alg, has_stark, 97n) ==
     Nat.add(17n, Nat.add(M.sig_verify_plasma(alg), M.stark_verify_plasma(has_stark))) : Nat}
  & ({Nat.is_le(w1, 96n) == True{} : Bool} ->
     {M.witness_plasma(True{}, False{}, alg, has_stark, w1) ==
      Nat.add(M.sig_verify_plasma(alg), M.stark_verify_plasma(has_stark)) : Nat})
  & ({Nat.is_le(w1, w2) == True{} : Bool} ->
     {Nat.is_le(M.witness_plasma(True{}, False{}, alg, has_stark, w1),
                M.witness_plasma(True{}, False{}, alg, has_stark, w2)) == True{} : Bool})

# Law 3: SporkMask downward closure enforces Sunset => PQAccounts => StateRoot,
# preserves Phase-0 bits 0..4 verbatim, and is strictly idempotent.
law spork_mask_downward_closure_idempotent:
  for +m: M.PQSporkFlags
  {M.pq_phase0_bits(M.normalize_pq_mask(m)) == M.pq_phase0_bits(m) : Nat}
  & ({M.pq_sunset_bit(m) == True{} : Bool} ->
     {M.pq_accounts_bit(M.normalize_pq_mask(m)) == True{} : Bool}
     & {M.pq_state_root(M.normalize_pq_mask(m)) == True{} : Bool})
  & ({M.pq_accounts_bit(M.normalize_pq_mask(m)) == True{} : Bool} ->
     {M.pq_state_root(M.normalize_pq_mask(m)) == True{} : Bool})
  & {M.normalize_pq_mask(M.normalize_pq_mask(m)) == M.normalize_pq_mask(m) : M.PQSporkFlags}

# Law 4: H_inc classical & hybrid sunset rejects Ed25519 (0x00) and normal Hybrid (0x81)
# sends whenever H_inc >= H_sunset regardless of MomentumAcknowledged height (Landmine #2),
# exempts Hybrid (0x81) strictly for AuthRegistry.UpgradeHybridToPureMLDSA44, and
# accepts all pure-PQ algorithms {0x01, 0x02, 0x03}.
law h_inc_sunset_rejects_classical_and_hybrid:
  for +h_sunset: Nat
  for +h_inc: Nat
  for +ma_h1: Nat
  for +ma_h2: Nat
  for +is_hyb_upg: Bool
  for +alg: Nat
  {M.admit_alg_at_h_inc(True{}, h_sunset, h_inc, ma_h1, is_hyb_upg, alg) ==
   M.admit_alg_at_h_inc(True{}, h_sunset, h_inc, ma_h2, is_hyb_upg, alg) : Bool}
  & ({Nat.is_le(h_sunset, h_inc) == True{} : Bool} ->
     {M.admit_alg_at_h_inc(True{}, h_sunset, h_inc, ma_h1, is_hyb_upg, 0n) == False{} : Bool}
     & {M.admit_alg_at_h_inc(True{}, h_sunset, h_inc, ma_h1, False{}, 129n) == False{} : Bool}
     & {M.admit_alg_at_h_inc(True{}, h_sunset, h_inc, ma_h1, True{}, 129n) == True{} : Bool}
     & {M.admit_alg_at_h_inc(True{}, h_sunset, h_inc, ma_h1, False{}, 1n) == True{} : Bool}
     & {M.admit_alg_at_h_inc(True{}, h_sunset, h_inc, ma_h1, False{}, 2n) == True{} : Bool}
     & {M.admit_alg_at_h_inc(True{}, h_sunset, h_inc, ma_h1, False{}, 3n) == True{} : Bool})

# Law 5: D-0 Pillar stake uniqueness (1 StakeAddress = At Most 1 Active Pillar):
# Registering or revoking Pillars strictly preserves unique_active_stakes, and
# registering onto an already-active StakeAddress is rejected with unchanged state.
law stake_address_unique_active_pillar_d0:
  for +ps: List<&2, M.PillarEntry>
  for +name_id: Nat
  for +stake: Nat
  for +huniq: {M.unique_active_stakes(ps) == True{} : Bool}
  {M.unique_active_stakes(M.pres_pillars(M.pillar_register_d0(ps, name_id, stake))) == True{} : Bool}
  & {M.unique_active_stakes(M.pillar_revoke_list(ps, name_id)) == True{} : Bool}
  & ({M.has_active_stake(ps, stake) == True{} : Bool} ->
     {M.pres_ok(M.pillar_register_d0(ps, name_id, stake)) == False{} : Bool}
     & {M.pres_pillars(M.pillar_register_d0(ps, name_id, stake)) == ps : List<&2, M.PillarEntry>})

# Law 6: D-2 >= 85% (8,500 bps) 2-Full-Epoch + Live Frontier Spork Readiness Gate:
# Zero total stake always fails closed, Spork #14 requires pure-PQ governance, and
# activation requires (implies) all three windows to meet >= 8,500 bps.
law readiness_85pct_two_epoch_spork_gate_d2:
  for +is_sunset: Bool
  for +gov_pq: Bool
  for +a2: Nat
  for +t2: Nat
  for +a1: Nat
  for +t1: Nat
  for +al: Nat
  for +tl: Nat
  {M.meets_85pct_bps(a2, 0n) == False{} : Bool}
  & {M.can_activate_pq_spork(True{}, False{}, a2, t2, a1, t1, al, tl) == False{} : Bool}
  & ({M.can_activate_pq_spork(is_sunset, gov_pq, a2, t2, a1, t1, al, tl) == True{} : Bool} ->
     {Nat.is_le(Nat.mul(t2, 8500n), Nat.mul(a2, 10000n)) == True{} : Bool}
     & {Nat.is_le(Nat.mul(t1, 8500n), Nat.mul(a1, 10000n)) == True{} : Bool}
     & {Nat.is_le(Nat.mul(tl, 8500n), Nat.mul(al, 10000n)) == True{} : Bool})

# Law 7: D-1 smt-v1 [0x00] Leaf vs [0x01] Internal node domain separation and
# committed keyset exclusion of top-level [0x00..0x02], per-account [0x03]||addr||[0x01..0x02],
# and [0x11] witness sidecars.
law smt_v1_leaf_internal_domain_separation_and_excluded_keys:
  for +path: Nat
  for +val_h: Nat
  for +left_h: Nat
  for +right_h: Nat
  for +top_p: Nat
  for +has_sub: Bool
  for +sub: Nat
  {M.smt_node_eq(M.smt_leaf_preimage(path, val_h), M.smt_internal_preimage(left_h, right_h)) == False{} : Bool}
  & {M.is_smt_v1_committed_key(True{}, top_p, has_sub, sub) == False{} : Bool}
  & {M.is_smt_v1_committed_key(False{}, 0n, has_sub, sub) == False{} : Bool}
  & {M.is_smt_v1_committed_key(False{}, 1n, has_sub, sub) == False{} : Bool}
  & {M.is_smt_v1_committed_key(False{}, 2n, has_sub, sub) == False{} : Bool}
  & {M.is_smt_v1_committed_key(False{}, 3n, True{}, 1n) == False{} : Bool}
  & {M.is_smt_v1_committed_key(False{}, 3n, True{}, 2n) == False{} : Bool}

# Law 8: AuthRegistry H_inc + 1 delayed key promotion & strictly monotonic RotationNonce:
# Scheduling a rotation at H_inc leaves the prior active key active at H_inc, promotes
# new_key at H_inc + 1 (clearing pending_eff_h to 0), and bumps RotationNonce by 1.
law auth_rotation_h_inc_plus_1_promotion_and_nonce_monotonic:
  for +h_inc: Nat
  for +new_alg: Nat
  for +new_key: Nat
  for +rec: M.AuthRec
  {M.auth_nonce(M.auth_schedule_rotation(h_inc, new_alg, new_key, rec)) ==
   1n+M.auth_nonce(rec) : Nat}
  & {M.auth_active_key(M.auth_effective_at(h_inc, M.auth_schedule_rotation(h_inc, new_alg, new_key, rec))) ==
     M.auth_active_key(M.auth_effective_at(h_inc, rec)) : Nat}
  & {M.auth_active_alg(M.auth_effective_at(Nat.add(h_inc, 1n), M.auth_schedule_rotation(h_inc, new_alg, new_key, rec))) ==
     new_alg : Nat}
  & {M.auth_active_key(M.auth_effective_at(Nat.add(h_inc, 1n), M.auth_schedule_rotation(h_inc, new_alg, new_key, rec))) ==
     new_key : Nat}
  & {M.auth_pending_eff_h(M.auth_effective_at(Nat.add(h_inc, 1n), M.auth_schedule_rotation(h_inc, new_alg, new_key, rec))) ==
     0n : Nat}
