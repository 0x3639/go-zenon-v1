import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Concrete witness checks for all 10 mutants in test/bend/pq_consensus/.
# Evaluates to True{} on the unmutated model and flips to False{} under every mutant.

# 1. bound-digest-drops-alg-id
def w_bound_digest_drops_alg_id() -> Bool:
  Bool.not(M.bound_preimage_eq(M.bound_preimage(129n, 1n, 42n, 99n), M.bound_preimage(0n, 1n, 42n, 99n)))

# 2. bound-digest-drops-pubkey-hash
def w_bound_digest_drops_pubkey_hash() -> Bool:
  Bool.not(M.bound_preimage_eq(M.bound_preimage(129n, 1n, 42n, 99n), M.bound_preimage(129n, 1n, 43n, 99n)))

# 3. witness-plasma-ignores-excess-bytes
def w_witness_plasma_ignores_excess_bytes() -> Bool:
  Nat.is_lt(
    M.witness_plasma(True{}, False{}, 1n, False{}, 96n),
    M.witness_plasma(True{}, False{}, 1n, False{}, 3734n))

# 4. spork-mask-skips-stateroot-closure
def w_spork_mask_skips_stateroot_closure() -> Bool:
  +m = M.normalize_pq_mask(M.PQMask{31n, False{}, False{}, False{}, False{}, False{}, True{}})
  Bool.and(M.pq_accounts_bit(m), M.pq_state_root(m))

# 5. sunset-uses-ma-height
def w_sunset_uses_ma_height() -> Bool:
  Bool.not(M.admit_alg_at_h_inc(True{}, 100n, 100n, 99n, False{}, 0n))

# 6. sunset-admits-hybrid
def w_sunset_admits_hybrid() -> Bool:
  Bool.and(
    Bool.not(M.admit_alg_at_h_inc(True{}, 100n, 100n, 100n, False{}, 129n)),
    M.admit_alg_at_h_inc(True{}, 100n, 100n, 100n, True{}, 129n))

# 7. d0-allows-duplicate-active-stake
def w_d0_allows_duplicate_active_stake() -> Bool:
  r1 = M.pillar_register_d0(Nil{}, 1n, 777n)
  r2 = M.pillar_register_d0(M.pres_pillars(r1), 2n, 777n)
  Bool.not(M.pres_ok(r2))

# 8. d2-relaxes-85pct-threshold
def w_d2_relaxes_85pct_threshold() -> Bool:
  Bool.not(M.can_activate_pq_spork(False{}, True{}, 84n, 100n, 90n, 100n, 90n, 100n))

# 9. smt-leaf-internal-tag-collision
def w_smt_leaf_internal_tag_collision() -> Bool:
  Bool.not(M.smt_node_eq(M.smt_leaf_preimage(10n, 20n), M.smt_internal_preimage(10n, 20n)))

# 10. auth-promotes-at-same-height
def w_auth_promotes_at_same_height() -> Bool:
  +r1 = M.auth_schedule_rotation(50n, 1n, 22n, M.ARec{0n, 11n, 0n, 0n, 0n, 0n})
  Bool.and(
    Nat.is_eq(M.auth_active_key(M.auth_effective_at(50n, r1)), 11n),
    Nat.is_eq(M.auth_active_key(M.auth_effective_at(51n, r1)), 22n))

def all_witnesses() -> Bool:
  Bool.and(w_bound_digest_drops_alg_id(),
    Bool.and(w_bound_digest_drops_pubkey_hash(),
      Bool.and(w_witness_plasma_ignores_excess_bytes(),
        Bool.and(w_spork_mask_skips_stateroot_closure(),
          Bool.and(w_sunset_uses_ma_height(),
            Bool.and(w_sunset_admits_hybrid(),
              Bool.and(w_d0_allows_duplicate_active_stake(),
                Bool.and(w_d2_relaxes_85pct_threshold(),
                  Bool.and(w_smt_leaf_internal_tag_collision(),
                    w_auth_promotes_at_same_height())))))))))

def main() -> Bool:
  all_witnesses()
