import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Concrete witness checks for all 16 Phase 1 mutants in test/bend/storage_overlay/.
# Every witness evaluates to True{} on the unmutated model and flips to False{}
# when its corresponding mutant is applied to model.bend.

# 1. delete-falls-through-to-base
def w_delete_falls_through_to_base() -> Bool:
  ov = M.overlay_delete(M.empty_overlay([M.KV{10n, 42n}], [M.KV{10n, 42n}]), 10n)
  M.maybe_nat_eq(M.overlay_get(ov, 10n), None{})

# 2. reset-wipes-pre-save-writes
def w_reset_wipes_pre_save_writes() -> Bool:
  ov1 = M.overlay_put(M.empty_overlay(Nil{}, Nil{}), 6n, 55n)
  +ov2 = M.overlay_reset(M.overlay_put(M.overlay_save(ov1), 7n, 99n))
  Bool.and(
    M.maybe_nat_eq(M.overlay_get(ov2, 6n), Some{55n}),
    M.maybe_nat_eq(M.overlay_get(ov2, 7n), None{}))

# 3. done-discards-writes
def w_done_discards_writes() -> Bool:
  ov1 = M.overlay_done(M.overlay_put(M.overlay_save(M.empty_overlay(Nil{}, Nil{})), 8n, 77n))
  M.maybe_nat_eq(M.overlay_get(ov1, 8n), Some{77n})

# 4. changes-unsorted
def w_changes_unsorted() -> Bool:
  ov = M.overlay_put(M.overlay_put(M.empty_overlay(Nil{}, Nil{}), 10n, 1n), 20n, 2n)
  M.patch_is_strictly_sorted(M.overlay_changes(ov))

# 5. rollback-restores-post-value
def w_rollback_restores_post_value() -> Bool:
  +base = {[M.KV{10n, 100n}] : List<&2, M.KVEntry>}
  +p = {[M.PPut{10n, 200n}] : List<&2, M.PatchEntry>}
  rb = M.compute_rollback(p, base)
  restored = M.apply_patch(rb, M.apply_patch(p, base))
  M.maybe_nat_eq(M.store_get(restored, 10n), Some{100n})

# 6. rollback-misses-prior-value-on-overwrite
def w_rollback_misses_prior_value_on_overwrite() -> Bool:
  +base = {[M.KV{11n, 300n}] : List<&2, M.KVEntry>}
  +p = {[M.PPut{11n, 400n}] : List<&2, M.PatchEntry>}
  rb = M.compute_rollback(p, base)
  restored = M.apply_patch(rb, M.apply_patch(p, base))
  M.maybe_nat_eq(M.store_get(restored, 11n), Some{300n})

# 7. native-delete-skips-rollback-entry
def w_native_delete_skips_rollback_entry() -> Bool:
  +base = {[M.KV{12n, 500n}] : List<&2, M.KVEntry>}
  +p = {[M.PDel{12n}] : List<&2, M.PatchEntry>}
  rb = M.compute_rollback(p, base)
  restored = M.apply_patch(rb, M.apply_patch(p, base))
  M.maybe_nat_eq(M.store_get(restored, 12n), Some{500n})

# 8. cache-delete-removes-height-marker
def w_cache_delete_removes_height_marker() -> Bool:
  +c1 = M.cache_delete(M.cache_put(Nil{}, 1n, 5n, 100n), 1n, 10n)
  Bool.and(
    M.cache_has_entry(c1, 1n, 10n),
    M.maybe_cache_val_eq(M.cache_find_value(c1, 1n, 10n), Some{M.CZero{}}))

# 9. cache-prune-deletes-baseline
def w_cache_prune_deletes_baseline() -> Bool:
  c0 = M.cache_put(M.cache_put(M.cache_put(Nil{}, 1n, 2n, 10n), 1n, 5n, 20n), 1n, 12n, 30n)
  c1 = M.cache_prune(c0, 1n, 8n)
  M.maybe_cache_val_eq(M.cache_find_value(c1, 1n, 8n), Some{M.CVal{20n}})

# 10. cache-find-returns-higher-height
def w_cache_find_returns_higher_height() -> Bool:
  c0 = M.cache_put(M.cache_put(Nil{}, 1n, 5n, 10n), 1n, 12n, 99n)
  M.maybe_cache_val_eq(M.cache_find_value(c0, 1n, 8n), Some{M.CVal{10n}})

# 11. set-frontier-included-in-block-hash
def w_set_frontier_included_in_block_hash() -> Bool:
  ov = M.overlay_put(M.overlay_put(M.empty_overlay(Nil{}, Nil{}), 0n, 1n), 6n, 2n)
  Bool.not(M.patch_has_key(M.account_block_changes(ov), 0n))

# 12. account-set-frontier-dropped-in-mom
def w_account_set_frontier_dropped_in_mom() -> Bool:
  ov = M.overlay_put(M.overlay_put(M.empty_overlay(Nil{}, Nil{}), 0n, 1n), 3n, 2n)
  +mc = M.momentum_changes(ov)
  Bool.and(Bool.not(M.patch_has_key(mc, 0n)), M.patch_has_key(mc, 3n))

# 13. overwrite-same-key-duplicates-patch
def w_overwrite_same_key_duplicates_patch() -> Bool:
  ov = M.overlay_put(M.overlay_put(M.empty_overlay(Nil{}, Nil{}), 9n, 1n), 9n, 2n)
  Nat.is_eq(M.patch_count_key(M.overlay_changes(ov), 9n), 1n)

# 14. delete-nonexistent-corrupts-base
def w_delete_nonexistent_corrupts_base() -> Bool:
  +base = {[M.KV{10n, 100n}] : List<&2, M.KVEntry>}
  +p = {[M.PDel{99n}] : List<&2, M.PatchEntry>}
  rb = M.compute_rollback(p, base)
  restored = M.apply_patch(rb, M.apply_patch(p, base))
  M.maybe_nat_eq(M.store_get(restored, 99n), None{})

# 15. pop-leaves-patch-entry
def w_pop_leaves_patch_entry() -> Bool:
  vs1 = M.vs_add(M.vs_empty(), [M.PPut{10n, 100n}])
  vs2 = M.vs_pop(vs1)
  Bool.not(M.vs_has_patch_at(vs2, 1n))

# 16. hot-cache-serves-stale-after-pop
def w_hot_cache_serves_stale_after_pop() -> Bool:
  vs1 = M.vs_add(M.vs_empty(), [M.PPut{10n, 100n}])
  vs2 = M.vs_add(vs1, [M.PPut{10n, 200n}])
  vs3 = M.vs_pop(vs2)
  M.maybe_nat_eq(M.vs_hot_get(vs3, 10n), Some{100n})

def all_witnesses() -> Bool:
  Bool.and(w_delete_falls_through_to_base(),
    Bool.and(w_reset_wipes_pre_save_writes(),
      Bool.and(w_done_discards_writes(),
        Bool.and(w_changes_unsorted(),
          Bool.and(w_rollback_restores_post_value(),
            Bool.and(w_rollback_misses_prior_value_on_overwrite(),
              Bool.and(w_native_delete_skips_rollback_entry(),
                Bool.and(w_cache_delete_removes_height_marker(),
                  Bool.and(w_cache_prune_deletes_baseline(),
                    Bool.and(w_cache_find_returns_higher_height(),
                      Bool.and(w_set_frontier_included_in_block_hash(),
                        Bool.and(w_account_set_frontier_dropped_in_mom(),
                          Bool.and(w_overwrite_same_key_duplicates_patch(),
                            Bool.and(w_delete_nonexistent_corrupts_base(),
                              Bool.and(w_pop_leaves_patch_entry(),
                                w_hot_cache_serves_stale_after_pop())))))))))))))))

def main() -> Bool:
  all_witnesses()
