import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Phase 1 Formal Laws (24 non-vacuous universal laws matching spec/09 §3.2).
# Every claim here is open and must be constructively proven in PROOF.bend
# (zero @unsafe, zero ?TODO, passing both --check-only and Lean 4.34.0 --verdict).

# Law 1: FlatOverlay Get after Put on the same key returns Some{v}.
law overlay_get_put_same_key:
  for +st: M.Overlay
  for +k: Nat
  for +v: Nat
  {M.overlay_get(M.overlay_put(st, k, v), k) == Some{v} : Maybe<&2, Nat>}

# Law 2: FlatOverlay Put on k1 never alters Get on any other key k2 != k1.
law overlay_get_put_other_key:
  for +st: M.Overlay
  for +k1: Nat
  for +k2: Nat
  for +v: Nat
  for hne: {Nat.is_eq(k1, k2) == False{} : Bool}
  {M.overlay_get(M.overlay_put(st, k1, v), k2) == M.overlay_get(st, k2) : Maybe<&2, Nat>}

# Law 3: FlatOverlay Delete hides any HotStateCache or Base value (never falls through).
law overlay_delete_hides_base:
  for +st: M.Overlay
  for +k: Nat
  {M.overlay_get(M.overlay_delete(st, k), k) == None{} : Maybe<&2, Nat>}

# Law 4: FlatOverlay Put after Delete restores visibility without disturbing other keys.
law overlay_put_after_delete_restores:
  for +st: M.Overlay
  for +k: Nat
  for +v: Nat
  for +other: Nat
  {M.overlay_get(M.overlay_put(M.overlay_delete(st, k), k, v), k) == Some{v} : Maybe<&2, Nat>}
  & ({Nat.is_eq(k, other) == False{} : Bool} ->
     {M.overlay_get(M.overlay_delete(st, k), other) == M.overlay_get(st, other) : Maybe<&2, Nat>})

# Law 5: Save -> arbitrary Put/Delete ops -> Reset restores exact pre-Save state
# (including any pre-Save writes like SequencerPopFront).
law save_reset_restores_exact_state:
  for +st: M.Overlay
  for +ops: List<&2, M.OvOp>
  for +k: Nat
  {M.overlay_get(M.overlay_reset(M.apply_overlay_ops(ops, M.overlay_save(st))), k) ==
   M.overlay_get(st, k) : Maybe<&2, Nat>}

# Law 6: Save -> arbitrary Put/Delete ops -> Done commits all writes since Save.
law save_done_commits_exact_writes:
  for +st: M.Overlay
  for +ops: List<&2, M.OvOp>
  for +k: Nat
  {M.overlay_get(M.overlay_done(M.apply_overlay_ops(ops, M.overlay_save(st))), k) ==
   M.overlay_get(M.apply_overlay_ops(ops, st), k) : Maybe<&2, Nat>}

# Law 7: Reset without an active Save checkpoint is an exact no-op.
law reset_without_save_is_noop:
  for +base: List<&2, M.KVEntry>
  for +hot: List<&2, M.KVEntry>
  for +ops: List<&2, M.OvOp>
  {M.overlay_reset(M.apply_overlay_ops(ops, M.empty_overlay(base, hot))) ==
   M.apply_overlay_ops(ops, M.empty_overlay(base, hot)) : M.Overlay}

# Law 8: Nested Save -> ops1 -> Save -> ops2 -> Reset preserves outer ops1 writes.
law nested_save_reset_preserves_outer_writes:
  for +st: M.Overlay
  for +ops1: List<&2, M.OvOp>
  for +ops2: List<&2, M.OvOp>
  for +k: Nat
  {M.overlay_get(
     M.overlay_reset(M.apply_overlay_ops(ops2, M.overlay_save(M.apply_overlay_ops(ops1, M.overlay_save(st))))),
     k) ==
   M.overlay_get(M.apply_overlay_ops(ops1, st), k) : Maybe<&2, Nat>}

# Law 9: FlatOverlay.Changes() is strictly sorted ascending and order-independent for distinct keys.
law changes_dump_sorted_canonical:
  for +st: M.Overlay
  for +base: List<&2, M.KVEntry>
  for +hot: List<&2, M.KVEntry>
  for +k1: Nat
  for +v1: Nat
  for +k2: Nat
  for +v2: Nat
  {M.patch_is_strictly_sorted(M.overlay_changes(st)) == True{} : Bool}
  & ({Nat.is_eq(k1, k2) == False{} : Bool} ->
     {M.overlay_changes(M.overlay_put(M.overlay_put(M.empty_overlay(base, hot), k1, v1), k2, v2)) ==
      M.overlay_changes(M.overlay_put(M.overlay_put(M.empty_overlay(base, hot), k2, v2), k1, v1)) : List<&2, M.PatchEntry>})

# Law 10: Overwriting the same key in FlatOverlay emits exactly 1 deduplicated entry (last write wins).
law changes_deduplicates_overwrite:
  for +st: M.Overlay
  for +k: Nat
  for +v1: Nat
  for +v2: Nat
  {M.patch_count_key(M.overlay_changes(M.overlay_put(M.overlay_put(st, k, v1), k, v2)), k) == 1n : Nat}
  & {M.patch_lookup(M.overlay_changes(M.overlay_put(M.overlay_put(st, k, v1), k, v2)), k) == M.FoundPut{v2} : M.PatchLookup}

# Law 11: AccountBlock ChangesHash excludes the account's own SetFrontier keys and keeps all others.
law changes_excludes_own_set_frontier:
  for +st: M.Overlay
  for +k: Nat
  ({M.is_own_set_frontier(k) == True{} : Bool} ->
   {M.patch_has_key(M.account_block_changes(st), k) == False{} : Bool})
  & ({M.is_own_set_frontier(k) == False{} : Bool} ->
     {M.patch_lookup(M.account_block_changes(st), k) == M.patch_lookup(M.overlay_changes(st), k) : M.PatchLookup})

# Law 12: Momentum ChangesHash excludes own SetFrontier keys while preserving confirmed accounts' SetFrontier keys.
law momentum_changes_includes_account_set_frontier:
  for +st: M.Overlay
  for +k: Nat
  ({M.is_own_set_frontier(k) == True{} : Bool} ->
   {M.patch_has_key(M.momentum_changes(st), k) == False{} : Bool})
  & ({M.is_acct_set_frontier(k) == True{} : Bool} ->
     {M.patch_lookup(M.momentum_changes(st), k) == M.patch_lookup(M.overlay_changes(st), k) : M.PatchLookup})

# Law 13: RollbackPatch is an exact left inverse of Apply for every base state and canonical patch.
law rollback_patch_left_inverse:
  for +base: List<&2, M.KVEntry>
  for +p: List<&2, M.PatchEntry>
  for +k: Nat
  for hs: {M.patch_is_strictly_sorted(p) == True{} : Bool}
  {M.store_get(M.apply_patch(M.compute_rollback(p, base), M.apply_patch(p, base)), k) ==
   M.store_get(base, k) : Maybe<&2, Nat>}

# Law 14: Deleting a nonexistent key leaves base and rolled-back base untouched and preserves other keys.
law delete_nonexistent_preserves_base:
  for +base: List<&2, M.KVEntry>
  for +k: Nat
  for +other: Nat
  ({M.store_get(base, k) == None{} : Maybe<&2, Nat>} ->
   {M.store_get(M.apply_patch([M.PDel{k}], base), k) == None{} : Maybe<&2, Nat>}
   & {M.store_get(M.apply_patch(M.compute_rollback([M.PDel{k}], base), M.apply_patch([M.PDel{k}], base)), k) == None{} : Maybe<&2, Nat>})
  & ({Nat.is_eq(k, other) == False{} : Bool} ->
     {M.store_get(M.apply_patch([M.PDel{k}], base), other) == M.store_get(base, other) : Maybe<&2, Nat>})

# Law 15: Native physical Delete([0x55]||k) is observationally identical to legacy empty-value tombstones.
law native_delete_matches_empty_tombstone:
  for +base: List<&2, M.KVEntry>
  for +p: List<&2, M.PatchEntry>
  for +k: Nat
  {M.store_get(M.apply_patch(p, base), k) ==
   M.legacy_get(M.apply_patch_legacy(p, M.to_legacy(base)), k) : Maybe<&2, Nat>}

# Law 16: VersionedStore Pop restores frontier and deletes both forward [0x66] and rollback [0x77] patch entries.
law pop_restores_frontier_and_cleans_patches:
  for +vs: M.VersionedStore
  for +p: List<&2, M.PatchEntry>
  for +k: Nat
  for hs: {M.patch_is_strictly_sorted(p) == True{} : Bool}
  for hfin: {Nat.is_le(M.vs_finalized(vs), M.vs_height(vs)) == True{} : Bool}
  {M.vs_height(M.vs_pop(M.vs_add(vs, p))) == M.vs_height(vs) : Nat}
  & {M.vs_frontier_get(M.vs_pop(M.vs_add(vs, p)), k) == M.vs_frontier_get(vs, k) : Maybe<&2, Nat>}
  & {M.vs_has_patch_at(M.vs_pop(M.vs_add(vs, p)), 1n+M.vs_height(vs)) == False{} : Bool}

# Law 17: Multi-height Pop(N) after Add(N) restores the exact ancestor height and frontier state.
law pop_n_restores_ancestor_exact:
  for +vs: M.VersionedStore
  for +ps: List<&2, List<&2, M.PatchEntry>>
  for +k: Nat
  for hs: {M.all_patches_sorted(ps) == True{} : Bool}
  for hfin: {Nat.is_le(M.vs_finalized(vs), M.vs_height(vs)) == True{} : Bool}
  {M.vs_height(M.vs_pop_n(List.length(&2, List<&2, M.PatchEntry>, ps), M.vs_add_many(ps, vs))) ==
   M.vs_height(vs) : Nat}
  & {M.vs_frontier_get(M.vs_pop_n(List.length(&2, List<&2, M.PatchEntry>, ps), M.vs_add_many(ps, vs)), k) ==
     M.vs_frontier_get(vs, k) : Maybe<&2, Nat>}

# Law 18: HotStateCache stays strictly coherent with Frontier across both Add and Pop (no stale values).
law hot_cache_coherent_after_add_and_pop:
  for +vs: M.VersionedStore
  for +p: List<&2, M.PatchEntry>
  for +k: Nat
  for hcoh: {M.vs_hot(vs) == M.vs_frontier(vs) : List<&2, M.KVEntry>}
  for hs: {M.patch_is_strictly_sorted(p) == True{} : Bool}
  for hfin: {Nat.is_le(M.vs_finalized(vs), M.vs_height(vs)) == True{} : Bool}
  {M.vs_hot_get(M.vs_add(vs, p), k) == M.vs_frontier_get(M.vs_add(vs, p), k) : Maybe<&2, Nat>}
  & {M.vs_hot_get(M.vs_pop(M.vs_add(vs, p)), k) == M.vs_frontier_get(M.vs_pop(M.vs_add(vs, p)), k) : Maybe<&2, Nat>}
  & {M.vs_hot_get(M.vs_pop(M.vs_add(vs, p)), k) == M.vs_frontier_get(vs, k) : Maybe<&2, Nat>}

# Law 19: FinalityWatermark forbids Pop at or below finalizedHeight and never exceeds the height:
# Pop and SetFinalizedHeight both preserve finalized <= height, and SetFinalizedHeight(n) is
# monotonic, advancing to exactly n iff finalized < n <= height and otherwise leaving the
# store unchanged (a stale advance above a rolled-back height is ignored, LUP-210 #83).
law finality_watermark_forbids_deep_pop:
  for +vs: M.VersionedStore
  for +new_fin: Nat
  ({Nat.is_le(M.vs_height(vs), M.vs_finalized(vs)) == True{} : Bool} ->
   {M.vs_pop(vs) == vs : M.VersionedStore})
  & ({Nat.is_le(M.vs_finalized(vs), M.vs_height(vs)) == True{} : Bool} ->
     {Nat.is_le(M.vs_finalized(M.vs_pop(vs)), M.vs_height(M.vs_pop(vs))) == True{} : Bool})
  & ({Nat.is_le(M.vs_finalized(vs), M.vs_height(vs)) == True{} : Bool} ->
     {Nat.is_le(M.vs_finalized(M.vs_set_finalized(vs, new_fin)),
                M.vs_height(M.vs_set_finalized(vs, new_fin))) == True{} : Bool})
  & {Nat.is_le(M.vs_finalized(vs), M.vs_finalized(M.vs_set_finalized(vs, new_fin))) == True{} : Bool}
  & ({Bool.and(Nat.is_lt(M.vs_finalized(vs), new_fin), Nat.is_le(new_fin, M.vs_height(vs))) == True{} : Bool} ->
     {M.vs_finalized(M.vs_set_finalized(vs, new_fin)) == new_fin : Nat})
  & ({Bool.and(Nat.is_lt(M.vs_finalized(vs), new_fin), Nat.is_le(new_fin, M.vs_height(vs))) == False{} : Bool} ->
     {M.vs_set_finalized(vs, new_fin) == vs : M.VersionedStore})

# Law 20: ChainCache findValue never returns an entry with height > target and finds exact Put at height h.
law cache_find_value_at_height_exact:
  for +c: List<&2, M.CacheEntry>
  for +a: Nat
  for +h: Nat
  for +v: Nat
  for +target: Nat
  {M.cf_height_le(M.cache_find_found(c, a, target), target) == True{} : Bool}
  & ({M.cache_sorted(c) == True{} : Bool} ->
     {M.cache_find_value(M.cache_put(c, a, h, v), a, h) == Some{M.CVal{v}} : Maybe<&2, M.CacheVal>})

# Law 21: ChainCache Delete writes an explicit zero-marker shadowing older heights while preserving history < h2.
law cache_delete_writes_zero_marker_not_tombstone:
  for +c: List<&2, M.CacheEntry>
  for +a: Nat
  for +h1: Nat
  for +v1: Nat
  for +h2: Nat
  for hs: {M.cache_sorted(c) == True{} : Bool}
  for hlt: {Nat.is_lt(h1, h2) == True{} : Bool}
  {M.cache_has_entry(M.cache_delete(M.cache_put(c, a, h1, v1), a, h2), a, h2) == True{} : Bool}
  & {M.cache_find_value(M.cache_delete(M.cache_put(c, a, h1, v1), a, h2), a, h2) == Some{M.CZero{}} : Maybe<&2, M.CacheVal>}
  & {M.cache_find_value(M.cache_delete(M.cache_put(c, a, h1, v1), a, h2), a, h1) == Some{M.CVal{v1}} : Maybe<&2, M.CacheVal>}

# Law 22: pruneAccountCache preserves the <= ack baseline so all queries at target >= ack are identical.
law cache_prune_preserves_ack_baseline:
  for +c: List<&2, M.CacheEntry>
  for +a: Nat
  for +ack: Nat
  for +target: Nat
  for hle: {Nat.is_le(ack, target) == True{} : Bool}
  {M.cache_find_value(M.cache_prune(c, a, ack), a, target) ==
   M.cache_find_value(c, a, target) : Maybe<&2, M.CacheVal>}

# Law 23: pruneAccountCache for addr1 never alters any query (at any height) for any other beneficiary addr2 != addr1.
law cache_prune_never_affects_older_unpruned_beneficiary:
  for +c: List<&2, M.CacheEntry>
  for +a1: Nat
  for +a2: Nat
  for +ack: Nat
  for +target: Nat
  for hne: {Nat.is_eq(a1, a2) == False{} : Bool}
  {M.cache_find_value(M.cache_prune(c, a1, ack), a2, target) ==
   M.cache_find_value(c, a2, target) : Maybe<&2, M.CacheVal>}

# Law 24: Coalesced BatchCommitter matches sequential Add identically + end-to-end Phase 1 story.
law storage_overlay_end_to_end_story:
  for +vs: M.VersionedStore
  for +ps: List<&2, List<&2, M.PatchEntry>>
  {M.vs_batch_add(ps, vs) == M.vs_add_many(ps, vs) : M.VersionedStore}
  & {M.story_storage_overlay_pipeline() == True{} : Bool}
