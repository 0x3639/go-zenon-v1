import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Concrete witness checks for all 14 Phase 2B (`pool_recency`) mutants.
# Every witness evaluates to True{} on the unmutated model and flips to False{}
# when its corresponding mutant is applied to model.bend.

# 1. sequencer-lifo-order
def w_sequencer_lifo_order() -> Bool:
  +ms = M.enqueue_embedded_sends([11n, 22n], M.empty_mailboxes(), 1n)
  Bool.and(
    M.maybe_nat_eq(M.sequencer_front(ms, 1n), Some{11n}),
    M.list_nat_eq(M.sequencer_drain(ms, 1n), [11n, 22n]))

# 2. sequencer-pop-skips-two
def w_sequencer_pop_skips_two() -> Bool:
  ms0 = M.enqueue_embedded_sends([11n, 22n, 33n], M.empty_mailboxes(), 1n)
  +ms1 = M.sequencer_pop(ms0, 1n)
  Bool.and(
    Nat.is_eq(M.mbox_seq_cursor(ms1, 1n), 1n),
    M.maybe_nat_eq(M.sequencer_front(ms1, 1n), Some{22n}))

# 3. receive-deletes-permanent-unreceived
def w_receive_deletes_permanent_unreceived() -> Bool:
  ms1 = M.confirm_send(M.empty_mailboxes(), 1n, 11n, True{})
  +ms2 = M.confirm_receive(ms1, 10n, 1n, 11n, 91n)
  Bool.and(
    Bool.not(M.mbox_is_pending(ms2, 1n, 11n)),
    M.mbox_is_unreceived(ms2, 1n, 11n))

# 4. sender-mailbox-writes-recipient
def w_sender_mailbox_writes_recipient() -> Bool:
  +ms1 = M.confirm_receive(M.empty_mailboxes(), 10n, 20n, 11n, 91n)
  Bool.and(
    M.maybe_nat_eq(M.mbox_get_recv_hdr(ms1, 10n, 11n), Some{91n}),
    M.maybe_nat_eq(M.mbox_get_recv_hdr(ms1, 20n, 11n), None{}))

# 5. recency-active-before-dp-spork
def w_recency_active_before_dp_spork() -> Bool:
  canon = {[M.HH{100n, 1n}, M.HH{300n, 10n}] : List<&2, M.HashHeight>}
  req = {M.RecReq{False{}, M.HH{300n, 10n}, canon, [M.Spork{True{}, 5n}]} : M.RecencyReq}
  M.recency_verdict_eq(M.recency_check(req, False{}, M.HH{999n, 1n}), M.RecencyOk{})

# 6. recency-blocks-embedded
def w_recency_blocks_embedded() -> Bool:
  canon = {[M.HH{100n, 1n}, M.HH{300n, 10n}] : List<&2, M.HashHeight>}
  req = {M.RecReq{True{}, M.HH{300n, 10n}, canon, [M.Spork{True{}, 5n}]} : M.RecencyReq}
  M.recency_verdict_eq(M.recency_check(req, True{}, M.HH{999n, 1n}), M.RecencyOk{})

# 7. recency-skips-canonical-check
def w_recency_skips_canonical_check() -> Bool:
  canon = {[M.HH{200n, 5n}, M.HH{250n, 8n}, M.HH{300n, 10n}] : List<&2, M.HashHeight>}
  req = {M.RecReq{True{}, M.HH{300n, 10n}, canon, [M.Spork{True{}, 5n}]} : M.RecencyReq}
  M.recency_verdict_eq(M.recency_check(req, False{}, M.HH{999n, 8n}), M.RecencyErrMissing{})

# 8. recency-allows-stale-spork-ack
def w_recency_allows_stale_spork_ack() -> Bool:
  canon = {[M.HH{100n, 1n}, M.HH{200n, 5n}, M.HH{300n, 10n}] : List<&2, M.HashHeight>}
  req = {M.RecReq{True{}, M.HH{300n, 10n}, canon, [M.Spork{True{}, 5n}]} : M.RecencyReq}
  M.recency_verdict_eq(M.recency_check(req, False{}, M.HH{100n, 1n}), M.RecencyErrStale{})

# 9. recency-keeps-descendants-after-evict
def w_recency_keeps_descendants_after_evict() -> Bool:
  canon = {[M.HH{100n, 1n}, M.HH{200n, 5n}, M.HH{300n, 10n}] : List<&2, M.HashHeight>}
  req = {M.RecReq{True{}, M.HH{300n, 10n}, canon, [M.Spork{True{}, 5n}]} : M.RecencyReq}
  +b1 = {M.PBlock{1n, 10n, 0n, False{}, 0n, 1n, 100n, 0n, M.HH{200n, 5n}} : M.PoolBlock}
  +b2 = {M.PBlock{2n, 20n, 10n, False{}, 0n, 1n, 100n, 0n, M.HH{100n, 1n}} : M.PoolBlock}
  +b3 = {M.PBlock{3n, 30n, 20n, False{}, 0n, 1n, 100n, 0n, M.HH{300n, 10n}} : M.PoolBlock}
  +ev = M.filter_uncommitted_recency([b1, b2, b3], req)
  Bool.and(
    M.pb_list_eq(M.evict_kept(ev), [b1]),
    M.pb_list_eq(M.evict_evicted(ev), [b2, b3]))

# 10. pool-cap-blocks-embedded
def w_pool_cap_blocks_embedded() -> Bool:
  Bool.and(
    M.pool_depth_allowed(499n, False{}, False{}),
    Bool.and(
      Bool.not(M.pool_depth_allowed(500n, False{}, False{})),
      Bool.and(
        M.pool_depth_allowed(500n, True{}, False{}),
        M.pool_depth_allowed(500n, False{}, True{}))))

# 11. pool-tiebreak-prefers-larger-hash
def w_pool_tiebreak_prefers_larger_hash() -> Bool:
  +b_lo = {M.PBlock{1n, 5n, 0n, False{}, 0n, 1n, 50n, 0n, M.HH{300n, 10n}} : M.PoolBlock}
  +b_hi = {M.PBlock{1n, 9n, 0n, False{}, 0n, 1n, 50n, 0n, M.HH{300n, 10n}} : M.PoolBlock}
  Bool.and(M.fork_beats(b_lo, b_hi), Bool.not(M.fork_beats(b_hi, b_lo)))

# 12. pool-replaces-embedded-changes-hash
def w_pool_replaces_embedded_changes_hash() -> Bool:
  +b_emb = {M.PBlock{1n, 15n, 0n, True{}, 77n, 1n, 10n, 0n, M.HH{300n, 10n}} : M.PoolBlock}
  +b_inc = {M.PBlock{1n, 1n, 0n, False{}, 0n, 1n, 1000n, 0n, M.HH{300n, 10n}} : M.PoolBlock}
  p0 = M.padd_pool(M.pool_add(M.pool_empty(0n, 0n), b_emb))
  res = M.pool_add(p0, b_inc)
  Bool.and(
    Bool.not(M.pool_can_replace_fork(b_emb, b_inc)),
    M.pool_status_eq(M.padd_status(res), M.PoolRejectedFork{}))

# 13. force-add-drops-higher-blocks
def w_force_add_drops_higher_blocks() -> Bool:
  +b1 = {M.PBlock{1n, 10n, 0n, False{}, 0n, 1n, 100n, 0n, M.HH{200n, 5n}} : M.PoolBlock}
  +b2 = {M.PBlock{2n, 20n, 10n, False{}, 0n, 1n, 100n, 0n, M.HH{300n, 10n}} : M.PoolBlock}
  +b1_new = {M.PBlock{1n, 10n, 0n, False{}, 0n, 99n, 100n, 0n, M.HH{200n, 5n}} : M.PoolBlock}
  p0 = M.padd_pool(M.pool_add(M.pool_empty(0n, 0n), b1))
  p1 = M.padd_pool(M.pool_add(p0, b2))
  +fa = M.pool_force_add(p1, b1_new)
  Bool.and(
    M.pool_status_eq(M.padd_status(fa), M.PoolReplaced{}),
    M.pb_list_eq(M.pool_blocks(M.padd_pool(fa)), [b1_new, b2]))

# 14. genesis-skips-supply-check
def w_genesis_skips_supply_check() -> Bool:
  good_cfg = {M.GConfig{
    [M.TSupply{M.zts_znn(), 35n}, M.TSupply{M.zts_qsr(), 20n}],
    [M.GBal{M.addr_pillar(), M.zts_znn(), 30n}, M.GBal{10n, M.zts_znn(), 5n}, M.GBal{M.addr_plasma(), M.zts_qsr(), 20n}],
    [M.GFusion{10n, 10n}, M.GFusion{11n, 10n}],
    [M.GPillar{1n, 15n}, M.GPillar{2n, 15n}],
    10n, 0n, 15n
  } : M.GenesisConfig}
  bad_cfg = {M.GConfig{
    [M.TSupply{M.zts_znn(), 999n}, M.TSupply{M.zts_qsr(), 20n}],
    [M.GBal{M.addr_pillar(), M.zts_znn(), 30n}, M.GBal{10n, M.zts_znn(), 5n}, M.GBal{M.addr_plasma(), M.zts_qsr(), 20n}],
    [M.GFusion{10n, 10n}, M.GFusion{11n, 10n}],
    [M.GPillar{1n, 15n}, M.GPillar{2n, 15n}],
    10n, 0n, 15n
  } : M.GenesisConfig}
  Bool.and(M.check_genesis(good_cfg), Bool.not(M.check_genesis(bad_cfg)))

def all_witnesses() -> Bool:
  Bool.and(w_sequencer_lifo_order(),
    Bool.and(w_sequencer_pop_skips_two(),
      Bool.and(w_receive_deletes_permanent_unreceived(),
        Bool.and(w_sender_mailbox_writes_recipient(),
          Bool.and(w_recency_active_before_dp_spork(),
            Bool.and(w_recency_blocks_embedded(),
              Bool.and(w_recency_skips_canonical_check(),
                Bool.and(w_recency_allows_stale_spork_ack(),
                  Bool.and(w_recency_keeps_descendants_after_evict(),
                    Bool.and(w_pool_cap_blocks_embedded(),
                      Bool.and(w_pool_tiebreak_prefers_larger_hash(),
                        Bool.and(w_pool_replaces_embedded_changes_hash(),
                          Bool.and(w_force_add_drops_higher_blocks(),
                            w_genesis_skips_supply_check())))))))))))))

def main() -> Bool:
  all_witnesses()
