import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Phase 2B Formal Laws (`pool_recency` — 20 non-vacuous universal laws matching spec/09 §3.3).
# Every claim here is open and must be constructively proven in PROOF.bend
# (zero @unsafe, zero ?TODO, passing both --check-only and Lean 4.34.0 --verdict).

# =============================================================================
# Subsystem 1: Mailbox & Embedded FIFO Sequencer (Laws 1-4 + 17)
# =============================================================================

# Law 1: Embedded FIFO sequencer drains enqueued sends in exact FIFO insertion order.
law sequencer_fifo_strict_order:
  for +hs: List<&2, Nat>
  for +ms: M.MailboxState
  for +addr: Nat
  for hsync: {M.mbox_seq_cursor(ms, addr) == M.mbox_num_inserted(ms, addr) : Nat}
  {M.sequencer_drain(M.enqueue_embedded_sends(hs, ms, addr), addr) == hs : List<&2, Nat>}

# Law 2: SequencerPop advances the embedded cursor by exactly 1 when non-empty,
# preserves numInserted and other addresses' cursors, and is a no-op when empty.
law sequencer_pop_advances_cursor_by_one:
  for +ms: M.MailboxState
  for +addr: Nat
  for +other: Nat
  ({Nat.is_lt(M.mbox_seq_cursor(ms, addr), M.mbox_num_inserted(ms, addr)) == True{} : Bool} ->
   {M.mbox_seq_cursor(M.sequencer_pop(ms, addr), addr) == 1n+M.mbox_seq_cursor(ms, addr) : Nat}
   & {M.mbox_num_inserted(M.sequencer_pop(ms, addr), addr) == M.mbox_num_inserted(ms, addr) : Nat})
  & ({Nat.is_lt(M.mbox_seq_cursor(ms, addr), M.mbox_num_inserted(ms, addr)) == False{} : Bool} ->
     {M.sequencer_pop(ms, addr) == ms : M.MailboxState})
  & ({Nat.is_eq(other, addr) == False{} : Bool} ->
     {M.mbox_seq_cursor(M.sequencer_pop(ms, addr), other) == M.mbox_seq_cursor(ms, other) : Nat})

# Law 3: ConfirmReceive deletes recipient pending [0x05], preserves permanent [0x04],
# and leaves all other unreceived pending entries untouched.
law receive_deletes_pending_keeps_unreceived:
  for +ms: M.MailboxState
  for +sender: Nat
  for +recipient: Nat
  for +h1: Nat
  for +r1: Nat
  for +emb: Bool
  for +other_a: Nat
  for +other_h: Nat
  {M.mbox_is_pending(
     M.confirm_receive(M.confirm_send(ms, recipient, h1, emb), sender, recipient, h1, r1),
     recipient, h1) == False{} : Bool}
  & {M.mbox_is_unreceived(
       M.confirm_receive(M.confirm_send(ms, recipient, h1, emb), sender, recipient, h1, r1),
       recipient, h1) == True{} : Bool}
  & ({Bool.and(Nat.is_eq(other_a, recipient), Nat.is_eq(other_h, h1)) == False{} : Bool} ->
     {M.mbox_is_pending(
        M.confirm_receive(M.confirm_send(ms, recipient, h1, emb), sender, recipient, h1, r1),
        other_a, other_h) ==
      M.mbox_is_pending(M.confirm_send(ms, recipient, h1, emb), other_a, other_h) : Bool})

# Law 4: ConfirmReceive records the receiving header [0x06] in the SENDER's mailbox
# without disturbing any other (addr, send_hash) entry (including recipient != sender).
law sender_mailbox_records_receiving_header:
  for +ms: M.MailboxState
  for +sender: Nat
  for +recipient: Nat
  for +send_hash: Nat
  for +recv_hash: Nat
  for +other_a: Nat
  for +other_h: Nat
  {M.mbox_get_recv_hdr(
     M.confirm_receive(ms, sender, recipient, send_hash, recv_hash),
     sender, send_hash) == Some{recv_hash} : Maybe<&2, Nat>}
  & ({Bool.and(Nat.is_eq(other_a, sender), Nat.is_eq(other_h, send_hash)) == False{} : Bool} ->
     {M.mbox_get_recv_hdr(
        M.confirm_receive(ms, sender, recipient, send_hash, recv_hash),
        other_a, other_h) ==
      M.mbox_get_recv_hdr(ms, other_a, other_h) : Maybe<&2, Nat>})

# =============================================================================
# Subsystem 2: Acknowledgement Recency — Issue #227 (Laws 5-10 + 18)
# =============================================================================

# Law 5: Acknowledgement recency is completely inactive before DynamicPlasmaSpork.
law recency_inactive_before_dp_spork:
  for +frontier: M.HashHeight
  for +canon: List<&2, M.HashHeight>
  for +sporks: List<&2, M.SporkRec>
  for +is_emb: Bool
  for +ma: M.HashHeight
  {M.recency_check(M.RecReq{False{}, frontier, canon, sporks}, is_emb, ma) == M.RecencyOk{} : M.RecencyVerdict}

# Law 6: Acknowledgement recency unconditionally exempts embedded contract blocks.
law recency_exempts_embedded_blocks:
  for +req: M.RecencyReq
  for +ma: M.HashHeight
  {M.recency_check(req, True{}, ma) == M.RecencyOk{} : M.RecencyVerdict}

# Law 7: Acknowledging the parent (frontier) momentum always passes recency.
law recency_parent_always_passes:
  for +dp: Bool
  for +frontier: M.HashHeight
  for +canon: List<&2, M.HashHeight>
  for +sporks: List<&2, M.SporkRec>
  for +is_emb: Bool
  {M.recency_check(M.RecReq{dp, frontier, canon, sporks}, is_emb, frontier) == M.RecencyOk{} : M.RecencyVerdict}

# Law 8: Under active DP spork, a user block acknowledging a non-canonical momentum
# (not the parent and not in canonical chain) is rejected with RecencyErrMissing.
law recency_rejects_noncanonical_ack:
  for +frontier: M.HashHeight
  for +canon: List<&2, M.HashHeight>
  for +sporks: List<&2, M.SporkRec>
  for +ma: M.HashHeight
  for hne: {M.hh_eq(ma, frontier) == False{} : Bool}
  for hnc: {M.hh_mem(canon, ma) == False{} : Bool}
  {M.recency_check(M.RecReq{True{}, frontier, canon, sporks}, False{}, ma) == M.RecencyErrMissing{} : M.RecencyVerdict}

# Law 9: Under active DP spork, a canonical non-parent ack predating ANY enforced spork
# (activated && enf_height <= frontier.height && ma.height < enf_height) is rejected with RecencyErrStale.
law recency_rejects_ack_predating_enforced_spork:
  for +frontier: M.HashHeight
  for +canon: List<&2, M.HashHeight>
  for +sporks: List<&2, M.SporkRec>
  for +ma: M.HashHeight
  for +enf_h: Nat
  for hne: {M.hh_eq(ma, frontier) == False{} : Bool}
  for hcan: {M.hh_mem(canon, ma) == True{} : Bool}
  for hsp: {M.spork_mem(sporks, M.Spork{True{}, enf_h}) == True{} : Bool}
  for henf: {Nat.is_le(enf_h, M.hh_height(frontier)) == True{} : Bool}
  for hpre: {Nat.is_lt(M.hh_height(ma), enf_h) == True{} : Bool}
  {M.recency_check(M.RecReq{True{}, frontier, canon, sporks}, False{}, ma) == M.RecencyErrStale{} : M.RecencyVerdict}

# Law 10: Filtering an uncommitted chain preserves exact partition, keeps only passing blocks,
# and upon the first failing block evicts BOTH that block AND all higher-height descendants.
law recency_evicts_failing_block_and_descendants:
  for +req: M.RecencyReq
  for +blocks: List<&2, M.PoolBlock>
  for +prefix: List<&2, M.PoolBlock>
  for +bad: M.PoolBlock
  for +desc: List<&2, M.PoolBlock>
  {List.append(&2, M.PoolBlock,
     M.evict_kept(M.filter_uncommitted_recency(blocks, req)),
     M.evict_evicted(M.filter_uncommitted_recency(blocks, req))) == blocks : List<&2, M.PoolBlock>}
  & {M.all_recency_ok(M.evict_kept(M.filter_uncommitted_recency(blocks, req)), req) == True{} : Bool}
  & ({M.all_recency_ok(prefix, req) == True{} : Bool} ->
     {M.recency_is_ok(M.recency_check(req, M.pb_is_embedded(bad), M.pb_ma(bad))) == False{} : Bool} ->
     {M.filter_uncommitted_recency(List.append(&2, M.PoolBlock, prefix, bad <> desc), req) ==
      M.EvictOut{prefix, bad <> desc} : M.EvictRes})

# =============================================================================
# Subsystem 3: AccountPool (Laws 11-15 + 19)
# =============================================================================

# Law 11: MaxUncommittedBlocksPerAccount = 500 caps user fast-forward blocks only;
# embedded blocks and ForceAdd are unconditionally exempt at any depth.
law pool_depth_500_cap_user_only:
  for +depth: Nat
  ({Nat.is_le(500n, depth) == True{} : Bool} ->
   {M.pool_depth_allowed(depth, False{}, False{}) == False{} : Bool})
  & ({Nat.is_lt(depth, 500n) == True{} : Bool} ->
     {M.pool_depth_allowed(depth, False{}, False{}) == True{} : Bool})
  & {M.pool_depth_allowed(depth, True{}, False{}) == True{} : Bool}
  & {M.pool_depth_allowed(depth, False{}, True{}) == True{} : Bool}

# Law 12: Uncommitted fork priority is a strict total order (irreflexive, asymmetric,
# transitive, and connex across all distinct-hash blocks).
law pool_priority_strict_total_order:
  for +a: M.PoolBlock
  for +b: M.PoolBlock
  for +c: M.PoolBlock
  {M.fork_beats(a, a) == False{} : Bool}
  & ({M.fork_beats(a, b) == True{} : Bool} ->
     {M.fork_beats(b, a) == False{} : Bool})
  & ({M.fork_beats(a, b) == True{} : Bool} ->
     {M.fork_beats(b, c) == True{} : Bool} ->
     {M.fork_beats(a, c) == True{} : Bool})
  & ({Nat.is_eq(M.pb_hash(a), M.pb_hash(b)) == False{} : Bool} ->
     {Bool.or(M.fork_beats(a, b), M.fork_beats(b, a)) == True{} : Bool})

# Law 13: On equal price-to-base-plasma ratios, AccountPool breaks ties strictly
# in favor of the SMALLER block hash (<), opposite to ContentSelector (>).
law pool_tiebreak_prefers_smaller_hash:
  for +a: M.PoolBlock
  for +b: M.PoolBlock
  for heq: {Nat.mul(M.pb_price_num(a), M.pb_base(b)) == Nat.mul(M.pb_price_num(b), M.pb_base(a)) : Nat}
  for hlt: {Nat.is_lt(M.pb_hash(a), M.pb_hash(b)) == True{} : Bool}
  {M.fork_beats(a, b) == True{} : Bool}
  & {M.fork_beats(b, a) == False{} : Bool}

# Law 14: Embedded contract blocks with non-zero ChangesHash can never be replaced
# by any uncommitted fork in AccountPool.Add, regardless of incoming price/hash.
law pool_embedded_changes_hash_immutable:
  for +ch: Nat
  for +chash: Nat
  for +prefix: List<&2, M.PoolBlock>
  for +existing: M.PoolBlock
  for +higher: List<&2, M.PoolBlock>
  for +incoming: M.PoolBlock
  for hemb: {M.pb_is_embedded(existing) == True{} : Bool}
  for hnz: {Nat.is_gt(M.pb_changes_hash(existing), 0n) == True{} : Bool}
  {M.pool_can_replace_fork(existing, incoming) == False{} : Bool}
  & ({M.chain_contiguous(prefix, ch, chash) == True{} : Bool} ->
     {M.pb_height(existing) == 1n+M.chain_tip_height(prefix, ch) : Nat} ->
     {M.pb_height(incoming) == M.pb_height(existing) : Nat} ->
     {M.pb_prev_hash(incoming) == M.chain_tip_hash(prefix, chash) : Nat} ->
     {Nat.is_eq(M.pb_hash(incoming), M.pb_hash(existing)) == False{} : Bool} ->
     {M.pool_add(
        M.APool{ch, chash, List.append(&2, M.PoolBlock, prefix, existing <> higher)},
        incoming) ==
      M.PAddRes{
        M.PoolRejectedFork{},
        M.APool{ch, chash, List.append(&2, M.PoolBlock, prefix, existing <> higher)}} : M.PoolAddRes})

# Law 15: ForceAdd on same (Hash, Height) with unequal bytes replaces the block
# authoritatively and replays every contiguous higher uncommitted block on top.
law force_add_replaces_unequal_bytes_and_replays_higher:
  for +ch: Nat
  for +chash: Nat
  for +prefix: List<&2, M.PoolBlock>
  for +existing: M.PoolBlock
  for +higher: List<&2, M.PoolBlock>
  for +incoming: M.PoolBlock
  for hcp: {M.chain_contiguous(prefix, ch, chash) == True{} : Bool}
  for heh: {M.pb_height(existing) == 1n+M.chain_tip_height(prefix, ch) : Nat}
  for hep: {M.pb_prev_hash(existing) == M.chain_tip_hash(prefix, chash) : Nat}
  for hch: {M.chain_contiguous(higher, M.pb_height(existing), M.pb_hash(existing)) == True{} : Bool}
  for hih: {M.pb_height(incoming) == M.pb_height(existing) : Nat}
  for hip: {M.pb_prev_hash(incoming) == M.pb_prev_hash(existing) : Nat}
  for hihash: {M.pb_hash(incoming) == M.pb_hash(existing) : Nat}
  for hneq: {Nat.is_eq(M.pb_bytes_tag(incoming), M.pb_bytes_tag(existing)) == False{} : Bool}
  {M.pool_force_add(
     M.APool{ch, chash, List.append(&2, M.PoolBlock, prefix, existing <> higher)},
     incoming) ==
   M.PAddRes{
     M.PoolReplaced{},
     M.APool{ch, chash, List.append(&2, M.PoolBlock, prefix, incoming <> higher)}} : M.PoolAddRes}
  & {M.pool_get_by_height(
       M.padd_pool(M.pool_force_add(
         M.APool{ch, chash, List.append(&2, M.PoolBlock, prefix, existing <> higher)},
         incoming)),
       M.pb_height(existing)) == Some{incoming} : Maybe<&2, M.PoolBlock>}

# =============================================================================
# Subsystem 4: Genesis Conservation (Law 16)
# =============================================================================

# Law 16: A valid genesis guarantees every listed ZTS totalSupply equals the exact sum
# of distributed genesis block balances, PlasmaContract QSR == sum fusions, and PillarContract ZNN == sum pillars.
law genesis_supply_equals_distributed_balances:
  for +cfg: M.GenesisConfig
  for +zts: Nat
  for +supply: Nat
  for hok: {M.check_genesis(cfg) == True{} : Bool}
  ({M.token_listed(M.gc_tokens(cfg), zts, supply) == True{} : Bool} ->
   {M.sum_token_balances(M.gc_balances(cfg), zts) == supply : Nat})
  & {M.sum_addr_token_balance(M.gc_balances(cfg), M.addr_plasma(), M.zts_qsr()) ==
     M.sum_fusions(M.gc_fusions(cfg)) : Nat}
  & {M.sum_addr_token_balance(M.gc_balances(cfg), M.addr_pillar(), M.zts_znn()) ==
     M.sum_pillars(M.gc_pillars(cfg)) : Nat}

# =============================================================================
# Complementary Protocol Laws (Laws 17-20)
# =============================================================================

# Law 17: Confirming a send to a non-embedded (user) address writes [0x04] & [0x05]
# and never enqueues into the embedded FIFO sequencer or alters any sequencer front.
law user_send_never_enqueues_sequencer:
  for +ms: M.MailboxState
  for +recipient: Nat
  for +send_hash: Nat
  for +any_addr: Nat
  {M.mbox_is_unreceived(M.confirm_send(ms, recipient, send_hash, False{}), recipient, send_hash) == True{} : Bool}
  & {M.mbox_is_pending(M.confirm_send(ms, recipient, send_hash, False{}), recipient, send_hash) == True{} : Bool}
  & {M.mbox_num_inserted(M.confirm_send(ms, recipient, send_hash, False{}), any_addr) ==
     M.mbox_num_inserted(ms, any_addr) : Nat}
  & {M.sequencer_front(M.confirm_send(ms, recipient, send_hash, False{}), any_addr) ==
     M.sequencer_front(ms, any_addr) : Maybe<&2, Nat>}

# Law 18: Unactivated sporks and future-enforcement sporks (> frontier height) do not raise
# min_ack_height; any canonical ack at height >= min_ack_height (including exact boundary ==) passes.
law recency_unactivated_or_future_spork_does_not_reject:
  for +frontier: M.HashHeight
  for +canon: List<&2, M.HashHeight>
  for +sporks: List<&2, M.SporkRec>
  for +ma: M.HashHeight
  for +eh: Nat
  {M.min_ack_height(M.Spork{False{}, eh} <> sporks, M.hh_height(frontier)) ==
   M.min_ack_height(sporks, M.hh_height(frontier)) : Nat}
  & ({Nat.is_lt(M.hh_height(frontier), eh) == True{} : Bool} ->
     {M.min_ack_height(M.Spork{True{}, eh} <> sporks, M.hh_height(frontier)) ==
      M.min_ack_height(sporks, M.hh_height(frontier)) : Nat})
  & ({M.hh_mem(canon, ma) == True{} : Bool} ->
     {Nat.is_le(M.min_ack_height(sporks, M.hh_height(frontier)), M.hh_height(ma)) == True{} : Bool} ->
     {M.recency_check(M.RecReq{True{}, frontier, canon, sporks}, False{}, ma) == M.RecencyOk{} : M.RecencyVerdict})

# Law 19: Competing non-embedded uncommitted fork replaces existing block and truncates
# higher descendants on strictly higher price ratio, and is rejected on strictly lower ratio.
law pool_fork_higher_ratio_replaces_and_truncates_higher:
  for +ch: Nat
  for +chash: Nat
  for +prefix: List<&2, M.PoolBlock>
  for +existing: M.PoolBlock
  for +higher: List<&2, M.PoolBlock>
  for +incoming: M.PoolBlock
  for hcp: {M.chain_contiguous(prefix, ch, chash) == True{} : Bool}
  for heh: {M.pb_height(existing) == 1n+M.chain_tip_height(prefix, ch) : Nat}
  for hih: {M.pb_height(incoming) == M.pb_height(existing) : Nat}
  for hip: {M.pb_prev_hash(incoming) == M.chain_tip_hash(prefix, chash) : Nat}
  for hne: {Nat.is_eq(M.pb_hash(incoming), M.pb_hash(existing)) == False{} : Bool}
  for husr: {M.pb_is_embedded(existing) == False{} : Bool}
  ({Nat.is_gt(Nat.mul(M.pb_price_num(incoming), M.pb_base(existing)),
              Nat.mul(M.pb_price_num(existing), M.pb_base(incoming))) == True{} : Bool} ->
   {M.pool_add(
      M.APool{ch, chash, List.append(&2, M.PoolBlock, prefix, existing <> higher)},
      incoming) ==
    M.PAddRes{
      M.PoolReplaced{},
      M.APool{ch, chash, List.append(&2, M.PoolBlock, prefix, [incoming])}} : M.PoolAddRes})
  & ({Nat.is_lt(Nat.mul(M.pb_price_num(incoming), M.pb_base(existing)),
                Nat.mul(M.pb_price_num(existing), M.pb_base(incoming))) == True{} : Bool} ->
     {M.pool_add(
        M.APool{ch, chash, List.append(&2, M.PoolBlock, prefix, existing <> higher)},
        incoming) ==
      M.PAddRes{
        M.PoolRejectedFork{},
        M.APool{ch, chash, List.append(&2, M.PoolBlock, prefix, existing <> higher)}} : M.PoolAddRes})

# Law 20: Valid genesis enforces SwapContract zero ZNN/QSR balances and exact
# pillar stake multiplication (sum_pillars == count * pillar_stake), plus end-to-end story.
law genesis_contract_conservation_and_end_to_end_story:
  for +cfg: M.GenesisConfig
  ({M.check_genesis(cfg) == True{} : Bool} ->
   {M.sum_addr_token_balance(M.gc_balances(cfg), M.addr_swap(), M.zts_znn()) == 0n : Nat}
   & {M.sum_addr_token_balance(M.gc_balances(cfg), M.addr_swap(), M.zts_qsr()) == 0n : Nat}
   & {M.sum_pillars(M.gc_pillars(cfg)) ==
      Nat.mul(List.length(&2, M.GenPillar, M.gc_pillars(cfg)), M.gc_pillar_stake(cfg)) : Nat})
  & {M.story_pool_recency_pipeline() == True{} : Bool}
