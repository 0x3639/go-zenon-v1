import Base
import ../common/arith.bend as Arith

# Phase 2 formal model (`pool_recency` — spec/09 §3.3, spec/04 §3.1-3.3, spec/05 §3.1):
#   1. Mailbox & Embedded FIFO Sequencer ([0x04] permanent unreceived, [0x05] pending,
#      [0x06] sender receiving header, [0x07] numInserted & seqCursor, [0x08]||idx FIFO)
#   2. Acknowledgement Recency (Issue #227: DynamicPlasmaSpork gate, embedded exemption,
#      parent momentum pass, canonical check, enforced-spork freshness, chain eviction)
#   3. AccountPool (MaxUncommittedBlocksPerAccount=500 user-only cap, uncommitted fork
#      priority strict total order with smaller-hash tie-break, embedded non-zero
#      ChangesHash immutability, ForceAdd unequal-bytes replacement & higher replay)
#   4. Genesis Conservation (ZTS totalSupply == sum distributed balances, Plasma QSR ==
#      sum fusions, Pillar ZNN == sum pillars, Swap ZNN/QSR == 0, fusion & pillar bounds)
# Zero @unsafe, zero ?TODO, zero mutual recursion, strict left-to-right structural termination.

# =============================================================================
# 1. Shared Primitive Types & Helpers
# =============================================================================

type HashHeight is Data:
  HH{hash: Nat, height: Nat}

def hh_hash(x: HashHeight) -> Nat:
  match x:
    case HH{h, _}:
      h

def hh_height(x: HashHeight) -> Nat:
  match x:
    case HH{_, ht}:
      ht

def hh_eq(a: HashHeight, b: HashHeight) -> Bool:
  match a b:
    case HH{h1, ht1} HH{h2, ht2}:
      Bool.and(Nat.is_eq(h1, h2), Nat.is_eq(ht1, ht2))

def hh_mem(xs: List<&2, HashHeight>, +target: HashHeight) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case x <> rest:
      Bool.or(hh_eq(x, target), hh_mem(rest, target))

def nat_max_step(le: Bool, a: Nat, b: Nat) -> Nat:
  match le:
    case True{}:
      b
    case False{}:
      a

def nat_max(+a: Nat, +b: Nat) -> Nat:
  nat_max_step(Nat.is_le(a, b), a, b)

def maybe_nat_eq(a: Maybe<&2, Nat>, b: Maybe<&2, Nat>) -> Bool:
  match a b:
    case None{} None{}:
      True{}
    case Some{x} Some{y}:
      Nat.is_eq(x, y)
    case _ _:
      False{}

def list_nat_eq(xs: List<&2, Nat>, ys: List<&2, Nat>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case a <> at b <> bt:
      Bool.and(Nat.is_eq(a, b), list_nat_eq(at, bt))
    case _ _:
      False{}

def pick_maybe_nat(hit: Bool, v: Nat, fallback: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match hit:
    case True{}:
      Some{v}
    case False{}:
      fallback

def pick_nat(hit: Bool, v: Nat, fallback: Nat) -> Nat:
  match hit:
    case True{}:
      v
    case False{}:
      fallback

def add_if(cond: Bool, x: Nat, acc: Nat) -> Nat:
  match cond:
    case True{}:
      Nat.add(x, acc)
    case False{}:
      acc

# =============================================================================
# 2. Mailbox & Embedded FIFO Sequencer (spec/04 §3.1, spec/03 §4.2)
# =============================================================================

type AddrHash is Data:
  AH{addr: Nat, hash: Nat}

type RecvHdr is Data:
  RH{sender: Nat, send_hash: Nat, recv_hash: Nat}

type AddrCount is Data:
  AC{addr: Nat, count: Nat}

type SeqSlot is Data:
  SS{addr: Nat, idx: Nat, send_hash: Nat}

type MailboxState is Data:
  MBox{
    unreceived: List<&2, AddrHash>,
    pending: List<&2, AddrHash>,
    recv_hdrs: List<&2, RecvHdr>,
    num_inserted: List<&2, AddrCount>,
    seq_entries: List<&2, SeqSlot>,
    seq_cursor: List<&2, AddrCount>
  }

def empty_mailboxes() -> MailboxState:
  MBox{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}}

def ah_has(xs: List<&2, AddrHash>, +a: Nat, +h: Nat) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case AH{ea, eh} <> rest:
      Bool.or(Bool.and(Nat.is_eq(ea, a), Nat.is_eq(eh, h)), ah_has(rest, a, h))

def ah_remove_keep(drop: Bool, e: AddrHash, rest: List<&2, AddrHash>) -> List<&2, AddrHash>:
  match drop:
    case True{}:
      rest
    case False{}:
      e <> rest

def ah_remove(xs: List<&2, AddrHash>, +a: Nat, +h: Nat) -> List<&2, AddrHash>:
  match xs:
    case Nil{}:
      Nil{}
    case AH{+ea, +eh} <> rest:
      ah_remove_keep(Bool.and(Nat.is_eq(ea, a), Nat.is_eq(eh, h)), AH{ea, eh}, ah_remove(rest, a, h))

def ah_add(xs: List<&2, AddrHash>, +a: Nat, +h: Nat) -> List<&2, AddrHash>:
  AH{a, h} <> ah_remove(xs, a, h)

def rh_get(xs: List<&2, RecvHdr>, +s: Nat, +h: Nat) -> Maybe<&2, Nat>:
  match xs:
    case Nil{}:
      None{}
    case RH{es, eh, er} <> rest:
      pick_maybe_nat(Bool.and(Nat.is_eq(es, s), Nat.is_eq(eh, h)), er, rh_get(rest, s, h))

def rh_put(xs: List<&2, RecvHdr>, s: Nat, h: Nat, r: Nat) -> List<&2, RecvHdr>:
  RH{s, h, r} <> xs

def ac_get(xs: List<&2, AddrCount>, +a: Nat) -> Nat:
  match xs:
    case Nil{}:
      0n
    case AC{ea, ec} <> rest:
      pick_nat(Nat.is_eq(ea, a), ec, ac_get(rest, a))

def ac_set(xs: List<&2, AddrCount>, a: Nat, c: Nat) -> List<&2, AddrCount>:
  AC{a, c} <> xs

def ss_get(xs: List<&2, SeqSlot>, +a: Nat, +idx: Nat) -> Maybe<&2, Nat>:
  match xs:
    case Nil{}:
      None{}
    case SS{ea, ei, esh} <> rest:
      pick_maybe_nat(Bool.and(Nat.is_eq(ea, a), Nat.is_eq(ei, idx)), esh, ss_get(rest, a, idx))

def ss_set(xs: List<&2, SeqSlot>, a: Nat, idx: Nat, sh: Nat) -> List<&2, SeqSlot>:
  SS{a, idx, sh} <> xs

def mbox_is_unreceived(ms: MailboxState, a: Nat, h: Nat) -> Bool:
  match ms:
    case MBox{unrec, _, _, _, _, _}:
      ah_has(unrec, a, h)

def mbox_is_pending(ms: MailboxState, a: Nat, h: Nat) -> Bool:
  match ms:
    case MBox{_, pend, _, _, _, _}:
      ah_has(pend, a, h)

def mbox_get_recv_hdr(ms: MailboxState, sender: Nat, send_hash: Nat) -> Maybe<&2, Nat>:
  match ms:
    case MBox{_, _, rhs, _, _, _}:
      rh_get(rhs, sender, send_hash)

def mbox_num_inserted(ms: MailboxState, addr: Nat) -> Nat:
  match ms:
    case MBox{_, _, _, nums, _, _}:
      ac_get(nums, addr)

def mbox_seq_cursor(ms: MailboxState, addr: Nat) -> Nat:
  match ms:
    case MBox{_, _, _, _, _, curs}:
      ac_get(curs, addr)

def mbox_set_cursor(ms: MailboxState, addr: Nat, c: Nat) -> MailboxState:
  match ms:
    case MBox{unrec, pend, rhs, nums, entries, curs}:
      MBox{unrec, pend, rhs, nums, entries, ac_set(curs, addr, c)}

def confirm_send_seq(
  is_embedded: Bool,
  unrec: List<&2, AddrHash>,
  pend: List<&2, AddrHash>,
  rhs: List<&2, RecvHdr>,
  +nums: List<&2, AddrCount>,
  entries: List<&2, SeqSlot>,
  curs: List<&2, AddrCount>,
  +recipient: Nat,
  send_hash: Nat
) -> MailboxState:
  match is_embedded:
    case False{}:
      MBox{unrec, pend, rhs, nums, entries, curs}
    case True{}:
      +k = ac_get(nums, recipient)
      MBox{unrec, pend, rhs, ac_set(nums, recipient, 1n+k), ss_set(entries, recipient, k, send_hash), curs}

def confirm_send(ms: MailboxState, +recipient: Nat, +send_hash: Nat, is_embedded: Bool) -> MailboxState:
  match ms:
    case MBox{unrec, pend, rhs, nums, entries, curs}:
      unrec1 = ah_add(unrec, recipient, send_hash)
      pend1 = ah_add(pend, recipient, send_hash)
      confirm_send_seq(is_embedded, unrec1, pend1, rhs, nums, entries, curs, recipient, send_hash)

def confirm_receive_keep_unreceived() -> Bool:
  True{}

def update_unreceived_on_recv(
  keep: Bool,
  unrec: List<&2, AddrHash>,
  recipient: Nat,
  send_hash: Nat
) -> List<&2, AddrHash>:
  match keep:
    case True{}:
      unrec
    case False{}:
      ah_remove(unrec, recipient, send_hash)

def confirm_receive_hdr_owner(sender: Nat, recipient: Nat) -> Nat:
  sender

def confirm_receive(
  ms: MailboxState,
  +sender: Nat,
  +recipient: Nat,
  +send_hash: Nat,
  recv_hash: Nat
) -> MailboxState:
  match ms:
    case MBox{unrec, pend, rhs, nums, entries, curs}:
      unrec1 = update_unreceived_on_recv(confirm_receive_keep_unreceived(), unrec, recipient, send_hash)
      pend1 = ah_remove(pend, recipient, send_hash)
      owner = confirm_receive_hdr_owner(sender, recipient)
      rhs1 = rh_put(rhs, owner, send_hash, recv_hash)
      MBox{unrec1, pend1, rhs1, nums, entries, curs}

def seq_front_index(cur: Nat, num: Nat) -> Nat:
  cur

def sequencer_front_go(
  has_item: Bool,
  entries: List<&2, SeqSlot>,
  addr: Nat,
  cur: Nat,
  num: Nat
) -> Maybe<&2, Nat>:
  match has_item:
    case True{}:
      ss_get(entries, addr, seq_front_index(cur, num))
    case False{}:
      None{}

def sequencer_front(ms: MailboxState, +addr: Nat) -> Maybe<&2, Nat>:
  match ms:
    case MBox{_, _, _, nums, entries, curs}:
      +cur = ac_get(curs, addr)
      +num = ac_get(nums, addr)
      sequencer_front_go(Nat.is_lt(cur, num), entries, addr, cur, num)

def seq_pop_next(cur: Nat) -> Nat:
  1n+cur

def sequencer_pop_go(
  has_item: Bool,
  unrec: List<&2, AddrHash>,
  pend: List<&2, AddrHash>,
  rhs: List<&2, RecvHdr>,
  nums: List<&2, AddrCount>,
  entries: List<&2, SeqSlot>,
  curs: List<&2, AddrCount>,
  addr: Nat,
  cur: Nat
) -> MailboxState:
  match has_item:
    case True{}:
      MBox{unrec, pend, rhs, nums, entries, ac_set(curs, addr, seq_pop_next(cur))}
    case False{}:
      MBox{unrec, pend, rhs, nums, entries, curs}

def sequencer_pop(ms: MailboxState, +addr: Nat) -> MailboxState:
  match ms:
    case MBox{unrec, pend, rhs, +nums, entries, +curs}:
      +cur = ac_get(curs, addr)
      num = ac_get(nums, addr)
      sequencer_pop_go(Nat.is_lt(cur, num), unrec, pend, rhs, nums, entries, curs, addr, cur)

def enqueue_embedded_sends(hs: List<&2, Nat>, ms: MailboxState, +addr: Nat) -> MailboxState:
  match hs:
    case Nil{}:
      ms
    case h <> rest:
      enqueue_embedded_sends(rest, confirm_send(ms, addr, h, True{}), addr)

def sequencer_drain_step(
  front: Maybe<&2, Nat>,
  rest_out: List<&2, Nat>
) -> List<&2, Nat>:
  match front:
    case None{}:
      Nil{}
    case Some{h}:
      h <> rest_out

def sequencer_drain_go(n: Nat, +ms: MailboxState, +addr: Nat) -> List<&2, Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+np:
      sequencer_drain_step(sequencer_front(ms, addr), sequencer_drain_go(np, sequencer_pop(ms, addr), addr))

def sequencer_drain(+ms: MailboxState, +addr: Nat) -> List<&2, Nat>:
  sequencer_drain_go(Nat.sub(mbox_num_inserted(ms, addr), mbox_seq_cursor(ms, addr)), ms, addr)

# =============================================================================
# 3. PoolBlock & Acknowledgement Recency (Issue #227, spec/05 §3.1)
# =============================================================================

type PoolBlock is Data:
  PBlock{
    height: Nat,
    hash: Nat,
    prev_hash: Nat,
    is_embedded: Bool,
    changes_hash: Nat,
    bytes_tag: Nat,
    price_num: Nat,
    base_pred: Nat,
    ma: HashHeight
  }

def pb_height(b: PoolBlock) -> Nat:
  match b:
    case PBlock{ht, _, _, _, _, _, _, _, _}:
      ht

def pb_hash(b: PoolBlock) -> Nat:
  match b:
    case PBlock{_, h, _, _, _, _, _, _, _}:
      h

def pb_prev_hash(b: PoolBlock) -> Nat:
  match b:
    case PBlock{_, _, ph, _, _, _, _, _, _}:
      ph

def pb_is_embedded(b: PoolBlock) -> Bool:
  match b:
    case PBlock{_, _, _, emb, _, _, _, _, _}:
      emb

def pb_changes_hash(b: PoolBlock) -> Nat:
  match b:
    case PBlock{_, _, _, _, ch, _, _, _, _}:
      ch

def pb_bytes_tag(b: PoolBlock) -> Nat:
  match b:
    case PBlock{_, _, _, _, _, bt, _, _, _}:
      bt

def pb_price_num(b: PoolBlock) -> Nat:
  match b:
    case PBlock{_, _, _, _, _, _, pn, _, _}:
      pn

def pb_base_pred(b: PoolBlock) -> Nat:
  match b:
    case PBlock{_, _, _, _, _, _, _, bp, _}:
      bp

def pb_base(b: PoolBlock) -> Nat:
  1n+pb_base_pred(b)

def pb_ma(b: PoolBlock) -> HashHeight:
  match b:
    case PBlock{_, _, _, _, _, _, _, _, ma}:
      ma

def bool_eq(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case _ _:
      False{}

def pb_eq(a: PoolBlock, b: PoolBlock) -> Bool:
  match a b:
    case PBlock{ht1, h1, ph1, e1, ch1, bt1, pn1, bp1, ma1} PBlock{ht2, h2, ph2, e2, ch2, bt2, pn2, bp2, ma2}:
      Bool.and(Nat.is_eq(ht1, ht2),
        Bool.and(Nat.is_eq(h1, h2),
          Bool.and(Nat.is_eq(ph1, ph2),
            Bool.and(bool_eq(e1, e2),
              Bool.and(Nat.is_eq(ch1, ch2),
                Bool.and(Nat.is_eq(bt1, bt2),
                  Bool.and(Nat.is_eq(pn1, pn2),
                    Bool.and(Nat.is_eq(bp1, bp2), hh_eq(ma1, ma2)))))))))

def pb_list_eq(xs: List<&2, PoolBlock>, ys: List<&2, PoolBlock>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case a <> at b <> bt:
      Bool.and(pb_eq(a, b), pb_list_eq(at, bt))
    case _ _:
      False{}

type SporkRec is Data:
  Spork{activated: Bool, enf_height: Nat}

def spork_eq(a: SporkRec, b: SporkRec) -> Bool:
  match a b:
    case Spork{act1, h1} Spork{act2, h2}:
      Bool.and(bool_eq(act1, act2), Nat.is_eq(h1, h2))

def spork_mem(xs: List<&2, SporkRec>, +target: SporkRec) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case sp <> rest:
      Bool.or(spork_eq(sp, target), spork_mem(rest, target))

type RecencyReq is Data:
  RecReq{
    dp_active: Bool,
    frontier: HashHeight,
    canonical: List<&2, HashHeight>,
    sporks: List<&2, SporkRec>
  }

type RecencyVerdict is Data:
  RecencyOk{}
  RecencyErrMissing{}
  RecencyErrStale{}

def recency_is_ok(v: RecencyVerdict) -> Bool:
  match v:
    case RecencyOk{}:
      True{}
    case RecencyErrMissing{}:
      False{}
    case RecencyErrStale{}:
      False{}

def recency_verdict_eq(a: RecencyVerdict, b: RecencyVerdict) -> Bool:
  match a b:
    case RecencyOk{} RecencyOk{}:
      True{}
    case RecencyErrMissing{} RecencyErrMissing{}:
      True{}
    case RecencyErrStale{} RecencyErrStale{}:
      True{}
    case _ _:
      False{}

def min_ack_step(enforced: Bool, enf_h: Nat, acc: Nat) -> Nat:
  match enforced:
    case True{}:
      nat_max(enf_h, acc)
    case False{}:
      acc

def min_ack_height(sporks: List<&2, SporkRec>, +frontier_h: Nat) -> Nat:
  match sporks:
    case Nil{}:
      0n
    case Spork{act, +enf_h} <> rest:
      min_ack_step(Bool.and(act, Nat.is_le(enf_h, frontier_h)), enf_h, min_ack_height(rest, frontier_h))

def recency_dp_gate(dp_active: Bool) -> Bool:
  dp_active

def recency_exempt_embedded(is_embedded: Bool) -> Bool:
  is_embedded

def recency_canonical_ok(canon: List<&2, HashHeight>, ma: HashHeight) -> Bool:
  hh_mem(canon, ma)

def recency_spork_stale(ma_h: Nat, min_h: Nat) -> Bool:
  Nat.is_lt(ma_h, min_h)

def recency_check_spork(stale: Bool) -> RecencyVerdict:
  match stale:
    case True{}:
      RecencyErrStale{}
    case False{}:
      RecencyOk{}

def recency_check_canon(is_canon: Bool, ma_h: Nat, min_h: Nat) -> RecencyVerdict:
  match is_canon:
    case False{}:
      RecencyErrMissing{}
    case True{}:
      recency_check_spork(recency_spork_stale(ma_h, min_h))

def recency_check_parent(
  is_parent: Bool,
  canon: List<&2, HashHeight>,
  sporks: List<&2, SporkRec>,
  frontier_h: Nat,
  +ma: HashHeight
) -> RecencyVerdict:
  match is_parent:
    case True{}:
      RecencyOk{}
    case False{}:
      recency_check_canon(recency_canonical_ok(canon, ma), hh_height(ma), min_ack_height(sporks, frontier_h))

def recency_check_emb(
  exempt: Bool,
  frontier: HashHeight,
  canon: List<&2, HashHeight>,
  sporks: List<&2, SporkRec>,
  +ma: HashHeight
) -> RecencyVerdict:
  match exempt:
    case True{}:
      RecencyOk{}
    case False{}:
      match frontier:
        case HH{fh, +fht}:
          recency_check_parent(hh_eq(ma, HH{fh, fht}), canon, sporks, fht, ma)

def recency_check_dp(
  active: Bool,
  is_embedded: Bool,
  frontier: HashHeight,
  canon: List<&2, HashHeight>,
  sporks: List<&2, SporkRec>,
  ma: HashHeight
) -> RecencyVerdict:
  match active:
    case False{}:
      RecencyOk{}
    case True{}:
      recency_check_emb(recency_exempt_embedded(is_embedded), frontier, canon, sporks, ma)

def recency_check(req: RecencyReq, is_embedded: Bool, ma: HashHeight) -> RecencyVerdict:
  match req:
    case RecReq{dp_active, frontier, canon, sporks}:
      recency_check_dp(recency_dp_gate(dp_active), is_embedded, frontier, canon, sporks, ma)

type EvictRes is Data:
  EvictOut{kept: List<&2, PoolBlock>, evicted: List<&2, PoolBlock>}

def evict_kept(r: EvictRes) -> List<&2, PoolBlock>:
  match r:
    case EvictOut{k, _}:
      k

def evict_evicted(r: EvictRes) -> List<&2, PoolBlock>:
  match r:
    case EvictOut{_, e}:
      e

def all_recency_ok(bs: List<&2, PoolBlock>, +req: RecencyReq) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case +b <> rest:
      Bool.and(recency_is_ok(recency_check(req, pb_is_embedded(b), pb_ma(b))), all_recency_ok(rest, req))

def recency_evict_stops_chain() -> Bool:
  True{}

def evict_on_fail(
  stops: Bool,
  b: PoolBlock,
  rest: List<&2, PoolBlock>,
  rec: EvictRes
) -> EvictRes:
  match stops:
    case True{}:
      EvictOut{Nil{}, b <> rest}
    case False{}:
      match rec:
        case EvictOut{k, e}:
          EvictOut{k, b <> e}

def evict_step(
  ok: Bool,
  b: PoolBlock,
  rest: List<&2, PoolBlock>,
  rec: EvictRes
) -> EvictRes:
  match ok:
    case True{}:
      match rec:
        case EvictOut{k, e}:
          EvictOut{b <> k, e}
    case False{}:
      evict_on_fail(recency_evict_stops_chain(), b, rest, rec)

def filter_uncommitted_recency(blocks: List<&2, PoolBlock>, +req: RecencyReq) -> EvictRes:
  match blocks:
    case Nil{}:
      EvictOut{Nil{}, Nil{}}
    case +b <> +rest:
      ok = recency_is_ok(recency_check(req, pb_is_embedded(b), pb_ma(b)))
      evict_step(ok, b, rest, filter_uncommitted_recency(rest, req))

# =============================================================================
# 4. AccountPool (500 Cap, Priority Order, Embedded Immutability, ForceAdd)
# =============================================================================

def max_uncommitted_blocks() -> Nat:
  500n

def pool_depth_exempt_embedded(is_embedded: Bool) -> Bool:
  is_embedded

def pool_depth_allowed_emb(exempt_emb: Bool, depth: Nat) -> Bool:
  match exempt_emb:
    case True{}:
      True{}
    case False{}:
      Nat.is_lt(depth, max_uncommitted_blocks())

def pool_depth_allowed(depth: Nat, is_embedded: Bool, is_force: Bool) -> Bool:
  match is_force:
    case True{}:
      True{}
    case False{}:
      pool_depth_allowed_emb(pool_depth_exempt_embedded(is_embedded), depth)

def pool_hash_tiebreak(h1: Nat, h2: Nat) -> Bool:
  Nat.is_lt(h1, h2)

def fork_beats_cmp(c: Cmp, h1: Nat, h2: Nat) -> Bool:
  match c:
    case GT{}:
      True{}
    case LT{}:
      False{}
    case EQ{}:
      pool_hash_tiebreak(h1, h2)

def fork_beats_pri(p1: Nat, b1p: Nat, h1: Nat, p2: Nat, b2p: Nat, h2: Nat) -> Bool:
  fork_beats_cmp(Nat.cmp(Nat.mul(p1, 1n+b2p), Nat.mul(p2, 1n+b1p)), h1, h2)

def fork_beats(a: PoolBlock, b: PoolBlock) -> Bool:
  match a b:
    case PBlock{_, h1, _, _, _, _, p1, b1p, _} PBlock{_, h2, _, _, _, _, p2, b2p, _}:
      fork_beats_pri(p1, b1p, h1, p2, b2p, h2)

def pool_embedded_is_protected(is_embedded: Bool, changes_hash: Nat) -> Bool:
  Bool.and(is_embedded, Nat.is_gt(changes_hash, 0n))

def pool_can_replace_fork_go(protected: Bool, existing: PoolBlock, incoming: PoolBlock) -> Bool:
  match protected:
    case True{}:
      False{}
    case False{}:
      fork_beats(incoming, existing)

def pool_can_replace_fork(+existing: PoolBlock, incoming: PoolBlock) -> Bool:
  pool_can_replace_fork_go(
    pool_embedded_is_protected(pb_is_embedded(existing), pb_changes_hash(existing)),
    existing, incoming)

type AccountPool is Data:
  APool{
    committed_h: Nat,
    committed_hash: Nat,
    blocks: List<&2, PoolBlock>
  }

type PoolAddStatus is Data:
  PoolAccepted{}
  PoolReplaced{}
  PoolRejectedCap{}
  PoolRejectedFork{}
  PoolRejectedContig{}
  PoolDuplicate{}

type PoolAddRes is Data:
  PAddRes{status: PoolAddStatus, pool: AccountPool}

type PoolWalkRes is Data:
  PWalk{status: PoolAddStatus, blocks: List<&2, PoolBlock>}

def padd_status(r: PoolAddRes) -> PoolAddStatus:
  match r:
    case PAddRes{st, _}:
      st

def padd_pool(r: PoolAddRes) -> AccountPool:
  match r:
    case PAddRes{_, p}:
      p

def pool_status_eq(a: PoolAddStatus, b: PoolAddStatus) -> Bool:
  match a b:
    case PoolAccepted{} PoolAccepted{}:
      True{}
    case PoolReplaced{} PoolReplaced{}:
      True{}
    case PoolRejectedCap{} PoolRejectedCap{}:
      True{}
    case PoolRejectedFork{} PoolRejectedFork{}:
      True{}
    case PoolRejectedContig{} PoolRejectedContig{}:
      True{}
    case PoolDuplicate{} PoolDuplicate{}:
      True{}
    case _ _:
      False{}

def pool_empty(committed_h: Nat, committed_hash: Nat) -> AccountPool:
  APool{committed_h, committed_hash, Nil{}}

def pool_blocks(p: AccountPool) -> List<&2, PoolBlock>:
  match p:
    case APool{_, _, bs}:
      bs

def pool_depth(p: AccountPool) -> Nat:
  List.length(&2, PoolBlock, pool_blocks(p))

def chain_tip_height(bs: List<&2, PoolBlock>, base_h: Nat) -> Nat:
  match bs:
    case Nil{}:
      base_h
    case b <> rest:
      chain_tip_height(rest, pb_height(b))

def chain_tip_hash(bs: List<&2, PoolBlock>, base_hash: Nat) -> Nat:
  match bs:
    case Nil{}:
      base_hash
    case b <> rest:
      chain_tip_hash(rest, pb_hash(b))

def chain_contiguous(bs: List<&2, PoolBlock>, prev_h: Nat, prev_hash: Nat) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case PBlock{+bh, +bhash, bprev, _, _, _, _, _, _} <> rest:
      Bool.and(
        Bool.and(Nat.is_eq(bh, 1n+prev_h), Nat.is_eq(bprev, prev_hash)),
        chain_contiguous(rest, bh, bhash))

def pick_maybe_pb(hit: Bool, b: PoolBlock, fallback: Maybe<&2, PoolBlock>) -> Maybe<&2, PoolBlock>:
  match hit:
    case True{}:
      Some{b}
    case False{}:
      fallback

def blocks_get_by_height(bs: List<&2, PoolBlock>, +h: Nat) -> Maybe<&2, PoolBlock>:
  match bs:
    case Nil{}:
      None{}
    case +b <> rest:
      pick_maybe_pb(Nat.is_eq(pb_height(b), h), b, blocks_get_by_height(rest, h))

def pool_get_by_height(p: AccountPool, h: Nat) -> Maybe<&2, PoolBlock>:
  blocks_get_by_height(pool_blocks(p), h)

def maybe_pb_eq(a: Maybe<&2, PoolBlock>, b: Maybe<&2, PoolBlock>) -> Bool:
  match a b:
    case None{} None{}:
      True{}
    case Some{x} Some{y}:
      pb_eq(x, y)
    case _ _:
      False{}

# Normal AccountPool.Add
def pool_add_append_cap(allowed: Bool, inc: PoolBlock) -> PoolWalkRes:
  match allowed:
    case True{}:
      PWalk{PoolAccepted{}, [inc]}
    case False{}:
      PWalk{PoolRejectedCap{}, Nil{}}

def pool_add_append_contig(contig: Bool, depth: Nat, +inc: PoolBlock) -> PoolWalkRes:
  match contig:
    case False{}:
      PWalk{PoolRejectedContig{}, Nil{}}
    case True{}:
      pool_add_append_cap(pool_depth_allowed(depth, pb_is_embedded(inc), False{}), inc)

def pool_add_replace_step(
  can_rep: Bool,
  b: PoolBlock,
  rest: List<&2, PoolBlock>,
  inc: PoolBlock
) -> PoolWalkRes:
  match can_rep:
    case True{}:
      PWalk{PoolReplaced{}, [inc]}
    case False{}:
      PWalk{PoolRejectedFork{}, b <> rest}

def pool_add_same_hash_step(
  same_hash: Bool,
  +b: PoolBlock,
  rest: List<&2, PoolBlock>,
  +inc: PoolBlock
) -> PoolWalkRes:
  match same_hash:
    case True{}:
      PWalk{PoolDuplicate{}, b <> rest}
    case False{}:
      pool_add_replace_step(pool_can_replace_fork(b, inc), b, rest, inc)

def pool_add_at_height(
  prev_ok: Bool,
  +b: PoolBlock,
  rest: List<&2, PoolBlock>,
  +inc: PoolBlock
) -> PoolWalkRes:
  match prev_ok:
    case False{}:
      PWalk{PoolRejectedContig{}, b <> rest}
    case True{}:
      pool_add_same_hash_step(Nat.is_eq(pb_hash(inc), pb_hash(b)), b, rest, inc)

def pool_walk_cons(b: PoolBlock, res: PoolWalkRes) -> PoolWalkRes:
  match res:
    case PWalk{st, bs1}:
      PWalk{st, b <> bs1}

def pool_add_step(
  same_h: Bool,
  prev_hash: Nat,
  +b: PoolBlock,
  rest: List<&2, PoolBlock>,
  +inc: PoolBlock,
  rec: PoolWalkRes
) -> PoolWalkRes:
  match same_h:
    case True{}:
      pool_add_at_height(Nat.is_eq(pb_prev_hash(inc), prev_hash), b, rest, inc)
    case False{}:
      pool_walk_cons(b, rec)

def pool_add_go(
  bs: List<&2, PoolBlock>,
  prev_h: Nat,
  +prev_hash: Nat,
  +total_depth: Nat,
  +inc: PoolBlock
) -> PoolWalkRes:
  match bs:
    case Nil{}:
      contig = Bool.and(Nat.is_eq(pb_height(inc), 1n+prev_h), Nat.is_eq(pb_prev_hash(inc), prev_hash))
      pool_add_append_contig(contig, total_depth, inc)
    case +b <> +rest:
      pool_add_step(
        Nat.is_eq(pb_height(inc), pb_height(b)),
        prev_hash,
        b,
        rest,
        inc,
        pool_add_go(rest, pb_height(b), pb_hash(b), total_depth, inc))

def pool_finish_walk(ch: Nat, chash: Nat, res: PoolWalkRes) -> PoolAddRes:
  match res:
    case PWalk{st, bs1}:
      PAddRes{st, APool{ch, chash, bs1}}

def pool_add(p: AccountPool, inc: PoolBlock) -> PoolAddRes:
  match p:
    case APool{+ch, +chash, +bs}:
      pool_finish_walk(ch, chash, pool_add_go(bs, ch, chash, List.length(&2, PoolBlock, bs), inc))

# Authoritative AccountPool.ForceAdd (unequal bytes replacement & higher replay)
def force_add_should_replay_higher() -> Bool:
  True{}

def replay_higher_step(ok: Bool, b: PoolBlock, rec: List<&2, PoolBlock>) -> List<&2, PoolBlock>:
  match ok:
    case True{}:
      b <> rec
    case False{}:
      Nil{}

def replay_higher_blocks(bs: List<&2, PoolBlock>, prev_h: Nat, prev_hash: Nat) -> List<&2, PoolBlock>:
  match bs:
    case Nil{}:
      Nil{}
    case +b <> rest:
      ok = Bool.and(Nat.is_eq(pb_height(b), 1n+prev_h), Nat.is_eq(pb_prev_hash(b), prev_hash))
      replay_higher_step(ok, b, replay_higher_blocks(rest, pb_height(b), pb_hash(b)))

def force_add_replay_dispatch(
  do_replay: Bool,
  higher: List<&2, PoolBlock>,
  h: Nat,
  hash: Nat
) -> List<&2, PoolBlock>:
  match do_replay:
    case True{}:
      replay_higher_blocks(higher, h, hash)
    case False{}:
      Nil{}

def pool_force_append_contig(contig: Bool, depth: Nat, +inc: PoolBlock) -> PoolWalkRes:
  match contig:
    case False{}:
      PWalk{PoolRejectedContig{}, Nil{}}
    case True{}:
      pool_add_append_cap(pool_depth_allowed(depth, pb_is_embedded(inc), True{}), inc)

def pool_force_same_bytes_step(
  same_bytes: Bool,
  b: PoolBlock,
  rest: List<&2, PoolBlock>,
  +inc: PoolBlock
) -> PoolWalkRes:
  match same_bytes:
    case True{}:
      PWalk{PoolDuplicate{}, b <> rest}
    case False{}:
      tail = force_add_replay_dispatch(force_add_should_replay_higher(), rest, pb_height(inc), pb_hash(inc))
      PWalk{PoolReplaced{}, inc <> tail}

def pool_force_same_hash_step(
  same_hash: Bool,
  +b: PoolBlock,
  rest: List<&2, PoolBlock>,
  +inc: PoolBlock
) -> PoolWalkRes:
  match same_hash:
    case True{}:
      pool_force_same_bytes_step(Nat.is_eq(pb_bytes_tag(inc), pb_bytes_tag(b)), b, rest, inc)
    case False{}:
      tail = force_add_replay_dispatch(force_add_should_replay_higher(), rest, pb_height(inc), pb_hash(inc))
      PWalk{PoolReplaced{}, inc <> tail}

def pool_force_at_height(
  prev_ok: Bool,
  +b: PoolBlock,
  rest: List<&2, PoolBlock>,
  +inc: PoolBlock
) -> PoolWalkRes:
  match prev_ok:
    case False{}:
      PWalk{PoolRejectedContig{}, b <> rest}
    case True{}:
      pool_force_same_hash_step(Nat.is_eq(pb_hash(inc), pb_hash(b)), b, rest, inc)

def pool_force_step(
  same_h: Bool,
  prev_hash: Nat,
  +b: PoolBlock,
  rest: List<&2, PoolBlock>,
  +inc: PoolBlock,
  rec: PoolWalkRes
) -> PoolWalkRes:
  match same_h:
    case True{}:
      pool_force_at_height(Nat.is_eq(pb_prev_hash(inc), prev_hash), b, rest, inc)
    case False{}:
      pool_walk_cons(b, rec)

def pool_force_add_go(
  bs: List<&2, PoolBlock>,
  prev_h: Nat,
  +prev_hash: Nat,
  +total_depth: Nat,
  +inc: PoolBlock
) -> PoolWalkRes:
  match bs:
    case Nil{}:
      contig = Bool.and(Nat.is_eq(pb_height(inc), 1n+prev_h), Nat.is_eq(pb_prev_hash(inc), prev_hash))
      pool_force_append_contig(contig, total_depth, inc)
    case +b <> +rest:
      pool_force_step(
        Nat.is_eq(pb_height(inc), pb_height(b)),
        prev_hash,
        b,
        rest,
        inc,
        pool_force_add_go(rest, pb_height(b), pb_hash(b), total_depth, inc))

def pool_force_add(p: AccountPool, inc: PoolBlock) -> PoolAddRes:
  match p:
    case APool{+ch, +chash, +bs}:
      pool_finish_walk(ch, chash, pool_force_add_go(bs, ch, chash, List.length(&2, PoolBlock, bs), inc))

def pool_apply_recency(p: AccountPool, req: RecencyReq) -> AccountPool:
  match p:
    case APool{ch, chash, bs}:
      APool{ch, chash, evict_kept(filter_uncommitted_recency(bs, req))}

# =============================================================================
# 5. Genesis Conservation (spec/04 §3.3, spec/09 §3.3)
# =============================================================================

def addr_plasma() -> Nat:
  1n

def addr_pillar() -> Nat:
  2n

def addr_swap() -> Nat:
  3n

def zts_znn() -> Nat:
  1n

def zts_qsr() -> Nat:
  2n

type TokenSupply is Data:
  TSupply{zts: Nat, total_supply: Nat}

type GenBalance is Data:
  GBal{addr: Nat, zts: Nat, amount: Nat}

type GenFusion is Data:
  GFusion{beneficiary: Nat, amount: Nat}

type GenPillar is Data:
  GPillar{name_id: Nat, stake: Nat}

type GenesisConfig is Data:
  GConfig{
    tokens: List<&2, TokenSupply>,
    balances: List<&2, GenBalance>,
    fusions: List<&2, GenFusion>,
    pillars: List<&2, GenPillar>,
    fuse_min: Nat,
    fuse_unit_pred: Nat,
    pillar_stake: Nat
  }

def gc_tokens(cfg: GenesisConfig) -> List<&2, TokenSupply>:
  match cfg:
    case GConfig{ts, _, _, _, _, _, _}:
      ts

def gc_balances(cfg: GenesisConfig) -> List<&2, GenBalance>:
  match cfg:
    case GConfig{_, bs, _, _, _, _, _}:
      bs

def gc_fusions(cfg: GenesisConfig) -> List<&2, GenFusion>:
  match cfg:
    case GConfig{_, _, fs, _, _, _, _}:
      fs

def gc_pillars(cfg: GenesisConfig) -> List<&2, GenPillar>:
  match cfg:
    case GConfig{_, _, _, ps, _, _, _}:
      ps

def gc_pillar_stake(cfg: GenesisConfig) -> Nat:
  match cfg:
    case GConfig{_, _, _, _, _, _, pstake}:
      pstake

def token_listed(ts: List<&2, TokenSupply>, +zts: Nat, +supply: Nat) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case TSupply{ez, es} <> rest:
      Bool.or(Bool.and(Nat.is_eq(ez, zts), Nat.is_eq(es, supply)), token_listed(rest, zts, supply))

def sum_token_balances(bs: List<&2, GenBalance>, +zts: Nat) -> Nat:
  match bs:
    case Nil{}:
      0n
    case GBal{_, ezts, amt} <> rest:
      add_if(Nat.is_eq(ezts, zts), amt, sum_token_balances(rest, zts))

def sum_addr_token_balance(bs: List<&2, GenBalance>, +addr: Nat, +zts: Nat) -> Nat:
  match bs:
    case Nil{}:
      0n
    case GBal{ea, ezts, amt} <> rest:
      add_if(Bool.and(Nat.is_eq(ea, addr), Nat.is_eq(ezts, zts)), amt, sum_addr_token_balance(rest, addr, zts))

def sum_fusions(fs: List<&2, GenFusion>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case GFusion{_, amt} <> rest:
      Nat.add(amt, sum_fusions(rest))

def sum_pillars(ps: List<&2, GenPillar>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case GPillar{_, stake} <> rest:
      Nat.add(stake, sum_pillars(rest))

def check_token_supplies(ts: List<&2, TokenSupply>, +bs: List<&2, GenBalance>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case TSupply{zts, supply} <> rest:
      Bool.and(Nat.is_eq(sum_token_balances(bs, zts), supply), check_token_supplies(rest, bs))

def check_fusions(fs: List<&2, GenFusion>, +fuse_min: Nat, +unit_pred: Nat) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case GFusion{_, +amt} <> rest:
      ok_min = Nat.is_le(fuse_min, amt)
      ok_mod = Nat.is_eq(Nat.mod(amt, 1n+unit_pred), 0n)
      Bool.and(Bool.and(ok_min, ok_mod), check_fusions(rest, fuse_min, unit_pred))

def check_pillars(ps: List<&2, GenPillar>, +pillar_stake: Nat) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case GPillar{_, stake} <> rest:
      Bool.and(Nat.is_eq(stake, pillar_stake), check_pillars(rest, pillar_stake))

def genesis_check_supplies_gate(ts: List<&2, TokenSupply>, bs: List<&2, GenBalance>) -> Bool:
  check_token_supplies(ts, bs)

def check_genesis(cfg: GenesisConfig) -> Bool:
  match cfg:
    case GConfig{ts, +bs, +fs, +ps, fmin, fup, pstake}:
      ok_sup = genesis_check_supplies_gate(ts, bs)
      ok_plasma = Nat.is_eq(sum_addr_token_balance(bs, addr_plasma(), zts_qsr()), sum_fusions(fs))
      ok_pillar = Nat.is_eq(sum_addr_token_balance(bs, addr_pillar(), zts_znn()), sum_pillars(ps))
      ok_swap_z = Nat.is_eq(sum_addr_token_balance(bs, addr_swap(), zts_znn()), 0n)
      ok_swap_q = Nat.is_eq(sum_addr_token_balance(bs, addr_swap(), zts_qsr()), 0n)
      ok_fus = check_fusions(fs, fmin, fup)
      ok_pil = check_pillars(ps, pstake)
      Bool.and(ok_sup,
        Bool.and(ok_plasma,
          Bool.and(ok_pillar,
            Bool.and(ok_swap_z,
              Bool.and(ok_swap_q,
                Bool.and(ok_fus, ok_pil))))))

# =============================================================================
# 6. End-to-End Phase 2 (`pool_recency`) Concrete Verification Story
# =============================================================================

def story_pool_recency_pipeline() -> Bool:
  # 1. Mailbox & Embedded FIFO Sequencer
  +ms1 = enqueue_embedded_sends([11n, 22n], empty_mailboxes(), 1n)
  +ms2 = confirm_receive(ms1, 10n, 1n, 11n, 91n)
  mb_ok = Bool.and(
    list_nat_eq(sequencer_drain(ms1, 1n), [11n, 22n]),
    Bool.and(
      Bool.not(mbox_is_pending(ms2, 1n, 11n)),
      Bool.and(
        mbox_is_unreceived(ms2, 1n, 11n),
        Bool.and(
          mbox_is_pending(ms2, 1n, 22n),
          maybe_nat_eq(mbox_get_recv_hdr(ms2, 10n, 91n), None{})))))
  mb_hdr_ok = maybe_nat_eq(mbox_get_recv_hdr(ms2, 10n, 11n), Some{91n})
  # 2. Acknowledgement Recency (Issue #227)
  +canon = {[HH{100n, 1n}, HH{200n, 5n}, HH{300n, 10n}] : List<&2, HashHeight>}
  +req = {RecReq{True{}, HH{300n, 10n}, canon, [Spork{True{}, 5n}]} : RecencyReq}
  +b1 = {PBlock{1n, 10n, 0n, False{}, 0n, 1n, 100n, 0n, HH{200n, 5n}} : PoolBlock}
  +b2 = {PBlock{2n, 20n, 10n, False{}, 0n, 1n, 100n, 0n, HH{100n, 1n}} : PoolBlock}
  +b3 = {PBlock{3n, 30n, 20n, False{}, 0n, 1n, 100n, 0n, HH{300n, 10n}} : PoolBlock}
  +ev = filter_uncommitted_recency([b1, b2, b3], req)
  rec_ok = Bool.and(
    pb_list_eq(evict_kept(ev), [b1]),
    pb_list_eq(evict_evicted(ev), [b2, b3]))
  # 3. AccountPool: tiebreak, embedded immutability, ForceAdd unequal-bytes replay
  +b_lo = {PBlock{1n, 5n, 0n, False{}, 0n, 1n, 50n, 0n, HH{300n, 10n}} : PoolBlock}
  +b_hi = {PBlock{1n, 9n, 0n, False{}, 0n, 1n, 50n, 0n, HH{300n, 10n}} : PoolBlock}
  +b_emb = {PBlock{1n, 15n, 0n, True{}, 77n, 1n, 10n, 0n, HH{300n, 10n}} : PoolBlock}
  +p0 = padd_pool(pool_add(pool_empty(0n, 0n), b1))
  +p1 = padd_pool(pool_add(p0, b2))
  +b1_new_bytes = {PBlock{1n, 10n, 0n, False{}, 0n, 99n, 100n, 0n, HH{200n, 5n}} : PoolBlock}
  +fa = pool_force_add(p1, b1_new_bytes)
  pool_ok = Bool.and(
    fork_beats(b_lo, b_hi),
    Bool.and(
      Bool.not(pool_can_replace_fork(b_emb, b_lo)),
      Bool.and(
        pool_status_eq(padd_status(fa), PoolReplaced{}),
        pb_list_eq(pool_blocks(padd_pool(fa)), [b1_new_bytes, b2]))))
  # 4. Genesis Conservation
  +cfg = {GConfig{
    [TSupply{zts_znn(), 35n}, TSupply{zts_qsr(), 20n}],
    [GBal{addr_pillar(), zts_znn(), 30n}, GBal{10n, zts_znn(), 5n}, GBal{addr_plasma(), zts_qsr(), 20n}],
    [GFusion{10n, 10n}, GFusion{11n, 10n}],
    [GPillar{1n, 15n}, GPillar{2n, 15n}],
    10n, 0n, 15n
  } : GenesisConfig}
  gen_ok = check_genesis(cfg)
  Bool.and(mb_ok, Bool.and(mb_hdr_ok, Bool.and(rec_ok, Bool.and(pool_ok, gen_ok))))
