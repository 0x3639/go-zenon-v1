import Base
import ./model.bend as M

# Executable stateful differential trace runner for Phase 2B (`pool_recency`).
# Usage:
#   bend test/bend/pool_recency/trace.bend "<cmd> <args...>" ...
#   bend test/bend/pool_recency/trace.bend file <path>
#   bend test/bend/pool_recency/trace.bend -- --file <path>
# Emits deterministic trace lines to compare against Go `//go:build bendrules` tests.

type TraceState is Data:
  TState{
    mbox: M.MailboxState,
    req: M.RecencyReq,
    pool: M.AccountPool,
    gen: M.GenesisConfig
  }

def empty_rec_req() -> M.RecencyReq:
  M.RecReq{False{}, M.HH{0n, 0n}, Nil{}, Nil{}}

def empty_gen() -> M.GenesisConfig:
  M.GConfig{Nil{}, Nil{}, Nil{}, Nil{}, 10n, 0n, 15n}

def empty_state() -> TraceState:
  TState{M.empty_mailboxes(), empty_rec_req(), M.pool_empty(0n, 0n), empty_gen()}

# =============================================================================
# Parsing & Formatting Helpers
# =============================================================================

def parse_nat(s: String) -> Nat:
  Maybe.default(&2, Nat, Nat.read(s), 0n)

def parse_bool(+s: String) -> Bool:
  Bool.or(String.eq(s, "1"), Bool.or(String.eq(s, "true"), String.eq(s, "True")))

def show_bool(b: Bool) -> String:
  match b:
    case True{}:
      "True"
    case False{}:
      "False"

def show_maybe_nat(mn: Maybe<&2, Nat>) -> String:
  match mn:
    case None{}:
      "None"
    case Some{v}:
      "Some=" ++ Nat.show(v)

def show_nat_list_join(xs: List<&2, Nat>) -> String:
  match xs:
    case Nil{}:
      ""
    case x <> Nil{}:
      Nat.show(x)
    case x <> h <> t:
      Nat.show(x) ++ "," ++ show_nat_list_join(h <> t)

def show_nat_list(xs: List<&2, Nat>) -> String:
  match xs:
    case Nil{}:
      "-"
    case x <> rest:
      show_nat_list_join(x <> rest)

def show_verdict(v: M.RecencyVerdict) -> String:
  match v:
    case M.RecencyOk{}:
      "Ok"
    case M.RecencyErrMissing{}:
      "ErrMissing"
    case M.RecencyErrStale{}:
      "ErrStale"

def show_pool_status(st: M.PoolAddStatus) -> String:
  match st:
    case M.PoolAccepted{}:
      "Accepted"
    case M.PoolReplaced{}:
      "Replaced"
    case M.PoolRejectedCap{}:
      "RejectedCap"
    case M.PoolRejectedFork{}:
      "RejectedFork"
    case M.PoolRejectedContig{}:
      "RejectedContig"
    case M.PoolDuplicate{}:
      "Duplicate"

def show_pb_short(b: M.PoolBlock) -> String:
  match b:
    case M.PBlock{ht, h, _, _, _, bt, _, _, _}:
      Nat.show(ht) ++ ":" ++ Nat.show(h) ++ ":" ++ Nat.show(bt)

def show_pb_list_join(bs: List<&2, M.PoolBlock>) -> String:
  match bs:
    case Nil{}:
      ""
    case b <> Nil{}:
      show_pb_short(b)
    case b <> h <> t:
      show_pb_short(b) ++ "," ++ show_pb_list_join(h <> t)

def show_pb_list(bs: List<&2, M.PoolBlock>) -> String:
  match bs:
    case Nil{}:
      "-"
    case b <> rest:
      show_pb_list_join(b <> rest)

def show_maybe_pb(mb: Maybe<&2, M.PoolBlock>) -> String:
  match mb:
    case None{}:
      "None"
    case Some{M.PBlock{ht, h, _, emb, ch, bt, _, _, _}}:
      "Some=" ++ Nat.show(ht) ++ ":" ++ Nat.show(h) ++ ":" ++ Nat.show(bt) ++ ":" ++ show_bool(emb) ++ ":" ++ Nat.show(ch)

# Parse "hash:height,..." or "-"
def parse_hh_item(parts: List<&2, String>) -> List<&2, M.HashHeight>:
  match parts:
    case hs <> hts <> Nil{}:
      [M.HH{parse_nat(hs), parse_nat(hts)}]
    case _:
      Nil{}

def parse_hh_items(items: List<&2, String>) -> List<&2, M.HashHeight>:
  match items:
    case Nil{}:
      Nil{}
    case it <> rest:
      List.append(&2, M.HashHeight, parse_hh_item(String.split(it, ':')), parse_hh_items(rest))

def parse_hh_csv_go(is_empty: Bool, s: String) -> List<&2, M.HashHeight>:
  match is_empty:
    case True{}:
      Nil{}
    case False{}:
      parse_hh_items(String.split(s, ','))

def parse_hh_csv(+s: String) -> List<&2, M.HashHeight>:
  parse_hh_csv_go(Bool.or(String.is_empty(s), String.eq(s, "-")), s)

# Parse "act:enf_h,..." or "-"
def parse_spork_item(parts: List<&2, String>) -> List<&2, M.SporkRec>:
  match parts:
    case as_s <> hs <> Nil{}:
      [M.Spork{parse_bool(as_s), parse_nat(hs)}]
    case _:
      Nil{}

def parse_spork_items(items: List<&2, String>) -> List<&2, M.SporkRec>:
  match items:
    case Nil{}:
      Nil{}
    case it <> rest:
      List.append(&2, M.SporkRec, parse_spork_item(String.split(it, ':')), parse_spork_items(rest))

def parse_spork_csv_go(is_empty: Bool, s: String) -> List<&2, M.SporkRec>:
  match is_empty:
    case True{}:
      Nil{}
    case False{}:
      parse_spork_items(String.split(s, ','))

def parse_spork_csv(+s: String) -> List<&2, M.SporkRec>:
  parse_spork_csv_go(Bool.or(String.is_empty(s), String.eq(s, "-")), s)

# =============================================================================
# Command Evaluators
# =============================================================================

def eval_reset_all(st: TraceState) -> String & TraceState:
  ("reset_all ok", empty_state())

# --- Mailbox & Embedded FIFO Sequencer ---

def eval_mb_reset(st: TraceState) -> String & TraceState:
  match st:
    case TState{_, req, pool, gen}:
      ("mb_reset ok", TState{M.empty_mailboxes(), req, pool, gen})

def eval_mb_send(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case rs <> hs <> es <> Nil{}:
      match st:
        case TState{mb, req, pool, gen}:
          mb1 = M.confirm_send(mb, parse_nat(rs), parse_nat(hs), parse_bool(es))
          ("mb_send ok", TState{mb1, req, pool, gen})
    case _:
      ("err mb_send", st)

def eval_mb_recv(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ss <> rs <> shs <> rhs <> Nil{}:
      match st:
        case TState{mb, req, pool, gen}:
          mb1 = M.confirm_receive(mb, parse_nat(ss), parse_nat(rs), parse_nat(shs), parse_nat(rhs))
          ("mb_recv ok", TState{mb1, req, pool, gen})
    case _:
      ("err mb_recv", st)

def eval_mb_seq_front(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> Nil{}:
      match st:
        case TState{+mb, req, pool, gen}:
          ("mb_seq_front " ++ show_maybe_nat(M.sequencer_front(mb, parse_nat(as_s))), TState{mb, req, pool, gen})
    case _:
      ("err mb_seq_front", st)

def eval_mb_seq_pop(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> Nil{}:
      match st:
        case TState{mb, req, pool, gen}:
          +a = parse_nat(as_s)
          +mb1 = M.sequencer_pop(mb, a)
          out = "mb_seq_pop cur=" ++ Nat.show(M.mbox_seq_cursor(mb1, a)) ++ " num=" ++ Nat.show(M.mbox_num_inserted(mb1, a))
          (out, TState{mb1, req, pool, gen})
    case _:
      ("err mb_seq_pop", st)

def eval_mb_seq_drain(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> Nil{}:
      match st:
        case TState{+mb, req, pool, gen}:
          ("mb_seq_drain " ++ show_nat_list(M.sequencer_drain(mb, parse_nat(as_s))), TState{mb, req, pool, gen})
    case _:
      ("err mb_seq_drain", st)

def eval_mb_status(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> hs <> Nil{}:
      match st:
        case TState{+mb, req, pool, gen}:
          +a = parse_nat(as_s)
          +h = parse_nat(hs)
          out = "mb_status unrec=" ++ show_bool(M.mbox_is_unreceived(mb, a, h)) ++
            " pend=" ++ show_bool(M.mbox_is_pending(mb, a, h)) ++
            " recv=" ++ show_maybe_nat(M.mbox_get_recv_hdr(mb, a, h))
          (out, TState{mb, req, pool, gen})
    case _:
      ("err mb_status", st)

def eval_mb_seq_info(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> Nil{}:
      match st:
        case TState{+mb, req, pool, gen}:
          +a = parse_nat(as_s)
          out = "mb_seq_info cur=" ++ Nat.show(M.mbox_seq_cursor(mb, a)) ++
            " num=" ++ Nat.show(M.mbox_num_inserted(mb, a)) ++
            " front=" ++ show_maybe_nat(M.sequencer_front(mb, a))
          (out, TState{mb, req, pool, gen})
    case _:
      ("err mb_seq_info", st)

# --- Acknowledgement Recency (Issue #227) ---

def eval_rec_reset(st: TraceState) -> String & TraceState:
  match st:
    case TState{mb, _, pool, gen}:
      ("rec_reset ok", TState{mb, empty_rec_req(), pool, gen})

def eval_rec_init(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case dps <> fhs <> fhts <> cs <> sps <> Nil{}:
      match st:
        case TState{mb, _, pool, gen}:
          +fht = parse_nat(fhts)
          +sp = parse_spork_csv(sps)
          req1 = {M.RecReq{parse_bool(dps), M.HH{parse_nat(fhs), fht}, parse_hh_csv(cs), sp} : M.RecencyReq}
          out = "rec_init min=" ++ Nat.show(M.min_ack_height(sp, fht))
          (out, TState{mb, req1, pool, gen})
    case _:
      ("err rec_init", st)

def eval_rec_check(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case es <> mhs <> mhts <> Nil{}:
      match st:
        case TState{mb, +req, pool, gen}:
          v = M.recency_check(req, parse_bool(es), M.HH{parse_nat(mhs), parse_nat(mhts)})
          ("rec_check " ++ show_verdict(v), TState{mb, req, pool, gen})
    case _:
      ("err rec_check", st)

def eval_rec_evict(st: TraceState) -> String & TraceState:
  match st:
    case TState{mb, +req, pool, gen}:
      match pool:
        case M.APool{ch, chash, bs}:
          +ev = M.filter_uncommitted_recency(bs, req)
          +kept = M.evict_kept(ev)
          evicted = M.evict_evicted(ev)
          out = "rec_evict kept=" ++ show_pb_list(kept) ++ " evicted=" ++ show_pb_list(evicted)
          (out, TState{mb, req, M.APool{ch, chash, kept}, gen})

# --- AccountPool ---

def eval_pool_reset(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case chs <> chashs <> Nil{}:
      match st:
        case TState{mb, req, _, gen}:
          ("pool_reset ok", TState{mb, req, M.pool_empty(parse_nat(chs), parse_nat(chashs)), gen})
    case _:
      ("err pool_reset", st)

def eval_pool_depth_check(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ds <> es <> fs <> Nil{}:
      ok = M.pool_depth_allowed(parse_nat(ds), parse_bool(es), parse_bool(fs))
      ("pool_depth_check " ++ show_bool(ok), st)
    case _:
      ("err pool_depth_check", st)

def eval_pool_beats(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case p1s <> b1s <> h1s <> p2s <> b2s <> h2s <> Nil{}:
      ok = M.fork_beats_pri(parse_nat(p1s), parse_nat(b1s), parse_nat(h1s), parse_nat(p2s), parse_nat(b2s), parse_nat(h2s))
      ("pool_beats " ++ show_bool(ok), st)
    case _:
      ("err pool_beats", st)

def eval_pool_add(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case hts <> hs <> phs <> es <> chs <> bts <> pns <> bps <> mahs <> mahts <> Nil{}:
      match st:
        case TState{mb, req, pool, gen}:
          blk = {M.PBlock{
            parse_nat(hts), parse_nat(hs), parse_nat(phs),
            parse_bool(es), parse_nat(chs), parse_nat(bts),
            parse_nat(pns), parse_nat(bps),
            M.HH{parse_nat(mahs), parse_nat(mahts)}} : M.PoolBlock}
          +res = M.pool_add(pool, blk)
          +p1 = M.padd_pool(res)
          out = "pool_add " ++ show_pool_status(M.padd_status(res)) ++ " depth=" ++ Nat.show(M.pool_depth(p1))
          (out, TState{mb, req, p1, gen})
    case _:
      ("err pool_add", st)

def eval_pool_force_add(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case hts <> hs <> phs <> es <> chs <> bts <> pns <> bps <> mahs <> mahts <> Nil{}:
      match st:
        case TState{mb, req, pool, gen}:
          blk = {M.PBlock{
            parse_nat(hts), parse_nat(hs), parse_nat(phs),
            parse_bool(es), parse_nat(chs), parse_nat(bts),
            parse_nat(pns), parse_nat(bps),
            M.HH{parse_nat(mahs), parse_nat(mahts)}} : M.PoolBlock}
          +res = M.pool_force_add(pool, blk)
          +p1 = M.padd_pool(res)
          out = "pool_force_add " ++ show_pool_status(M.padd_status(res)) ++ " depth=" ++ Nat.show(M.pool_depth(p1))
          (out, TState{mb, req, p1, gen})
    case _:
      ("err pool_force_add", st)

def eval_pool_get(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case hs <> Nil{}:
      match st:
        case TState{mb, req, +pool, gen}:
          ("pool_get " ++ show_maybe_pb(M.pool_get_by_height(pool, parse_nat(hs))), TState{mb, req, pool, gen})
    case _:
      ("err pool_get", st)

def eval_pool_blocks(st: TraceState) -> String & TraceState:
  match st:
    case TState{mb, req, +pool, gen}:
      ("pool_blocks " ++ show_pb_list(M.pool_blocks(pool)), TState{mb, req, pool, gen})

# --- Genesis Conservation ---

def eval_gen_reset(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case fms <> fups <> pss <> Nil{}:
      match st:
        case TState{mb, req, pool, _}:
          g1 = {M.GConfig{Nil{}, Nil{}, Nil{}, Nil{}, parse_nat(fms), parse_nat(fups), parse_nat(pss)} : M.GenesisConfig}
          ("gen_reset ok", TState{mb, req, pool, g1})
    case _:
      ("err gen_reset", st)

def eval_gen_add_token(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case zs <> ss <> Nil{}:
      match st:
        case TState{mb, req, pool, M.GConfig{ts, bs, fs, ps, fmin, fup, pstake}}:
          ts1 = List.append(&2, M.TokenSupply, ts, [M.TSupply{parse_nat(zs), parse_nat(ss)}])
          ("gen_add_token ok", TState{mb, req, pool, M.GConfig{ts1, bs, fs, ps, fmin, fup, pstake}})
    case _:
      ("err gen_add_token", st)

def eval_gen_add_bal(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> zs <> amts <> Nil{}:
      match st:
        case TState{mb, req, pool, M.GConfig{ts, bs, fs, ps, fmin, fup, pstake}}:
          bs1 = List.append(&2, M.GenBalance, bs, [M.GBal{parse_nat(as_s), parse_nat(zs), parse_nat(amts)}])
          ("gen_add_bal ok", TState{mb, req, pool, M.GConfig{ts, bs1, fs, ps, fmin, fup, pstake}})
    case _:
      ("err gen_add_bal", st)

def eval_gen_add_fusion(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case bs_s <> amts <> Nil{}:
      match st:
        case TState{mb, req, pool, M.GConfig{ts, bs, fs, ps, fmin, fup, pstake}}:
          fs1 = List.append(&2, M.GenFusion, fs, [M.GFusion{parse_nat(bs_s), parse_nat(amts)}])
          ("gen_add_fusion ok", TState{mb, req, pool, M.GConfig{ts, bs, fs1, ps, fmin, fup, pstake}})
    case _:
      ("err gen_add_fusion", st)

def eval_gen_add_pillar(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ns <> sts <> Nil{}:
      match st:
        case TState{mb, req, pool, M.GConfig{ts, bs, fs, ps, fmin, fup, pstake}}:
          ps1 = List.append(&2, M.GenPillar, ps, [M.GPillar{parse_nat(ns), parse_nat(sts)}])
          ("gen_add_pillar ok", TState{mb, req, pool, M.GConfig{ts, bs, fs, ps1, fmin, fup, pstake}})
    case _:
      ("err gen_add_pillar", st)

def eval_gen_check(st: TraceState) -> String & TraceState:
  match st:
    case TState{mb, req, pool, +gen}:
      ok = M.check_genesis(gen)
      znn_s = M.sum_token_balances(M.gc_balances(gen), M.zts_znn())
      qsr_s = M.sum_token_balances(M.gc_balances(gen), M.zts_qsr())
      fus_s = M.sum_fusions(M.gc_fusions(gen))
      pil_s = M.sum_pillars(M.gc_pillars(gen))
      out = "gen_check " ++ show_bool(ok) ++
        " znn_sum=" ++ Nat.show(znn_s) ++
        " qsr_sum=" ++ Nat.show(qsr_s) ++
        " fus_sum=" ++ Nat.show(fus_s) ++
        " pil_sum=" ++ Nat.show(pil_s)
      (out, TState{mb, req, pool, gen})

# =============================================================================
# Command Dispatch Chain (26 commands)
# =============================================================================

def dispatch_25(hit: Bool, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_gen_check(st)
    case False{}:
      ("err unknown", st)

def dispatch_24(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_gen_add_pillar(args, st)
    case False{}:
      dispatch_25(String.eq(cmd, "gen_check"), args, st)

def dispatch_23(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_gen_add_fusion(args, st)
    case False{}:
      dispatch_24(String.eq(cmd, "gen_add_pillar"), cmd, args, st)

def dispatch_22(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_gen_add_bal(args, st)
    case False{}:
      dispatch_23(String.eq(cmd, "gen_add_fusion"), cmd, args, st)

def dispatch_21(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_gen_add_token(args, st)
    case False{}:
      dispatch_22(String.eq(cmd, "gen_add_bal"), cmd, args, st)

def dispatch_20(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_gen_reset(args, st)
    case False{}:
      dispatch_21(String.eq(cmd, "gen_add_token"), cmd, args, st)

def dispatch_19(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pool_blocks(st)
    case False{}:
      dispatch_20(String.eq(cmd, "gen_reset"), cmd, args, st)

def dispatch_18(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pool_get(args, st)
    case False{}:
      dispatch_19(String.eq(cmd, "pool_blocks"), cmd, args, st)

def dispatch_17(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pool_force_add(args, st)
    case False{}:
      dispatch_18(String.eq(cmd, "pool_get"), cmd, args, st)

def dispatch_16(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pool_add(args, st)
    case False{}:
      dispatch_17(String.eq(cmd, "pool_force_add"), cmd, args, st)

def dispatch_15(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pool_beats(args, st)
    case False{}:
      dispatch_16(String.eq(cmd, "pool_add"), cmd, args, st)

def dispatch_14(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pool_depth_check(args, st)
    case False{}:
      dispatch_15(String.eq(cmd, "pool_beats"), cmd, args, st)

def dispatch_13(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pool_reset(args, st)
    case False{}:
      dispatch_14(String.eq(cmd, "pool_depth_check"), cmd, args, st)

def dispatch_12(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_rec_evict(st)
    case False{}:
      dispatch_13(String.eq(cmd, "pool_reset"), cmd, args, st)

def dispatch_11(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_rec_check(args, st)
    case False{}:
      dispatch_12(String.eq(cmd, "rec_evict"), cmd, args, st)

def dispatch_10(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_rec_init(args, st)
    case False{}:
      dispatch_11(String.eq(cmd, "rec_check"), cmd, args, st)

def dispatch_9(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_rec_reset(st)
    case False{}:
      dispatch_10(String.eq(cmd, "rec_init"), cmd, args, st)

def dispatch_8(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_mb_seq_info(args, st)
    case False{}:
      dispatch_9(String.eq(cmd, "rec_reset"), cmd, args, st)

def dispatch_7(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_mb_status(args, st)
    case False{}:
      dispatch_8(String.eq(cmd, "mb_seq_info"), cmd, args, st)

def dispatch_6(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_mb_seq_drain(args, st)
    case False{}:
      dispatch_7(String.eq(cmd, "mb_status"), cmd, args, st)

def dispatch_5(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_mb_seq_pop(args, st)
    case False{}:
      dispatch_6(String.eq(cmd, "mb_seq_drain"), cmd, args, st)

def dispatch_4(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_mb_seq_front(args, st)
    case False{}:
      dispatch_5(String.eq(cmd, "mb_seq_pop"), cmd, args, st)

def dispatch_3(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_mb_recv(args, st)
    case False{}:
      dispatch_4(String.eq(cmd, "mb_seq_front"), cmd, args, st)

def dispatch_2(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_mb_send(args, st)
    case False{}:
      dispatch_3(String.eq(cmd, "mb_recv"), cmd, args, st)

def dispatch_1(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_mb_reset(st)
    case False{}:
      dispatch_2(String.eq(cmd, "mb_send"), cmd, args, st)

def dispatch_0(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_reset_all(st)
    case False{}:
      dispatch_1(String.eq(cmd, "mb_reset"), cmd, args, st)

def dispatch_cmd(+cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  dispatch_0(String.eq(cmd, "reset_all"), cmd, args, st)

# =============================================================================
# CLI & File Trace Driver
# =============================================================================

def eval_tokens(toks: List<&2, String>, st: TraceState) -> String & TraceState:
  match toks:
    case Nil{}:
      ("", st)
    case cmd <> args:
      dispatch_cmd(cmd, args, st)

def eval_line_go(empty: Bool, t: String, st: TraceState) -> String & TraceState:
  match empty:
    case True{}:
      ("", st)
    case False{}:
      eval_tokens(String.split(t, ' '), st)

def eval_line(line: String, st: TraceState) -> String & TraceState:
  +t = String.trim(line)
  eval_line_go(String.is_empty(t), t, st)

def print_if_nonempty(empty: Bool, out: String) -> IO(Unit):
  match empty:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      IO.print(out)

def eval_lines_step(res: String & TraceState, cont: TraceState -> IO(Unit)) -> IO(Unit):
  (+out, st1) = res
  do IO<Unit>:
    print_if_nonempty(String.is_empty(out), out)
    cont(st1)

def run_lines(lines: List<&2, String>, st: TraceState) -> IO(Unit):
  match lines:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case h <> t:
      eval_lines_step(eval_line(h, st), st1 => run_lines(t, st1))

def run_file_read(fr: File & Result<&1, &1, U32 & String, String>) -> IO(Unit):
  (f2, res) = fr
  do IO<Unit>:
    content : String <- IO.pass(String, res)
    File.close(f2)
    run_lines(String.lines(content), empty_state())

def run_file(path: String) -> IO(Unit):
  do IO<Unit>:
    f : File <- IO.try(File, File.open(path, "r"))
    fr : File & Result<&1, &1, U32 & String, String> <- File.read(f, 1048576)
    run_file_read(fr)

def to_data_list(xs: List<String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case h <> t:
      h <> to_data_list(t)

def run_args_maybe_file(is_file: Bool, path: String, fallback: List<&2, String>) -> IO(Unit):
  match is_file:
    case True{}:
      run_file(path)
    case False{}:
      run_lines(fallback, empty_state())

def run_args_strip_dd(is_dd: Bool, rest: List<&2, String>, orig: List<&2, String>) -> IO(Unit):
  match is_dd:
    case True{}:
      match rest:
        case +flag <> +path <> Nil{}:
          run_args_maybe_file(Bool.or(String.eq(flag, "file"), String.eq(flag, "--file")), path, [flag, path])
        case other:
          run_lines(other, empty_state())
    case False{}:
      run_lines(orig, empty_state())

def run_args(args: List<&2, String>) -> IO(Unit):
  match args:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case +flag <> +path <> Nil{}:
      run_args_maybe_file(Bool.or(String.eq(flag, "file"), String.eq(flag, "--file")), path, [flag, path])
    case +first <> +rest:
      run_args_strip_dd(String.eq(first, "--"), rest, first <> rest)

def main() -> IO(Unit):
  do IO<Unit>:
    raw : List<String> <- IO.args()
    run_args(List.tail(&2, String, to_data_list(raw)))
