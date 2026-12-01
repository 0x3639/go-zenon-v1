import Base
import ./model.bend as M

# Executable stateful differential trace runner for Phase 6 (`sync_reorg`).
# Usage:
#   bend test/bend/sync_reorg/trace.bend "<cmd> <args...>" ...
#   bend test/bend/sync_reorg/trace.bend file <path>
#   bend test/bend/sync_reorg/trace.bend -- --file <path>
# Emits deterministic trace lines for Go `//go:build bendrules` tests.

type TraceState is Data:
  TState{
    chain: M.SyncChain,
    quarantined: List<&2, Nat>,
    connected: List<&2, Nat>,
    budget_debt: Nat,
    peers: List<&2, M.PeerRec>
  }

def empty_state() -> TraceState:
  TState{M.SChain{Nil{}, Nil{}, 0n}, Nil{}, Nil{}, 0n, Nil{}}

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

def parse_nat_items(items: List<&2, String>) -> List<&2, Nat>:
  match items:
    case Nil{}:
      Nil{}
    case it <> rest:
      parse_nat(it) <> parse_nat_items(rest)

def parse_nat_csv_go(is_empty: Bool, s: String) -> List<&2, Nat>:
  match is_empty:
    case True{}:
      Nil{}
    case False{}:
      parse_nat_items(String.split(s, ','))

def parse_nat_csv(+s: String) -> List<&2, Nat>:
  parse_nat_csv_go(Bool.or(String.is_empty(s), String.eq(s, "-")), s)

def show_nat_join(xs: List<&2, Nat>) -> String:
  match xs:
    case Nil{}:
      ""
    case x <> Nil{}:
      Nat.show(x)
    case x <> h <> t:
      Nat.show(x) ++ "," ++ show_nat_join(h <> t)

def show_nat_csv(xs: List<&2, Nat>) -> String:
  match xs:
    case Nil{}:
      "-"
    case h <> t:
      show_nat_join(h <> t)

def show_verify_err(e: M.VerifyErr) -> String:
  match e:
    case M.VOk{}:
      "Ok"
    case M.VErrContext{}:
      "ErrContext"
    case M.VErrHash{}:
      "ErrHash"
    case M.VErrSig{}:
      "ErrSig"
    case M.VErrPoW{}:
      "ErrPoW"
    case M.VErrState{}:
      "ErrState"

def show_reorg_status(st: M.ReorgStatus) -> String:
  match st:
    case M.ReorgOk{}:
      "Ok"
    case M.ReorgErrMisplaced{}:
      "ErrMisplaced"
    case M.ReorgErrInconclusive{}:
      "ErrInconclusive"
    case M.ReorgErrSideInvalid{p}:
      "ErrSideInvalid(" ++ Nat.show(p) ++ ")"

def parse_mom_item_fields(fs: List<&2, String>) -> M.MomItem:
  match fs:
    case c <> h <> s <> p <> st <> Nil{}:
      M.MItem{parse_bool(c), parse_bool(h), parse_bool(s), parse_bool(p), parse_bool(st)}
    case _:
      M.MItem{False{}, False{}, False{}, False{}, False{}}

def parse_mom_items(items: List<&2, String>) -> List<&2, M.MomItem>:
  match items:
    case Nil{}:
      Nil{}
    case it <> rest:
      parse_mom_item_fields(String.split(it, ',')) <> parse_mom_items(rest)

def parse_mom_batch_go(is_empty: Bool, s: String) -> List<&2, M.MomItem>:
  match is_empty:
    case True{}:
      Nil{}
    case False{}:
      parse_mom_items(String.split(s, ';'))

def parse_mom_batch(+s: String) -> List<&2, M.MomItem>:
  parse_mom_batch_go(Bool.or(String.is_empty(s), String.eq(s, "-")), s)

def parse_side_blk_fields(fs: List<&2, String>) -> M.SideBlock:
  match fs:
    case bid <> v <> tx <> Nil{}:
      M.SBlk{parse_nat(bid), parse_bool(v), parse_nat(tx)}
    case _:
      M.SBlk{0n, False{}, 0n}

def parse_side_blks(items: List<&2, String>) -> List<&2, M.SideBlock>:
  match items:
    case Nil{}:
      Nil{}
    case it <> rest:
      parse_side_blk_fields(String.split(it, ',')) <> parse_side_blks(rest)

def parse_side_batch_go(is_empty: Bool, s: String) -> List<&2, M.SideBlock>:
  match is_empty:
    case True{}:
      Nil{}
    case False{}:
      parse_side_blks(String.split(s, ';'))

def parse_side_batch(+s: String) -> List<&2, M.SideBlock>:
  parse_side_batch_go(Bool.or(String.is_empty(s), String.eq(s, "-")), s)

def peer_append(ps: List<&2, M.PeerRec>, p: M.PeerRec) -> List<&2, M.PeerRec>:
  match ps:
    case Nil{}:
      p <> Nil{}
    case h <> rest:
      h <> peer_append(rest, p)

# =============================================================================
# Command Evaluators (20 commands)
# =============================================================================

def eval_reset_all(st: TraceState) -> String & TraceState:
  ("reset_all ok", empty_state())

# --- 1. Stage-2 Parallel Pre-Verification vs Serial ---

def eval_verify_item(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case cs <> hs <> ss <> ps <> sts <> Nil{}:
      +m = {M.MItem{parse_bool(cs), parse_bool(hs), parse_bool(ss), parse_bool(ps), parse_bool(sts)} : M.MomItem}
      ep = M.stage4_verify_item(M.stage2_preverify_item(m))
      es = M.verify_item_serial(m)
      out = "verify_item par=" ++ show_verify_err(ep) ++ " ser=" ++ show_verify_err(es)
      (out, st)
    case _:
      ("err verify_item", st)

def eval_verify_batch(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case bs <> Nil{}:
      +batch = parse_mom_batch(bs)
      +vp = M.verify_batch_parallel(batch)
      +vs = M.verify_batch_serial(batch)
      out = "verify_batch par_idx=" ++ Nat.show(M.vres_idx(vp))
        ++ " par_err=" ++ show_verify_err(M.vres_err(vp))
        ++ " ser_idx=" ++ Nat.show(M.vres_idx(vs))
        ++ " ser_err=" ++ show_verify_err(M.vres_err(vs))
        ++ " eq=" ++ show_bool(M.verify_res_eq(vp, vs))
      (out, st)
    case _:
      ("err verify_batch", st)

def eval_verify_batch_drop(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case orig_s <> bs <> Nil{}:
      match st:
        case TState{ch, qs, cs, debt, peers}:
          +vr = M.verify_batch_parallel(parse_mom_batch(bs))
          +cs1 = M.drop_on_batch_rejected(cs, vr, parse_nat(orig_s))
          out = "verify_batch_drop idx=" ++ Nat.show(M.vres_idx(vr))
            ++ " err=" ++ show_verify_err(M.vres_err(vr))
            ++ " connected=" ++ show_nat_csv(cs1)
          (out, TState{ch, qs, cs1, debt, peers})
    case _:
      ("err verify_batch_drop", st)

# --- 2. 30-Block Strict `>` Reorg & Rollback ---

def eval_chain_set(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case canon_s <> mp_s <> fin_s <> Nil{}:
      match st:
        case TState{_, qs, cs, debt, peers}:
          +canon = parse_nat_csv(canon_s)
          +mp = parse_nat_csv(mp_s)
          +fin = parse_nat(fin_s)
          +h = List.length(&2, Nat, canon)
          out = "chain_set height=" ++ Nat.show(h)
            ++ " finalized=" ++ Nat.show(fin)
            ++ " cap=" ++ Nat.show(M.effective_reorg_cap(h, fin))
            ++ " mp=" ++ show_nat_csv(mp)
          (out, TState{M.SChain{canon, mp, fin}, qs, cs, debt, peers})
    case _:
      ("err chain_set", st)

def eval_chain_state(st: TraceState) -> String & TraceState:
  match st:
    case TState{M.SChain{+canon, +mp, +fin}, qs, cs, debt, peers}:
      +h = List.length(&2, Nat, canon)
      out = "chain_state height=" ++ Nat.show(h)
        ++ " finalized=" ++ Nat.show(fin)
        ++ " cap=" ++ Nat.show(M.effective_reorg_cap(h, fin))
        ++ " canon=" ++ show_nat_csv(canon)
        ++ " mp=" ++ show_nat_csv(mp)
      (out, TState{M.SChain{canon, mp, fin}, qs, cs, debt, peers})

def eval_reorg_import(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case fork_s <> orig_s <> side_s <> Nil{}:
      match st:
        case TState{sc, qs, cs, debt, peers}:
          +res = M.reorg_import(sc, parse_nat(fork_s), parse_side_batch(side_s), parse_nat(orig_s))
          +sc1 = M.rres_chain(res)
          +qs1 = M.quarantine_on_reorg_res(qs, res)
          out = "reorg_import status=" ++ show_reorg_status(M.rres_status(res))
            ++ " height=" ++ Nat.show(M.schain_height(sc1))
            ++ " canon=" ++ show_nat_csv(M.schain_canonical(sc1))
            ++ " mp=" ++ show_nat_csv(M.schain_mempool(sc1))
            ++ " quarantined=" ++ show_nat_csv(qs1)
          (out, TState{sc1, qs1, cs, debt, peers})
    case _:
      ("err reorg_import", st)

# --- 3. Quarantine & Connected Peers ---

def eval_quarantine_set(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case qs_s <> Nil{}:
      match st:
        case TState{sc, _, cs, debt, peers}:
          +qs1 = parse_nat_csv(qs_s)
          ("quarantine_set qs=" ++ show_nat_csv(qs1), TState{sc, qs1, cs, debt, peers})
    case _:
      ("err quarantine_set", st)

def eval_quarantine_check(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ps <> Nil{}:
      match st:
        case TState{sc, +qs, cs, debt, peers}:
          +p = parse_nat(ps)
          out = "quarantine_check peer=" ++ Nat.show(p) ++ " mem=" ++ show_bool(M.nat_list_mem(qs, p))
          (out, TState{sc, qs, cs, debt, peers})
    case _:
      ("err quarantine_check", st)

def eval_connected_set(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case cs_s <> Nil{}:
      match st:
        case TState{sc, qs, _, debt, peers}:
          +cs1 = parse_nat_csv(cs_s)
          ("connected_set cs=" ++ show_nat_csv(cs1), TState{sc, qs, cs1, debt, peers})
    case _:
      ("err connected_set", st)

def eval_connected_check(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ps <> Nil{}:
      match st:
        case TState{sc, qs, +cs, debt, peers}:
          +p = parse_nat(ps)
          out = "connected_check peer=" ++ Nat.show(p) ++ " mem=" ++ show_bool(M.nat_list_mem(cs, p))
          (out, TState{sc, qs, cs, debt, peers})
    case _:
      ("err connected_check", st)

# --- 4A. RequestBudget ---

def eval_budget_set(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ds <> Nil{}:
      match st:
        case TState{sc, qs, cs, _, peers}:
          +d = parse_nat(ds)
          ("budget_set debt=" ++ Nat.show(d), TState{sc, qs, cs, d, peers})
    case _:
      ("err budget_set", st)

def eval_budget_cost(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case bs <> ms <> Nil{}:
      out = "budget_cost cost=" ++ Nat.show(M.budget_cost(parse_nat(bs), parse_nat(ms)))
      (out, st)
    case _:
      ("err budget_cost", st)

def eval_budget_refill(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case es <> rs <> Nil{}:
      match st:
        case TState{sc, qs, cs, debt, peers}:
          +d1 = M.budget_refill(debt, parse_nat(es), parse_nat(rs))
          ("budget_refill debt=" ++ Nat.show(d1), TState{sc, qs, cs, d1, peers})
    case _:
      ("err budget_refill", st)

def eval_budget_charge(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case bs <> ms <> burst_s <> Nil{}:
      match st:
        case TState{sc, qs, cs, debt, peers}:
          +r = M.budget_charge(debt, parse_nat(bs), parse_nat(ms), parse_nat(burst_s))
          +d1 = M.bres_debt(r)
          out = "budget_charge allowed=" ++ show_bool(M.bres_allowed(r)) ++ " debt=" ++ Nat.show(d1)
          (out, TState{sc, qs, cs, d1, peers})
    case _:
      ("err budget_charge", st)

# --- 4B. PeerDB Two-Tier Eviction ---

def eval_peer_clear(st: TraceState) -> String & TraceState:
  match st:
    case TState{sc, qs, cs, debt, _}:
      ("peer_clear count=0", TState{sc, qs, cs, debt, Nil{}})

def eval_peer_add(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ids <> os <> fs <> ls <> Nil{}:
      match st:
        case TState{sc, qs, cs, debt, peers}:
          +peers1 = peer_append(peers, M.PRec{parse_nat(ids), parse_nat(os), parse_nat(fs), parse_nat(ls)})
          ("peer_add count=" ++ Nat.show(List.length(&2, M.PeerRec, peers1)), TState{sc, qs, cs, debt, peers1})
    case _:
      ("err peer_add", st)

def eval_peer_evict_go(
  peers: List<&2, M.PeerRec>,
  +now: Nat,
  +est_age: Nat,
  sc: M.SyncChain,
  qs: List<&2, Nat>,
  cs: List<&2, Nat>,
  debt: Nat
) -> String & TraceState:
  match peers:
    case Nil{}:
      ("peer_evict empty", TState{sc, qs, cs, debt, Nil{}})
    case +h <> +t:
      +v = M.peerdb_select_victim(h, t, now, est_age)
      +vid = M.prec_id(v)
      +peers1 = M.peer_remove_id(h <> t, vid)
      out = "peer_evict victim_id=" ++ Nat.show(vid)
        ++ " victim_origin=" ++ Nat.show(M.prec_origin(v))
        ++ " newcomer=" ++ show_bool(M.peer_is_newcomer(now, est_age, v))
        ++ " remaining=" ++ Nat.show(List.length(&2, M.PeerRec, peers1))
      (out, TState{sc, qs, cs, debt, peers1})

def eval_peer_evict(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case now_s <> est_s <> Nil{}:
      match st:
        case TState{sc, qs, cs, debt, peers}:
          eval_peer_evict_go(peers, parse_nat(now_s), parse_nat(est_s), sc, qs, cs, debt)
    case _:
      ("err peer_evict", st)

# --- 4C. Broadcast Fanout & Story ---

def eval_broadcast_fanout(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ns <> Nil{}:
      +n = parse_nat(ns)
      out = "broadcast_fanout n=" ++ Nat.show(n)
        ++ " full=" ++ Nat.show(M.broadcast_full_count(n))
        ++ " isqrt=" ++ Nat.show(M.isqrt(n))
      (out, st)
    case _:
      ("err broadcast_fanout", st)

def eval_story(st: TraceState) -> String & TraceState:
  ("story ok=" ++ show_bool(M.story_sync_reorg()), st)

# =============================================================================
# Command Dispatcher (20 commands)
# =============================================================================

def dispatch_19(hit: Bool, cmd: String, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_story(st)
    case False{}:
      ("err unknown " ++ cmd, st)

def dispatch_18(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_broadcast_fanout(args, st)
    case False{}:
      dispatch_19(String.eq(cmd, "story"), cmd, st)

def dispatch_17(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_peer_evict(args, st)
    case False{}:
      dispatch_18(String.eq(cmd, "broadcast_fanout"), cmd, args, st)

def dispatch_16(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_peer_add(args, st)
    case False{}:
      dispatch_17(String.eq(cmd, "peer_evict"), cmd, args, st)

def dispatch_15(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_peer_clear(st)
    case False{}:
      dispatch_16(String.eq(cmd, "peer_add"), cmd, args, st)

def dispatch_14(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_budget_charge(args, st)
    case False{}:
      dispatch_15(String.eq(cmd, "peer_clear"), cmd, args, st)

def dispatch_13(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_budget_refill(args, st)
    case False{}:
      dispatch_14(String.eq(cmd, "budget_charge"), cmd, args, st)

def dispatch_12(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_budget_cost(args, st)
    case False{}:
      dispatch_13(String.eq(cmd, "budget_refill"), cmd, args, st)

def dispatch_11(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_budget_set(args, st)
    case False{}:
      dispatch_12(String.eq(cmd, "budget_cost"), cmd, args, st)

def dispatch_10(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_connected_check(args, st)
    case False{}:
      dispatch_11(String.eq(cmd, "budget_set"), cmd, args, st)

def dispatch_9(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_connected_set(args, st)
    case False{}:
      dispatch_10(String.eq(cmd, "connected_check"), cmd, args, st)

def dispatch_8(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_quarantine_check(args, st)
    case False{}:
      dispatch_9(String.eq(cmd, "connected_set"), cmd, args, st)

def dispatch_7(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_quarantine_set(args, st)
    case False{}:
      dispatch_8(String.eq(cmd, "quarantine_check"), cmd, args, st)

def dispatch_6(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_reorg_import(args, st)
    case False{}:
      dispatch_7(String.eq(cmd, "quarantine_set"), cmd, args, st)

def dispatch_5(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_chain_state(st)
    case False{}:
      dispatch_6(String.eq(cmd, "reorg_import"), cmd, args, st)

def dispatch_4(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_chain_set(args, st)
    case False{}:
      dispatch_5(String.eq(cmd, "chain_state"), cmd, args, st)

def dispatch_3(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_verify_batch_drop(args, st)
    case False{}:
      dispatch_4(String.eq(cmd, "chain_set"), cmd, args, st)

def dispatch_2(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_verify_batch(args, st)
    case False{}:
      dispatch_3(String.eq(cmd, "verify_batch_drop"), cmd, args, st)

def dispatch_1(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_verify_item(args, st)
    case False{}:
      dispatch_2(String.eq(cmd, "verify_batch"), cmd, args, st)

def dispatch_0(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_reset_all(st)
    case False{}:
      dispatch_1(String.eq(cmd, "verify_item"), cmd, args, st)

def dispatch_cmd(+cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  dispatch_0(String.eq(cmd, "reset_all"), cmd, args, st)

# =============================================================================
# CLI & File Runner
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

def run_args(args: List<&2, String>) -> IO(Unit):
  match args:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case +flag <> +path <> Nil{}:
      run_args_maybe_file(Bool.or(String.eq(flag, "file"), String.eq(flag, "--file")), path, [flag, path])
    case other:
      run_lines(other, empty_state())

def main() -> IO(Unit):
  do IO<Unit>:
    raw : List<String> <- IO.args()
    run_args(List.tail(&2, String, to_data_list(raw)))
