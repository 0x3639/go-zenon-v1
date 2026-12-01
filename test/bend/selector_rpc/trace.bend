import Base
import ./model.bend as M

# Executable stateful differential trace runner for Phase 7 (`selector_rpc`).
# Usage:
#   bend test/bend/selector_rpc/trace.bend "<cmd> <args...>" ...
#   bend test/bend/selector_rpc/trace.bend file <path>
#   bend test/bend/selector_rpc/trace.bend -- --file <path>
# Emits deterministic trace lines for Go `//go:build bendrules` tests.

type TraceState is Data:
  TState{
    budgets: M.Budgets,
    base_usage: M.Usage,
    contracts: List<&2, M.ContractBatch>,
    users: List<&2, M.UserCand>,
    http_cap: Nat,
    http_in_flight: Nat,
    ws_conn_cap: Nat,
    ws_global_cap: Nat,
    ws_conn_subs: Nat,
    ws_global_subs: Nat
  }

def empty_state() -> TraceState:
  TState{
    M.Budg{1000n, 1000n, 1000n, 100n, 100n},
    M.zero_usage(),
    Nil{},
    Nil{},
    256n,
    0n,
    64n,
    Nat.mul(64n, 64n),
    0n,
    0n}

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

def parse_desc_fields(fs: List<&2, String>) -> M.DescSpec:
  match fs:
    case a <> h <> w <> p <> Nil{}:
      M.DSpec{parse_nat(a), parse_nat(h), parse_nat(w), parse_nat(p)}
    case _:
      M.DSpec{0n, 0n, 0n, 0n}

def parse_desc_items(items: List<&2, String>) -> List<&2, M.DescSpec>:
  match items:
    case Nil{}:
      Nil{}
    case it <> rest:
      parse_desc_fields(String.split(it, ',')) <> parse_desc_items(rest)

def parse_descs_go(is_empty: Bool, s: String) -> List<&2, M.DescSpec>:
  match is_empty:
    case True{}:
      Nil{}
    case False{}:
      parse_desc_items(String.split(s, ';'))

def parse_descs(+s: String) -> List<&2, M.DescSpec>:
  parse_descs_go(Bool.or(String.is_empty(s), String.eq(s, "-")), s)

def cb_append(xs: List<&2, M.ContractBatch>, x: M.ContractBatch) -> List<&2, M.ContractBatch>:
  match xs:
    case Nil{}:
      x <> Nil{}
    case h <> rest:
      h <> cb_append(rest, x)

def uc_append(xs: List<&2, M.UserCand>, x: M.UserCand) -> List<&2, M.UserCand>:
  match xs:
    case Nil{}:
      x <> Nil{}
    case h <> rest:
      h <> uc_append(rest, x)

def show_kind(k: M.BlockKind) -> String:
  match k:
    case M.KindContract{}:
      "C"
    case M.KindUser{}:
      "U"

def show_entry(e: M.SelectedEntry) -> String:
  match e:
    case M.SEntry{k, a, h, bid, _, _, _}:
      show_kind(k) ++ ":" ++ Nat.show(a) ++ ":" ++ Nat.show(h) ++ ":" ++ Nat.show(bid)

def show_entries_join(xs: List<&2, M.SelectedEntry>) -> String:
  match xs:
    case Nil{}:
      ""
    case x <> Nil{}:
      show_entry(x)
    case x <> h <> t:
      show_entry(x) ++ "," ++ show_entries_join(h <> t)

def show_entries_csv(xs: List<&2, M.SelectedEntry>) -> String:
  match xs:
    case Nil{}:
      "-"
    case h <> t:
      show_entries_join(h <> t)

def show_batch_item(r: M.BatchItemRes) -> String:
  match r:
    case M.BItemOk{sz}:
      "ok:" ++ Nat.show(sz)
    case M.BItemErr32003{}:
      "err32003"

def show_batch_items_join(xs: List<&2, M.BatchItemRes>) -> String:
  match xs:
    case Nil{}:
      ""
    case x <> Nil{}:
      show_batch_item(x)
    case x <> h <> t:
      show_batch_item(x) ++ "," ++ show_batch_items_join(h <> t)

def show_batch_items_csv(xs: List<&2, M.BatchItemRes>) -> String:
  match xs:
    case Nil{}:
      "-"
    case h <> t:
      show_batch_items_join(h <> t)

def show_rpc_status(s: M.RpcAdmStatus) -> String:
  match s:
    case M.RpcOk{}:
      "Ok"
    case M.RpcErr32600{}:
      "Err32600"
    case M.RpcErr32005{}:
      "Err32005"
    case M.RpcErrSubCap{}:
      "ErrSubCap"

def show_gate_line(r: M.GateRes) -> String:
  match r:
    case M.GateAdmit{n}:
      "http_gate_admit admitted=True status=200 err=Ok in_flight=" ++ Nat.show(n)
    case M.GateBusy{_, _, n}:
      "http_gate_admit admitted=False status=503 err=-32005 in_flight=" ++ Nat.show(n)

def pick_users(do_sort: Bool, us: List<&2, M.UserCand>) -> List<&2, M.UserCand>:
  match do_sort:
    case True{}:
      M.sort_user_cands(us)
    case False{}:
      us

# =============================================================================
# Command Evaluators (18 commands)
# =============================================================================

def eval_reset_all(st: TraceState) -> String & TraceState:
  ("reset_all ok", empty_state())

def eval_budget_set(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case mw <> mp <> mpl <> mcb <> mab <> bw <> Nil{}:
      match st:
        case TState{_, _, cbs, us, hcap, hinf, wcc, wgc, wcs, wgs}:
          +w = parse_nat(mw)
          +p = parse_nat(mp)
          +pl = parse_nat(mpl)
          +cb = parse_nat(mcb)
          +ab = parse_nat(mab)
          +bwire = parse_nat(bw)
          out = "budget_set wire=" ++ Nat.show(w)
            ++ " proto=" ++ Nat.show(p)
            ++ " plasma=" ++ Nat.show(pl)
            ++ " cblks=" ++ Nat.show(cb)
            ++ " ablks=" ++ Nat.show(ab)
            ++ " base_wire=" ++ Nat.show(bwire)
          (out, TState{M.Budg{w, p, pl, cb, ab}, M.Use{bwire, 0n, 0n, 0n, 0n}, cbs, us, hcap, hinf, wcc, wgc, wcs, wgs})
    case _:
      ("err budget_set", st)

def eval_contract_clear(st: TraceState) -> String & TraceState:
  match st:
    case TState{b, bu, _, us, hcap, hinf, wcc, wgc, wcs, wgs}:
      ("contract_clear count=0", TState{b, bu, Nil{}, us, hcap, hinf, wcc, wgc, wcs, wgs})

def eval_contract_add(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case bid <> pa <> ph <> pw <> pp <> val <> ds <> Nil{}:
      match st:
        case TState{b, bu, cbs, us, hcap, hinf, wcc, wgc, wcs, wgs}:
          cb = {M.CBatch{parse_nat(bid), parse_nat(pa), parse_nat(ph), parse_nat(pw), parse_nat(pp), parse_descs(ds), parse_bool(val)} : M.ContractBatch}
          +cbs1 = cb_append(cbs, cb)
          ("contract_add count=" ++ Nat.show(List.length(&2, M.ContractBatch, cbs1)), TState{b, bu, cbs1, us, hcap, hinf, wcc, wgc, wcs, wgs})
    case _:
      ("err contract_add", st)

def eval_user_clear(st: TraceState) -> String & TraceState:
  match st:
    case TState{b, bu, cbs, _, hcap, hinf, wcc, wgc, wcs, wgs}:
      ("user_clear count=0", TState{b, bu, cbs, Nil{}, hcap, hinf, wcc, wgc, wcs, wgs})

def eval_user_add(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case a <> h <> pr <> hs <> w <> pt <> pl <> val <> Nil{}:
      match st:
        case TState{b, bu, cbs, us, hcap, hinf, wcc, wgc, wcs, wgs}:
          uc = {M.UCand{parse_nat(a), parse_nat(h), parse_nat(pr), parse_nat(hs), parse_nat(w), parse_nat(pt), parse_nat(pl), parse_bool(val)} : M.UserCand}
          +us1 = uc_append(us, uc)
          ("user_add count=" ++ Nat.show(List.length(&2, M.UserCand, us1)), TState{b, bu, cbs, us1, hcap, hinf, wcc, wgc, wcs, wgs})
    case _:
      ("err user_add", st)

def eval_select_run(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case sort_s <> Nil{}:
      match st:
        case TState{+b, +bu, +cbs, +us, hcap, hinf, wcc, wgc, wcs, wgs}:
          +res = M.select_momentum(cbs, pick_users(parse_bool(sort_s), us), bu, b)
          +es = M.sel_entries(res)
          +u = M.sel_usage(res)
          out = "select_run count=" ++ Nat.show(List.length(&2, M.SelectedEntry, es))
            ++ " order_ok=" ++ show_bool(M.contracts_precede_users(es))
            ++ " fits=" ++ show_bool(M.usage_fits(u, b))
            ++ " wire=" ++ Nat.show(M.use_wire(u))
            ++ " proto=" ++ Nat.show(M.use_proto(u))
            ++ " plasma=" ++ Nat.show(M.use_user_plasma(u))
            ++ " cblks=" ++ Nat.show(M.use_contract_blocks(u))
            ++ " ablks=" ++ Nat.show(M.use_account_blocks(u))
            ++ " entries=" ++ show_entries_csv(es)
            ++ " skipped=" ++ show_nat_csv(M.sel_skipped(res))
          (out, TState{b, bu, cbs, us, hcap, hinf, wcc, wgc, wcs, wgs})
    case _:
      ("err select_run", st)

def eval_compare_priority(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case p1 <> h1 <> p2 <> h2 <> Nil{}:
      +c1 = {M.UCand{1n, 1n, parse_nat(p1), parse_nat(h1), 0n, 0n, 0n, True{}} : M.UserCand}
      +c2 = {M.UCand{2n, 1n, parse_nat(p2), parse_nat(h2), 0n, 0n, 0n, True{}} : M.UserCand}
      out = "compare_priority sel=" ++ show_bool(M.selector_higher_priority(c1, c2))
        ++ " sel_rev=" ++ show_bool(M.selector_higher_priority(c2, c1))
        ++ " pool=" ++ show_bool(M.pool_higher_priority(c1, c2))
        ++ " pool_rev=" ++ show_bool(M.pool_higher_priority(c2, c1))
      (out, st)
    case _:
      ("err compare_priority", st)

def eval_rpc_batch_pack(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case cap_s <> sz_s <> Nil{}:
      +res = M.rpc_pack_batch(parse_nat_csv(sz_s), parse_nat(cap_s))
      out = "rpc_batch_pack len=" ++ Nat.show(List.length(&2, M.BatchItemRes, res))
        ++ " ok_bytes=" ++ Nat.show(M.batch_ok_bytes(res))
        ++ " tail_ok=" ++ show_bool(M.batch_is_ok_then_32003_tail(res))
        ++ " items=" ++ show_batch_items_csv(res)
      (out, st)
    case _:
      ("err rpc_batch_pack", st)

def eval_rpc_batch_count(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case cnt_s <> cap_s <> Nil{}:
      out = "rpc_batch_count status=" ++ show_rpc_status(M.rpc_batch_count_check(parse_nat(cnt_s), parse_nat(cap_s)))
      (out, st)
    case _:
      ("err rpc_batch_count", st)

def eval_http_gate_set(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case cap_s <> inf_s <> Nil{}:
      match st:
        case TState{b, bu, cbs, us, _, _, wcc, wgc, wcs, wgs}:
          +cap = parse_nat(cap_s)
          +inf = parse_nat(inf_s)
          ("http_gate_set cap=" ++ Nat.show(cap) ++ " in_flight=" ++ Nat.show(inf),
           TState{b, bu, cbs, us, cap, inf, wcc, wgc, wcs, wgs})
    case _:
      ("err http_gate_set", st)

def eval_http_gate_admit(st: TraceState) -> String & TraceState:
  match st:
    case TState{b, bu, cbs, us, +hcap, hinf, wcc, wgc, wcs, wgs}:
      +r = M.http_gate_admit(hinf, hcap)
      (show_gate_line(r), TState{b, bu, cbs, us, hcap, M.gate_in_flight(r), wcc, wgc, wcs, wgs})

def eval_http_gate_release(st: TraceState) -> String & TraceState:
  match st:
    case TState{b, bu, cbs, us, hcap, hinf, wcc, wgc, wcs, wgs}:
      +n = M.http_gate_release(hinf)
      ("http_gate_release in_flight=" ++ Nat.show(n), TState{b, bu, cbs, us, hcap, n, wcc, wgc, wcs, wgs})

def eval_http_gate_default(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case inf_s <> Nil{}:
      +r = M.http_gate_default(parse_nat(inf_s))
      out = "http_gate_default admitted=" ++ show_bool(M.gate_admitted(r)) ++ " in_flight=" ++ Nat.show(M.gate_in_flight(r))
      (out, st)
    case _:
      ("err http_gate_default", st)

def eval_ws_sub_set(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case cc_s <> gc_s <> c_s <> g_s <> Nil{}:
      match st:
        case TState{b, bu, cbs, us, hcap, hinf, _, _, _, _}:
          +cc = parse_nat(cc_s)
          +gc = parse_nat(gc_s)
          +c = parse_nat(c_s)
          +g = parse_nat(g_s)
          out = "ws_sub_set ccap=" ++ Nat.show(cc) ++ " gcap=" ++ Nat.show(gc) ++ " c=" ++ Nat.show(c) ++ " g=" ++ Nat.show(g)
          (out, TState{b, bu, cbs, us, hcap, hinf, cc, gc, c, g})
    case _:
      ("err ws_sub_set", st)

def eval_ws_sub_admit(st: TraceState) -> String & TraceState:
  match st:
    case TState{b, bu, cbs, us, hcap, hinf, +wcc, +wgc, wcs, wgs}:
      +r = M.ws_sub_admit(wcs, wgs, wcc, wgc)
      +c1 = M.ws_sub_conn(r)
      +g1 = M.ws_sub_global(r)
      out = "ws_sub_admit ok=" ++ show_bool(M.ws_sub_ok(r)) ++ " c=" ++ Nat.show(c1) ++ " g=" ++ Nat.show(g1)
      (out, TState{b, bu, cbs, us, hcap, hinf, wcc, wgc, c1, g1})

def eval_ws_sub_release(st: TraceState) -> String & TraceState:
  match st:
    case TState{b, bu, cbs, us, hcap, hinf, wcc, wgc, wcs, wgs}:
      +c1 = Nat.sub(wcs, 1n)
      +g1 = Nat.sub(wgs, 1n)
      ("ws_sub_release c=" ++ Nat.show(c1) ++ " g=" ++ Nat.show(g1), TState{b, bu, cbs, us, hcap, hinf, wcc, wgc, c1, g1})

def eval_story(st: TraceState) -> String & TraceState:
  ("story ok=" ++ show_bool(M.story_selector_rpc()), st)

# =============================================================================
# Command Dispatcher (18 commands)
# =============================================================================

def dispatch_17(hit: Bool, cmd: String, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_story(st)
    case False{}:
      ("err unknown " ++ cmd, st)

def dispatch_16(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_ws_sub_release(st)
    case False{}:
      dispatch_17(String.eq(cmd, "story"), cmd, st)

def dispatch_15(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_ws_sub_admit(st)
    case False{}:
      dispatch_16(String.eq(cmd, "ws_sub_release"), cmd, args, st)

def dispatch_14(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_ws_sub_set(args, st)
    case False{}:
      dispatch_15(String.eq(cmd, "ws_sub_admit"), cmd, args, st)

def dispatch_13(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_http_gate_default(args, st)
    case False{}:
      dispatch_14(String.eq(cmd, "ws_sub_set"), cmd, args, st)

def dispatch_12(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_http_gate_release(st)
    case False{}:
      dispatch_13(String.eq(cmd, "http_gate_default"), cmd, args, st)

def dispatch_11(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_http_gate_admit(st)
    case False{}:
      dispatch_12(String.eq(cmd, "http_gate_release"), cmd, args, st)

def dispatch_10(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_http_gate_set(args, st)
    case False{}:
      dispatch_11(String.eq(cmd, "http_gate_admit"), cmd, args, st)

def dispatch_9(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_rpc_batch_count(args, st)
    case False{}:
      dispatch_10(String.eq(cmd, "http_gate_set"), cmd, args, st)

def dispatch_8(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_rpc_batch_pack(args, st)
    case False{}:
      dispatch_9(String.eq(cmd, "rpc_batch_count"), cmd, args, st)

def dispatch_7(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_compare_priority(args, st)
    case False{}:
      dispatch_8(String.eq(cmd, "rpc_batch_pack"), cmd, args, st)

def dispatch_6(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_select_run(args, st)
    case False{}:
      dispatch_7(String.eq(cmd, "compare_priority"), cmd, args, st)

def dispatch_5(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_user_add(args, st)
    case False{}:
      dispatch_6(String.eq(cmd, "select_run"), cmd, args, st)

def dispatch_4(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_user_clear(st)
    case False{}:
      dispatch_5(String.eq(cmd, "user_add"), cmd, args, st)

def dispatch_3(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_contract_add(args, st)
    case False{}:
      dispatch_4(String.eq(cmd, "user_clear"), cmd, args, st)

def dispatch_2(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_contract_clear(st)
    case False{}:
      dispatch_3(String.eq(cmd, "contract_add"), cmd, args, st)

def dispatch_1(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_budget_set(args, st)
    case False{}:
      dispatch_2(String.eq(cmd, "contract_clear"), cmd, args, st)

def dispatch_0(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_reset_all(st)
    case False{}:
      dispatch_1(String.eq(cmd, "budget_set"), cmd, args, st)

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
