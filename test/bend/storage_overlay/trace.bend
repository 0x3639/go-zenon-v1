import Base
import ./model.bend as M

# Executable stateful differential trace runner for Phase 1 (`storage_overlay`).
# Usage:
#   bend test/bend/storage_overlay/trace.bend "<cmd> <args...>" ...
#   bend test/bend/storage_overlay/trace.bend file <path>
#   bend test/bend/storage_overlay/trace.bend -- --file <path>
# Emits deterministic trace lines to compare against Go `//go:build bendrules` tests.

type TraceState is Data:
  TState{
    ov: M.Overlay,
    vs: M.VersionedStore,
    cc: List<&2, M.CacheEntry>
  }

def empty_state() -> TraceState:
  TState{M.empty_overlay(Nil{}, Nil{}), M.vs_empty(), Nil{}}

def parse_nat(s: String) -> Nat:
  Maybe.default(&2, Nat, Nat.read(s), 0n)

def show_maybe_nat(mn: Maybe<&2, Nat>) -> String:
  match mn:
    case None{}:
      "None"
    case Some{v}:
      "Some=" ++ Nat.show(v)

def show_cache_val(v: M.CacheVal) -> String:
  match v:
    case M.CVal{n}:
      "Val=" ++ Nat.show(n)
    case M.CZero{}:
      "Zero"

def show_maybe_cache_val(mv: Maybe<&2, M.CacheVal>) -> String:
  match mv:
    case None{}:
      "None"
    case Some{v}:
      show_cache_val(v)

def show_patch_entry(e: M.PatchEntry) -> String:
  match e:
    case M.PPut{k, v}:
      "P:" ++ Nat.show(k) ++ ":" ++ Nat.show(v)
    case M.PDel{k}:
      "D:" ++ Nat.show(k)

def show_patch_join(ps: List<&2, M.PatchEntry>) -> String:
  match ps:
    case Nil{}:
      ""
    case e <> Nil{}:
      show_patch_entry(e)
    case e <> h <> t:
      show_patch_entry(e) ++ "," ++ show_patch_join(h <> t)

def show_patch(ps: List<&2, M.PatchEntry>) -> String:
  match ps:
    case Nil{}:
      "-"
    case e <> rest:
      show_patch_join(e <> rest)

# Parsing helpers:
#   KV CSV:    "-" or "k:v,k:v,..."
#   Patch CSV: "-" or "P:k:v,D:k,..."
#   Batch:     "patch1;patch2;..."

def parse_kv_item(parts: List<&2, String>) -> List<&2, M.KVEntry>:
  match parts:
    case ks <> vs <> Nil{}:
      [M.KV{parse_nat(ks), parse_nat(vs)}]
    case _:
      Nil{}

def parse_kv_items(items: List<&2, String>) -> List<&2, M.KVEntry>:
  match items:
    case Nil{}:
      Nil{}
    case it <> rest:
      List.append(&2, M.KVEntry, parse_kv_item(String.split(it, ':')), parse_kv_items(rest))

def parse_kv_csv_go(is_empty: Bool, s: String) -> List<&2, M.KVEntry>:
  match is_empty:
    case True{}:
      Nil{}
    case False{}:
      parse_kv_items(String.split(s, ','))

def parse_kv_csv(+s: String) -> List<&2, M.KVEntry>:
  parse_kv_csv_go(Bool.or(String.is_empty(s), String.eq(s, "-")), s)

def parse_patch_put(rest: List<&2, String>) -> List<&2, M.PatchEntry>:
  match rest:
    case ks <> vs <> Nil{}:
      [M.PPut{parse_nat(ks), parse_nat(vs)}]
    case _:
      Nil{}

def parse_patch_del(rest: List<&2, String>) -> List<&2, M.PatchEntry>:
  match rest:
    case ks <> Nil{}:
      [M.PDel{parse_nat(ks)}]
    case _:
      Nil{}

def parse_patch_put_or_del(is_put: Bool, is_del: Bool, rest: List<&2, String>) -> List<&2, M.PatchEntry>:
  match is_put is_del:
    case True{} _:
      parse_patch_put(rest)
    case False{} True{}:
      parse_patch_del(rest)
    case _ _:
      Nil{}

def parse_patch_item(parts: List<&2, String>) -> List<&2, M.PatchEntry>:
  match parts:
    case +tag <> rest:
      parse_patch_put_or_del(String.eq(tag, "P"), String.eq(tag, "D"), rest)
    case Nil{}:
      Nil{}

def parse_patch_items(items: List<&2, String>) -> List<&2, M.PatchEntry>:
  match items:
    case Nil{}:
      Nil{}
    case it <> rest:
      List.append(&2, M.PatchEntry, parse_patch_item(String.split(it, ':')), parse_patch_items(rest))

def parse_patch_csv_go(is_empty: Bool, s: String) -> List<&2, M.PatchEntry>:
  match is_empty:
    case True{}:
      Nil{}
    case False{}:
      parse_patch_items(String.split(s, ','))

def parse_patch_csv(+s: String) -> List<&2, M.PatchEntry>:
  parse_patch_csv_go(Bool.or(String.is_empty(s), String.eq(s, "-")), s)

def parse_batch_items(items: List<&2, String>) -> List<&2, List<&2, M.PatchEntry>>:
  match items:
    case Nil{}:
      Nil{}
    case it <> rest:
      parse_patch_csv(it) <> parse_batch_items(rest)

def parse_batch_go(is_empty: Bool, s: String) -> List<&2, List<&2, M.PatchEntry>>:
  match is_empty:
    case True{}:
      Nil{}
    case False{}:
      parse_batch_items(String.split(s, ';'))

def parse_batch(+s: String) -> List<&2, List<&2, M.PatchEntry>>:
  parse_batch_go(Bool.or(String.is_empty(s), String.eq(s, "EMPTY")), s)

# =============================================================================
# Command Evaluators
# =============================================================================

def eval_reset_all(st: TraceState) -> String & TraceState:
  ("reset_all ok", empty_state())

def eval_ov_reset_all(st: TraceState) -> String & TraceState:
  match st:
    case TState{_, vs, cc}:
      ("ov_reset_all ok", TState{M.empty_overlay(Nil{}, Nil{}), vs, cc})

def eval_ov_init(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case base_s <> hot_s <> Nil{}:
      match st:
        case TState{_, vs, cc}:
          ov1 = M.empty_overlay(parse_kv_csv(base_s), parse_kv_csv(hot_s))
          ("ov_init ok", TState{ov1, vs, cc})
    case _:
      ("err ov_init", st)

def eval_ov_put(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ks <> vs_s <> Nil{}:
      match st:
        case TState{ov, vs, cc}:
          ("ov_put ok", TState{M.overlay_put(ov, parse_nat(ks), parse_nat(vs_s)), vs, cc})
    case _:
      ("err ov_put", st)

def eval_ov_del(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ks <> Nil{}:
      match st:
        case TState{ov, vs, cc}:
          ("ov_del ok", TState{M.overlay_delete(ov, parse_nat(ks)), vs, cc})
    case _:
      ("err ov_del", st)

def eval_ov_save(st: TraceState) -> String & TraceState:
  match st:
    case TState{ov, vs, cc}:
      ("ov_save ok", TState{M.overlay_save(ov), vs, cc})

def eval_ov_reset(st: TraceState) -> String & TraceState:
  match st:
    case TState{ov, vs, cc}:
      ("ov_reset ok", TState{M.overlay_reset(ov), vs, cc})

def eval_ov_done(st: TraceState) -> String & TraceState:
  match st:
    case TState{ov, vs, cc}:
      ("ov_done ok", TState{M.overlay_done(ov), vs, cc})

def eval_ov_get(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ks <> Nil{}:
      match st:
        case TState{+ov, vs, cc}:
          ("ov_get " ++ show_maybe_nat(M.overlay_get(ov, parse_nat(ks))), TState{ov, vs, cc})
    case _:
      ("err ov_get", st)

def eval_ov_changes(st: TraceState) -> String & TraceState:
  match st:
    case TState{+ov, vs, cc}:
      ("ov_changes " ++ show_patch(M.overlay_changes(ov)), TState{ov, vs, cc})

def eval_ov_ab_changes(st: TraceState) -> String & TraceState:
  match st:
    case TState{+ov, vs, cc}:
      ("ov_ab_changes " ++ show_patch(M.account_block_changes(ov)), TState{ov, vs, cc})

def eval_ov_mom_changes(st: TraceState) -> String & TraceState:
  match st:
    case TState{+ov, vs, cc}:
      ("ov_mom_changes " ++ show_patch(M.momentum_changes(ov)), TState{ov, vs, cc})

def eval_vs_reset(st: TraceState) -> String & TraceState:
  match st:
    case TState{ov, _, cc}:
      ("vs_reset ok", TState{ov, M.vs_empty(), cc})

def eval_vs_add(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ps <> Nil{}:
      match st:
        case TState{ov, vs, cc}:
          +vs1 = M.vs_add(vs, parse_patch_csv(ps))
          ("vs_add h=" ++ Nat.show(M.vs_height(vs1)), TState{ov, vs1, cc})
    case _:
      ("err vs_add", st)

def eval_vs_add_ov(st: TraceState) -> String & TraceState:
  match st:
    case TState{+ov, vs, cc}:
      +vs1 = M.vs_add(vs, M.overlay_changes(ov))
      ("vs_add_ov h=" ++ Nat.show(M.vs_height(vs1)), TState{ov, vs1, cc})

def eval_vs_batch_add(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case bs <> Nil{}:
      match st:
        case TState{ov, vs, cc}:
          +vs1 = M.vs_batch_add(parse_batch(bs), vs)
          ("vs_batch_add h=" ++ Nat.show(M.vs_height(vs1)), TState{ov, vs1, cc})
    case _:
      ("err vs_batch_add", st)

def eval_vs_pop(st: TraceState) -> String & TraceState:
  match st:
    case TState{ov, vs, cc}:
      +vs1 = M.vs_pop(vs)
      ("vs_pop h=" ++ Nat.show(M.vs_height(vs1)), TState{ov, vs1, cc})

def eval_vs_pop_n(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ns <> Nil{}:
      match st:
        case TState{ov, vs, cc}:
          +vs1 = M.vs_pop_n(parse_nat(ns), vs)
          ("vs_pop_n h=" ++ Nat.show(M.vs_height(vs1)), TState{ov, vs1, cc})
    case _:
      ("err vs_pop_n", st)

def eval_vs_fin(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case hs <> Nil{}:
      match st:
        case TState{ov, vs, cc}:
          +h = parse_nat(hs)
          +vs1 = M.vs_set_finalized(vs, h)
          ("vs_fin fin=" ++ Nat.show(M.vs_finalized(vs1)), TState{ov, vs1, cc})
    case _:
      ("err vs_fin", st)

def eval_vs_get(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ks <> Nil{}:
      match st:
        case TState{ov, +vs, cc}:
          +k = parse_nat(ks)
          out = "vs_get fr=" ++ show_maybe_nat(M.vs_frontier_get(vs, k)) ++ " hot=" ++ show_maybe_nat(M.vs_hot_get(vs, k))
          (out, TState{ov, vs, cc})
    case _:
      ("err vs_get", st)

def eval_vs_has_patch(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case hs <> Nil{}:
      match st:
        case TState{ov, +vs, cc}:
          ("vs_has_patch " ++ Bool.show(M.vs_has_patch_at(vs, parse_nat(hs))), TState{ov, vs, cc})
    case _:
      ("err vs_has_patch", st)

def eval_vs_height(st: TraceState) -> String & TraceState:
  match st:
    case TState{ov, +vs, cc}:
      ("vs_height " ++ Nat.show(M.vs_height(vs)), TState{ov, vs, cc})

def eval_vs_rollback(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ps <> Nil{}:
      match st:
        case TState{ov, +vs, cc}:
          rb = M.compute_rollback(parse_patch_csv(ps), M.vs_frontier(vs))
          ("vs_rollback " ++ show_patch(rb), TState{ov, vs, cc})
    case _:
      ("err vs_rollback", st)

def eval_cc_reset(st: TraceState) -> String & TraceState:
  match st:
    case TState{ov, vs, _}:
      ("cc_reset ok", TState{ov, vs, Nil{}})

def eval_cc_put(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> hs <> vs_s <> Nil{}:
      match st:
        case TState{ov, vs, cc}:
          cc1 = M.cache_put(cc, parse_nat(as_s), parse_nat(hs), parse_nat(vs_s))
          ("cc_put ok", TState{ov, vs, cc1})
    case _:
      ("err cc_put", st)

def eval_cc_del(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> hs <> Nil{}:
      match st:
        case TState{ov, vs, cc}:
          cc1 = M.cache_delete(cc, parse_nat(as_s), parse_nat(hs))
          ("cc_del ok", TState{ov, vs, cc1})
    case _:
      ("err cc_del", st)

def eval_cc_prune(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> acks <> Nil{}:
      match st:
        case TState{ov, vs, cc}:
          cc1 = M.cache_prune(cc, parse_nat(as_s), parse_nat(acks))
          ("cc_prune ok", TState{ov, vs, cc1})
    case _:
      ("err cc_prune", st)

def eval_cc_find(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> ts <> Nil{}:
      match st:
        case TState{ov, vs, +cc}:
          out = "cc_find " ++ show_maybe_cache_val(M.cache_find_value(cc, parse_nat(as_s), parse_nat(ts)))
          (out, TState{ov, vs, cc})
    case _:
      ("err cc_find", st)

def eval_cc_has(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> hs <> Nil{}:
      match st:
        case TState{ov, vs, +cc}:
          ("cc_has " ++ Bool.show(M.cache_has_entry(cc, parse_nat(as_s), parse_nat(hs))), TState{ov, vs, cc})
    case _:
      ("err cc_has", st)

# =============================================================================
# Command Dispatch Chain
# =============================================================================

def dispatch_28(hit: Bool, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_cc_has(args, st)
    case False{}:
      ("err unknown", st)

def dispatch_27(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_cc_find(args, st)
    case False{}:
      dispatch_28(String.eq(cmd, "cc_has"), args, st)

def dispatch_26(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_cc_prune(args, st)
    case False{}:
      dispatch_27(String.eq(cmd, "cc_find"), cmd, args, st)

def dispatch_25(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_cc_del(args, st)
    case False{}:
      dispatch_26(String.eq(cmd, "cc_prune"), cmd, args, st)

def dispatch_24(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_cc_put(args, st)
    case False{}:
      dispatch_25(String.eq(cmd, "cc_del"), cmd, args, st)

def dispatch_23(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_cc_reset(st)
    case False{}:
      dispatch_24(String.eq(cmd, "cc_put"), cmd, args, st)

def dispatch_22(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_vs_rollback(args, st)
    case False{}:
      dispatch_23(String.eq(cmd, "cc_reset"), cmd, args, st)

def dispatch_21(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_vs_height(st)
    case False{}:
      dispatch_22(String.eq(cmd, "vs_rollback"), cmd, args, st)

def dispatch_20(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_vs_has_patch(args, st)
    case False{}:
      dispatch_21(String.eq(cmd, "vs_height"), cmd, args, st)

def dispatch_19(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_vs_get(args, st)
    case False{}:
      dispatch_20(String.eq(cmd, "vs_has_patch"), cmd, args, st)

def dispatch_18(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_vs_fin(args, st)
    case False{}:
      dispatch_19(String.eq(cmd, "vs_get"), cmd, args, st)

def dispatch_17(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_vs_pop_n(args, st)
    case False{}:
      dispatch_18(String.eq(cmd, "vs_fin"), cmd, args, st)

def dispatch_16(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_vs_pop(st)
    case False{}:
      dispatch_17(String.eq(cmd, "vs_pop_n"), cmd, args, st)

def dispatch_15(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_vs_batch_add(args, st)
    case False{}:
      dispatch_16(String.eq(cmd, "vs_pop"), cmd, args, st)

def dispatch_14(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_vs_add_ov(st)
    case False{}:
      dispatch_15(String.eq(cmd, "vs_batch_add"), cmd, args, st)

def dispatch_13(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_vs_add(args, st)
    case False{}:
      dispatch_14(String.eq(cmd, "vs_add_ov"), cmd, args, st)

def dispatch_12(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_vs_reset(st)
    case False{}:
      dispatch_13(String.eq(cmd, "vs_add"), cmd, args, st)

def dispatch_11(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_ov_mom_changes(st)
    case False{}:
      dispatch_12(String.eq(cmd, "vs_reset"), cmd, args, st)

def dispatch_10(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_ov_ab_changes(st)
    case False{}:
      dispatch_11(String.eq(cmd, "ov_mom_changes"), cmd, args, st)

def dispatch_9(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_ov_changes(st)
    case False{}:
      dispatch_10(String.eq(cmd, "ov_ab_changes"), cmd, args, st)

def dispatch_8(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_ov_get(args, st)
    case False{}:
      dispatch_9(String.eq(cmd, "ov_changes"), cmd, args, st)

def dispatch_7(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_ov_done(st)
    case False{}:
      dispatch_8(String.eq(cmd, "ov_get"), cmd, args, st)

def dispatch_6(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_ov_reset(st)
    case False{}:
      dispatch_7(String.eq(cmd, "ov_done"), cmd, args, st)

def dispatch_5(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_ov_save(st)
    case False{}:
      dispatch_6(String.eq(cmd, "ov_reset"), cmd, args, st)

def dispatch_4(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_ov_del(args, st)
    case False{}:
      dispatch_5(String.eq(cmd, "ov_save"), cmd, args, st)

def dispatch_3(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_ov_put(args, st)
    case False{}:
      dispatch_4(String.eq(cmd, "ov_del"), cmd, args, st)

def dispatch_2(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_ov_init(args, st)
    case False{}:
      dispatch_3(String.eq(cmd, "ov_put"), cmd, args, st)

def dispatch_1(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_ov_reset_all(st)
    case False{}:
      dispatch_2(String.eq(cmd, "ov_init"), cmd, args, st)

def dispatch_0(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_reset_all(st)
    case False{}:
      dispatch_1(String.eq(cmd, "ov_reset_all"), cmd, args, st)

def dispatch_cmd(+cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  dispatch_0(String.eq(cmd, "reset_all"), cmd, args, st)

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
