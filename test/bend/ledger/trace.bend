import Base
import ./model.bend as M

# Executable stateful differential trace runner for Phase 4A (`ledger`).
# Usage:
#   bend test/bend/ledger/trace.bend "<cmd> <args...>" ...
#   bend test/bend/ledger/trace.bend file <path>
#   bend test/bend/ledger/trace.bend -- --file <path>
# Emits deterministic trace lines to compare against Go `//go:build bendrules` tests.

type TraceState is Data:
  TState{led: M.Ledger}

def empty_state() -> TraceState:
  TState{M.empty_ledger()}

# =============================================================================
# Parsing & Formatting Helpers
# =============================================================================

def parse_nat(s: String) -> Nat:
  Maybe.default(&2, Nat, Nat.read(s), 0n)

def parse_bool(+s: String) -> Bool:
  Bool.or(String.eq(s, "1"), Bool.or(String.eq(s, "true"), String.eq(s, "True")))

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

def show_ledger_status(st: M.LedgerStatus) -> String:
  match st:
    case M.LOk{}:
      "Ok"
    case M.LErrInsufficientBalance{}:
      "ErrInsufficientBalance"
    case M.LErrHeightContig{}:
      "ErrHeightContig"
    case M.LErrFromMissing{}:
      "ErrFromMissing"
    case M.LErrUnconfirmed{}:
      "ErrUnconfirmed"
    case M.LErrAlreadyReceived{}:
      "ErrAlreadyReceived"
    case M.LErrReceiverMismatch{}:
      "ErrReceiverMismatch"

def show_maybe_send(ms: Maybe<&2, M.SendRec>) -> String:
  match ms:
    case None{}:
      "None"
    case Some{M.SRec{sid, fr, to, amt, conf, rcvd}}:
      "Some=" ++ Nat.show(sid) ++ ":" ++ Nat.show(fr) ++ ":" ++ Nat.show(to) ++ ":" ++
        Nat.show(amt) ++ ":" ++ show_bool(conf) ++ ":" ++ show_bool(rcvd)

def show_emb_outcome(o: M.EmbOutcome) -> String:
  match o:
    case M.EmbDeposited{amt}:
      "Deposited=" ++ Nat.show(amt)
    case M.EmbMethodOk{amt}:
      "MethodOk=" ++ Nat.show(amt)
    case M.EmbRefundUser{amt}:
      "RefundUser=" ++ Nat.show(amt)
    case M.EmbRefundContract{amt}:
      "RefundContract=" ++ Nat.show(amt)
    case M.EmbRollbackNoRefund{}:
      "RollbackNoRefund"
    case M.EmbStalled{}:
      "Stalled"

# =============================================================================
# Command Evaluators (16 commands)
# =============================================================================

def eval_reset_all(st: TraceState) -> String & TraceState:
  ("reset_all ok", empty_state())

def eval_fund(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> amts <> Nil{}:
      match st:
        case TState{led}:
          +a = parse_nat(as_s)
          +led1 = M.ledger_fund(led, a, parse_nat(amts))
          out = "fund ok bal=" ++ Nat.show(M.acct_balance(led1, a)) ++
            " total=" ++ Nat.show(M.ledger_total_value(led1))
          (out, TState{led1})
    case _:
      ("err fund", st)

def eval_send(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case frs <> tos <> amts <> hs <> Nil{}:
      match st:
        case TState{led}:
          +fr = parse_nat(frs)
          +res = M.ledger_send(led, fr, parse_nat(tos), parse_nat(amts), parse_nat(hs))
          +led1 = M.lsr_ledger(res)
          out = "send " ++ show_ledger_status(M.lsr_status(res)) ++
            " next_id=" ++ Nat.show(M.ledger_next_id(led1)) ++
            " bal=" ++ Nat.show(M.acct_balance(led1, fr)) ++
            " h=" ++ Nat.show(M.acct_height(led1, fr)) ++
            " total=" ++ Nat.show(M.ledger_total_value(led1))
          (out, TState{led1})
    case _:
      ("err send", st)

def eval_confirm(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ids_s <> Nil{}:
      match st:
        case TState{led}:
          +led1 = M.confirm_momentum(led, parse_nat_csv(ids_s))
          out = "confirm ok total=" ++ Nat.show(M.ledger_total_value(led1))
          (out, TState{led1})
    case _:
      ("err confirm", st)

def eval_recv(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case rs <> sids <> hs <> strs <> Nil{}:
      match st:
        case TState{led}:
          +r = parse_nat(rs)
          +res = M.ledger_receive(led, r, parse_nat(sids), parse_nat(hs), parse_bool(strs))
          +led1 = M.lsr_ledger(res)
          out = "recv " ++ show_ledger_status(M.lsr_status(res)) ++
            " bal=" ++ Nat.show(M.acct_balance(led1, r)) ++
            " h=" ++ Nat.show(M.acct_height(led1, r)) ++
            " total=" ++ Nat.show(M.ledger_total_value(led1))
          (out, TState{led1})
    case _:
      ("err recv", st)

def eval_bal(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> Nil{}:
      match st:
        case TState{+led}:
          ("bal " ++ Nat.show(M.acct_balance(led, parse_nat(as_s))), TState{led})
    case _:
      ("err bal", st)

def eval_height(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> Nil{}:
      match st:
        case TState{+led}:
          ("height " ++ Nat.show(M.acct_height(led, parse_nat(as_s))), TState{led})
    case _:
      ("err height", st)

def eval_send_info(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case sids <> Nil{}:
      match st:
        case TState{+led}:
          ("send_info " ++ show_maybe_send(M.find_send(led, parse_nat(sids))), TState{led})
    case _:
      ("err send_info", st)

def eval_total_value(st: TraceState) -> String & TraceState:
  match st:
    case TState{M.Led{+accts, +sends, +nid}}:
      sb = M.sum_balances(accts)
      su = M.sum_unreceived(sends)
      tot = M.ledger_total_value(M.Led{accts, sends, nid})
      out = "total_value total=" ++ Nat.show(tot) ++
        " bals=" ++ Nat.show(sb) ++
        " unrec=" ++ Nat.show(su)
      (out, TState{M.Led{accts, sends, nid}})

def eval_gate(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case cids <> fhs <> ghs <> Nil{}:
      +cid = parse_nat(cids)
      +fh = parse_nat(fhs)
      +gh = parse_nat(ghs)
      out = "gate allow_mismatch=" ++ show_bool(M.allow_receiver_mismatch(cid, fh, gh)) ++
        " strict=" ++ show_bool(M.strict_addressee_enforced(cid, fh, gh))
      (out, st)
    case _:
      ("err gate", st)

def eval_emb_recv(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case rps <> embs <> dts <> moks <> amts <> Nil{}:
      o = M.embedded_receive_outcome(parse_bool(rps), parse_bool(embs), parse_bool(dts), parse_bool(moks), parse_nat(amts))
      ("emb_recv " ++ show_emb_outcome(o), st)
    case _:
      ("err emb_recv", st)

def eval_rollback(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case rps <> embs <> amts <> Nil{}:
      o = M.rollback_embedded(parse_bool(rps), parse_bool(embs), parse_nat(amts))
      ("rollback " ++ show_emb_outcome(o), st)
    case _:
      ("err rollback", st)

def eval_spork_active(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case acts <> enfs <> hs <> Nil{}:
      sp = {M.SporkSched{parse_bool(acts), parse_nat(enfs)} : M.SporkSchedule}
      ("spork_active " ++ show_bool(M.spork_active_at(sp, parse_nat(hs))), st)
    case _:
      ("err spork_active", st)

def eval_bsearch(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case acts <> enfs <> los <> his <> Nil{}:
      sp = {M.SporkSched{parse_bool(acts), parse_nat(enfs)} : M.SporkSchedule}
      ("bsearch " ++ show_maybe_nat(M.recovery_height_bsearch(sp, parse_nat(los), parse_nat(his))), st)
    case _:
      ("err bsearch", st)

def eval_burn_ma(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case acts <> enfs <> embs <> brns <> scs <> frs <> mas <> Nil{}:
      sp = {M.SporkSched{parse_bool(acts), parse_nat(enfs)} : M.SporkSchedule}
      ok = M.contract_receive_ma_valid(sp, parse_bool(embs), parse_bool(brns), parse_nat(scs), parse_nat(frs), parse_nat(mas))
      ("burn_ma " ++ show_bool(ok), st)
    case _:
      ("err burn_ma", st)

def eval_story(st: TraceState) -> String & TraceState:
  ("story " ++ show_bool(M.story_ledger_pipeline()), st)

# =============================================================================
# Command Dispatch Chain (16 commands)
# =============================================================================

def dispatch_15(hit: Bool, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_story(st)
    case False{}:
      ("err unknown", st)

def dispatch_14(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_burn_ma(args, st)
    case False{}:
      dispatch_15(String.eq(cmd, "story"), st)

def dispatch_13(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_bsearch(args, st)
    case False{}:
      dispatch_14(String.eq(cmd, "burn_ma"), cmd, args, st)

def dispatch_12(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_spork_active(args, st)
    case False{}:
      dispatch_13(String.eq(cmd, "bsearch"), cmd, args, st)

def dispatch_11(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_rollback(args, st)
    case False{}:
      dispatch_12(String.eq(cmd, "spork_active"), cmd, args, st)

def dispatch_10(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_emb_recv(args, st)
    case False{}:
      dispatch_11(String.eq(cmd, "rollback"), cmd, args, st)

def dispatch_9(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_gate(args, st)
    case False{}:
      dispatch_10(String.eq(cmd, "emb_recv"), cmd, args, st)

def dispatch_8(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_total_value(st)
    case False{}:
      dispatch_9(String.eq(cmd, "gate"), cmd, args, st)

def dispatch_7(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_send_info(args, st)
    case False{}:
      dispatch_8(String.eq(cmd, "total_value"), cmd, args, st)

def dispatch_6(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_height(args, st)
    case False{}:
      dispatch_7(String.eq(cmd, "send_info"), cmd, args, st)

def dispatch_5(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_bal(args, st)
    case False{}:
      dispatch_6(String.eq(cmd, "height"), cmd, args, st)

def dispatch_4(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_recv(args, st)
    case False{}:
      dispatch_5(String.eq(cmd, "bal"), cmd, args, st)

def dispatch_3(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_confirm(args, st)
    case False{}:
      dispatch_4(String.eq(cmd, "recv"), cmd, args, st)

def dispatch_2(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_send(args, st)
    case False{}:
      dispatch_3(String.eq(cmd, "confirm"), cmd, args, st)

def dispatch_1(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_fund(args, st)
    case False{}:
      dispatch_2(String.eq(cmd, "send"), cmd, args, st)

def dispatch_0(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_reset_all(st)
    case False{}:
      dispatch_1(String.eq(cmd, "fund"), cmd, args, st)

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
