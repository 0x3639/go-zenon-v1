import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Executable differential trace runner for Phase 1A-1E Post-Quantum Consensus (`pq_consensus`).
# Usage:
#   bend test/bend/pq_consensus/trace.bend "<cmd> <args...>" ...
#   bend test/bend/pq_consensus/trace.bend file <path>
#   bend test/bend/pq_consensus/trace.bend -- --file <path>
# Emits deterministic trace lines for Go `//go:build bendrules` tests.

type TraceState is Data:
  TState{
    pillars: List<&2, M.PillarEntry>,
    auth: M.AuthRec
  }

def init_auth() -> M.AuthRec:
  M.ARec{0n, 0n, 0n, 0n, 0n, 0n}

def empty_state() -> TraceState:
  TState{Nil{}, init_auth()}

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

# =============================================================================
# Command Evaluators
# =============================================================================

def eval_reset_all(_st: TraceState) -> String & TraceState:
  ("reset_all ok", empty_state())

def eval_bound(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case a1s <> a2s <> d1s <> d2s <> p1s <> p2s <> ms <> Nil{}:
      +m = parse_nat(ms)
      eq = M.bound_preimage_eq(
        M.bound_preimage(parse_nat(a1s), parse_nat(d1s), parse_nat(p1s), m),
        M.bound_preimage(parse_nat(a2s), parse_nat(d2s), parse_nat(p2s), m))
      ("bound eq=" ++ show_bool(eq), st)
    case _:
      ("err bound", st)

def eval_wplasma(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case v2s <> embs <> algs <> hpks <> heqs <> stks <> Nil{}:
      +alg = parse_nat(algs)
      +stkb = parse_nat(stks)
      tot = M.total_witness_bytes(alg, parse_bool(hpks), parse_bool(heqs), stkb)
      wp = M.witness_plasma(parse_bool(v2s), parse_bool(embs), alg, Nat.is_lt(0n, stkb), tot)
      ("wplasma " ++ Nat.show(wp), st)
    case _:
      ("err wplasma", st)

def eval_sporkmask(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case p0s <> srs <> pqas <> mahis <> zenos <> btcs <> suns <> Nil{}:
      +nm = M.normalize_pq_mask(M.PQMask{
        parse_nat(p0s), parse_bool(srs), parse_bool(pqas),
        parse_bool(mahis), parse_bool(zenos), parse_bool(btcs), parse_bool(suns)})
      out = "sporkmask p0=" ++ Nat.show(M.pq_phase0_bits(nm))
        ++ " sr=" ++ show_bool(M.pq_state_root(nm))
        ++ " pqa=" ++ show_bool(M.pq_accounts_bit(nm))
        ++ " mahi=" ++ show_bool(M.pq_mahi_bit(nm))
        ++ " zeno=" ++ show_bool(M.pq_zeno_bit(nm))
        ++ " btc=" ++ show_bool(M.pq_btc_bit(nm))
        ++ " sunset=" ++ show_bool(M.pq_sunset_bit(nm))
      (out, st)
    case _:
      ("err sporkmask", st)

def eval_sunset(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ens <> hss <> his <> mas <> algs <> Nil{}:
      ok = M.admit_alg_at_h_inc(
        parse_bool(ens), parse_nat(hss), parse_nat(his), parse_nat(mas), False{}, parse_nat(algs))
      ("sunset ok=" ++ show_bool(ok), st)
    case ens <> hss <> his <> mas <> upgs <> algs <> Nil{}:
      ok = M.admit_alg_at_h_inc(
        parse_bool(ens), parse_nat(hss), parse_nat(his), parse_nat(mas), parse_bool(upgs), parse_nat(algs))
      ("sunset ok=" ++ show_bool(ok), st)
    case _:
      ("err sunset", st)

def eval_pillar_reg(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case nids <> sts <> Nil{}:
      match st:
        case TState{ps, auth}:
          +r = M.pillar_register_d0(ps, parse_nat(nids), parse_nat(sts))
          +ps1 = M.pres_pillars(r)
          out = "pillar_reg ok=" ++ show_bool(M.pres_ok(r))
            ++ " uniq=" ++ show_bool(M.unique_active_stakes(ps1))
          (out, TState{ps1, auth})
    case _:
      ("err pillar_reg", st)

def eval_pillar_rev(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case nids <> Nil{}:
      match st:
        case TState{ps, auth}:
          +ps1 = M.pillar_revoke_list(ps, parse_nat(nids))
          out = "pillar_rev uniq=" ++ show_bool(M.unique_active_stakes(ps1))
          (out, TState{ps1, auth})
    case _:
      ("err pillar_rev", st)

def eval_gate_d2(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case suns <> govs <> a2s <> t2s <> a1s <> t1s <> als <> tls <> Nil{}:
      ok = M.can_activate_pq_spork(
        parse_bool(suns), parse_bool(govs),
        parse_nat(a2s), parse_nat(t2s),
        parse_nat(a1s), parse_nat(t1s),
        parse_nat(als), parse_nat(tls))
      ("gate_d2 ok=" ++ show_bool(ok), st)
    case _:
      ("err gate_d2", st)

def eval_smtv1_dom(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case xs <> ys <> Nil{}:
      +x = parse_nat(xs)
      +y = parse_nat(ys)
      eq = M.smt_node_eq(M.smt_leaf_preimage(x, y), M.smt_internal_preimage(x, y))
      ("smtv1_dom eq=" ++ show_bool(eq), st)
    case _:
      ("err smtv1_dom", st)

def eval_smtv1_key(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case scs <> tps <> hsubs <> subs <> Nil{}:
      comm = M.is_smt_v1_committed_key(
        parse_bool(scs), parse_nat(tps), parse_bool(hsubs), parse_nat(subs))
      ("smtv1_key comm=" ++ show_bool(comm), st)
    case _:
      ("err smtv1_key", st)

def eval_auth_rot(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case his <> algs <> keys <> Nil{}:
      match st:
        case TState{ps, auth}:
          +r1 = M.auth_schedule_rotation(parse_nat(his), parse_nat(algs), parse_nat(keys), auth)
          out = "auth_rot nonce=" ++ Nat.show(M.auth_nonce(r1))
            ++ " peff=" ++ Nat.show(M.auth_pending_eff_h(r1))
          (out, TState{ps, r1})
    case _:
      ("err auth_rot", st)

def eval_auth_q(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case hqs <> Nil{}:
      match st:
        case TState{ps, +auth}:
          +eff = M.auth_effective_at(parse_nat(hqs), auth)
          out = "auth_q alg=" ++ Nat.show(M.auth_active_alg(eff))
            ++ " key=" ++ Nat.show(M.auth_active_key(eff))
            ++ " peff=" ++ Nat.show(M.auth_pending_eff_h(eff))
            ++ " nonce=" ++ Nat.show(M.auth_nonce(eff))
          (out, TState{ps, auth})
    case _:
      ("err auth_q", st)

# =============================================================================
# Command Dispatch Chain
# =============================================================================

def dispatch_11(hit: Bool, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_auth_q(args, st)
    case False{}:
      ("err unknown", st)

def dispatch_10(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_auth_rot(args, st)
    case False{}:
      dispatch_11(String.eq(cmd, "auth_q"), args, st)

def dispatch_9(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_smtv1_key(args, st)
    case False{}:
      dispatch_10(String.eq(cmd, "auth_rot"), cmd, args, st)

def dispatch_8(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_smtv1_dom(args, st)
    case False{}:
      dispatch_9(String.eq(cmd, "smtv1_key"), cmd, args, st)

def dispatch_7(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_gate_d2(args, st)
    case False{}:
      dispatch_8(String.eq(cmd, "smtv1_dom"), cmd, args, st)

def dispatch_6(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pillar_rev(args, st)
    case False{}:
      dispatch_7(String.eq(cmd, "gate_d2"), cmd, args, st)

def dispatch_5(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pillar_reg(args, st)
    case False{}:
      dispatch_6(String.eq(cmd, "pillar_rev"), cmd, args, st)

def dispatch_4(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_sunset(args, st)
    case False{}:
      dispatch_5(String.eq(cmd, "pillar_reg"), cmd, args, st)

def dispatch_3(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_sporkmask(args, st)
    case False{}:
      dispatch_4(String.eq(cmd, "sunset"), cmd, args, st)

def dispatch_2(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_wplasma(args, st)
    case False{}:
      dispatch_3(String.eq(cmd, "sporkmask"), cmd, args, st)

def dispatch_1(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_bound(args, st)
    case False{}:
      dispatch_2(String.eq(cmd, "wplasma"), cmd, args, st)

def dispatch_0(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_reset_all(st)
    case False{}:
      dispatch_1(String.eq(cmd, "bound"), cmd, args, st)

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
