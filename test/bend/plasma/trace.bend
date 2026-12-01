import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Executable differential trace runner for Phase 2A (`plasma`).
# Usage:
#   bend test/bend/plasma/trace.bend "<cmd> <args...>" ...
#   bend test/bend/plasma/trace.bend file <path>
#   bend test/bend/plasma/trace.bend -- --file <path>
# Emits deterministic trace lines for Go `//go:build bendrules` tests.

type TraceState is Data:
  TState{
    fcfg: M.FuseCfg,
    fst: M.FuseState,
    ap: M.AcctPlasma,
    spork: M.SporkRecord
  }

def default_fcfg() -> M.FuseCfg:
  M.FCfg{10n, 100n, 21n, 50n, 36n}

def empty_state() -> TraceState:
  TState{default_fcfg(), M.FState{0n, Nil{}, Nil{}}, M.AP{0n, 0n, 0n}, M.Spork{False{}, 0n}}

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

def show_price_cmp(c: M.PriceCmp) -> String:
  match c:
    case M.PriceHigher{}:
      "Higher"
    case M.PriceSame{}:
      "Same"
    case M.PriceWorse{}:
      "Worse"

def show_cand_addrs_join(cs: List<&2, M.SelCand>) -> String:
  match cs:
    case Nil{}:
      ""
    case M.SC{a, _, _, _} <> Nil{}:
      Nat.show(a)
    case M.SC{a, _, _, _} <> h <> t:
      Nat.show(a) ++ "," ++ show_cand_addrs_join(h <> t)

def show_cand_addrs(cs: List<&2, M.SelCand>) -> String:
  match cs:
    case Nil{}:
      "-"
    case c <> rest:
      show_cand_addrs_join(c <> rest)

# Parsing helpers:
#   Wallets CSV:    "-" or "addr:bal,addr:bal,..."
#   Candidates CSV: "-" or "addr:h:fused:valid,..."

def parse_wallet_item(parts: List<&2, String>) -> List<&2, M.WalletEntry>:
  match parts:
    case as_s <> bs <> Nil{}:
      [M.WE{parse_nat(as_s), parse_nat(bs)}]
    case _:
      Nil{}

def parse_wallet_items(items: List<&2, String>) -> List<&2, M.WalletEntry>:
  match items:
    case Nil{}:
      Nil{}
    case it <> rest:
      List.append(&2, M.WalletEntry, parse_wallet_item(String.split(it, ':')), parse_wallet_items(rest))

def parse_wallet_csv_go(is_empty: Bool, s: String) -> List<&2, M.WalletEntry>:
  match is_empty:
    case True{}:
      Nil{}
    case False{}:
      parse_wallet_items(String.split(s, ','))

def parse_wallet_csv(+s: String) -> List<&2, M.WalletEntry>:
  parse_wallet_csv_go(Bool.or(String.is_empty(s), String.eq(s, "-")), s)

def parse_cand_item(parts: List<&2, String>) -> List<&2, M.SelCand>:
  match parts:
    case as_s <> hs <> fs <> vs <> Nil{}:
      [M.SC{parse_nat(as_s), parse_nat(hs), parse_nat(fs), parse_bool(vs)}]
    case _:
      Nil{}

def parse_cand_items(items: List<&2, String>) -> List<&2, M.SelCand>:
  match items:
    case Nil{}:
      Nil{}
    case it <> rest:
      List.append(&2, M.SelCand, parse_cand_item(String.split(it, ':')), parse_cand_items(rest))

def parse_cand_csv_go(is_empty: Bool, s: String) -> List<&2, M.SelCand>:
  match is_empty:
    case True{}:
      Nil{}
    case False{}:
      parse_cand_items(String.split(s, ','))

def parse_cand_csv(+s: String) -> List<&2, M.SelCand>:
  parse_cand_csv_go(Bool.or(String.is_empty(s), String.eq(s, "-")), s)

# =============================================================================
# Command Evaluators
# =============================================================================

def eval_reset_all(st: TraceState) -> String & TraceState:
  ("reset_all ok", empty_state())

# Stateless PR #346 PoW & PoWPlasma

def eval_pow_u(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ms <> ds <> Nil{}:
      t = M.pow_target_unsigned(parse_nat(ms), parse_nat(ds))
      ("pow_u " ++ Nat.show(t), st)
    case _:
      ("err pow_u", st)

def eval_pow_l(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case hs <> ds <> Nil{}:
      t = M.pow_target_legacy(parse_nat(hs), parse_nat(ds))
      ("pow_l " ++ Nat.show(t), st)
    case _:
      ("err pow_l", st)

def eval_pow_chk(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ss <> dps <> hs <> ds <> vs <> Nil{}:
      ok = M.pow_check(parse_bool(ss), parse_bool(dps), parse_nat(hs), parse_nat(ds), parse_nat(vs))
      ("pow_chk " ++ show_bool(ok), st)
    case _:
      ("err pow_chk", st)

def eval_pow_p(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ds <> dpps <> mps <> Nil{}:
      p = M.pow_plasma(parse_nat(ds), parse_nat(dpps), parse_nat(mps))
      ("pow_p " ++ Nat.show(p), st)
    case _:
      ("err pow_p", st)

# Stateless BasePlasma / PriceValue / ValidPrice / HigherPrice

def eval_base_p(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case es <> bs <> fs <> ds <> pps <> pfs <> pws <> Nil{}:
      +sp = M.compute_base_plasma(
        parse_bool(es), parse_nat(bs), parse_nat(fs), parse_nat(ds),
        parse_nat(pps), parse_nat(pfs), parse_nat(pws))
      ("base_p bf=" ++ Nat.show(M.bs_bf(sp)) ++ " bw=" ++ Nat.show(M.bs_bw(sp)), st)
    case _:
      ("err base_p", st)

def eval_pvalue(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case fs <> pps <> pfs <> pws <> Nil{}:
      pv = M.price_value(parse_nat(fs), parse_nat(pps), parse_nat(pfs), parse_nat(pws))
      ("pvalue " ++ Nat.show(pv), st)
    case _:
      ("err pvalue", st)

def eval_vprice(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case bs <> fs <> pps <> pfs <> pws <> sbs <> sps <> Nil{}:
      ok = M.valid_price(
        parse_nat(bs), parse_nat(fs), parse_nat(pps), parse_nat(pfs),
        parse_nat(pws), parse_nat(sbs), parse_nat(sps))
      ("vprice " ++ show_bool(ok), st)
    case _:
      ("err vprice", st)

def eval_hprice(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case pvas <> bas <> pvbs <> bbs <> Nil{}:
      c = M.higher_price(parse_nat(pvas), parse_nat(bas), parse_nat(pvbs), parse_nat(bbs))
      ("hprice " ++ show_price_cmp(c), st)
    case _:
      ("err hprice", st)

# Stateless Euclidean NextResourcePrice

def eval_nrp(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ps <> us <> ts <> mps <> dns <> mins <> Nil{}:
      np = M.next_resource_price(
        parse_nat(ps), parse_nat(us), parse_nat(ts),
        parse_nat(mps), parse_nat(dns), parse_nat(mins))
      ("nrp " ++ Nat.show(np), st)
    case _:
      ("err nrp", st)

# Stateless PlasmaVariables & FusionPlasma

def eval_pvars(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case min_s <> max_s <> mbs <> fts <> pts <> mps <> dns <> Nil{}:
      ok = M.plasma_vars_valid(
        parse_nat(min_s), parse_nat(max_s), parse_nat(mbs),
        parse_nat(fts), parse_nat(pts), parse_nat(mps), parse_nat(dns))
      ("pvars " ++ show_bool(ok), st)
    case _:
      ("err pvars", st)

def eval_fplasma(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ucs <> ppus <> mus <> qs <> Nil{}:
      cfg = {M.FCfg{parse_nat(ucs), 0n, parse_nat(ppus), parse_nat(mus), 0n} : M.FuseCfg}
      p = M.fused_plasma_for(cfg, parse_nat(qs))
      ("fplasma " ++ Nat.show(p), st)
    case _:
      ("err fplasma", st)

# Stateful QSR Fusion

def eval_fuse_init(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ucs <> mins <> ppus <> mus <> exps <> ws_s <> Nil{}:
      match st:
        case TState{_, _, ap, sp}:
          cfg1 = {M.FCfg{parse_nat(ucs), parse_nat(mins), parse_nat(ppus), parse_nat(mus), parse_nat(exps)} : M.FuseCfg}
          +fst1 = {M.FState{0n, parse_wallet_csv(ws_s), Nil{}} : M.FuseState}
          ("fuse_init tot=" ++ Nat.show(M.total_qsr(fst1)), TState{cfg1, fst1, ap, sp})
    case _:
      ("err fuse_init", st)

def eval_fuse(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case hs <> ids <> ows <> bns <> ams <> Nil{}:
      match st:
        case TState{+cfg, fst, ap, sp}:
          +bn = parse_nat(bns)
          +r = M.fuse(cfg, parse_nat(hs), fst, parse_nat(ids), parse_nat(ows), bn, parse_nat(ams))
          +fst1 = M.fres_state(r)
          out = "fuse ok=" ++ show_bool(M.fres_ok(r))
            ++ " tot=" ++ Nat.show(M.total_qsr(fst1))
            ++ " vault=" ++ Nat.show(M.fs_vault(fst1))
            ++ " ben=" ++ Nat.show(M.beneficiary_fused(M.fs_entries(fst1), bn))
          (out, TState{cfg, fst1, ap, sp})
    case _:
      ("err fuse", st)

def eval_cancel(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case hs <> cs <> ids <> Nil{}:
      match st:
        case TState{cfg, fst, ap, sp}:
          +r = M.cancel_fuse(parse_nat(hs), fst, parse_nat(cs), parse_nat(ids))
          +fst1 = M.fres_state(r)
          out = "cancel ok=" ++ show_bool(M.fres_ok(r))
            ++ " tot=" ++ Nat.show(M.total_qsr(fst1))
            ++ " vault=" ++ Nat.show(M.fs_vault(fst1))
          (out, TState{cfg, fst1, ap, sp})
    case _:
      ("err cancel", st)

def eval_fuse_q(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> bns <> Nil{}:
      match st:
        case TState{cfg, +fst, ap, sp}:
          out = "fuse_q bal=" ++ Nat.show(M.wallet_get(M.fs_wallets(fst), parse_nat(as_s)))
            ++ " ben=" ++ Nat.show(M.beneficiary_fused(M.fs_entries(fst), parse_nat(bns)))
            ++ " tot=" ++ Nat.show(M.total_qsr(fst))
            ++ " vault=" ++ Nat.show(M.fs_vault(fst))
          (out, TState{cfg, fst, ap, sp})
    case _:
      ("err fuse_q", st)

# Stateful Submit / Confirm / Tick & ContentSelector

def eval_ap_init(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case cs <> us <> ps <> Nil{}:
      match st:
        case TState{cfg, fst, _, sp}:
          +ap1 = {M.AP{parse_nat(cs), parse_nat(us), parse_nat(ps)} : M.AcctPlasma}
          out = "ap_init cap=" ++ Nat.show(M.ap_cap(ap1))
            ++ " used=" ++ Nat.show(M.ap_used(ap1))
            ++ " pend=" ++ Nat.show(M.ap_pending(ap1))
          (out, TState{cfg, fst, ap1, sp})
    case _:
      ("err ap_init", st)

def eval_ap_sub(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case fs <> Nil{}:
      match st:
        case TState{cfg, fst, ap, sp}:
          +r = M.submit_plasma(ap, parse_nat(fs))
          +ap1 = M.sres_acct(r)
          out = "ap_sub ok=" ++ show_bool(M.sres_ok(r))
            ++ " used=" ++ Nat.show(M.ap_used(ap1))
            ++ " pend=" ++ Nat.show(M.ap_pending(ap1))
          (out, TState{cfg, fst, ap1, sp})
    case _:
      ("err ap_sub", st)

def eval_ap_conf(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case fs <> Nil{}:
      match st:
        case TState{cfg, fst, ap, sp}:
          +r = M.confirm_stateless(ap, parse_nat(fs))
          +ap1 = M.sres_acct(r)
          out = "ap_conf ok=" ++ show_bool(M.sres_ok(r))
            ++ " used=" ++ Nat.show(M.ap_used(ap1))
            ++ " pend=" ++ Nat.show(M.ap_pending(ap1))
          (out, TState{cfg, fst, ap1, sp})
    case _:
      ("err ap_conf", st)

def eval_ap_tick(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case cs <> Nil{}:
      match st:
        case TState{cfg, fst, ap, sp}:
          +ap1 = M.tick_promote(ap, parse_nat(cs))
          out = "ap_tick used=" ++ Nat.show(M.ap_used(ap1))
            ++ " pend=" ++ Nat.show(M.ap_pending(ap1))
          (out, TState{cfg, fst, ap1, sp})
    case _:
      ("err ap_tick", st)

def eval_sel(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case bs <> cs_s <> Nil{}:
      +so = M.select_blocks(parse_cand_csv(cs_s), Nil{}, parse_nat(bs))
      +sel = M.sout_selected(so)
      out = "sel n=" ++ Nat.show(List.length(&2, M.SelCand, sel))
        ++ " rel=" ++ Nat.show(M.sout_released(so))
        ++ " rem=" ++ Nat.show(M.sout_rem(so))
        ++ " addrs=" ++ show_cand_addrs(sel)
      (out, st)
    case _:
      ("err sel", st)

# Stateful Spork

def eval_spork_reset(st: TraceState) -> String & TraceState:
  match st:
    case TState{cfg, fst, ap, _}:
      ("spork_reset ok", TState{cfg, fst, ap, M.Spork{False{}, 0n}})

def spork_eh(sp: M.SporkRecord) -> Nat:
  match sp:
    case M.Spork{_, eh}:
      eh

def eval_spork_act(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case hs <> Nil{}:
      match st:
        case TState{cfg, fst, ap, sp}:
          +r = M.activate_spork(parse_nat(hs), sp)
          +sp1 = M.ares_rec(r)
          out = "spork_act ok=" ++ show_bool(M.ares_ok(r))
            ++ " eh=" ++ Nat.show(spork_eh(sp1))
          (out, TState{cfg, fst, ap, sp1})
    case _:
      ("err spork_act", st)

def eval_spork_chk(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case qs <> Nil{}:
      match st:
        case TState{cfg, fst, ap, +sp}:
          ("spork_chk " ++ show_bool(M.is_spork_active(parse_nat(qs), sp)), TState{cfg, fst, ap, sp})
    case _:
      ("err spork_chk", st)

# =============================================================================
# Command Dispatch Chain
# =============================================================================

def dispatch_23(hit: Bool, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_spork_chk(args, st)
    case False{}:
      ("err unknown", st)

def dispatch_22(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_spork_act(args, st)
    case False{}:
      dispatch_23(String.eq(cmd, "spork_chk"), args, st)

def dispatch_21(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_spork_reset(st)
    case False{}:
      dispatch_22(String.eq(cmd, "spork_act"), cmd, args, st)

def dispatch_20(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_sel(args, st)
    case False{}:
      dispatch_21(String.eq(cmd, "spork_reset"), cmd, args, st)

def dispatch_19(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_ap_tick(args, st)
    case False{}:
      dispatch_20(String.eq(cmd, "sel"), cmd, args, st)

def dispatch_18(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_ap_conf(args, st)
    case False{}:
      dispatch_19(String.eq(cmd, "ap_tick"), cmd, args, st)

def dispatch_17(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_ap_sub(args, st)
    case False{}:
      dispatch_18(String.eq(cmd, "ap_conf"), cmd, args, st)

def dispatch_16(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_ap_init(args, st)
    case False{}:
      dispatch_17(String.eq(cmd, "ap_sub"), cmd, args, st)

def dispatch_15(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_fuse_q(args, st)
    case False{}:
      dispatch_16(String.eq(cmd, "ap_init"), cmd, args, st)

def dispatch_14(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_cancel(args, st)
    case False{}:
      dispatch_15(String.eq(cmd, "fuse_q"), cmd, args, st)

def dispatch_13(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_fuse(args, st)
    case False{}:
      dispatch_14(String.eq(cmd, "cancel"), cmd, args, st)

def dispatch_12(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_fuse_init(args, st)
    case False{}:
      dispatch_13(String.eq(cmd, "fuse"), cmd, args, st)

def dispatch_11(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_fplasma(args, st)
    case False{}:
      dispatch_12(String.eq(cmd, "fuse_init"), cmd, args, st)

def dispatch_10(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pvars(args, st)
    case False{}:
      dispatch_11(String.eq(cmd, "fplasma"), cmd, args, st)

def dispatch_9(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_nrp(args, st)
    case False{}:
      dispatch_10(String.eq(cmd, "pvars"), cmd, args, st)

def dispatch_8(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_hprice(args, st)
    case False{}:
      dispatch_9(String.eq(cmd, "nrp"), cmd, args, st)

def dispatch_7(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_vprice(args, st)
    case False{}:
      dispatch_8(String.eq(cmd, "hprice"), cmd, args, st)

def dispatch_6(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pvalue(args, st)
    case False{}:
      dispatch_7(String.eq(cmd, "vprice"), cmd, args, st)

def dispatch_5(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_base_p(args, st)
    case False{}:
      dispatch_6(String.eq(cmd, "pvalue"), cmd, args, st)

def dispatch_4(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pow_p(args, st)
    case False{}:
      dispatch_5(String.eq(cmd, "base_p"), cmd, args, st)

def dispatch_3(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pow_chk(args, st)
    case False{}:
      dispatch_4(String.eq(cmd, "pow_p"), cmd, args, st)

def dispatch_2(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pow_l(args, st)
    case False{}:
      dispatch_3(String.eq(cmd, "pow_chk"), cmd, args, st)

def dispatch_1(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pow_u(args, st)
    case False{}:
      dispatch_2(String.eq(cmd, "pow_l"), cmd, args, st)

def dispatch_0(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_reset_all(st)
    case False{}:
      dispatch_1(String.eq(cmd, "pow_u"), cmd, args, st)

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
