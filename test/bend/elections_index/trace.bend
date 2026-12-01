import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Executable differential trace runner for Phase 3 (`elections_index`).
# Usage:
#   bend test/bend/elections_index/trace.bend "<cmd> <args...>" ...
#   bend test/bend/elections_index/trace.bend file <path>
#   bend test/bend/elections_index/trace.bend -- --file <path>
# Emits deterministic trace lines for Go `//go:build bendrules` tests.

type TraceState is Data:
  TState{
    sys: M.IdxSys,
    pcache: List<&2, M.PointCacheEntry>
  }

def empty_state() -> TraceState:
  TState{M.empty_sys(), Nil{}}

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
# CSV Parsers & Formatters
# =============================================================================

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

def parse_pd_item(parts: List<&2, String>) -> List<&2, M.PillarDeleg>:
  match parts:
    case ns <> ws <> Nil{}:
      [M.PD{parse_nat(ns), parse_nat(ws)}]
    case _:
      Nil{}

def parse_pd_items(items: List<&2, String>) -> List<&2, M.PillarDeleg>:
  match items:
    case Nil{}:
      Nil{}
    case it <> rest:
      List.append(&2, M.PillarDeleg, parse_pd_item(String.split(it, ':')), parse_pd_items(rest))

def parse_pd_csv_go(is_empty: Bool, s: String) -> List<&2, M.PillarDeleg>:
  match is_empty:
    case True{}:
      Nil{}
    case False{}:
      parse_pd_items(String.split(s, ','))

def parse_pd_csv(+s: String) -> List<&2, M.PillarDeleg>:
  parse_pd_csv_go(Bool.or(String.is_empty(s), String.eq(s, "-")), s)

def show_pd_join(xs: List<&2, M.PillarDeleg>) -> String:
  match xs:
    case Nil{}:
      ""
    case M.PD{n, w} <> Nil{}:
      Nat.show(n) ++ ":" ++ Nat.show(w)
    case M.PD{n, w} <> h <> t:
      Nat.show(n) ++ ":" ++ Nat.show(w) ++ "," ++ show_pd_join(h <> t)

def show_pd_csv(xs: List<&2, M.PillarDeleg>) -> String:
  match xs:
    case Nil{}:
      "-"
    case h <> t:
      show_pd_join(h <> t)

def show_pd_names_join(xs: List<&2, M.PillarDeleg>) -> String:
  match xs:
    case Nil{}:
      ""
    case M.PD{n, _} <> Nil{}:
      Nat.show(n)
    case M.PD{n, _} <> h <> t:
      Nat.show(n) ++ "," ++ show_pd_names_join(h <> t)

def show_pd_names(xs: List<&2, M.PillarDeleg>) -> String:
  match xs:
    case Nil{}:
      "-"
    case h <> t:
      show_pd_names_join(h <> t)

def parse_ms_item(parts: List<&2, String>) -> List<&2, M.MomStamp>:
  match parts:
    case hs <> tss <> has <> phs <> Nil{}:
      [M.MStamp{parse_nat(hs), parse_nat(tss), parse_nat(has), parse_nat(phs)}]
    case _:
      Nil{}

def parse_ms_items(items: List<&2, String>) -> List<&2, M.MomStamp>:
  match items:
    case Nil{}:
      Nil{}
    case it <> rest:
      List.append(&2, M.MomStamp, parse_ms_item(String.split(it, ':')), parse_ms_items(rest))

def parse_ms_csv_go(is_empty: Bool, s: String) -> List<&2, M.MomStamp>:
  match is_empty:
    case True{}:
      Nil{}
    case False{}:
      parse_ms_items(String.split(s, ','))

def parse_ms_csv(+s: String) -> List<&2, M.MomStamp>:
  parse_ms_csv_go(Bool.or(String.is_empty(s), String.eq(s, "-")), s)

def parse_point_parts(parts: List<&2, String>) -> M.Point:
  match parts:
    case ps <> es <> exp_s <> fs <> ws <> nps <> Nil{}:
      M.Pt{parse_nat(ps), parse_nat(es), parse_nat(exp_s), parse_nat(fs), parse_nat(ws), parse_nat(nps)}
    case _:
      M.Pt{0n, 0n, 0n, 0n, 0n, 0n}

def parse_point(s: String) -> M.Point:
  parse_point_parts(String.split(s, ':'))

def show_point(pt: M.Point) -> String:
  match pt:
    case M.Pt{p, e, ex, f, w, np}:
      "prev=" ++ Nat.show(p)
        ++ " end=" ++ Nat.show(e)
        ++ " exp=" ++ Nat.show(ex)
        ++ " fact=" ++ Nat.show(f)
        ++ " w=" ++ Nat.show(w)
        ++ " np=" ++ Nat.show(np)

def show_select_res(r: M.SelectRes) -> String:
  match r:
    case M.SelErrEmpty{}:
      "ErrEmpty"
    case M.SelOk{ps}:
      show_pd_names(ps)

def show_maybe_ms(mm: Maybe<&2, M.MomStamp>) -> String:
  match mm:
    case None{}:
      "None"
    case Some{M.MStamp{h, ts, ha, _}}:
      "Some=" ++ Nat.show(h) ++ ":" ++ Nat.show(ts) ++ ":" ++ Nat.show(ha)

def show_maybe_point(mp: Maybe<&2, M.Point>) -> String:
  match mp:
    case None{}:
      "None"
    case Some{pt}:
      show_point(pt)

# =============================================================================
# Command Evaluators
# =============================================================================

def eval_reset_all(st: TraceState) -> String & TraceState:
  ("reset_all ok", empty_state())

# Subsystem 1: Incremental DelegationIndex (stateful)

def eval_idx_reset(st: TraceState) -> String & TraceState:
  match st:
    case TState{_, pc}:
      ("idx_reset ok", TState{M.empty_sys(), pc})

def eval_idx_reg(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ps <> ss <> Nil{}:
      match st:
        case TState{sys, pc}:
          +p = parse_nat(ps)
          +sys1 = M.apply_op(M.OpRegister{p, parse_nat(ss)}, sys)
          out = "idx_reg p=" ++ Nat.show(p)
            ++ " idx=" ++ Nat.show(M.idx_get_weight(M.sys_idx(sys1), p))
            ++ " full=" ++ Nat.show(M.full_scan_weight(M.sys_cs(sys1), p))
          (out, TState{sys1, pc})
    case _:
      ("err idx_reg", st)

def eval_idx_rev(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ps <> Nil{}:
      match st:
        case TState{sys, pc}:
          +p = parse_nat(ps)
          +sys1 = M.apply_op(M.OpRevoke{p}, sys)
          out = "idx_rev p=" ++ Nat.show(p)
            ++ " idx=" ++ Nat.show(M.idx_get_weight(M.sys_idx(sys1), p))
            ++ " full=" ++ Nat.show(M.full_scan_weight(M.sys_cs(sys1), p))
          (out, TState{sys1, pc})
    case _:
      ("err idx_rev", st)

def eval_idx_del(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case bks <> ps <> Nil{}:
      match st:
        case TState{sys, pc}:
          +bk = parse_nat(bks)
          +p = parse_nat(ps)
          +sys1 = M.apply_op(M.OpDelegate{bk, p}, sys)
          out = "idx_del bk=" ++ Nat.show(bk)
            ++ " p=" ++ Nat.show(p)
            ++ " idx=" ++ Nat.show(M.idx_get_weight(M.sys_idx(sys1), p))
            ++ " full=" ++ Nat.show(M.full_scan_weight(M.sys_cs(sys1), p))
          (out, TState{sys1, pc})
    case _:
      ("err idx_del", st)

def eval_idx_undel(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case bks <> Nil{}:
      match st:
        case TState{sys, pc}:
          sys1 = M.apply_op(M.OpUndelegate{parse_nat(bks)}, sys)
          ("idx_undel ok", TState{sys1, pc})
    case _:
      ("err idx_undel", st)

def eval_idx_credit(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> amts <> Nil{}:
      match st:
        case TState{sys, pc}:
          +addr = parse_nat(as_s)
          +sys1 = M.apply_op(M.OpCreditZnn{addr, parse_nat(amts)}, sys)
          out = "idx_credit addr=" ++ Nat.show(addr)
            ++ " bal=" ++ Nat.show(M.bal_get(M.cs_bals(M.sys_cs(sys1)), addr))
          (out, TState{sys1, pc})
    case _:
      ("err idx_credit", st)

def eval_idx_xfer(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case fs <> ts <> amts <> Nil{}:
      match st:
        case TState{sys, pc}:
          +fr = parse_nat(fs)
          +to = parse_nat(ts)
          +sys1 = M.apply_op(M.OpTransferZnn{fr, to, parse_nat(amts)}, sys)
          out = "idx_xfer fb=" ++ Nat.show(M.bal_get(M.cs_bals(M.sys_cs(sys1)), fr))
            ++ " tb=" ++ Nat.show(M.bal_get(M.cs_bals(M.sys_cs(sys1)), to))
          (out, TState{sys1, pc})
    case _:
      ("err idx_xfer", st)

def eval_idx_commit(st: TraceState) -> String & TraceState:
  match st:
    case TState{sys, pc}:
      ("idx_commit ok", TState{M.apply_op(M.OpCommit{}, sys), pc})

def eval_idx_rollback(st: TraceState) -> String & TraceState:
  match st:
    case TState{sys, pc}:
      ("idx_rollback ok", TState{M.apply_op(M.OpRollback{}, sys), pc})

def eval_idx_q(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ps <> Nil{}:
      match st:
        case TState{+sys, pc}:
          +p = parse_nat(ps)
          out = "idx_q idx=" ++ Nat.show(M.idx_get_weight(M.sys_idx(sys), p))
            ++ " full=" ++ Nat.show(M.full_scan_weight(M.sys_cs(sys), p))
          (out, TState{sys, pc})
    case _:
      ("err idx_q", st)

# Subsystem 2: SortPDByWeight

def eval_pd_before(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case n1s <> w1s <> n2s <> w2s <> Nil{}:
      ok = M.pd_before(M.PD{parse_nat(n1s), parse_nat(w1s)}, M.PD{parse_nat(n2s), parse_nat(w2s)})
      ("pd_before " ++ show_bool(ok), st)
    case _:
      ("err pd_before", st)

def eval_sort_pd(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case pds <> Nil{}:
      sorted = M.sort_pd_by_weight(parse_pd_csv(pds))
      ("sort_pd " ++ show_pd_csv(sorted), st)
    case _:
      ("err sort_pd", st)

# Subsystem 3: SelectProducers

def eval_sel_prod(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case tks <> rks <> pds <> pas <> pbs <> pss <> Nil{}:
      r = M.select_producers(
        parse_nat(tks), parse_nat(rks),
        parse_pd_csv(pds),
        parse_nat_csv(pas), parse_nat_csv(pbs), parse_nat_csv(pss))
      ("sel_prod " ++ show_select_res(r), st)
    case _:
      ("err sel_prod", st)

def eval_sel_gb(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case gbs <> us <> Nil{}:
      gb = M.select_build_groupB(parse_pd_csv(gbs), parse_pd_csv(us))
      ("sel_gb " ++ show_pd_csv(gb), st)
    case _:
      ("err sel_gb", st)

def eval_repeat_fill(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ts <> us <> Nil{}:
      res = M.repeat_fill_pd(parse_nat(ts), parse_pd_csv(us), M.PD{0n, 0n})
      ("repeat_fill " ++ show_pd_csv(res), st)
    case _:
      ("err repeat_fill", st)

# Subsystem 4: ProofTime, GetMomentumBeforeTime & On-Grid Slot Verification

def eval_proof_time(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case t0s <> ds <> tks <> Nil{}:
      pt = M.gen_proof_time(parse_nat(t0s), parse_nat(ds), parse_nat(tks))
      ("proof_time " ++ Nat.show(pt), st)
    case _:
      ("err proof_time", st)

def eval_before_time(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case mss <> ts <> Nil{}:
      res = M.get_momentum_before_time(parse_ms_csv(mss), parse_nat(ts))
      ("before_time " ++ show_maybe_ms(res), st)
    case _:
      ("err before_time", st)

def eval_slot_chk(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case t0s <> sds <> ncs <> prs <> tss <> ps <> Nil{}:
      ok = M.verify_slot_timestamp(
        parse_nat(t0s), parse_nat(sds), parse_nat(ncs),
        parse_nat_csv(prs), parse_nat(tss), parse_nat(ps))
      ("slot_chk " ++ show_bool(ok), st)
    case _:
      ("err slot_chk", st)

# Subsystem 5: PeriodPoints, CompoundPoints & Reorg Invalidation

def eval_pp_build(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ehs <> mss <> exp_s <> ws <> Nil{}:
      pt = M.build_period_point(parse_nat(ehs), parse_ms_csv(mss), parse_nat(exp_s), parse_nat(ws))
      ("pp_build " ++ show_point(pt), st)
    case _:
      ("err pp_build", st)

def eval_cp_comb(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case p1s <> p2s <> Nil{}:
      res = M.compound_combine(parse_point(p1s), parse_point(p2s))
      ("cp_comb " ++ show_maybe_point(res), st)
    case _:
      ("err cp_comb", st)

def eval_cp_cache(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case fts <> ets <> ks <> pts <> Nil{}:
      match st:
        case TState{sys, pc}:
          +ft = parse_nat(fts)
          +et = parse_nat(ets)
          +pc1 = M.maybe_cache_point(ft, et, pc, parse_nat(ks), parse_point(pts))
          out = "cp_cache cached=" ++ show_bool(M.should_cache_point(ft, et))
            ++ " len=" ++ Nat.show(List.length(&2, M.PointCacheEntry, pc1))
          (out, TState{sys, pc1})
    case _:
      ("err cp_cache", st)

def eval_cp_avg(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ws <> nps <> mts <> Nil{}:
      avg = M.compound_avg_weight(parse_nat(ws), parse_nat(nps), parse_nat(mts))
      ("cp_avg " ++ Nat.show(avg), st)
    case _:
      ("err cp_avg", st)

def eval_cp_valid(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case fs <> des <> ces <> Nil{}:
      ok = M.db_point_valid(parse_bool(fs), parse_nat(des), parse_nat(ces))
      ("cp_valid " ++ show_bool(ok), st)
    case _:
      ("err cp_valid", st)

# Subsystem 6: FinalityWatermark

def eval_max_reorg(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case mrs <> frs <> fis <> Nil{}:
      eff = M.effective_max_reorg(parse_nat(mrs), parse_nat(frs), parse_nat(fis))
      ("max_reorg " ++ Nat.show(eff), st)
    case _:
      ("err max_reorg", st)

# =============================================================================
# Command Dispatch (total, no match on computed values)
# =============================================================================

def dispatch_24(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_max_reorg(args, st)
    case False{}:
      ("err unknown:" ++ cmd, st)

def dispatch_23(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_cp_valid(args, st)
    case False{}:
      dispatch_24(String.eq(cmd, "max_reorg"), cmd, args, st)

def dispatch_22(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_cp_avg(args, st)
    case False{}:
      dispatch_23(String.eq(cmd, "cp_valid"), cmd, args, st)

def dispatch_21(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_cp_cache(args, st)
    case False{}:
      dispatch_22(String.eq(cmd, "cp_avg"), cmd, args, st)

def dispatch_20(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_cp_comb(args, st)
    case False{}:
      dispatch_21(String.eq(cmd, "cp_cache"), cmd, args, st)

def dispatch_19(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pp_build(args, st)
    case False{}:
      dispatch_20(String.eq(cmd, "cp_comb"), cmd, args, st)

def dispatch_18(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_slot_chk(args, st)
    case False{}:
      dispatch_19(String.eq(cmd, "pp_build"), cmd, args, st)

def dispatch_17(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_before_time(args, st)
    case False{}:
      dispatch_18(String.eq(cmd, "slot_chk"), cmd, args, st)

def dispatch_16(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_proof_time(args, st)
    case False{}:
      dispatch_17(String.eq(cmd, "before_time"), cmd, args, st)

def dispatch_15(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_repeat_fill(args, st)
    case False{}:
      dispatch_16(String.eq(cmd, "proof_time"), cmd, args, st)

def dispatch_14(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_sel_gb(args, st)
    case False{}:
      dispatch_15(String.eq(cmd, "repeat_fill"), cmd, args, st)

def dispatch_13(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_sel_prod(args, st)
    case False{}:
      dispatch_14(String.eq(cmd, "sel_gb"), cmd, args, st)

def dispatch_12(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_sort_pd(args, st)
    case False{}:
      dispatch_13(String.eq(cmd, "sel_prod"), cmd, args, st)

def dispatch_11(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pd_before(args, st)
    case False{}:
      dispatch_12(String.eq(cmd, "sort_pd"), cmd, args, st)

def dispatch_10(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_idx_q(args, st)
    case False{}:
      dispatch_11(String.eq(cmd, "pd_before"), cmd, args, st)

def dispatch_9(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_idx_rollback(st)
    case False{}:
      dispatch_10(String.eq(cmd, "idx_q"), cmd, args, st)

def dispatch_8(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_idx_commit(st)
    case False{}:
      dispatch_9(String.eq(cmd, "idx_rollback"), cmd, args, st)

def dispatch_7(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_idx_xfer(args, st)
    case False{}:
      dispatch_8(String.eq(cmd, "idx_commit"), cmd, args, st)

def dispatch_6(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_idx_credit(args, st)
    case False{}:
      dispatch_7(String.eq(cmd, "idx_xfer"), cmd, args, st)

def dispatch_5(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_idx_undel(args, st)
    case False{}:
      dispatch_6(String.eq(cmd, "idx_credit"), cmd, args, st)

def dispatch_4(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_idx_del(args, st)
    case False{}:
      dispatch_5(String.eq(cmd, "idx_undel"), cmd, args, st)

def dispatch_3(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_idx_rev(args, st)
    case False{}:
      dispatch_4(String.eq(cmd, "idx_del"), cmd, args, st)

def dispatch_2(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_idx_reg(args, st)
    case False{}:
      dispatch_3(String.eq(cmd, "idx_rev"), cmd, args, st)

def dispatch_1(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_idx_reset(st)
    case False{}:
      dispatch_2(String.eq(cmd, "idx_reg"), cmd, args, st)

def dispatch_0(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_reset_all(st)
    case False{}:
      dispatch_1(String.eq(cmd, "idx_reset"), cmd, args, st)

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
