import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Executable differential trace runner for Phase 4B (`rewards`).
# Usage:
#   bend test/bend/rewards/trace.bend "<cmd> <args...>" ...
#   bend test/bend/rewards/trace.bend file <path>
#   bend test/bend/rewards/trace.bend -- --file <path>
# Emits deterministic trace lines for Go `//go:build bendrules` tests.

type TraceState is Data:
  TState{
    ds: M.DelegState,
    terms: List<&2, M.TermRec>,
    cur_terms: M.TermsPair,
    rsys: M.RewardsSys
  }

def empty_state() -> TraceState:
  TState{M.DState{Nil{}, Nil{}}, Nil{}, M.TPair{0n, 0n}, M.empty_rewards_sys()}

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

def parse_cid_step2(is_s: Bool) -> M.ContractId:
  match is_s:
    case True{}:
      M.CSentinel{}
    case False{}:
      M.CStake{}

def parse_cid_step1(is_p: Bool, +s: String) -> M.ContractId:
  match is_p:
    case True{}:
      M.CPillar{}
    case False{}:
      parse_cid_step2(Bool.or(String.eq(s, "sentinel"), String.eq(s, "1")))

def parse_cid(+s: String) -> M.ContractId:
  parse_cid_step1(Bool.or(String.eq(s, "pillar"), String.eq(s, "0")), s)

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

def parse_maybe_nat_go(is_none: Bool, s: String) -> Maybe<&2, Nat>:
  match is_none:
    case True{}:
      None{}
    case False{}:
      Some{parse_nat(s)}

def parse_maybe_nat(+s: String) -> Maybe<&2, Nat>:
  parse_maybe_nat_go(Bool.or(String.eq(s, "none"), Bool.or(String.eq(s, "-"), String.is_empty(s))), s)

def parse_dacct_item(parts: List<&2, String>) -> List<&2, M.DelegAcct>:
  match parts:
    case as_s <> zs <> ds <> Nil{}:
      [M.DAcct{parse_nat(as_s), parse_nat(zs), parse_maybe_nat(ds)}]
    case _:
      Nil{}

def parse_dacct_items(items: List<&2, String>) -> List<&2, M.DelegAcct>:
  match items:
    case Nil{}:
      Nil{}
    case it <> rest:
      List.append(&2, M.DelegAcct, parse_dacct_item(String.split(it, ':')), parse_dacct_items(rest))

def parse_dacct_csv_go(is_empty: Bool, s: String) -> List<&2, M.DelegAcct>:
  match is_empty:
    case True{}:
      Nil{}
    case False{}:
      parse_dacct_items(String.split(s, ','))

def parse_dacct_csv(+s: String) -> List<&2, M.DelegAcct>:
  parse_dacct_csv_go(Bool.or(String.is_empty(s), String.eq(s, "-")), s)

def parse_plus_nats_go(is_empty: Bool, s: String) -> List<&2, Nat>:
  match is_empty:
    case True{}:
      Nil{}
    case False{}:
      parse_nat_items(String.split(s, '+'))

def parse_plus_nats(+s: String) -> List<&2, Nat>:
  parse_plus_nats_go(Bool.or(String.is_empty(s), String.eq(s, "-")), s)

def parse_brow_item(parts: List<&2, String>) -> List<&2, M.BackerEpochRow>:
  match parts:
    case bks <> wss <> Nil{}:
      [M.BRow{parse_nat(bks), parse_plus_nats(wss)}]
    case _:
      Nil{}

def parse_brow_items(items: List<&2, String>) -> List<&2, M.BackerEpochRow>:
  match items:
    case Nil{}:
      Nil{}
    case it <> rest:
      List.append(&2, M.BackerEpochRow, parse_brow_item(String.split(it, ':')), parse_brow_items(rest))

def parse_brow_csv_go(is_empty: Bool, s: String) -> List<&2, M.BackerEpochRow>:
  match is_empty:
    case True{}:
      Nil{}
    case False{}:
      parse_brow_items(String.split(s, ','))

def parse_brow_csv(+s: String) -> List<&2, M.BackerEpochRow>:
  parse_brow_csv_go(Bool.or(String.is_empty(s), String.eq(s, "-")), s)

def show_terms_pair(tp: M.TermsPair) -> String:
  match tp:
    case M.TPair{gb, gd}:
      "gb=" ++ Nat.show(gb) ++ " gd=" ++ Nat.show(gd)

# =============================================================================
# Command Evaluators
# =============================================================================

def eval_reset_all(st: TraceState) -> String & TraceState:
  ("reset_all ok", empty_state())

# Subsystem 1: Emissions & Pool Shares

def eval_emit_znn(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case es <> Nil{}:
      ("emit_znn " ++ Nat.show(M.znn_epoch_units(parse_nat(es))), st)
    case _:
      ("err emit_znn", st)

def eval_emit_qsr(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case es <> Nil{}:
      ("emit_qsr " ++ Nat.show(M.qsr_epoch_units(parse_nat(es))), st)
    case _:
      ("err emit_qsr", st)

def eval_znn_pools(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case zs <> ms <> Nil{}:
      +z = parse_nat(zs)
      +m = parse_nat(ms)
      out = "znn_pools prod=" ++ Nat.show(M.znn_pillar_prod_pool(z))
        ++ " deleg=" ++ Nat.show(M.znn_pillar_deleg_pool(z))
        ++ " sent=" ++ Nat.show(M.znn_sentinel_pool(z))
        ++ " liq=" ++ Nat.show(M.znn_liquidity_pool(z))
        ++ " pm=" ++ Nat.show(M.pillar_prod_per_mom(z, m))
        ++ " dm=" ++ Nat.show(M.pillar_deleg_per_mom(z, m))
      (out, st)
    case _:
      ("err znn_pools", st)

def eval_qsr_pools(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case qs <> Nil{}:
      +q = parse_nat(qs)
      out = "qsr_pools sent=" ++ Nat.show(M.qsr_sentinel_pool(q))
        ++ " liq=" ++ Nat.show(M.qsr_liquidity_pool(q))
        ++ " stake=" ++ Nat.show(M.qsr_stake_pool(q))
      (out, st)
    case _:
      ("err qsr_pools", st)

# Subsystem 2: Zero-Lock Delegation & 288-Tick Snapshot

def eval_deleg_init(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case acs <> sns <> Nil{}:
      match st:
        case TState{_, ts, ct, rs}:
          +live = parse_dacct_csv(acs)
          snap = parse_brow_csv(sns)
          out = "deleg_init sup=" ++ Nat.show(M.total_znn_supply(live))
            ++ " del=" ++ Nat.show(M.total_delegated_weight(live))
          (out, TState{M.DState{live, snap}, ts, ct, rs})
    case _:
      ("err deleg_init", st)

def eval_deleg_set(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> ps <> Nil{}:
      match st:
        case TState{M.DState{live, snap}, ts, ct, rs}:
          +a = parse_nat(as_s)
          +p = parse_nat(ps)
          +live1 = M.delegate_acct(live, a, p)
          out = "deleg_set bal=" ++ Nat.show(M.acct_bal(live1, a))
            ++ " del=" ++ Nat.show(M.total_delegated_weight(live1))
            ++ " pw=" ++ Nat.show(M.pillar_deleg_weight(live1, p))
          (out, TState{M.DState{live1, snap}, ts, ct, rs})
    case _:
      ("err deleg_set", st)

def eval_deleg_undel(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> bks <> nts <> Nil{}:
      match st:
        case TState{ds, ts, ct, rs}:
          +a = parse_nat(as_s)
          +ds1 = M.ds_undelegate(ds, a)
          +live1 = M.ds_live(ds1)
          out = "deleg_undel bal=" ++ Nat.show(M.acct_bal(live1, a))
            ++ " del=" ++ Nat.show(M.total_delegated_weight(live1))
            ++ " snap_avg=" ++ Nat.show(M.snap_backer_avg(M.ds_snap(ds1), parse_nat(bks), parse_nat(nts)))
          (out, TState{ds1, ts, ct, rs})
    case _:
      ("err deleg_undel", st)

def eval_deleg_q(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case as_s <> ps <> Nil{}:
      match st:
        case TState{M.DState{+live, snap}, ts, ct, rs}:
          out = "deleg_q bal=" ++ Nat.show(M.acct_bal(live, parse_nat(as_s)))
            ++ " pw=" ++ Nat.show(M.pillar_deleg_weight(live, parse_nat(ps)))
            ++ " del=" ++ Nat.show(M.total_delegated_weight(live))
            ++ " sup=" ++ Nat.show(M.total_znn_supply(live))
          (out, TState{M.DState{live, snap}, ts, ct, rs})
    case _:
      ("err deleg_q", st)

# Subsystem 3: EpochRewardTermsSpork

def eval_terms_reset(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case gbs <> gds <> Nil{}:
      match st:
        case TState{ds, _, _, rs}:
          ("terms_reset ok", TState{ds, Nil{}, M.TPair{parse_nat(gbs), parse_nat(gds)}, rs})
    case _:
      ("err terms_reset", st)

def eval_terms_upd(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case sps <> gbs <> gds <> ces <> ues <> Nil{}:
      match st:
        case TState{ds, ts, ct, rs}:
          +new_t = {M.TPair{parse_nat(gbs), parse_nat(gds)} : M.TermsPair}
          +ts1 = M.update_pillar_terms(parse_bool(sps), ts, ct, new_t, parse_nat(ces), parse_nat(ues))
          out = "terms_upd len=" ++ Nat.show(List.length(&2, M.TermRec, ts1))
            ++ " sorted=" ++ show_bool(M.terms_strictly_sorted(ts1))
          (out, TState{ds, ts1, new_t, rs})
    case _:
      ("err terms_upd", st)

def eval_terms_res(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case sps <> tes <> Nil{}:
      match st:
        case TState{ds, +ts, +ct, rs}:
          r = M.resolve_terms(parse_bool(sps), ts, ct, parse_nat(tes))
          ("terms_res " ++ show_terms_pair(r), TState{ds, ts, ct, rs})
    case _:
      ("err terms_res", st)

def eval_terms_prune(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case tes <> Nil{}:
      match st:
        case TState{ds, ts, ct, rs}:
          +ts1 = M.prune_terms_for_epoch(ts, parse_nat(tes))
          out = "terms_prune len=" ++ Nat.show(List.length(&2, M.TermRec, ts1))
            ++ " sorted=" ++ show_bool(M.terms_strictly_sorted(ts1))
          (out, TState{ds, ts1, ct, rs})
    case _:
      ("err terms_prune", st)

def eval_terms_valid(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case gbs <> gds <> Nil{}:
      ok = M.valid_terms(M.TPair{parse_nat(gbs), parse_nat(gds)})
      ("terms_valid " ++ show_bool(ok), st)
    case _:
      ("err terms_valid", st)

# Subsystem 4: Pillar Two-Pool Split & Zero-Backer Fallback

def eval_pillar_rew(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case pms <> dms <> prs <> ex_s <> wps <> bes <> wts <> Nil{}:
      +prod = parse_nat(prs)
      +exp_n = parse_nat(ex_s)
      br = M.pillar_block_reward(parse_nat(pms), prod, exp_n)
      dr = M.pillar_deleg_reward(parse_nat(dms), prod, exp_n, parse_nat(wps), parse_nat(bes), parse_nat(wts))
      ("pillar_rew br=" ++ Nat.show(br) ++ " dr=" ++ Nat.show(dr), st)
    case _:
      ("err pillar_rew", st)

def eval_pillar_split(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case brs <> drs <> gbs <> gds <> tws <> wss <> Nil{}:
      +br = parse_nat(brs)
      +dr = parse_nat(drs)
      +gb = parse_nat(gbs)
      +gd = parse_nat(gds)
      tg = M.pillar_to_give(br, dr, gb, gd)
      +r = M.pillar_split(br, dr, gb, gd, parse_nat(tws), parse_nat_csv(wss))
      +bs = M.psplit_backers(r)
      out = "pillar_split owner=" ++ Nat.show(M.psplit_owner(r))
        ++ " tg=" ++ Nat.show(tg)
        ++ " bsum=" ++ Nat.show(M.sum_nats(bs))
        ++ " backers=" ++ show_nat_csv(bs)
      (out, st)
    case _:
      ("err pillar_split", st)

# Subsystem 5: Sentinel Strict > 90% & Distribution

def eval_sent_elig(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ds <> ss <> es <> Nil{}:
      ok = M.sentinel_uptime_eligible(parse_nat(ds), parse_nat(ss), parse_nat(es))
      ("sent_elig " ++ show_bool(ok), st)
    case _:
      ("err sent_elig", st)

def eval_sent_dist(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case zs <> qs <> cs <> Nil{}:
      +r = M.sentinel_distribute(parse_nat(zs), parse_nat(qs), parse_nat(cs))
      ("sent_dist z=" ++ Nat.show(M.sshare_znn(r)) ++ " q=" ++ Nat.show(M.sshare_qsr(r)), st)
    case _:
      ("err sent_dist", st)

def eval_sent_reg(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ex_s <> zs <> rqs <> Nil{}:
      ok = M.sentinel_register_allowed(parse_bool(ex_s), parse_nat(zs), parse_nat(rqs))
      ("sent_reg " ++ show_bool(ok), st)
    case _:
      ("err sent_reg", st)

# Subsystem 6: Stake Weighting & QSR Distribution & Pruning

def eval_stake_wt(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ams <> ms <> Nil{}:
      w = M.stake_weighted_amount(parse_nat(ams), parse_nat(ms))
      ("stake_wt " ++ Nat.show(w), st)
    case _:
      ("err stake_wt", st)

def eval_stake_ew(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case ws <> sts <> rvs <> ses <> ees <> Nil{}:
      ew = M.stake_entry_epoch_weight(parse_nat(ws), parse_nat(sts), parse_nat(rvs), parse_nat(ses), parse_nat(ees))
      ("stake_ew " ++ Nat.show(ew), st)
    case _:
      ("err stake_ew", st)

def eval_stake_dist(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case qs <> sws <> wss <> Nil{}:
      +res = M.stake_distribute(parse_nat(qs), parse_nat_csv(wss), parse_nat(sws))
      ("stake_dist sum=" ++ Nat.show(M.sum_nats(res)) ++ " shares=" ++ show_nat_csv(res), st)
    case _:
      ("err stake_dist", st)

def eval_stake_prune(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case rvs <> ees <> dps <> szs <> Nil{}:
      ok = M.stake_should_prune_rev(parse_nat(rvs), parse_nat(ees), parse_bool(dps), parse_bool(szs))
      ("stake_prune " ++ show_bool(ok), st)
    case _:
      ("err stake_prune", st)

# Subsystem 7: MaxRewardEpochsPerCall = 50 Cap & Delays

def eval_upd_chk(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case lhs <> fhs <> gs <> fts <> ets <> ds <> Nil{}:
      ho = M.update_height_due(parse_nat(lhs), parse_nat(fhs), parse_nat(gs))
      eo = M.epoch_due(parse_nat(fts), parse_nat(ets), parse_nat(ds))
      ("upd_chk h=" ++ show_bool(ho) ++ " e=" ++ show_bool(eo), st)
    case _:
      ("err upd_chk", st)

def eval_upd_cap(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case lps <> dps <> pls <> dues <> Nil{}:
      +lp = parse_nat(lps)
      +dp = parse_bool(dps)
      +pl = parse_nat(pls)
      +due = parse_nat(dues)
      s = M.epochs_settled_in_call(dp, pl, due)
      n = M.next_last_epoch_after_call(lp, dp, pl, due)
      ("upd_cap settled=" ++ Nat.show(s) ++ " next=" ++ Nat.show(n), st)
    case _:
      ("err upd_cap", st)

# Subsystem 8: Isolated Per-Contract CollectReward & History

def eval_rew_add(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case cids <> eps <> as_s <> zs <> qs <> Nil{}:
      match st:
        case TState{ds, ts, ct, rs}:
          +cid = parse_cid(cids)
          +ep = parse_nat(eps)
          +a = parse_nat(as_s)
          +rs1 = M.add_reward(rs, cid, ep, a, parse_nat(zs), parse_nat(qs))
          +led = M.get_ledger(rs1, cid)
          +deps = M.led_deps(led)
          +hist = M.led_hist(led)
          out = "rew_add has=" ++ show_bool(M.dep_has(deps, a))
            ++ " z=" ++ Nat.show(M.dep_get_znn(deps, a))
            ++ " q=" ++ Nat.show(M.dep_get_qsr(deps, a))
            ++ " hz=" ++ Nat.show(M.hist_get_znn(hist, a, ep))
            ++ " hq=" ++ Nat.show(M.hist_get_qsr(hist, a, ep))
          (out, TState{ds, ts, ct, rs1})
    case _:
      ("err rew_add", st)

def eval_rew_col(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case cids <> as_s <> Nil{}:
      match st:
        case TState{ds, ts, ct, rs}:
          +cid = parse_cid(cids)
          +a = parse_nat(as_s)
          +res = M.collect_reward(rs, cid, a)
          +rs1 = M.cres_sys(res)
          +deps = M.led_deps(M.get_ledger(rs1, cid))
          out = "rew_col ok=" ++ show_bool(M.cres_ok(res))
            ++ " z=" ++ Nat.show(M.cres_znn(res))
            ++ " q=" ++ Nat.show(M.cres_qsr(res))
            ++ " rem_z=" ++ Nat.show(M.dep_get_znn(deps, a))
            ++ " rem_q=" ++ Nat.show(M.dep_get_qsr(deps, a))
          (out, TState{ds, ts, ct, rs1})
    case _:
      ("err rew_col", st)

def eval_rew_q(args: List<&2, String>, st: TraceState) -> String & TraceState:
  match args:
    case cids <> eps <> as_s <> Nil{}:
      match st:
        case TState{ds, ts, ct, +rs}:
          +cid = parse_cid(cids)
          +ep = parse_nat(eps)
          +a = parse_nat(as_s)
          +led = M.get_ledger(rs, cid)
          +deps = M.led_deps(led)
          +hist = M.led_hist(led)
          out = "rew_q has=" ++ show_bool(M.dep_has(deps, a))
            ++ " z=" ++ Nat.show(M.dep_get_znn(deps, a))
            ++ " q=" ++ Nat.show(M.dep_get_qsr(deps, a))
            ++ " hz=" ++ Nat.show(M.hist_get_znn(hist, a, ep))
            ++ " hq=" ++ Nat.show(M.hist_get_qsr(hist, a, ep))
            ++ " tot_z=" ++ Nat.show(M.dep_total_znn(deps))
            ++ " tot_q=" ++ Nat.show(M.dep_total_qsr(deps))
          (out, TState{ds, ts, ct, rs})
    case _:
      ("err rew_q", st)

# =============================================================================
# Command Dispatch (total, no match on computed values)
# =============================================================================

def dispatch_27(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_rew_q(args, st)
    case False{}:
      ("err unknown:" ++ cmd, st)

def dispatch_26(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_rew_col(args, st)
    case False{}:
      dispatch_27(String.eq(cmd, "rew_q"), cmd, args, st)

def dispatch_25(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_rew_add(args, st)
    case False{}:
      dispatch_26(String.eq(cmd, "rew_col"), cmd, args, st)

def dispatch_24(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_upd_cap(args, st)
    case False{}:
      dispatch_25(String.eq(cmd, "rew_add"), cmd, args, st)

def dispatch_23(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_upd_chk(args, st)
    case False{}:
      dispatch_24(String.eq(cmd, "upd_cap"), cmd, args, st)

def dispatch_22(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_stake_prune(args, st)
    case False{}:
      dispatch_23(String.eq(cmd, "upd_chk"), cmd, args, st)

def dispatch_21(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_stake_dist(args, st)
    case False{}:
      dispatch_22(String.eq(cmd, "stake_prune"), cmd, args, st)

def dispatch_20(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_stake_ew(args, st)
    case False{}:
      dispatch_21(String.eq(cmd, "stake_dist"), cmd, args, st)

def dispatch_19(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_stake_wt(args, st)
    case False{}:
      dispatch_20(String.eq(cmd, "stake_ew"), cmd, args, st)

def dispatch_18(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_sent_reg(args, st)
    case False{}:
      dispatch_19(String.eq(cmd, "stake_wt"), cmd, args, st)

def dispatch_17(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_sent_dist(args, st)
    case False{}:
      dispatch_18(String.eq(cmd, "sent_reg"), cmd, args, st)

def dispatch_16(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_sent_elig(args, st)
    case False{}:
      dispatch_17(String.eq(cmd, "sent_dist"), cmd, args, st)

def dispatch_15(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pillar_split(args, st)
    case False{}:
      dispatch_16(String.eq(cmd, "sent_elig"), cmd, args, st)

def dispatch_14(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_pillar_rew(args, st)
    case False{}:
      dispatch_15(String.eq(cmd, "pillar_split"), cmd, args, st)

def dispatch_13(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_terms_valid(args, st)
    case False{}:
      dispatch_14(String.eq(cmd, "pillar_rew"), cmd, args, st)

def dispatch_12(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_terms_prune(args, st)
    case False{}:
      dispatch_13(String.eq(cmd, "terms_valid"), cmd, args, st)

def dispatch_11(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_terms_res(args, st)
    case False{}:
      dispatch_12(String.eq(cmd, "terms_prune"), cmd, args, st)

def dispatch_10(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_terms_upd(args, st)
    case False{}:
      dispatch_11(String.eq(cmd, "terms_res"), cmd, args, st)

def dispatch_9(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_terms_reset(args, st)
    case False{}:
      dispatch_10(String.eq(cmd, "terms_upd"), cmd, args, st)

def dispatch_8(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_deleg_q(args, st)
    case False{}:
      dispatch_9(String.eq(cmd, "terms_reset"), cmd, args, st)

def dispatch_7(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_deleg_undel(args, st)
    case False{}:
      dispatch_8(String.eq(cmd, "deleg_q"), cmd, args, st)

def dispatch_6(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_deleg_set(args, st)
    case False{}:
      dispatch_7(String.eq(cmd, "deleg_undel"), cmd, args, st)

def dispatch_5(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_deleg_init(args, st)
    case False{}:
      dispatch_6(String.eq(cmd, "deleg_set"), cmd, args, st)

def dispatch_4(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_qsr_pools(args, st)
    case False{}:
      dispatch_5(String.eq(cmd, "deleg_init"), cmd, args, st)

def dispatch_3(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_znn_pools(args, st)
    case False{}:
      dispatch_4(String.eq(cmd, "qsr_pools"), cmd, args, st)

def dispatch_2(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_emit_qsr(args, st)
    case False{}:
      dispatch_3(String.eq(cmd, "znn_pools"), cmd, args, st)

def dispatch_1(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_emit_znn(args, st)
    case False{}:
      dispatch_2(String.eq(cmd, "emit_qsr"), cmd, args, st)

def dispatch_0(hit: Bool, +cmd: String, args: List<&2, String>, st: TraceState) -> String & TraceState:
  match hit:
    case True{}:
      eval_reset_all(st)
    case False{}:
      dispatch_1(String.eq(cmd, "emit_znn"), cmd, args, st)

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
