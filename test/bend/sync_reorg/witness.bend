import Base
import ./model.bend as M

# Concrete witnesses for all 12 witnessed mutants of Phase 6 (`sync_reorg`).
# Evaluates to True{} on the clean model and flips to False{} on every mutant.

def mk_nat_chain(+n: Nat) -> List<&2, Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+np:
      (1n+np) <> mk_nat_chain(np)

def mk_valid_side(+n: Nat) -> List<&2, M.SideBlock>:
  match n:
    case 0n:
      Nil{}
    case 1n+np:
      M.SBlk{1n+np, True{}, 0n} <> mk_valid_side(np)

# 1. parallel-aborts-crypto-before-context
def w_01() -> Bool:
  +batch = {[M.MItem{False{}, False{}, True{}, True{}, True{}}] : List<&2, M.MomItem>}
  +vp = M.verify_batch_parallel(batch)
  vs = M.verify_batch_serial(batch)
  Bool.and(M.verify_res_eq(vp, vs), M.verify_err_eq(M.vres_err(vp), M.VErrContext{}))

# 2. parallel-skips-pow-verdict
def w_02() -> Bool:
  +batch = {[M.MItem{True{}, True{}, True{}, False{}, True{}}] : List<&2, M.MomItem>}
  +vp = M.verify_batch_parallel(batch)
  vs = M.verify_batch_serial(batch)
  Bool.and(M.verify_res_eq(vp, vs), M.verify_err_eq(M.vres_err(vp), M.VErrPoW{}))

# 3. reorg-allows-depth-31
def w_03() -> Bool:
  sc0 = {M.SChain{mk_nat_chain(31n), Nil{}, 0n} : M.SyncChain}
  r = M.reorg_import(sc0, 0n, mk_valid_side(32n), 7n)
  Bool.and(Bool.not(M.rstatus_ok(M.rres_status(r))), Nat.is_eq(M.effective_reorg_cap(31n, 0n), 30n))

# 4. reorg-allows-equal-height
def w_04() -> Bool:
  sc0 = {M.SChain{[2n, 1n], Nil{}, 0n} : M.SyncChain}
  r = M.reorg_import(sc0, 1n, [M.SBlk{3n, True{}, 0n}], 7n)
  Bool.not(M.rstatus_ok(M.rres_status(r)))

# 5. reorg-failed-side-forgets-mempool-restore
def w_05() -> Bool:
  sc0 = {M.SChain{[2n, 1n], [10n, 20n], 0n} : M.SyncChain}
  +r = M.reorg_import(sc0, 1n, [M.SBlk{3n, True{}, 10n}, M.SBlk{4n, False{}, 20n}], 7n)
  Bool.and(Bool.not(M.rstatus_ok(M.rres_status(r))), M.nat_list_mem(M.schain_mempool(M.rres_chain(r)), 10n))

# 6. reorg-failed-side-keeps-partial-chain
def w_06() -> Bool:
  sc0 = {M.SChain{[20n, 10n], [1n], 0n} : M.SyncChain}
  +r = M.reorg_import(sc0, 0n, [M.SBlk{99n, True{}, 1n}, M.SBlk{100n, True{}, 2n}, M.SBlk{101n, False{}, 3n}], 7n)
  +ch = M.schain_canonical(M.rres_chain(r))
  Bool.and(M.nat_list_mem(ch, 20n), Bool.not(M.nat_list_mem(ch, 99n)))

# 7. reorg-ignores-finality-watermark
def w_07() -> Bool:
  sc0 = {M.SChain{[3n, 2n, 1n], Nil{}, 2n} : M.SyncChain}
  r = M.reorg_import(sc0, 1n, [M.SBlk{4n, True{}, 0n}, M.SBlk{5n, True{}, 0n}, M.SBlk{6n, True{}, 0n}], 7n)
  Bool.and(Bool.not(M.rstatus_ok(M.rres_status(r))), Nat.is_eq(M.effective_reorg_cap(3n, 2n), 1n))

# 8. side-invalid-skips-origin-quarantine
def w_08() -> Bool:
  +qs1 = M.quarantine_on_reorg_res([3n], M.RRes{M.ReorgErrSideInvalid{7n}, M.SChain{Nil{}, Nil{}, 0n}})
  Bool.and(M.nat_list_mem(qs1, 7n), Bool.not(M.nat_list_mem(qs1, 8n)))

# 9. batch-rejected-keeps-session-origin
def w_09() -> Bool:
  +cs1 = M.drop_on_batch_rejected([5n, 7n, 9n], M.VRes{0n, M.VErrHash{}}, 7n)
  Bool.and(Bool.not(M.nat_list_mem(cs1, 7n)), M.nat_list_mem(cs1, 9n))

# 10. budget-miss-cost-is-1-not-8
def w_10() -> Bool:
  Bool.and(Nat.is_eq(M.budget_cost(2n, 3n), 26n), Bool.not(M.bres_allowed(M.budget_charge(0n, 2n, 3n, 20n))))

# 11. budget-burst-disconnect-disabled
def w_11() -> Bool:
  +r = M.budget_charge(10n, 5n, 2n, 20n)
  Bool.and(Bool.not(M.bres_allowed(r)), Nat.is_eq(M.bres_debt(r), 20n))

# 12. peerdb-evicts-established-before-newcomer
def w_12() -> Bool:
  e1 = {M.PRec{1n, 9n, 0n, 1n} : M.PeerRec}
  e2 = {M.PRec{2n, 9n, 0n, 2n} : M.PeerRec}
  n1 = {M.PRec{3n, 5n, 14n, 15n} : M.PeerRec}
  v = M.peerdb_select_victim(e1, [e2, n1], 16n, 8n)
  Nat.is_eq(M.prec_id(v), 3n)

def main() -> Bool:
  Bool.and(w_01(),
  Bool.and(w_02(),
  Bool.and(w_03(),
  Bool.and(w_04(),
  Bool.and(w_05(),
  Bool.and(w_06(),
  Bool.and(w_07(),
  Bool.and(w_08(),
  Bool.and(w_09(),
  Bool.and(w_10(),
  Bool.and(w_11(),
           w_12())))))))))))
