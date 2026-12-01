import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Concrete witness checks for all 16 Phase 4A (`ledger`) mutants.
# Every witness evaluates to True{} on the unmutated model and flips to False{}
# when its corresponding mutant is applied to model.bend.

# 1. send-does-not-debit
def w_send_does_not_debit() -> Bool:
  l0 = M.ledger_fund(M.empty_ledger(), 1n, 100n)
  +r = M.ledger_send(l0, 1n, 2n, 40n, 1n)
  +l1 = M.lsr_ledger(r)
  Bool.and(
    M.ledger_status_eq(M.lsr_status(r), M.LOk{}),
    Bool.and(
      Nat.is_eq(M.acct_balance(l1, 1n), 60n),
      Nat.is_eq(M.ledger_total_value(l1), 100n)))

# 2. send-allows-overspend
def w_send_allows_overspend() -> Bool:
  l0 = M.ledger_fund(M.empty_ledger(), 1n, 50n)
  +r = M.ledger_send(l0, 1n, 2n, 80n, 1n)
  Bool.and(
    M.ledger_status_eq(M.lsr_status(r), M.LErrInsufficientBalance{}),
    Nat.is_eq(M.acct_balance(M.lsr_ledger(r), 1n), 50n))

# 3. send-skips-height-contig
def w_send_skips_height_contig() -> Bool:
  l0 = M.ledger_fund(M.empty_ledger(), 1n, 100n)
  +r = M.ledger_send(l0, 1n, 2n, 40n, 2n)
  Bool.and(
    M.ledger_status_eq(M.lsr_status(r), M.LErrHeightContig{}),
    Nat.is_eq(M.acct_height(M.lsr_ledger(r), 1n), 0n))

# 4. send-auto-confirms
def w_send_auto_confirms() -> Bool:
  l0 = M.ledger_fund(M.empty_ledger(), 1n, 100n)
  l1 = M.lsr_ledger(M.ledger_send(l0, 1n, 2n, 40n, 1n))
  M.maybe_send_eq(M.find_send(l1, 0n), Some{M.SRec{0n, 1n, 2n, 40n, False{}, False{}}})

# 5. receive-skips-height-contig
def w_receive_skips_height_contig() -> Bool:
  l0 = M.ledger_fund(M.empty_ledger(), 1n, 100n)
  l1 = M.lsr_ledger(M.ledger_send(l0, 1n, 2n, 40n, 1n))
  l2 = M.confirm_momentum(l1, [0n])
  +r = M.ledger_receive(l2, 2n, 0n, 2n, True{})
  Bool.and(
    M.ledger_status_eq(M.lsr_status(r), M.LErrHeightContig{}),
    Nat.is_eq(M.acct_balance(M.lsr_ledger(r), 2n), 0n))

# 6. receive-allows-unconfirmed
def w_receive_allows_unconfirmed() -> Bool:
  l0 = M.ledger_fund(M.empty_ledger(), 1n, 100n)
  l1 = M.lsr_ledger(M.ledger_send(l0, 1n, 2n, 40n, 1n))
  +r = M.ledger_receive(l1, 2n, 0n, 1n, True{})
  Bool.and(
    M.ledger_status_eq(M.lsr_status(r), M.LErrUnconfirmed{}),
    Nat.is_eq(M.acct_balance(M.lsr_ledger(r), 2n), 0n))

# 7. receive-allows-double-spend
def w_receive_allows_double_spend() -> Bool:
  l0 = M.ledger_fund(M.empty_ledger(), 1n, 100n)
  l1 = M.lsr_ledger(M.ledger_send(l0, 1n, 2n, 40n, 1n))
  l2 = M.confirm_momentum(l1, [0n])
  +r1 = M.ledger_receive(l2, 2n, 0n, 1n, True{})
  l3 = M.lsr_ledger(r1)
  +r2 = M.ledger_receive(l3, 2n, 0n, 2n, True{})
  Bool.and(
    M.ledger_status_eq(M.lsr_status(r1), M.LOk{}),
    Bool.and(
      M.ledger_status_eq(M.lsr_status(r2), M.LErrAlreadyReceived{}),
      Nat.is_eq(M.acct_balance(M.lsr_ledger(r2), 2n), 40n)))

# 8. receive-ignores-strict-addressee
def w_receive_ignores_strict_addressee() -> Bool:
  l0 = M.ledger_fund(M.empty_ledger(), 1n, 100n)
  l1 = M.lsr_ledger(M.ledger_send(l0, 1n, 2n, 40n, 1n))
  +l2 = M.confirm_momentum(l1, [0n])
  r_strict = M.ledger_receive(l2, 3n, 0n, 1n, True{})
  r_legacy = M.ledger_receive(l2, 3n, 0n, 1n, False{})
  Bool.and(
    M.ledger_status_eq(M.lsr_status(r_strict), M.LErrReceiverMismatch{}),
    M.ledger_status_eq(M.lsr_status(r_legacy), M.LOk{}))

# 9. mainnet-gate-allows-non-mainnet-mismatch
def w_mainnet_gate_allows_non_mainnet_mismatch() -> Bool:
  Bool.and(
    M.strict_addressee_enforced(2n, 5n, 10n),
    Bool.not(M.strict_addressee_enforced(1n, 5n, 10n)))

# 10. mainnet-gate-uses-le-instead-of-lt
def w_mainnet_gate_uses_le_instead_of_lt() -> Bool:
  Bool.and(
    M.strict_addressee_enforced(1n, 10n, 10n),
    Bool.not(M.strict_addressee_enforced(1n, 9n, 10n)))

# 11. momentum-credits-balance
def w_momentum_credits_balance() -> Bool:
  l0 = M.ledger_fund(M.empty_ledger(), 1n, 100n)
  l1 = M.lsr_ledger(M.ledger_send(l0, 1n, 2n, 40n, 1n))
  +l2 = M.confirm_momentum(l1, [0n])
  Bool.and(
    Nat.is_eq(M.acct_balance(l2, 0n), 0n),
    Nat.is_eq(M.ledger_total_value(l2), 100n))

# 12. embedded-refund-spork-ignores-deposit
def w_embedded_refund_spork_ignores_deposit() -> Bool:
  Bool.and(
    M.emb_outcome_eq(M.embedded_receive_outcome(True{}, True{}, True{}, False{}, 25n), M.EmbDeposited{25n}),
    M.emb_outcome_eq(M.embedded_receive_outcome(False{}, True{}, True{}, False{}, 25n), M.EmbStalled{}))

# 13. rollback-stalls-post-spork-contract
def w_rollback_stalls_post_spork_contract() -> Bool:
  Bool.and(
    M.emb_outcome_eq(M.embedded_receive_outcome(True{}, True{}, False{}, False{}, 25n), M.EmbRefundContract{25n}),
    M.emb_outcome_eq(M.embedded_receive_outcome(False{}, True{}, False{}, False{}, 25n), M.EmbStalled{}))

# 14. bsearch-skips-mid-on-left
def w_bsearch_skips_mid_on_left() -> Bool:
  sp = {M.SporkSched{True{}, 12n} : M.SporkSchedule}
  M.maybe_nat_eq(M.recovery_height_bsearch(sp, 5n, 19n), Some{12n})

# 15. spork-active-at-height-one
def w_spork_active_at_height_one() -> Bool:
  +sp = {M.SporkSched{True{}, 0n} : M.SporkSchedule}
  Bool.and(
    Bool.not(M.spork_active_at(sp, 1n)),
    M.maybe_nat_eq(M.recovery_height_bsearch(sp, 0n, 1n), None{}))

# 16. burn-recovery-allows-non-burn
def w_burn_recovery_allows_non_burn() -> Bool:
  +sp = {M.SporkSched{True{}, 12n} : M.SporkSchedule}
  Bool.and(
    M.contract_receive_ma_valid(sp, True{}, True{}, 5n, 20n, 12n),
    Bool.not(M.contract_receive_ma_valid(sp, True{}, False{}, 5n, 20n, 12n)))

def all_witnesses() -> Bool:
  Bool.and(w_send_does_not_debit(),
    Bool.and(w_send_allows_overspend(),
      Bool.and(w_send_skips_height_contig(),
        Bool.and(w_send_auto_confirms(),
          Bool.and(w_receive_skips_height_contig(),
            Bool.and(w_receive_allows_unconfirmed(),
              Bool.and(w_receive_allows_double_spend(),
                Bool.and(w_receive_ignores_strict_addressee(),
                  Bool.and(w_mainnet_gate_allows_non_mainnet_mismatch(),
                    Bool.and(w_mainnet_gate_uses_le_instead_of_lt(),
                      Bool.and(w_momentum_credits_balance(),
                        Bool.and(w_embedded_refund_spork_ignores_deposit(),
                          Bool.and(w_rollback_stalls_post_spork_contract(),
                            Bool.and(w_bsearch_skips_mid_on_left(),
                              Bool.and(w_spork_active_at_height_one(),
                                w_burn_recovery_allows_non_burn())))))))))))))))

def main() -> Bool:
  all_witnesses()
