import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Phase 4A Formal Laws (`ledger` — 20 non-vacuous universal laws matching spec/09 §3.5).
# Every claim here is open and must be constructively proven in PROOF.bend
# (zero @unsafe, zero ?TODO, passing both --check-only and Lean 4.34.0 --verdict).

# =============================================================================
# Group A: Dual-Ledger Value Conservation & Send Lifecycle (Laws 1-5)
# =============================================================================

# Law 1: No value is ever created or destroyed by any send, momentum confirmation,
# receive (strict or legacy), or arbitrary sequence of ledger transitions.
law no_value_created:
  for +l: M.Ledger
  for +step: M.LedgerStep
  for +steps: List<&2, M.LedgerStep>
  {M.ledger_total_value(M.apply_step(step, l)) == M.ledger_total_value(l) : Nat}
  & {M.ledger_total_value(M.apply_steps(steps, l)) == M.ledger_total_value(l) : Nat}

# Law 2: Overspend is always refused and leaves the entire ledger unchanged.
law overspend_refused:
  for +l: M.Ledger
  for +from: Nat
  for +to: Nat
  for +amt: Nat
  for hlt: {Nat.is_lt(M.acct_balance(l, from), amt) == True{} : Bool}
  {M.ledger_send(l, from, to, amt, 1n+M.acct_height(l, from)) ==
   M.LRes{M.LErrInsufficientBalance{}, l} : M.LStepRes}

# Law 3: A valid send debits sender balance, advances height by 1, and records
# an unconfirmed, unreceived in-flight send at next_id.
law send_debits_and_enqueues_unconfirmed:
  for +l: M.Ledger
  for +from: Nat
  for +to: Nat
  for +amt: Nat
  for hle: {Nat.is_le(amt, M.acct_balance(l, from)) == True{} : Bool}
  {M.lsr_status(M.ledger_send(l, from, to, amt, 1n+M.acct_height(l, from))) == M.LOk{} : M.LedgerStatus}
  & {M.acct_balance(M.lsr_ledger(M.ledger_send(l, from, to, amt, 1n+M.acct_height(l, from))), from) ==
     Nat.sub(M.acct_balance(l, from), amt) : Nat}
  & {M.acct_height(M.lsr_ledger(M.ledger_send(l, from, to, amt, 1n+M.acct_height(l, from))), from) ==
     1n+M.acct_height(l, from) : Nat}
  & {M.find_send(M.lsr_ledger(M.ledger_send(l, from, to, amt, 1n+M.acct_height(l, from))), M.ledger_next_id(l)) ==
     Some{M.SRec{M.ledger_next_id(l), from, to, amt, False{}, False{}}} : Maybe<&2, M.SendRec>}

# Law 4: Send enforces strict 1 + height account-chain contiguity.
law send_requires_strict_height_contiguity:
  for +l: M.Ledger
  for +from: Nat
  for +to: Nat
  for +amt: Nat
  for +h: Nat
  for hne: {Nat.is_eq(h, 1n+M.acct_height(l, from)) == False{} : Bool}
  {M.ledger_send(l, from, to, amt, h) == M.LRes{M.LErrHeightContig{}, l} : M.LStepRes}

# Law 5: Receive enforces strict 1 + height account-chain contiguity.
law receive_requires_strict_height_contiguity:
  for +l: M.Ledger
  for +recv: Nat
  for +sid: Nat
  for +h: Nat
  for +strict: Bool
  for hne: {Nat.is_eq(h, 1n+M.acct_height(l, recv)) == False{} : Bool}
  {M.ledger_receive(l, recv, sid, h, strict) == M.LRes{M.LErrHeightContig{}, l} : M.LStepRes}

# =============================================================================
# Group B: Confirmation, Momentum, Receive-Once & Addressee Gate (Laws 6-12)
# =============================================================================

# Law 6: Every send can be received at most once; any already-received send or
# second receive after a successful receive is refused (LErrAlreadyReceived when
# addressee is permitted, and always leaves ledger state unchanged for any caller).
law receive_once:
  for +l: M.Ledger
  for +recv1: Nat
  for +recv2: Nat
  for +sid: Nat
  for +fr: Nat
  for +to: Nat
  for +amt: Nat
  for +strict1: Bool
  for +strict2: Bool
  ({M.find_send(l, sid) == Some{M.SRec{sid, fr, to, amt, True{}, True{}}} : Maybe<&2, M.SendRec>} ->
   {M.recv_addressee_ok(strict1, recv1, to) == True{} : Bool} ->
   {M.ledger_receive(l, recv1, sid, 1n+M.acct_height(l, recv1), strict1) ==
    M.LRes{M.LErrAlreadyReceived{}, l} : M.LStepRes})
  & ({M.find_send(l, sid) == Some{M.SRec{sid, fr, to, amt, True{}, False{}}} : Maybe<&2, M.SendRec>} ->
     {M.recv_addressee_ok(strict1, recv1, to) == True{} : Bool} ->
     {M.lsr_ledger(M.ledger_receive(
        M.lsr_ledger(M.ledger_receive(l, recv1, sid, 1n+M.acct_height(l, recv1), strict1)),
        recv2, sid,
        1n+M.acct_height(M.lsr_ledger(M.ledger_receive(l, recv1, sid, 1n+M.acct_height(l, recv1), strict1)), recv2),
        strict2)) ==
      M.lsr_ledger(M.ledger_receive(l, recv1, sid, 1n+M.acct_height(l, recv1), strict1)) : M.Ledger}
     & ({M.recv_addressee_ok(strict2, recv2, to) == True{} : Bool} ->
        {M.ledger_receive(
           M.lsr_ledger(M.ledger_receive(l, recv1, sid, 1n+M.acct_height(l, recv1), strict1)),
           recv2, sid,
           1n+M.acct_height(M.lsr_ledger(M.ledger_receive(l, recv1, sid, 1n+M.acct_height(l, recv1), strict1)), recv2),
           strict2) ==
         M.LRes{M.LErrAlreadyReceived{},
           M.lsr_ledger(M.ledger_receive(l, recv1, sid, 1n+M.acct_height(l, recv1), strict1))} : M.LStepRes}))

# Law 7: Under strict mode (post-10,109,240 or non-mainnet), only the addressee can
# receive; under pre-gate legacy mode (strict=False), mismatch is tolerated while conserving value.
law receive_only_by_the_addressee:
  for +l: M.Ledger
  for +recv: Nat
  for +sid: Nat
  for +fr: Nat
  for +to: Nat
  for +amt: Nat
  for hfind: {M.find_send(l, sid) == Some{M.SRec{sid, fr, to, amt, True{}, False{}}} : Maybe<&2, M.SendRec>}
  for hne: {Nat.is_eq(recv, to) == False{} : Bool}
  {M.ledger_receive(l, recv, sid, 1n+M.acct_height(l, recv), True{}) ==
   M.LRes{M.LErrReceiverMismatch{}, l} : M.LStepRes}
  & {M.lsr_status(M.ledger_receive(l, recv, sid, 1n+M.acct_height(l, recv), False{})) == M.LOk{} : M.LedgerStatus}
  & {M.ledger_total_value(M.lsr_ledger(M.ledger_receive(l, recv, sid, 1n+M.acct_height(l, recv), False{}))) ==
     M.ledger_total_value(l) : Nat}

# Law 8: Mainnet ReceiverMismatchEnforcementHeight (10,109,240) gate exactness:
# non-mainnet and heights >= gate always enforce strict addressee; mainnet < gate tolerates mismatch.
law mainnet_receiver_mismatch_height_gate:
  for +chain_id: Nat
  for +frontier_h: Nat
  for +gate_h: Nat
  ({Nat.is_eq(chain_id, 1n) == False{} : Bool} ->
   {M.strict_addressee_enforced(chain_id, frontier_h, gate_h) == True{} : Bool})
  & ({Nat.is_le(gate_h, frontier_h) == True{} : Bool} ->
     {M.strict_addressee_enforced(chain_id, frontier_h, gate_h) == True{} : Bool})
  & ({Nat.is_eq(chain_id, 1n) == True{} : Bool} ->
     {Nat.is_lt(frontier_h, gate_h) == True{} : Bool} ->
     {M.strict_addressee_enforced(chain_id, frontier_h, gate_h) == False{} : Bool})

# Law 9: A send cannot be received until confirmed in a momentum.
law receive_only_when_confirmed:
  for +l: M.Ledger
  for +recv: Nat
  for +sid: Nat
  for +fr: Nat
  for +to: Nat
  for +amt: Nat
  for +rcvd: Bool
  for +strict: Bool
  for hfind: {M.find_send(l, sid) == Some{M.SRec{sid, fr, to, amt, False{}, rcvd}} : Maybe<&2, M.SendRec>}
  {M.ledger_receive(l, recv, sid, 1n+M.acct_height(l, recv), strict) ==
   M.LRes{M.LErrUnconfirmed{}, l} : M.LStepRes}

# Law 10: Receiving a nonexistent send hash is refused without modifying state.
law receive_missing_send_refused:
  for +l: M.Ledger
  for +recv: Nat
  for +sid: Nat
  for +strict: Bool
  for hmiss: {M.find_send(l, sid) == None{} : Maybe<&2, M.SendRec>}
  {M.ledger_receive(l, recv, sid, 1n+M.acct_height(l, recv), strict) ==
   M.LRes{M.LErrFromMissing{}, l} : M.LStepRes}

# Law 11: Momentum confirmation only sets confirmed=True on listed sends; it never
# alters any account balance, account height, received flag, or total ledger value.
law momentum_only_confirms:
  for +l: M.Ledger
  for +ids: List<&2, Nat>
  for +a: Nat
  for +sid: Nat
  for +fr: Nat
  for +to: Nat
  for +amt: Nat
  for +conf: Bool
  for +rcvd: Bool
  {M.acct_balance(M.confirm_momentum(l, ids), a) == M.acct_balance(l, a) : Nat}
  & {M.acct_height(M.confirm_momentum(l, ids), a) == M.acct_height(l, a) : Nat}
  & {M.ledger_total_value(M.confirm_momentum(l, ids)) == M.ledger_total_value(l) : Nat}
  & ({M.find_send(l, sid) == Some{M.SRec{sid, fr, to, amt, conf, rcvd}} : Maybe<&2, M.SendRec>} ->
     {M.find_send(M.confirm_momentum(l, [sid]), sid) ==
      Some{M.SRec{sid, fr, to, amt, True{}, rcvd}} : Maybe<&2, M.SendRec>})

# Law 12: A valid strict receive credits the exact amount to addressee, advances
# addressee height by 1, and leaves every other account untouched.
law receive_credits_addressee_and_advances_height:
  for +l: M.Ledger
  for +sid: Nat
  for +fr: Nat
  for +to: Nat
  for +amt: Nat
  for +other: Nat
  for hfind: {M.find_send(l, sid) == Some{M.SRec{sid, fr, to, amt, True{}, False{}}} : Maybe<&2, M.SendRec>}
  {M.lsr_status(M.ledger_receive(l, to, sid, 1n+M.acct_height(l, to), True{})) == M.LOk{} : M.LedgerStatus}
  & {M.acct_balance(M.lsr_ledger(M.ledger_receive(l, to, sid, 1n+M.acct_height(l, to), True{})), to) ==
     Nat.add(M.acct_balance(l, to), amt) : Nat}
  & {M.acct_height(M.lsr_ledger(M.ledger_receive(l, to, sid, 1n+M.acct_height(l, to), True{})), to) ==
     1n+M.acct_height(l, to) : Nat}
  & ({Nat.is_eq(other, to) == False{} : Bool} ->
     {M.acct_balance(M.lsr_ledger(M.ledger_receive(l, to, sid, 1n+M.acct_height(l, to), True{})), other) ==
      M.acct_balance(l, other) : Nat}
     & {M.acct_height(M.lsr_ledger(M.ledger_receive(l, to, sid, 1n+M.acct_height(l, to), True{})), other) ==
        M.acct_height(l, other) : Nat})

# =============================================================================
# Group C: EmbeddedRefundSpork Deposit & Rollback Refund (Laws 13-16)
# =============================================================================

# Law 13: Post-EmbeddedRefundSpork, contract-to-contract empty-data refund sends
# deposit directly into the recipient contract balance with zero descendants.
law embedded_refund_spork_deposits_empty_contract_send:
  for +method_ok: Bool
  for +amt: Nat
  {M.embedded_receive_outcome(True{}, True{}, True{}, method_ok, amt) == M.EmbDeposited{amt} : M.EmbOutcome}

# Law 14: Pre-EmbeddedRefundSpork, a positive-amount contract-to-contract empty-data
# send hits ErrContractMethodNotFound on rollback applySend and stalls the mailbox.
law pre_spork_empty_contract_refund_stalls_mailbox:
  for +method_ok: Bool
  for +ap: Nat
  {M.embedded_receive_outcome(False{}, True{}, True{}, method_ok, 1n+ap) == M.EmbStalled{} : M.EmbOutcome}

# Law 15: Failed contract calls from user senders refund positive amounts via
# ContractSend both pre- and post-spork (and emit no refund when amount == 0).
law rollback_refunds_user_sender_both_eras:
  for +refund_spork: Bool
  for +data_empty: Bool
  for +ap: Nat
  {M.embedded_receive_outcome(refund_spork, False{}, data_empty, False{}, 1n+ap) == M.EmbRefundUser{1n+ap} : M.EmbOutcome}
  & {M.embedded_receive_outcome(refund_spork, False{}, data_empty, False{}, 0n) == M.EmbRollbackNoRefund{} : M.EmbOutcome}

# Law 16: Failed non-empty contract-to-contract calls with amount > 0 refund cleanly
# via applyTransfer post-EmbeddedRefundSpork and stall pre-EmbeddedRefundSpork.
law rollback_refunds_embedded_sender_only_post_spork:
  for +ap: Nat
  {M.embedded_receive_outcome(True{}, True{}, False{}, False{}, 1n+ap) == M.EmbRefundContract{1n+ap} : M.EmbOutcome}
  & {M.embedded_receive_outcome(False{}, True{}, False{}, False{}, 1n+ap) == M.EmbStalled{} : M.EmbOutcome}

# =============================================================================
# Group D: Token.Burn() Recovery Height Binary Search & Story (Laws 17-20)
# =============================================================================

# Law 17: Recovery height binary search finds the exact earliest active height in
# [lo, hi]: lo <= r <= hi, active at r, and inactive for every x in [lo, r).
law recovery_bsearch_finds_exact_earliest_active_height:
  for +sp: M.SporkSchedule
  for +lo: Nat
  for +hi: Nat
  for +x: Nat
  for hle: {Nat.is_le(lo, hi) == True{} : Bool}
  for hact: {M.spork_active_at(sp, hi) == True{} : Bool}
  {M.recovery_height_bsearch(sp, lo, hi) == Some{M.bsearch_go(Nat.sub(hi, lo), sp, lo, hi)} : Maybe<&2, Nat>}
  & {Nat.is_le(lo, M.bsearch_go(Nat.sub(hi, lo), sp, lo, hi)) == True{} : Bool}
  & {Nat.is_le(M.bsearch_go(Nat.sub(hi, lo), sp, lo, hi), hi) == True{} : Bool}
  & {M.spork_active_at(sp, M.bsearch_go(Nat.sub(hi, lo), sp, lo, hi)) == True{} : Bool}
  & ({Nat.is_le(lo, x) == True{} : Bool} ->
     {Nat.is_lt(x, M.bsearch_go(Nat.sub(hi, lo), sp, lo, hi)) == True{} : Bool} ->
     {M.spork_active_at(sp, x) == False{} : Bool})

# Law 18: Recovery binary search returns None on empty range or inactive frontier,
# and spork_active_at is strictly False at height 1.
law recovery_bsearch_none_when_inactive_or_empty_range:
  for +sp: M.SporkSchedule
  for +lo: Nat
  for +hi: Nat
  {M.spork_active_at(sp, 1n) == False{} : Bool}
  & ({Nat.is_lt(hi, lo) == True{} : Bool} ->
     {M.recovery_height_bsearch(sp, lo, hi) == None{} : Maybe<&2, Nat>})
  & ({M.spork_active_at(sp, hi) == False{} : Bool} ->
     {M.recovery_height_bsearch(sp, lo, hi) == None{} : Maybe<&2, Nat>})

# Law 19: ContractReceive MA validation always accepts ma == sendConfHeight, and
# accepts the recovery height ONLY for pre-spork embedded Token.Burn() calls.
law token_burn_recovery_ma_accepts_only_earliest_for_pre_spork_embedded_burn:
  for +sp: M.SporkSchedule
  for +is_emb_sender: Bool
  for +is_token_burn: Bool
  for +send_conf_h: Nat
  for +frontier_h: Nat
  for +ma_h: Nat
  {M.contract_receive_ma_valid(sp, is_emb_sender, is_token_burn, send_conf_h, frontier_h, send_conf_h) == True{} : Bool}
  & ({Nat.is_eq(ma_h, send_conf_h) == False{} : Bool} ->
     {is_token_burn == False{} : Bool} ->
     {M.contract_receive_ma_valid(sp, is_emb_sender, is_token_burn, send_conf_h, frontier_h, ma_h) == False{} : Bool})
  & ({Nat.is_eq(ma_h, send_conf_h) == False{} : Bool} ->
     {is_emb_sender == False{} : Bool} ->
     {M.contract_receive_ma_valid(sp, is_emb_sender, is_token_burn, send_conf_h, frontier_h, ma_h) == False{} : Bool})
  & ({Nat.is_eq(ma_h, send_conf_h) == False{} : Bool} ->
     {M.spork_active_at(sp, send_conf_h) == True{} : Bool} ->
     {M.contract_receive_ma_valid(sp, is_emb_sender, is_token_burn, send_conf_h, frontier_h, ma_h) == False{} : Bool})
  & ({M.spork_active_at(sp, send_conf_h) == False{} : Bool} ->
     {Nat.is_le(send_conf_h, frontier_h) == True{} : Bool} ->
     {M.spork_active_at(sp, frontier_h) == True{} : Bool} ->
     {M.contract_receive_ma_valid(sp, True{}, True{}, send_conf_h, frontier_h, M.bsearch_go(Nat.sub(frontier_h, send_conf_h), sp, send_conf_h, frontier_h)) == True{} : Bool})

# Law 20: Account heights are monotonically non-decreasing across arbitrary step
# sequences, plus end-to-end Phase 4A ledger verification story.
law ledger_end_to_end_story_and_multi_step_monotonicity:
  for +steps: List<&2, M.LedgerStep>
  for +l: M.Ledger
  for +a: Nat
  {Nat.is_le(M.acct_height(l, a), M.acct_height(M.apply_steps(steps, l), a)) == True{} : Bool}
  & {M.story_ledger_pipeline() == True{} : Bool}
