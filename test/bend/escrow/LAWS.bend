import Base
import ../common/arith.bend as Arith
import ./model.bend as M

# Phase 5A (`escrow` — spec/09 §3.6 #1) open universal formal laws.
# 33 non-vacuous universal `law` theorems proved constructively in PROOF.bend
# (zero @unsafe, zero ?TODO, passing both --check-only and Lean 4.34.0 --verdict).

# =============================================================================
# Group 1: Global Vault Conservation, Window Disjointness & VM Rollback (1-6)
# =============================================================================

# Law 1: Global single-step value conservation & vault-entries consistency across all 11 escrow operations
law vault_keeps_value:
  for +st: M.EscrowState
  for +step: M.EscrowStep
  for +desc_ok: Bool
  {Nat.add(M.total_locked_entries(M.vm_state(M.vm_exec_with_desc(st, step, desc_ok))),
           Nat.add(M.vm_payout(M.vm_exec_with_desc(st, step, desc_ok)),
                   M.vm_refund(M.vm_exec_with_desc(st, step, desc_ok))))
   == Nat.add(M.total_locked_entries(st), M.step_sent_amount(step)) : Nat}
  & ({M.vaults_match_entries(st) == True{} : Bool} ->
     {M.vaults_match_entries(M.vm_state(M.vm_exec_with_desc(st, step, desc_ok))) == True{} : Bool})

# Law 2: Strict non-overlapping & exhaustive unlock vs reclaim/cancel windows across all 4 escrow contracts
law windows_do_not_overlap:
  for +now: Nat
  for +expiry: Nat
  {Bool.and(M.htlc_unlock_window(now, expiry), M.htlc_reclaim_window(now, expiry)) == False{} : Bool}
  & {Bool.or(M.htlc_unlock_window(now, expiry), M.htlc_reclaim_window(now, expiry)) == True{} : Bool}
  & {Bool.and(M.ptlc_unlock_window(now, expiry), M.ptlc_reclaim_window(now, expiry)) == False{} : Bool}
  & {Bool.or(M.ptlc_unlock_window(now, expiry), M.ptlc_reclaim_window(now, expiry)) == True{} : Bool}
  & {Bool.and(Nat.is_lt(now, expiry), M.stake_cancel_due(now, expiry)) == False{} : Bool}
  & {Bool.and(Nat.is_lt(now, expiry), M.plasma_cancel_due(now, expiry)) == False{} : Bool}

# Law 3: Any failed contract call changes nothing in state, pays 0, and refunds sent_amount
law failed_call_changes_nothing:
  for +st: M.EscrowState
  for +step: M.EscrowStep
  for +err: M.EscrowErr
  for +st_err: M.EscrowState
  for hfail: {M.eval_escrow_step(st, step) == M.EscErr{err, st_err} : M.EscrowRes}
  {M.vm_ok(M.vm_exec_escrow(st, step)) == False{} : Bool}
  & {M.vm_err(M.vm_exec_escrow(st, step)) == err : M.EscrowErr}
  & {M.vm_state(M.vm_exec_escrow(st, step)) == st : M.EscrowState}
  & {M.vm_payout(M.vm_exec_escrow(st, step)) == 0n : Nat}
  & {M.vm_refund(M.vm_exec_escrow(st, step)) == M.step_sent_amount(step) : Nat}

# Law 4: Descendant applySend failure rolls back all contract writes, pays 0, and refunds sent_amount (spec/05 §4 Step 5)
law vm_descendant_failure_rolls_back_all:
  for +st: M.EscrowState
  for +step: M.EscrowStep
  {M.vm_ok(M.vm_exec_with_desc(st, step, False{})) == False{} : Bool}
  & {M.vm_state(M.vm_exec_with_desc(st, step, False{})) == st : M.EscrowState}
  & {M.vm_payout(M.vm_exec_with_desc(st, step, False{})) == 0n : Nat}
  & {M.vm_refund(M.vm_exec_with_desc(st, step, False{})) == M.step_sent_amount(step) : Nat}

# Law 5: Only the maker/owner can reclaim or cancel across HTLC, PTLC, Stake, and Plasma
law only_the_maker_reclaims:
  for +st: M.EscrowState
  for +id: Nat
  for +maker: Nat
  for +sender: Nat
  for +now: Nat
  for +with_sig: Bool
  for +sig_len: Nat
  for +sig_ok: Bool
  for +dp: Bool
  for hne: {Nat.is_eq(sender, maker) == False{} : Bool}
  (@+tk: Nat -> @+amt: Nat -> @+exp: Nat -> @+ht: Nat -> @+kms: Nat -> @+hl: Nat ->
   {M.htlcs_find(M.st_htlcs(st), id) == Some{M.HtlcRec{id, maker, tk, amt, exp, ht, kms, hl}} : Maybe<&2, M.HtlcEntry>} ->
   {M.htlc_reclaim(st, sender, id, now) == M.EscErr{M.EErrPermissionDenied{}, st} : M.EscrowRes})
  & (@+amt: Nat -> @+exp: Nat -> @+pt: Nat -> @+pl: Nat -> @+dst: Nat -> @+hrl: Bool -> @+rpt: Nat -> @+rpl: Nat ->
     {M.ptlcs_find(M.st_ptlcs(st), id) == Some{M.PtlcRec{id, maker, amt, exp, pt, pl, dst, hrl, rpt, rpl}} : Maybe<&2, M.PtlcEntry>} ->
     {M.ptlc_reclaim(st, with_sig, sender, id, now, sig_len, sig_ok) == M.EscErr{M.EErrPermissionDenied{}, st} : M.EscrowRes})
  & (@+amt: Nat -> @+wa: Nat -> @+stt: Nat -> @+rvt: Nat -> @+exp: Nat ->
     {M.stakes_no_dup(M.st_stakes(st)) == True{} : Bool} ->
     {M.stakes_find_by_id(M.st_stakes(st), id) == Some{M.StkRec{id, maker, amt, wa, stt, rvt, exp}} : Maybe<&2, M.StakeEntry>} ->
     {M.stake_cancel(st, dp, sender, id, now) == M.EscErr{M.EErrDataNonExistent{}, st} : M.EscrowRes})
  & (@+amt: Nat -> @+eh: Nat -> @+ben: Nat ->
     {M.fusions_no_dup(M.st_fusions(st)) == True{} : Bool} ->
     {M.fusions_find_by_id(M.st_fusions(st), id) == Some{M.FusRec{id, maker, amt, eh, ben}} : Maybe<&2, M.FusionEntry>} ->
     {M.plasma_cancel_fuse(st, sender, id, now) == M.EscErr{M.EErrDataNonExistent{}, st} : M.EscrowRes})

# Law 6: Multi-step VM batch conservation & end-to-end escrow pipeline story
law escrow_end_to_end_story_and_multi_step_conservation:
  for steps: List<&2, M.EscrowStep>
  for +st: M.EscrowState
  {Nat.add(M.total_locked_entries(M.vmb_state(M.vm_exec_steps(steps, st))),
           Nat.add(M.vmb_paid(M.vm_exec_steps(steps, st)),
                   M.vmb_refunded(M.vm_exec_steps(steps, st))))
   == Nat.add(M.total_locked_entries(st), M.vmb_in(M.vm_exec_steps(steps, st))) : Nat}
  & ({M.vaults_match_entries(st) == True{} : Bool} ->
     {M.vaults_match_entries(M.vmb_state(M.vm_exec_steps(steps, st))) == True{} : Bool})
  & {M.story_escrow_pipeline() == True{} : Bool}

# =============================================================================
# Group 2: HTLC Rules (7-14)
# =============================================================================

# Law 7: HTLC Create validates hash type {0,1}, 32B digest, positive amount, and future expiry
law htlc_create_validates_params_and_expiry:
  for +st: M.EscrowState
  for +id: Nat
  for +maker: Nat
  for +taker: Nat
  for +amt_p: Nat
  for +now: Nat
  for +expiry: Nat
  for +ht: Nat
  for +lock_len: Nat
  for +kms: Nat
  for +hl: Nat
  ({Nat.is_le(2n, ht) == True{} : Bool} ->
   {M.htlc_create(st, id, maker, taker, 1n+amt_p, now, expiry, ht, lock_len, kms, hl) == M.EscErr{M.EErrInvalidHashType{}, st} : M.EscrowRes})
  & ({M.htlc_hash_type_ok(ht) == True{} : Bool} ->
     {Nat.is_eq(lock_len, 32n) == False{} : Bool} ->
     {M.htlc_create(st, id, maker, taker, 1n+amt_p, now, expiry, ht, lock_len, kms, hl) == M.EscErr{M.EErrInvalidHashDigest{}, st} : M.EscrowRes})
  & ({M.htlc_hash_type_ok(ht) == True{} : Bool} ->
     {M.htlc_create(st, id, maker, taker, 0n, now, expiry, ht, 32n, kms, hl) == M.EscErr{M.EErrInvalidTokenOrAmount{}, st} : M.EscrowRes})
  & ({M.htlc_hash_type_ok(ht) == True{} : Bool} ->
     {Nat.is_le(expiry, now) == True{} : Bool} ->
     {M.htlc_create(st, id, maker, taker, 1n+amt_p, now, expiry, ht, 32n, kms, hl) == M.EscErr{M.EErrInvalidExpirationTime{}, st} : M.EscrowRes})
  & ({M.htlc_hash_type_ok(ht) == True{} : Bool} ->
     {Nat.is_lt(now, expiry) == True{} : Bool} ->
     {M.htlcs_has(M.st_htlcs(st), id) == False{} : Bool} ->
     {M.esc_is_ok(M.htlc_create(st, id, maker, taker, 1n+amt_p, now, expiry, ht, 32n, kms, hl)) == True{} : Bool}
     & {M.htlcs_find(M.st_htlcs(M.esc_state(M.htlc_create(st, id, maker, taker, 1n+amt_p, now, expiry, ht, 32n, kms, hl))), id)
        == Some{M.HtlcRec{id, maker, taker, 1n+amt_p, expiry, ht, kms, hl}} : Maybe<&2, M.HtlcEntry>}
     & ({M.htlcs_no_dup(M.st_htlcs(st)) == True{} : Bool} ->
        {M.htlcs_no_dup(M.st_htlcs(M.esc_state(M.htlc_create(st, id, maker, taker, 1n+amt_p, now, expiry, ht, 32n, kms, hl)))) == True{} : Bool}))

# Law 8: HTLC Unlock pays at most once (second unlock OR reclaim after successful unlock fails with ErrDataNonExistent)
law unlock_pays_once:
  for +st: M.EscrowState
  for +dp1: Bool
  for +dp2: Bool
  for +s1: Nat
  for +s2: Nat
  for +id: Nat
  for +now1: Nat
  for +now2: Nat
  for +plen1: Nat
  for +plen2: Nat
  for +ph1: Nat
  for +ph2: Nat
  for +rcp: Nat
  for +pay: Nat
  for +st1: M.EscrowState
  for hnd: {M.htlcs_no_dup(M.st_htlcs(st)) == True{} : Bool}
  for hok: {M.htlc_unlock(st, dp1, s1, id, now1, plen1, ph1) == M.EscOk{rcp, pay, st1} : M.EscrowRes}
  ({M.htlc_post_dp_len_ok(dp2, plen2) == True{} : Bool} ->
   {M.htlc_unlock(st1, dp2, s2, id, now2, plen2, ph2) == M.EscErr{M.EErrDataNonExistent{}, st1} : M.EscrowRes})
  & {M.htlc_reclaim(st1, s2, id, now2) == M.EscErr{M.EErrDataNonExistent{}, st1} : M.EscrowRes}
  & {M.esc_payout(M.htlc_unlock(st1, dp2, s2, id, now2, plen2, ph2)) == 0n : Nat}

# Law 9: HTLC Reclaim pays at most once (subsequent reclaim OR unlock fails with ErrDataNonExistent)
law htlc_reclaim_pays_once:
  for +st: M.EscrowState
  for +s1: Nat
  for +s2: Nat
  for +dp2: Bool
  for +id: Nat
  for +now1: Nat
  for +now2: Nat
  for +plen2: Nat
  for +ph2: Nat
  for +rcp: Nat
  for +pay: Nat
  for +st1: M.EscrowState
  for hnd: {M.htlcs_no_dup(M.st_htlcs(st)) == True{} : Bool}
  for hok: {M.htlc_reclaim(st, s1, id, now1) == M.EscOk{rcp, pay, st1} : M.EscrowRes}
  {M.htlc_reclaim(st1, s2, id, now2) == M.EscErr{M.EErrDataNonExistent{}, st1} : M.EscrowRes}
  & ({M.htlc_post_dp_len_ok(dp2, plen2) == True{} : Bool} ->
     {M.htlc_unlock(st1, dp2, s2, id, now2, plen2, ph2) == M.EscErr{M.EErrDataNonExistent{}, st1} : M.EscrowRes})

# Law 10: HTLC Unlock enforces preimage size <= KeyMaxSize, exact hash lock match, and pays HashLocked (taker)
law htlc_unlock_requires_valid_preimage_size_and_hash:
  for +st: M.EscrowState
  for +dp: Bool
  for +sender: Nat
  for +id: Nat
  for +maker: Nat
  for +taker: Nat
  for +amt: Nat
  for +now: Nat
  for +expiry: Nat
  for +ht: Nat
  for +kms: Nat
  for +hl: Nat
  for +plen: Nat
  for +ph: Nat
  for hsend: {M.htlc_post_dp_len_ok(dp, plen) == True{} : Bool}
  for hfind: {M.htlcs_find(M.st_htlcs(st), id) == Some{M.HtlcRec{id, maker, taker, amt, expiry, ht, kms, hl}} : Maybe<&2, M.HtlcEntry>}
  for hpxy: {Bool.or(M.proxies_allowed(M.st_proxies(st), taker), Nat.is_eq(sender, taker)) == True{} : Bool}
  for hwin: {Nat.is_lt(now, expiry) == True{} : Bool}
  ({Nat.is_lt(kms, plen) == True{} : Bool} ->
   {M.htlc_unlock(st, dp, sender, id, now, plen, ph) == M.EscErr{M.EErrInvalidPreimage{}, st} : M.EscrowRes})
  & ({Nat.is_le(plen, kms) == True{} : Bool} ->
     {Nat.is_eq(ph, hl) == False{} : Bool} ->
     {M.htlc_unlock(st, dp, sender, id, now, plen, ph) == M.EscErr{M.EErrInvalidPreimage{}, st} : M.EscrowRes})
  & ({Nat.is_le(plen, kms) == True{} : Bool} ->
     {M.esc_is_ok(M.htlc_unlock(st, dp, sender, id, now, plen, hl)) == True{} : Bool}
     & {M.esc_recipient(M.htlc_unlock(st, dp, sender, id, now, plen, hl)) == taker : Nat}
     & {M.esc_payout(M.htlc_unlock(st, dp, sender, id, now, plen, hl)) == amt : Nat})

# Law 11: HTLC Unlock post-DP <= 255B preimage send gate (enforced post-DP, inactive pre-DP)
law htlc_unlock_post_dp_255_byte_send_gate:
  for +st: M.EscrowState
  for +sender: Nat
  for +id: Nat
  for +now: Nat
  for +plen: Nat
  for +ph: Nat
  ({Nat.is_lt(255n, plen) == True{} : Bool} ->
   {M.htlc_unlock_send_ok(True{}, 0n, plen) == False{} : Bool}
   & {M.htlc_unlock(st, True{}, sender, id, now, plen, ph) == M.EscErr{M.EErrInvalidPreimage{}, st} : M.EscrowRes})
  & ({Nat.is_le(plen, 255n) == True{} : Bool} ->
     {M.htlc_unlock_send_ok(True{}, 0n, plen) == True{} : Bool})
  & {M.htlc_unlock_send_ok(False{}, 0n, plen) == True{} : Bool}

# Law 12: HTLC 3-state proxy unlock semantics (absent -> allowed, Deny blocks non-taker only, Allow re-enables)
law htlc_proxy_unlock_three_state_semantics:
  for +st: M.EscrowState
  for +id: Nat
  for +maker: Nat
  for +taker: Nat
  for +proxy: Nat
  for +amt: Nat
  for +now: Nat
  for +expiry: Nat
  for +ht: Nat
  for +kms: Nat
  for +hl: Nat
  for +plen: Nat
  for hne: {Nat.is_eq(proxy, taker) == False{} : Bool}
  for hfind: {M.htlcs_find(M.st_htlcs(st), id) == Some{M.HtlcRec{id, maker, taker, amt, expiry, ht, kms, hl}} : Maybe<&2, M.HtlcEntry>}
  for hwin: {Nat.is_lt(now, expiry) == True{} : Bool}
  for hlen: {Nat.is_le(plen, kms) == True{} : Bool}
  {M.proxies_allowed(Nil{}, taker) == True{} : Bool}
  & {M.htlc_unlock(M.esc_state(M.htlc_set_proxy(st, taker, False{})), False{}, proxy, id, now, plen, hl)
     == M.EscErr{M.EErrPermissionDenied{}, M.esc_state(M.htlc_set_proxy(st, taker, False{}))} : M.EscrowRes}
  & {M.esc_is_ok(M.htlc_unlock(M.esc_state(M.htlc_set_proxy(st, taker, False{})), False{}, taker, id, now, plen, hl)) == True{} : Bool}
  & {M.esc_is_ok(M.htlc_unlock(M.esc_state(M.htlc_set_proxy(M.esc_state(M.htlc_set_proxy(st, taker, False{})), taker, True{})), False{}, proxy, id, now, plen, hl)) == True{} : Bool}
  & {M.esc_recipient(M.htlc_unlock(M.esc_state(M.htlc_set_proxy(st, taker, True{})), False{}, proxy, id, now, plen, hl)) == taker : Nat}

# Law 13: HTLC Unlock refused at or after expiration (now >= expiry -> ErrExpired)
law htlc_unlock_refused_at_or_after_expiry:
  for +st: M.EscrowState
  for +dp: Bool
  for +sender: Nat
  for +id: Nat
  for +maker: Nat
  for +taker: Nat
  for +amt: Nat
  for +now: Nat
  for +expiry: Nat
  for +ht: Nat
  for +kms: Nat
  for +hl: Nat
  for +plen: Nat
  for +ph: Nat
  for hsend: {M.htlc_post_dp_len_ok(dp, plen) == True{} : Bool}
  for hfind: {M.htlcs_find(M.st_htlcs(st), id) == Some{M.HtlcRec{id, maker, taker, amt, expiry, ht, kms, hl}} : Maybe<&2, M.HtlcEntry>}
  for hpxy: {Bool.or(M.proxies_allowed(M.st_proxies(st), taker), Nat.is_eq(sender, taker)) == True{} : Bool}
  for hexp: {Nat.is_le(expiry, now) == True{} : Bool}
  {M.htlc_unlock(st, dp, sender, id, now, plen, ph) == M.EscErr{M.EErrExpired{}, st} : M.EscrowRes}

# Law 14: HTLC Reclaim refused strictly before expiration (now < expiry -> ErrReclaimNotDue)
law htlc_reclaim_refused_before_expiry:
  for +st: M.EscrowState
  for +id: Nat
  for +maker: Nat
  for +taker: Nat
  for +amt: Nat
  for +now: Nat
  for +expiry: Nat
  for +ht: Nat
  for +kms: Nat
  for +hl: Nat
  for hfind: {M.htlcs_find(M.st_htlcs(st), id) == Some{M.HtlcRec{id, maker, taker, amt, expiry, ht, kms, hl}} : Maybe<&2, M.HtlcEntry>}
  for hlt: {Nat.is_lt(now, expiry) == True{} : Bool}
  {M.htlc_reclaim(st, maker, id, now) == M.EscErr{M.EErrReclaimNotDue{}, st} : M.EscrowRes}

# =============================================================================
# Group 3: PTLC Rules (15-23)
# =============================================================================

# Law 15: PTLC Secp256k1 (type 2) forbidden as reclaim lock AND requires non-zero payable destination on Create
law ptlc_secp256k1_forbidden_as_reclaim_lock_and_requires_destination:
  for +st: M.EscrowState
  for +id: Nat
  for +maker: Nat
  for +amt_p: Nat
  for +now: Nat
  for +expiry: Nat
  for +pl: Nat
  for +dst_p: Nat
  for +rlen: Nat
  for +rpl: Nat
  for +bad_pt: Nat
  {M.ptlc_reclaim_point_type_ok(0n) == True{} : Bool}
  & {M.ptlc_reclaim_point_type_ok(1n) == True{} : Bool}
  & {M.ptlc_reclaim_point_type_ok(2n) == False{} : Bool}
  & ({Nat.is_le(2n, bad_pt) == True{} : Bool} ->
     {M.ptlc_create(st, id, maker, 1n+amt_p, now, expiry, 0n, 32n, pl, 1n+dst_p, True{}, True{}, bad_pt, rlen, rpl)
      == M.EscErr{M.EErrInvalidPointType{}, st} : M.EscrowRes})
  & {M.ptlc_create(st, id, maker, 1n+amt_p, now, expiry, 2n, 33n, pl, 0n, True{}, False{}, 0n, 0n, 0n)
     == M.EscErr{M.EErrInvalidDestination{}, st} : M.EscrowRes}

# Law 16: PTLC payable destination & bound-destination enforcement on Unlock / ProxyUnlock
law ptlc_payable_destination_enforced:
  for +st: M.EscrowState
  for +is_proxy: Bool
  for +sender: Nat
  for +id: Nat
  for +dest: Nat
  for +is_user: Bool
  for +now: Nat
  for +sig_len: Nat
  for +wok: Bool
  for hlen: {Bool.or(Nat.is_eq(sig_len, 32n), Nat.is_eq(sig_len, 64n)) == True{} : Bool}
  {M.is_payable_dest(False{}, dest) == False{} : Bool}
  & {M.is_payable_dest(is_user, 0n) == False{} : Bool}
  & {M.ptlc_unlock(st, is_proxy, sender, id, dest, False{}, now, sig_len, wok) == M.EscErr{M.EErrInvalidDestination{}, st} : M.EscrowRes}
  & {M.ptlc_unlock(st, True{}, sender, id, 0n, is_user, now, sig_len, wok) == M.EscErr{M.EErrInvalidDestination{}, st} : M.EscrowRes}
  & (@+mk: Nat -> @+amt: Nat -> @+exp: Nat -> @+pt: Nat -> @+pl: Nat -> @+ed_p: Nat -> @+hrl: Bool -> @+rpt: Nat -> @+rpl: Nat ->
     {M.is_payable_dest(is_user, M.ptlc_effective_dest(is_proxy, sender, dest)) == True{} : Bool} ->
     {M.ptlcs_find(M.st_ptlcs(st), id) == Some{M.PtlcRec{id, mk, amt, exp, pt, pl, 1n+ed_p, hrl, rpt, rpl}} : Maybe<&2, M.PtlcEntry>} ->
     {Nat.is_eq(M.ptlc_effective_dest(is_proxy, sender, dest), 1n+ed_p) == False{} : Bool} ->
     {M.ptlc_unlock(st, is_proxy, sender, id, dest, is_user, now, sig_len, wok) == M.EscErr{M.EErrPermissionDenied{}, st} : M.EscrowRes})

# Law 17: PTLC Unlock / ProxyUnlock pays at most once (subsequent unlock OR reclaim fails with ErrDataNonExistent)
law ptlc_unlock_pays_once:
  for +st: M.EscrowState
  for +ip1: Bool
  for +ip2: Bool
  for +s1: Nat
  for +s2: Nat
  for +id: Nat
  for +d1: Nat
  for +d2: Nat
  for +u1: Bool
  for +u2: Bool
  for +now1: Nat
  for +now2: Nat
  for +sl1: Nat
  for +sl2: Nat
  for +w1: Bool
  for +w2: Bool
  for +ws: Bool
  for +rcp: Nat
  for +pay: Nat
  for +st1: M.EscrowState
  for hnd: {M.ptlcs_no_dup(M.st_ptlcs(st)) == True{} : Bool}
  for hok: {M.ptlc_unlock(st, ip1, s1, id, d1, u1, now1, sl1, w1) == M.EscOk{rcp, pay, st1} : M.EscrowRes}
  ({Bool.or(Nat.is_eq(sl2, 32n), Nat.is_eq(sl2, 64n)) == True{} : Bool} ->
   {M.is_payable_dest(u2, M.ptlc_effective_dest(ip2, s2, d2)) == True{} : Bool} ->
   {M.ptlc_unlock(st1, ip2, s2, id, d2, u2, now2, sl2, w2) == M.EscErr{M.EErrDataNonExistent{}, st1} : M.EscrowRes})
  & {M.ptlc_reclaim(st1, ws, s2, id, now2, sl2, w2) == M.EscErr{M.EErrDataNonExistent{}, st1} : M.EscrowRes}

# Law 18: PTLC Reclaim / ReclaimWithSignature pays at most once (subsequent reclaim OR unlock fails)
law ptlc_reclaim_pays_once:
  for +st: M.EscrowState
  for +ws1: Bool
  for +ws2: Bool
  for +ip2: Bool
  for +s1: Nat
  for +s2: Nat
  for +id: Nat
  for +d2: Nat
  for +u2: Bool
  for +now1: Nat
  for +now2: Nat
  for +sl1: Nat
  for +sl2: Nat
  for +ok1: Bool
  for +ok2: Bool
  for +rcp: Nat
  for +pay: Nat
  for +st1: M.EscrowState
  for hnd: {M.ptlcs_no_dup(M.st_ptlcs(st)) == True{} : Bool}
  for hok: {M.ptlc_reclaim(st, ws1, s1, id, now1, sl1, ok1) == M.EscOk{rcp, pay, st1} : M.EscrowRes}
  {M.ptlc_reclaim(st1, ws2, s2, id, now2, sl2, ok2) == M.EscErr{M.EErrDataNonExistent{}, st1} : M.EscrowRes}
  & ({Bool.or(Nat.is_eq(sl2, 32n), Nat.is_eq(sl2, 64n)) == True{} : Bool} ->
     {M.is_payable_dest(u2, M.ptlc_effective_dest(ip2, s2, d2)) == True{} : Bool} ->
     {M.ptlc_unlock(st1, ip2, s2, id, d2, u2, now2, sl2, ok2) == M.EscErr{M.EErrDataNonExistent{}, st1} : M.EscrowRes})

# Law 19: PTLC witness length & error-code rules (Secp256k1 -> ErrInvalidPointScalar; ED25519/BIP340 -> ErrInvalidPointSignature)
law ptlc_unlock_witness_rules_and_error_codes:
  for +st: M.EscrowState
  for +is_proxy: Bool
  for +sender: Nat
  for +id: Nat
  for +dest: Nat
  for +is_user: Bool
  for +now: Nat
  for +sig_len: Nat
  for +wok: Bool
  ({Nat.is_eq(sig_len, 32n) == False{} : Bool} ->
   {Nat.is_eq(sig_len, 64n) == False{} : Bool} ->
   {M.ptlc_unlock(st, is_proxy, sender, id, dest, is_user, now, sig_len, wok) == M.EscErr{M.EErrInvalidPointSignature{}, st} : M.EscrowRes})
  & (@+mk: Nat -> @+amt: Nat -> @+exp: Nat -> @+pl: Nat -> @+ed: Nat -> @+hrl: Bool -> @+rpt: Nat -> @+rpl: Nat ->
     {M.is_payable_dest(is_user, M.ptlc_effective_dest(is_proxy, sender, dest)) == True{} : Bool} ->
     {M.ptlcs_find(M.st_ptlcs(st), id) == Some{M.PtlcRec{id, mk, amt, exp, 2n, pl, ed, hrl, rpt, rpl}} : Maybe<&2, M.PtlcEntry>} ->
     {Bool.or(Nat.is_eq(ed, 0n), Nat.is_eq(M.ptlc_effective_dest(is_proxy, sender, dest), ed)) == True{} : Bool} ->
     {Nat.is_lt(now, exp) == True{} : Bool} ->
     {M.ptlc_unlock(st, is_proxy, sender, id, dest, is_user, now, 64n, True{}) == M.EscErr{M.EErrInvalidPointScalar{}, st} : M.EscrowRes}
     & {M.ptlc_unlock(st, is_proxy, sender, id, dest, is_user, now, 32n, False{}) == M.EscErr{M.EErrInvalidPointScalar{}, st} : M.EscrowRes})
  & (@+mk: Nat -> @+amt: Nat -> @+exp: Nat -> @+pl: Nat -> @+ed: Nat -> @+hrl: Bool -> @+rpt: Nat -> @+rpl: Nat ->
     {M.is_payable_dest(is_user, M.ptlc_effective_dest(is_proxy, sender, dest)) == True{} : Bool} ->
     {M.ptlcs_find(M.st_ptlcs(st), id) == Some{M.PtlcRec{id, mk, amt, exp, 0n, pl, ed, hrl, rpt, rpl}} : Maybe<&2, M.PtlcEntry>} ->
     {Bool.or(Nat.is_eq(ed, 0n), Nat.is_eq(M.ptlc_effective_dest(is_proxy, sender, dest), ed)) == True{} : Bool} ->
     {Nat.is_lt(now, exp) == True{} : Bool} ->
     {M.ptlc_unlock(st, is_proxy, sender, id, dest, is_user, now, 32n, True{}) == M.EscErr{M.EErrInvalidPointSignature{}, st} : M.EscrowRes}
     & {M.ptlc_unlock(st, is_proxy, sender, id, dest, is_user, now, 64n, False{}) == M.EscErr{M.EErrInvalidPointSignature{}, st} : M.EscrowRes})

# Law 20: PTLC ProxyUnlock pays explicit destination (not sender), while direct Unlock pays sender
law ptlc_proxy_unlock_pays_explicit_destination:
  for +st: M.EscrowState
  for +sender_p: Nat
  for +dest_p: Nat
  for +id: Nat
  for +mk: Nat
  for +amt: Nat
  for +now: Nat
  for +exp: Nat
  for +pl: Nat
  for +hrl: Bool
  for +rpt: Nat
  for +rpl: Nat
  for hfind: {M.ptlcs_find(M.st_ptlcs(st), id) == Some{M.PtlcRec{id, mk, amt, exp, 0n, pl, 0n, hrl, rpt, rpl}} : Maybe<&2, M.PtlcEntry>}
  for hwin: {Nat.is_lt(now, exp) == True{} : Bool}
  {M.esc_is_ok(M.ptlc_unlock(st, True{}, 1n+sender_p, id, 1n+dest_p, True{}, now, 64n, True{})) == True{} : Bool}
  & {M.esc_recipient(M.ptlc_unlock(st, True{}, 1n+sender_p, id, 1n+dest_p, True{}, now, 64n, True{})) == 1n+dest_p : Nat}
  & {M.esc_payout(M.ptlc_unlock(st, True{}, 1n+sender_p, id, 1n+dest_p, True{}, now, 64n, True{})) == amt : Nat}
  & {M.esc_is_ok(M.ptlc_unlock(st, False{}, 1n+sender_p, id, 1n+dest_p, True{}, now, 64n, True{})) == True{} : Bool}
  & {M.esc_recipient(M.ptlc_unlock(st, False{}, 1n+sender_p, id, 1n+dest_p, True{}, now, 64n, True{})) == 1n+sender_p : Nat}

# Law 21: PTLC Reclaim without signature is rejected when a reclaim lock ([0x02]) exists
law ptlc_reclaim_without_signature_rejected_when_reclaim_lock_present:
  for +st: M.EscrowState
  for +id: Nat
  for +maker: Nat
  for +amt: Nat
  for +now: Nat
  for +exp: Nat
  for +pt: Nat
  for +pl: Nat
  for +ed: Nat
  for +rpt: Nat
  for +rpl: Nat
  for +sl: Nat
  for +sok: Bool
  for hfind: {M.ptlcs_find(M.st_ptlcs(st), id) == Some{M.PtlcRec{id, maker, amt, exp, pt, pl, ed, True{}, rpt, rpl}} : Maybe<&2, M.PtlcEntry>}
  for hdue: {Nat.is_le(exp, now) == True{} : Bool}
  {M.ptlc_reclaim(st, False{}, maker, id, now, sl, sok) == M.EscErr{M.EErrReclaimSignatureRequired{}, st} : M.EscrowRes}

# Law 22: PTLC ReclaimWithSignature rejects absent lock (ErrNoReclaimLock), requires 64B valid sig, and succeeds when valid
law ptlc_reclaim_with_signature_requires_reclaim_lock_and_valid_64b_sig:
  for +st: M.EscrowState
  for +id: Nat
  for +maker: Nat
  for +amt: Nat
  for +now: Nat
  for +exp: Nat
  for +pt: Nat
  for +pl: Nat
  for +ed: Nat
  for +rpt: Nat
  for +rpl: Nat
  for +sl: Nat
  for +sok: Bool
  for hdue: {Nat.is_le(exp, now) == True{} : Bool}
  ({M.ptlcs_find(M.st_ptlcs(st), id) == Some{M.PtlcRec{id, maker, amt, exp, pt, pl, ed, False{}, rpt, rpl}} : Maybe<&2, M.PtlcEntry>} ->
   {M.ptlc_reclaim(st, True{}, maker, id, now, sl, sok) == M.EscErr{M.EErrNoReclaimLock{}, st} : M.EscrowRes})
  & ({M.ptlcs_find(M.st_ptlcs(st), id) == Some{M.PtlcRec{id, maker, amt, exp, pt, pl, ed, True{}, rpt, rpl}} : Maybe<&2, M.PtlcEntry>} ->
     ({Nat.is_eq(sl, 64n) == False{} : Bool} ->
      {M.ptlc_reclaim(st, True{}, maker, id, now, sl, sok) == M.EscErr{M.EErrInvalidPointSignature{}, st} : M.EscrowRes})
     & {M.ptlc_reclaim(st, True{}, maker, id, now, 64n, False{}) == M.EscErr{M.EErrInvalidPointSignature{}, st} : M.EscrowRes}
     & {M.esc_is_ok(M.ptlc_reclaim(st, True{}, maker, id, now, 64n, True{})) == True{} : Bool}
     & {M.esc_recipient(M.ptlc_reclaim(st, True{}, maker, id, now, 64n, True{})) == maker : Nat}
     & {M.esc_payout(M.ptlc_reclaim(st, True{}, maker, id, now, 64n, True{})) == amt : Nat})

# Law 23: PTLC Unlock refused at/after expiry (ErrExpired) and Reclaim/ReclaimWithSignature refused before expiry (ErrReclaimNotDue)
law ptlc_unlock_refused_at_or_after_expiry_and_reclaim_before_expiry:
  for +st: M.EscrowState
  for +is_proxy: Bool
  for +with_sig: Bool
  for +sender: Nat
  for +dest: Nat
  for +is_user: Bool
  for +id: Nat
  for +maker: Nat
  for +amt: Nat
  for +now: Nat
  for +exp: Nat
  for +pt: Nat
  for +pl: Nat
  for +ed: Nat
  for +hrl: Bool
  for +rpt: Nat
  for +rpl: Nat
  for +sl: Nat
  for +wok: Bool
  for hfind: {M.ptlcs_find(M.st_ptlcs(st), id) == Some{M.PtlcRec{id, maker, amt, exp, pt, pl, ed, hrl, rpt, rpl}} : Maybe<&2, M.PtlcEntry>}
  ({Bool.or(Nat.is_eq(sl, 32n), Nat.is_eq(sl, 64n)) == True{} : Bool} ->
   {M.is_payable_dest(is_user, M.ptlc_effective_dest(is_proxy, sender, dest)) == True{} : Bool} ->
   {Bool.or(Nat.is_eq(ed, 0n), Nat.is_eq(M.ptlc_effective_dest(is_proxy, sender, dest), ed)) == True{} : Bool} ->
   {Nat.is_le(exp, now) == True{} : Bool} ->
   {M.ptlc_unlock(st, is_proxy, sender, id, dest, is_user, now, sl, wok) == M.EscErr{M.EErrExpired{}, st} : M.EscrowRes})
  & ({with_sig == hrl : Bool} ->
     {Nat.is_lt(now, exp) == True{} : Bool} ->
     {M.ptlc_reclaim(st, with_sig, maker, id, now, sl, wok) == M.EscErr{M.EErrReclaimNotDue{}, st} : M.EscrowRes})

# =============================================================================
# Group 4: Stake Rules (24-28)
# =============================================================================

# Law 24: Stake Create validates amount >= min_stake > 0, months in 1..12, and computes weighted_amount
law stake_create_period_bounds_and_weighted_amount:
  for +st: M.EscrowState
  for +id: Nat
  for +owner: Nat
  for +amt_p: Nat
  for +min_s: Nat
  for +months: Nat
  for +unit_s: Nat
  for +now: Nat
  {M.stake_create(st, id, owner, 0n, min_s, months, unit_s, now) == M.EscErr{M.EErrInvalidTokenOrAmount{}, st} : M.EscrowRes}
  & ({Nat.is_le(min_s, 1n+amt_p) == True{} : Bool} ->
     {M.stake_create(st, id, owner, 1n+amt_p, min_s, 0n, unit_s, now) == M.EscErr{M.EErrInvalidStakingPeriod{}, st} : M.EscrowRes}
     & ({Nat.is_lt(12n, months) == True{} : Bool} ->
        {M.stake_create(st, id, owner, 1n+amt_p, min_s, months, unit_s, now) == M.EscErr{M.EErrInvalidStakingPeriod{}, st} : M.EscrowRes})
     & ({M.stake_period_ok(months) == True{} : Bool} ->
        {M.stakes_has_id(M.st_stakes(st), id) == False{} : Bool} ->
        {M.esc_is_ok(M.stake_create(st, id, owner, 1n+amt_p, min_s, months, unit_s, now)) == True{} : Bool}
        & {M.stakes_find(M.st_stakes(M.esc_state(M.stake_create(st, id, owner, 1n+amt_p, min_s, months, unit_s, now))), owner, id)
           == Some{M.StkRec{id, owner, 1n+amt_p, M.stake_weight(months, 1n+amt_p), now, 0n, Nat.add(now, Nat.mul(months, unit_s))}} : Maybe<&2, M.StakeEntry>}))

# Law 25: Stake weighted_amount is monotone in months and >= amount for all months >= 1
law stake_weighted_amount_monotone_in_months_and_bounded:
  for +m1p: Nat
  for +m2: Nat
  for +amt: Nat
  for hle: {Nat.is_le(1n+m1p, m2) == True{} : Bool}
  {Nat.is_le(amt, M.stake_weight(1n+m1p, amt)) == True{} : Bool}
  & {Nat.is_le(M.stake_weight(1n+m1p, amt), M.stake_weight(m2, amt)) == True{} : Bool}

# Law 26: Stake Cancel pays positive value at most once across BOTH pre-DP and post-DP eras
law claim_pays_once:
  for +st: M.EscrowState
  for +dp1: Bool
  for +dp2: Bool
  for +owner: Nat
  for +id: Nat
  for +amt: Nat
  for +wa: Nat
  for +stt: Nat
  for +exp: Nat
  for +now1: Nat
  for +now2: Nat
  for hfind: {M.stakes_find(M.st_stakes(st), owner, id) == Some{M.StkRec{id, owner, amt, wa, stt, 0n, exp}} : Maybe<&2, M.StakeEntry>}
  for hdue: {Nat.is_le(exp, now1) == True{} : Bool}
  {M.esc_is_ok(M.stake_cancel(st, dp1, owner, id, now1)) == True{} : Bool}
  & {M.esc_payout(M.stake_cancel(st, dp1, owner, id, now1)) == amt : Nat}
  & {M.esc_payout(M.stake_cancel(M.esc_state(M.stake_cancel(st, dp1, owner, id, now1)), dp2, owner, id, now2)) == 0n : Nat}

# Law 27: Pre-DP Stake Cancel overwrites revoke_time with 0 payout vs Post-DP ErrStakeAlreadyRevoked
law stake_cancel_pre_dp_zero_overwrite_vs_post_dp_already_revoked:
  for +st: M.EscrowState
  for +dp1: Bool
  for +owner: Nat
  for +id: Nat
  for +amt: Nat
  for +wa: Nat
  for +stt: Nat
  for +exp: Nat
  for +t1: Nat
  for +now2: Nat
  for hfind: {M.stakes_find(M.st_stakes(st), owner, id) == Some{M.StkRec{id, owner, amt, wa, stt, 0n, exp}} : Maybe<&2, M.StakeEntry>}
  for hdue1: {Nat.is_le(exp, 1n+t1) == True{} : Bool}
  for hdue2: {Nat.is_le(exp, now2) == True{} : Bool}
  {M.stake_cancel(M.esc_state(M.stake_cancel(st, dp1, owner, id, 1n+t1)), True{}, owner, id, now2)
   == M.EscErr{M.EErrStakeAlreadyRevoked{}, M.esc_state(M.stake_cancel(st, dp1, owner, id, 1n+t1))} : M.EscrowRes}
  & {M.esc_is_ok(M.stake_cancel(M.esc_state(M.stake_cancel(st, dp1, owner, id, 1n+t1)), False{}, owner, id, now2)) == True{} : Bool}
  & {M.esc_payout(M.stake_cancel(M.esc_state(M.stake_cancel(st, dp1, owner, id, 1n+t1)), False{}, owner, id, now2)) == 0n : Nat}
  & {M.stakes_find(M.st_stakes(M.esc_state(M.stake_cancel(M.esc_state(M.stake_cancel(st, dp1, owner, id, 1n+t1)), False{}, owner, id, now2))), owner, id)
     == Some{M.StkRec{id, owner, 0n, wa, stt, now2, exp}} : Maybe<&2, M.StakeEntry>}

# Law 28: Stake Cancel refused before expiration (now < expiry -> ErrRevokeNotDue)
law stake_cancel_refused_before_expiry:
  for +st: M.EscrowState
  for +dp: Bool
  for +owner: Nat
  for +id: Nat
  for +amt: Nat
  for +wa: Nat
  for +stt: Nat
  for +exp: Nat
  for +now: Nat
  for hfind: {M.stakes_find(M.st_stakes(st), owner, id) == Some{M.StkRec{id, owner, amt, wa, stt, 0n, exp}} : Maybe<&2, M.StakeEntry>}
  for hlt: {Nat.is_lt(now, exp) == True{} : Bool}
  {M.stake_cancel(st, dp, owner, id, now) == M.EscErr{M.EErrRevokeNotDue{}, st} : M.EscrowRes}

# =============================================================================
# Group 5: Plasma.Fuse / CancelFuse Rules (29-33)
# =============================================================================

# Law 29: Plasma Fuse validates amount >= min_fuse > 0 and step quantum, updates vault & [0x02] beneficiary total
law plasma_fuse_validates_min_and_quantum_and_updates_vault:
  for +st: M.EscrowState
  for +id: Nat
  for +owner: Nat
  for +ben: Nat
  for +amt_p: Nat
  for +min_f: Nat
  for +step_p: Nat
  for +fh: Nat
  for +lock_b: Nat
  ({Nat.is_lt(1n+amt_p, min_f) == True{} : Bool} ->
   {M.plasma_fuse(st, id, owner, ben, 1n+amt_p, min_f, 1n+step_p, fh, lock_b) == M.EscErr{M.EErrInvalidTokenOrAmount{}, st} : M.EscrowRes})
  & ({Nat.is_eq(Nat.mod(1n+amt_p, 1n+step_p), 0n) == False{} : Bool} ->
     {M.plasma_fuse(st, id, owner, ben, 1n+amt_p, min_f, 1n+step_p, fh, lock_b) == M.EscErr{M.EErrInvalidTokenOrAmount{}, st} : M.EscrowRes})
  & ({Nat.is_le(min_f, 1n+amt_p) == True{} : Bool} ->
     {Nat.is_eq(Nat.mod(1n+amt_p, 1n+step_p), 0n) == True{} : Bool} ->
     {M.fusions_has_id(M.st_fusions(st), id) == False{} : Bool} ->
     {M.esc_is_ok(M.plasma_fuse(st, id, owner, ben, 1n+amt_p, min_f, 1n+step_p, fh, lock_b)) == True{} : Bool}
     & {M.st_plasma_vault(M.esc_state(M.plasma_fuse(st, id, owner, ben, 1n+amt_p, min_f, 1n+step_p, fh, lock_b)))
        == Nat.add(M.st_plasma_vault(st), 1n+amt_p) : Nat}
     & {M.ben_get(M.st_ben_totals(M.esc_state(M.plasma_fuse(st, id, owner, ben, 1n+amt_p, min_f, 1n+step_p, fh, lock_b))), ben)
        == Nat.add(M.ben_get(M.st_ben_totals(st), ben), 1n+amt_p) : Nat})

# Law 30: Plasma CancelFuse pays at most once (second CancelFuse fails with ErrDataNonExistent)
law reclaim_pays_once:
  for +st: M.EscrowState
  for +owner: Nat
  for +id: Nat
  for +h1: Nat
  for +h2: Nat
  for +rcp: Nat
  for +pay: Nat
  for +st1: M.EscrowState
  for hnd: {M.fusions_no_dup(M.st_fusions(st)) == True{} : Bool}
  for hok: {M.plasma_cancel_fuse(st, owner, id, h1) == M.EscOk{rcp, pay, st1} : M.EscrowRes}
  {M.plasma_cancel_fuse(st1, owner, id, h2) == M.EscErr{M.EErrDataNonExistent{}, st1} : M.EscrowRes}
  & {M.esc_payout(M.plasma_cancel_fuse(st1, owner, id, h2)) == 0n : Nat}

# Law 31: Plasma CancelFuse refused before expiration height (frontier_h < exp_h -> ErrRevokeNotDue)
law plasma_cancel_fuse_refused_before_expiration_height:
  for +st: M.EscrowState
  for +owner: Nat
  for +id: Nat
  for +amt: Nat
  for +exp_h: Nat
  for +ben: Nat
  for +fh: Nat
  for hfind: {M.fusions_find(M.st_fusions(st), owner, id) == Some{M.FusRec{id, owner, amt, exp_h, ben}} : Maybe<&2, M.FusionEntry>}
  for hlt: {Nat.is_lt(fh, exp_h) == True{} : Bool}
  {M.plasma_cancel_fuse(st, owner, id, fh) == M.EscErr{M.EErrRevokeNotDue{}, st} : M.EscrowRes}

# Law 32: Plasma CancelFuse decrements beneficiary [0x02] total, preserves other beneficiaries, and deletes [0x02] when reaching 0
law plasma_cancel_fuse_decrements_and_deletes_zero_beneficiary:
  for +st: M.EscrowState
  for +owner: Nat
  for +id: Nat
  for +amt: Nat
  for +exp_h: Nat
  for +ben: Nat
  for +other: Nat
  for +fh: Nat
  for hnd: {M.ben_no_dup(M.st_ben_totals(st)) == True{} : Bool}
  for hfind: {M.fusions_find(M.st_fusions(st), owner, id) == Some{M.FusRec{id, owner, amt, exp_h, ben}} : Maybe<&2, M.FusionEntry>}
  for hdue: {Nat.is_le(exp_h, fh) == True{} : Bool}
  {M.ben_get(M.st_ben_totals(M.esc_state(M.plasma_cancel_fuse(st, owner, id, fh))), ben)
   == Nat.sub(M.ben_get(M.st_ben_totals(st), ben), amt) : Nat}
  & ({Nat.is_eq(other, ben) == False{} : Bool} ->
     {M.ben_get(M.st_ben_totals(M.esc_state(M.plasma_cancel_fuse(st, owner, id, fh))), other)
      == M.ben_get(M.st_ben_totals(st), other) : Nat})
  & ({M.ben_get(M.st_ben_totals(st), ben) == amt : Nat} ->
     {M.ben_key_present(M.st_ben_totals(M.esc_state(M.plasma_cancel_fuse(st, owner, id, fh))), ben) == False{} : Bool})
  & ({Nat.is_lt(amt, M.ben_get(M.st_ben_totals(st), ben)) == True{} : Bool} ->
     {M.ben_key_present(M.st_ben_totals(M.esc_state(M.plasma_cancel_fuse(st, owner, id, fh))), ben) == True{} : Bool})

# Law 33: Plasma fusion vault conservation ([0x01] fusions == [0x02] beneficiary totals == plasma_vault across Fuse & CancelFuse)
law plasma_fusion_vault_conservation:
  for +st: M.EscrowState
  for +id: Nat
  for +owner: Nat
  for +ben: Nat
  for +amt: Nat
  for +min_f: Nat
  for +step_u: Nat
  for +fh: Nat
  for +lock_b: Nat
  for hnd: {M.ben_no_dup(M.st_ben_totals(st)) == True{} : Bool}
  for hsum: {M.sum_ben_totals(M.st_ben_totals(st)) == M.sum_fusions(M.st_fusions(st)) : Nat}
  for hper: (@+b: Nat -> {M.ben_get(M.st_ben_totals(st), b) == M.sum_fusions_for(M.st_fusions(st), b) : Nat})
  for hvlt: {M.st_plasma_vault(st) == M.sum_fusions(M.st_fusions(st)) : Nat}
  ({M.ben_no_dup(M.st_ben_totals(M.esc_state(M.plasma_fuse(st, id, owner, ben, amt, min_f, step_u, fh, lock_b)))) == True{} : Bool}
   & {M.sum_ben_totals(M.st_ben_totals(M.esc_state(M.plasma_fuse(st, id, owner, ben, amt, min_f, step_u, fh, lock_b))))
      == M.sum_fusions(M.st_fusions(M.esc_state(M.plasma_fuse(st, id, owner, ben, amt, min_f, step_u, fh, lock_b)))) : Nat}
   & {M.st_plasma_vault(M.esc_state(M.plasma_fuse(st, id, owner, ben, amt, min_f, step_u, fh, lock_b)))
      == M.sum_fusions(M.st_fusions(M.esc_state(M.plasma_fuse(st, id, owner, ben, amt, min_f, step_u, fh, lock_b)))) : Nat})
  & ({M.ben_no_dup(M.st_ben_totals(M.esc_state(M.plasma_cancel_fuse(st, owner, id, fh)))) == True{} : Bool}
     & {M.sum_ben_totals(M.st_ben_totals(M.esc_state(M.plasma_cancel_fuse(st, owner, id, fh))))
        == M.sum_fusions(M.st_fusions(M.esc_state(M.plasma_cancel_fuse(st, owner, id, fh)))) : Nat}
     & {M.st_plasma_vault(M.esc_state(M.plasma_cancel_fuse(st, owner, id, fh)))
        == M.sum_fusions(M.st_fusions(M.esc_state(M.plasma_cancel_fuse(st, owner, id, fh)))) : Nat})
