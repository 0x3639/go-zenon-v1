#!/usr/bin/env python3
"""Witnessed model mutant definitions and self-verification runner for `escrow`.

Defines ESCROW_MUTANTS (17 Mutant specs matching test/bend/mutants.py's
Mutant dataclass fields: name, rel_path, old, new, description) so
test/bend/mutants.py can register `escrow` cleanly without conflicts.

Running directly (`python3 test/bend/escrow/mutants_spec.py`) verifies:
  1. Unmutated PROOF.bend --check-only passes (`ALL PROOFS CHECK`).
  2. Unmutated witness.bend exits 0 and prints `True{}`.
  3. Every one of the 17 mutants in an isolated temp directory:
     - matches exactly 1 occurrence in `rel_path`,
     - mutated `model.bend` itself typechecks cleanly (`ALL PROOFS CHECK`),
     - fails PROOF.bend --check-only with `SOME PROOFS FAIL`, AND
     - flips witness.bend cleanly from `True{}` to `False{}`.
"""

import argparse
import dataclasses
import os
import shutil
import subprocess
import sys
import tempfile
from typing import List, Optional, Tuple


@dataclasses.dataclass(frozen=True)
class Mutant:
    name: str
    rel_path: str
    old: str
    new: str
    description: str


ESCROW_MUTANTS: List[Mutant] = [
    Mutant(
        name="htlc-unlock-allows-at-expiry",
        rel_path="model.bend",
        old="def htlc_unlock_window(now: Nat, expiry: Nat) -> Bool:\n  Nat.is_lt(now, expiry)",
        new="def htlc_unlock_window(now: Nat, expiry: Nat) -> Bool:\n  Nat.is_le(now, expiry)",
        description="HTLC Unlock permits now == expiry instead of strict now < expiry (overlapping reclaim window)",
    ),
    Mutant(
        name="htlc-unlock-keeps-entry",
        rel_path="model.bend",
        old="def htlc_unlock_should_delete() -> Bool:\n  True{}",
        new="def htlc_unlock_should_delete() -> Bool:\n  False{}",
        description="HTLC Unlock fails to delete [0x01] entry, allowing double-unlock",
    ),
    Mutant(
        name="htlc-unlock-pays-sender",
        rel_path="model.bend",
        old="def htlc_unlock_recipient(sender: Nat, taker: Nat) -> Nat:\n  taker",
        new="def htlc_unlock_recipient(sender: Nat, taker: Nat) -> Nat:\n  sender",
        description="HTLC Unlock pays caller/proxy instead of HashLocked taker",
    ),
    Mutant(
        name="htlc-proxy-default-denied",
        rel_path="model.bend",
        old="def htlc_proxy_default() -> Bool:\n  True{}",
        new="def htlc_proxy_default() -> Bool:\n  False{}",
        description="HTLC absent [0x02] proxy entry defaults to denied instead of allowed",
    ),
    Mutant(
        name="htlc-skips-post-dp-255-gate",
        rel_path="model.bend",
        old="def htlc_post_dp_len_ok(dp_active: Bool, plen: Nat) -> Bool:\n  Bool.or(Bool.not(dp_active), Nat.is_le(plen, 255n))",
        new="def htlc_post_dp_len_ok(dp_active: Bool, plen: Nat) -> Bool:\n  True{}",
        description="HTLC Unlock skips post-DP <= 255B preimage send gate",
    ),
    Mutant(
        name="htlc-reclaim-ignores-maker",
        rel_path="model.bend",
        old="def htlc_reclaim_maker_ok(sender: Nat, maker: Nat) -> Bool:\n  Nat.is_eq(sender, maker)",
        new="def htlc_reclaim_maker_ok(sender: Nat, maker: Nat) -> Bool:\n  True{}",
        description="HTLC Reclaim permits non-maker caller to reclaim entry",
    ),
    Mutant(
        name="htlc-skips-hashlock-check",
        rel_path="model.bend",
        old="def htlc_hash_matches(preimage_hash: Nat, hash_lock: Nat) -> Bool:\n  Nat.is_eq(preimage_hash, hash_lock)",
        new="def htlc_hash_matches(preimage_hash: Nat, hash_lock: Nat) -> Bool:\n  True{}",
        description="HTLC Unlock skips hash(preimage) == HashLock verification",
    ),
    Mutant(
        name="ptlc-allows-secp256k1-reclaim-lock",
        rel_path="model.bend",
        old="def ptlc_reclaim_point_type_ok(pt: Nat) -> Bool:\n  Nat.is_le(pt, 1n)",
        new="def ptlc_reclaim_point_type_ok(pt: Nat) -> Bool:\n  Nat.is_le(pt, 2n)",
        description="PTLC CreateWithReclaimLock permits forbidden Secp256k1Point (type 2) reclaim lock",
    ),
    Mutant(
        name="ptlc-allows-zero-dest-for-secp256k1",
        rel_path="model.bend",
        old="def ptlc_secp256k1_requires_dest() -> Bool:\n  True{}",
        new="def ptlc_secp256k1_requires_dest() -> Bool:\n  False{}",
        description="PTLC Create allows ZeroAddress open destination for Secp256k1Point locks",
    ),
    Mutant(
        name="ptlc-proxy-unlock-pays-sender",
        rel_path="model.bend",
        old="def ptlc_effective_dest(is_proxy: Bool, sender: Nat, dest: Nat) -> Nat:\n  pick_nat(is_proxy, dest, sender)",
        new="def ptlc_effective_dest(is_proxy: Bool, sender: Nat, dest: Nat) -> Nat:\n  sender",
        description="PTLC ProxyUnlock pays caller sender instead of explicit destination argument",
    ),
    Mutant(
        name="ptlc-reclaim-skips-lock-check",
        rel_path="model.bend",
        old="def ptlc_reclaim_must_have_no_lock(has_lock: Bool) -> Bool:\n  Bool.not(has_lock)",
        new="def ptlc_reclaim_must_have_no_lock(has_lock: Bool) -> Bool:\n  True{}",
        description="PTLC Reclaim bypasses [0x02] reclaim lock signature requirement",
    ),
    Mutant(
        name="ptlc-secp256k1-bad-scalar-wrong-err",
        rel_path="model.bend",
        old="def ptlc_scalar_err() -> EscrowErr:\n  EErrInvalidPointScalar{}",
        new="def ptlc_scalar_err() -> EscrowErr:\n  EErrInvalidPointSignature{}",
        description="PTLC Secp256k1 scalar failure returns ErrInvalidPointSignature instead of ErrInvalidPointScalar",
    ),
    Mutant(
        name="stake-cancel-post-dp-allows-second",
        rel_path="model.bend",
        old="def stake_post_dp_reject_revoked(dp_active: Bool, revoke_time: Nat) -> Bool:\n  Bool.and(dp_active, Nat.is_gt(revoke_time, 0n))",
        new="def stake_post_dp_reject_revoked(dp_active: Bool, revoke_time: Nat) -> Bool:\n  False{}",
        description="Post-DP Stake.Cancel fails to reject already-revoked entry with ErrStakeAlreadyRevoked",
    ),
    Mutant(
        name="stake-cancel-keeps-amount-nonzero",
        rel_path="model.bend",
        old="def stake_cancel_new_amount(old_amt: Nat) -> Nat:\n  0n",
        new="def stake_cancel_new_amount(old_amt: Nat) -> Nat:\n  old_amt",
        description="Stake.Cancel leaves entry amount non-zero, enabling double-payout on second cancel",
    ),
    Mutant(
        name="plasma-cancel-early-before-expiry",
        rel_path="model.bend",
        old="def plasma_cancel_due(frontier_h: Nat, exp_h: Nat) -> Bool:\n  Nat.is_le(exp_h, frontier_h)",
        new="def plasma_cancel_due(frontier_h: Nat, exp_h: Nat) -> Bool:\n  True{}",
        description="Plasma.CancelFuse ignores expirationHeight and allows premature cancellation",
    ),
    Mutant(
        name="plasma-cancel-keeps-zero-beneficiary",
        rel_path="model.bend",
        old="def ben_delete_on_zero() -> Bool:\n  True{}",
        new="def ben_delete_on_zero() -> Bool:\n  False{}",
        description="Plasma.CancelFuse retains zeroed [0x02] beneficiary entry instead of deleting it",
    ),
    Mutant(
        name="vm-failed-call-skips-refund",
        rel_path="model.bend",
        old="def vm_rollback_refund_amount(sent_amt: Nat) -> Nat:\n  sent_amt",
        new="def vm_rollback_refund_amount(sent_amt: Nat) -> Nat:\n  0n",
        description="VM rollbackEmbedded drops caller refund on failed contract call (loses value)",
    ),
]


def resolve_bend_bin(explicit: Optional[str] = None) -> str:
    if explicit and os.path.isfile(explicit) and os.access(explicit, os.X_OK):
        return explicit
    env_bin = os.environ.get("BEND_BIN", "")
    if env_bin and os.path.isfile(env_bin) and os.access(env_bin, os.X_OK):
        return env_bin
    home_bin = os.path.expanduser("~/.bend/bin/bend")
    if os.path.isfile(home_bin) and os.access(home_bin, os.X_OK):
        return home_bin
    found = shutil.which("bend")
    if found:
        return found
    raise FileNotFoundError("bend binary not found (checked BEND_BIN, ~/.bend/bin/bend, PATH)")


def last_nonempty_line(text: str) -> str:
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    return lines[-1] if lines else ""


def extract_failure_location(text: str) -> str:
    for ln in text.splitlines():
        s = ln.strip()
        if s.startswith("Location:"):
            return s
    return ""


def run_bend(bend_bin: str, workdir: str, args: List[str]) -> Tuple[int, str]:
    env = dict(os.environ)
    env["BEND_NO_TELEMETRY"] = "1"
    proc = subprocess.run(
        [bend_bin] + args,
        cwd=workdir,
        env=env,
        capture_output=True,
        text=True,
    )
    out = (proc.stdout or "") + ("\n" + proc.stderr if proc.stderr else "")
    return proc.returncode, out


def verify_all_mutants(repo_root: str, bend_bin: str) -> int:
    suite = "escrow"
    src_bend = os.path.join(repo_root, "test", "bend")
    src_common = os.path.join(src_bend, "common")
    src_suite = os.path.join(src_bend, suite)

    ver_rc, ver_out = run_bend(bend_bin, repo_root, ["version"])
    print(f"=== {suite} mutant self-verification ({last_nonempty_line(ver_out)}, n={len(ESCROW_MUTANTS)}) ===")
    if ver_rc != 0:
        print(f"ERROR: bend version failed: {ver_out}", file=sys.stderr)
        return 2

    # Baseline PROOF.bend
    base_p_rc, base_p_out = run_bend(bend_bin, repo_root, [f"test/bend/{suite}/PROOF.bend", "--check-only"])
    if base_p_rc != 0 or "ALL PROOFS CHECK" not in base_p_out:
        print(f"  [ERROR]  baseline PROOF.bend failed (rc={base_p_rc}):\n{base_p_out}", file=sys.stderr)
        return 2
    print(f"  [ok]     {suite} baseline PROOF.bend: ALL PROOFS CHECK")

    # Baseline witness.bend
    base_w_rc, base_w_out = run_bend(bend_bin, repo_root, [f"test/bend/{suite}/witness.bend"])
    base_val = last_nonempty_line(base_w_out)
    if base_w_rc != 0 or base_val not in ("True{}", "True"):
        print(f"  [ERROR]  baseline witness.bend failed (rc={base_w_rc}, out={base_val!r})", file=sys.stderr)
        return 2
    print(f"  [ok]     {suite} baseline witness.bend: {base_val}")

    caught = 0
    total = len(ESCROW_MUTANTS)

    for m in ESCROW_MUTANTS:
        tmp_dir = tempfile.mkdtemp(prefix=f"go-zenon-escrow-{m.name}-")
        try:
            dest_bend = os.path.join(tmp_dir, "test", "bend")
            os.makedirs(dest_bend, exist_ok=True)
            shutil.copytree(src_common, os.path.join(dest_bend, "common"))
            shutil.copytree(src_suite, os.path.join(dest_bend, suite))

            target = os.path.join(dest_bend, suite, m.rel_path)
            with open(target, "r", encoding="utf-8") as fh:
                orig = fh.read()
            count = orig.count(m.old)
            if count != 1:
                print(f"  [ERROR]  {suite}/{m.name}: expected 1 match in {m.rel_path}, found {count}", file=sys.stderr)
                continue
            mutated = orig.replace(m.old, m.new, 1)
            with open(target, "w", encoding="utf-8") as fh:
                fh.write(mutated)

            m_rc, m_out = run_bend(bend_bin, tmp_dir, [f"test/bend/{suite}/model.bend", "--check-only"])
            if m_rc != 0 or "ALL PROOFS CHECK" not in m_out:
                print(f"  [ERROR]  {suite}/{m.name}: mutated model.bend failed typecheck (rc={m_rc}):\n{m_out}", file=sys.stderr)
                continue

            p_rc, p_out = run_bend(bend_bin, tmp_dir, [f"test/bend/{suite}/PROOF.bend", "--check-only"])
            w_rc, w_out = run_bend(bend_bin, tmp_dir, [f"test/bend/{suite}/witness.bend"])

            proof_passed = (p_rc == 0) or ("ALL PROOFS CHECK" in p_out)
            proof_has_fail = "SOME PROOFS FAIL" in p_out
            wit_val = last_nonempty_line(w_out)
            wit_flipped = (w_rc == 0) and (wit_val in ("False{}", "False"))
            loc = extract_failure_location(p_out)

            if proof_passed:
                print(f"  [MISSED] {suite}/{m.name}: PROOF STILL PASSED (witness={wit_val!r})", file=sys.stderr)
            elif not proof_has_fail:
                print(f"  [ERROR]  {suite}/{m.name}: PROOF failed without SOME PROOFS FAIL (rc={p_rc})", file=sys.stderr)
            elif not wit_flipped:
                print(f"  [MISSED] {suite}/{m.name}: PROOF failed but witness={wit_val!r} (rc={w_rc})", file=sys.stderr)
            else:
                caught += 1
                print(f"  [caught] {suite}/{m.name}: proof=SOME PROOFS FAIL ({loc}), witness={base_val} -> {wit_val}")
        finally:
            shutil.rmtree(tmp_dir, ignore_errors=True)

    print(f"  summary ({suite}): {caught}/{total} caught")
    return 0 if (total > 0 and caught == total) else 1


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Self-verify all 17 escrow witnessed mutants.")
    parser.add_argument("--root", default=None, help="Repository root containing test/bend")
    parser.add_argument("--bend-bin", default=None, help="Explicit path to bend 2.0.40 binary")
    args = parser.parse_args(argv)

    script_dir = os.path.dirname(os.path.abspath(__file__))
    repo_root = args.root or os.path.abspath(os.path.join(script_dir, "..", "..", ".."))
    bend_bin = resolve_bend_bin(args.bend_bin)
    return verify_all_mutants(repo_root, bend_bin)


if __name__ == "__main__":
    sys.exit(main())
