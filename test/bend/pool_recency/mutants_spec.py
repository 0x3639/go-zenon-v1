#!/usr/bin/env python3
"""Witnessed model mutant definitions and self-verification runner for `pool_recency`.

Defines POOL_RECENCY_MUTANTS (14 Mutant specs matching test/bend/mutants.py's
Mutant dataclass fields: name, rel_path, old, new, description) so
test/bend/mutants.py can register `pool_recency` cleanly without conflicts.

Running directly (`python3 test/bend/pool_recency/mutants_spec.py`) verifies:
  1. Unmutated PROOF.bend --check-only passes (`ALL PROOFS CHECK`).
  2. Unmutated witness.bend exits 0 and prints `True{}`.
  3. Every one of the 14 mutants in an isolated temp directory:
     - matches exactly 1 occurrence in `rel_path`,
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


POOL_RECENCY_MUTANTS: List[Mutant] = [
    Mutant(
        name="sequencer-lifo-order",
        rel_path="model.bend",
        old="def seq_front_index(cur: Nat, num: Nat) -> Nat:\n  cur",
        new="def seq_front_index(cur: Nat, num: Nat) -> Nat:\n  Nat.sub(num, 1n)",
        description="Embedded sequencer reads newest slot (LIFO) instead of cursor (FIFO)",
    ),
    Mutant(
        name="sequencer-pop-skips-two",
        rel_path="model.bend",
        old="def seq_pop_next(cur: Nat) -> Nat:\n  1n+cur",
        new="def seq_pop_next(cur: Nat) -> Nat:\n  2n+cur",
        description="SequencerPop advances embedded cursor by 2 instead of 1",
    ),
    Mutant(
        name="receive-deletes-permanent-unreceived",
        rel_path="model.bend",
        old="def confirm_receive_keep_unreceived() -> Bool:\n  True{}",
        new="def confirm_receive_keep_unreceived() -> Bool:\n  False{}",
        description="ConfirmReceive deletes permanent [0x04] unreceived index instead of keeping it",
    ),
    Mutant(
        name="sender-mailbox-writes-recipient",
        rel_path="model.bend",
        old="def confirm_receive_hdr_owner(sender: Nat, recipient: Nat) -> Nat:\n  sender",
        new="def confirm_receive_hdr_owner(sender: Nat, recipient: Nat) -> Nat:\n  recipient",
        description="ConfirmReceive records [0x06] receiving header in recipient mailbox instead of sender",
    ),
    Mutant(
        name="recency-active-before-dp-spork",
        rel_path="model.bend",
        old="def recency_dp_gate(dp_active: Bool) -> Bool:\n  dp_active",
        new="def recency_dp_gate(dp_active: Bool) -> Bool:\n  True{}",
        description="Issue #227 recency check enforced even before DynamicPlasmaSpork activates",
    ),
    Mutant(
        name="recency-blocks-embedded",
        rel_path="model.bend",
        old="def recency_exempt_embedded(is_embedded: Bool) -> Bool:\n  is_embedded",
        new="def recency_exempt_embedded(is_embedded: Bool) -> Bool:\n  False{}",
        description="Issue #227 recency check fails to exempt embedded contract blocks",
    ),
    Mutant(
        name="recency-skips-canonical-check",
        rel_path="model.bend",
        old="def recency_canonical_ok(canon: List<&2, HashHeight>, ma: HashHeight) -> Bool:\n  hh_mem(canon, ma)",
        new="def recency_canonical_ok(canon: List<&2, HashHeight>, ma: HashHeight) -> Bool:\n  True{}",
        description="Issue #227 recency check accepts non-canonical MomentumAcknowledged",
    ),
    Mutant(
        name="recency-allows-stale-spork-ack",
        rel_path="model.bend",
        old="def recency_spork_stale(ma_h: Nat, min_h: Nat) -> Bool:\n  Nat.is_lt(ma_h, min_h)",
        new="def recency_spork_stale(ma_h: Nat, min_h: Nat) -> Bool:\n  False{}",
        description="Issue #227 recency check accepts ack predating an enforced spork",
    ),
    Mutant(
        name="recency-keeps-descendants-after-evict",
        rel_path="model.bend",
        old="def recency_evict_stops_chain() -> Bool:\n  True{}",
        new="def recency_evict_stops_chain() -> Bool:\n  False{}",
        description="Recency eviction keeps higher-height descendants after a failing block",
    ),
    Mutant(
        name="pool-cap-blocks-embedded",
        rel_path="model.bend",
        old="def pool_depth_exempt_embedded(is_embedded: Bool) -> Bool:\n  is_embedded",
        new="def pool_depth_exempt_embedded(is_embedded: Bool) -> Bool:\n  False{}",
        description="AccountPool 500-block depth cap erroneously restricts embedded blocks",
    ),
    Mutant(
        name="pool-tiebreak-prefers-larger-hash",
        rel_path="model.bend",
        old="def pool_hash_tiebreak(h1: Nat, h2: Nat) -> Bool:\n  Nat.is_lt(h1, h2)",
        new="def pool_hash_tiebreak(h1: Nat, h2: Nat) -> Bool:\n  Nat.is_gt(h1, h2)",
        description="AccountPool uncommitted fork tie-break prefers larger hash instead of smaller hash",
    ),
    Mutant(
        name="pool-replaces-embedded-changes-hash",
        rel_path="model.bend",
        old="def pool_embedded_is_protected(is_embedded: Bool, changes_hash: Nat) -> Bool:\n  Bool.and(is_embedded, Nat.is_gt(changes_hash, 0n))",
        new="def pool_embedded_is_protected(is_embedded: Bool, changes_hash: Nat) -> Bool:\n  False{}",
        description="AccountPool allows uncommitted forks to replace embedded blocks with non-zero ChangesHash",
    ),
    Mutant(
        name="force-add-drops-higher-blocks",
        rel_path="model.bend",
        old="def force_add_should_replay_higher() -> Bool:\n  True{}",
        new="def force_add_should_replay_higher() -> Bool:\n  False{}",
        description="AccountPool ForceAdd drops higher uncommitted blocks instead of replaying them",
    ),
    Mutant(
        name="genesis-skips-supply-check",
        rel_path="model.bend",
        old="def genesis_check_supplies_gate(ts: List<&2, TokenSupply>, bs: List<&2, GenBalance>) -> Bool:\n  check_token_supplies(ts, bs)",
        new="def genesis_check_supplies_gate(ts: List<&2, TokenSupply>, bs: List<&2, GenBalance>) -> Bool:\n  True{}",
        description="CheckGenesis skips ZTS totalSupply == sum(GenesisBlocks) conservation check",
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
    suite = "pool_recency"
    src_bend = os.path.join(repo_root, "test", "bend")
    src_common = os.path.join(src_bend, "common")
    src_suite = os.path.join(src_bend, suite)

    ver_rc, ver_out = run_bend(bend_bin, repo_root, ["version"])
    print(f"=== {suite} mutant self-verification ({last_nonempty_line(ver_out)}, n={len(POOL_RECENCY_MUTANTS)}) ===")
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
    total = len(POOL_RECENCY_MUTANTS)

    for m in POOL_RECENCY_MUTANTS:
        tmp_dir = tempfile.mkdtemp(prefix=f"go-zenon-pool-recency-{m.name}-")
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

            p_rc, p_out = run_bend(bend_bin, tmp_dir, [f"test/bend/{suite}/PROOF.bend", "--check-only"])
            w_rc, w_out = run_bend(bend_bin, tmp_dir, [f"test/bend/{suite}/witness.bend"])

            proof_passed = (p_rc == 0) or ("ALL PROOFS CHECK" in p_out)
            proof_has_fail = "SOME PROOFS FAIL" in p_out
            wit_val = last_nonempty_line(w_out)
            wit_flipped = (w_rc == 0) and (wit_val in ("False{}", "False"))

            if proof_passed:
                print(f"  [MISSED] {suite}/{m.name}: PROOF STILL PASSED (witness={wit_val!r})", file=sys.stderr)
            elif not proof_has_fail:
                print(f"  [ERROR]  {suite}/{m.name}: PROOF failed without SOME PROOFS FAIL (rc={p_rc})", file=sys.stderr)
            elif not wit_flipped:
                print(f"  [MISSED] {suite}/{m.name}: PROOF failed but witness={wit_val!r} (rc={w_rc})", file=sys.stderr)
            else:
                caught += 1
                print(f"  [caught] {suite}/{m.name}: proof=SOME PROOFS FAIL, witness={base_val} -> {wit_val}")
        finally:
            shutil.rmtree(tmp_dir, ignore_errors=True)

    print(f"  summary ({suite}): {caught}/{total} caught")
    return 0 if (total > 0 and caught == total) else 1


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Self-verify all 14 pool_recency witnessed mutants.")
    parser.add_argument("--root", default=None, help="Repository root containing test/bend")
    parser.add_argument("--bend-bin", default=None, help="Explicit path to bend 2.0.40 binary")
    args = parser.parse_args(argv)

    script_dir = os.path.dirname(os.path.abspath(__file__))
    repo_root = args.root or os.path.abspath(os.path.join(script_dir, "..", "..", ".."))
    bend_bin = resolve_bend_bin(args.bend_bin)
    return verify_all_mutants(repo_root, bend_bin)


if __name__ == "__main__":
    sys.exit(main())
