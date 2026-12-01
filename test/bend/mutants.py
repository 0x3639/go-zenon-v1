#!/usr/bin/env python3
"""Witnessed model mutant registry, applicator, and strict judge for go-zenon-v1.

Implements Step 3 of spec/09-BEND-FORMAL-VERIFICATION.md:
- Applies exact single-occurrence mutations to an isolated copy of test/bend/
  (never modifies production files in-place).
- Judges each mutant strictly:
    1. Unmutated witness.bend must exit 0 and print `True{}`.
    2. Mutated PROOF.bend --check-only must fail with `SOME PROOFS FAIL`
       (never `ALL PROOFS CHECK`, and never a silent parse/infra error).
    3. Mutated witness.bend must exit 0 and print `False{}`.
- Only a mutant satisfying ALL THREE conditions is marked `caught`.
"""

import argparse
import dataclasses
import os
import shutil
import sys
from typing import Dict, List, Optional, Tuple


@dataclasses.dataclass(frozen=True)
class Mutant:
    name: str
    rel_path: str
    old: str
    new: str
    description: str


MUTANTS: Dict[str, List[Mutant]] = {
    "arith_abi": [
        Mutant(
            name="floor-uses-trunc",
            rel_path="model.bend",
            old="Arith.Int.neg_of_nat(Arith.ceil_div(1n+p, b))",
            new="Arith.Int.neg_of_nat(Nat.div(1n+p, b))",
            description="FloorDiv on negative dividend uses truncating Nat.div instead of ceil_div",
        ),
        Mutant(
            name="limb-carry-dropped",
            rel_path="model.bend",
            old="+st1 = add_limb(base, a1, b1, step_carry(st0))",
            new="+st1 = add_limb(base, a1, b1, 0n)",
            description="u256_add drops carry from limb 0 into limb 1",
        ),
        Mutant(
            name="sub-borrow-dropped",
            rel_path="model.bend",
            old="+st1 = sub_limb(base, a1, b1, step_carry(st0))",
            new="+st1 = sub_limb(base, a1, b1, 0n)",
            description="u256_sub drops borrow from limb 0 into limb 1",
        ),
        Mutant(
            name="zero-minimal-writes-0x00",
            rel_path="model.bend",
            old="def minimal_empty_result() -> List<&2, Nat>:\n  Nil{}",
            new="def minimal_empty_result() -> List<&2, Nat>:\n  [0n]",
            description="ToMinimalBytes(0) emits [0x00] instead of empty slice []",
        ),
        Mutant(
            name="bech32-pad-false",
            rel_path="model.bend",
            old="def bech32_decode_pad() -> Bool:\n  True{}",
            new="def bech32_decode_pad() -> Bool:\n  False{}",
            description="Bech32 5->8 bit conversion uses pad=False instead of Zenon's pad=True",
        ),
        Mutant(
            name="abi-aliasing-budget-skipped",
            rel_path="model.bend",
            old="def abi_budget_check(buf_len: Nat, decoded: Nat, elem_len: Nat) -> Bool:\n  Nat.is_le(elem_len, Nat.sub(buf_len, decoded))",
            new="def abi_budget_check(buf_len: Nat, decoded: Nat, elem_len: Nat) -> Bool:\n  True{}",
            description="Issue #269 dynamic aliasing cumulative byte budget check disabled",
        ),
        Mutant(
            name="abi-aliasing-resets-decoded",
            rel_path="model.bend",
            old="def abi_next_decoded(decoded: Nat, elem_len: Nat) -> Nat:\n  Nat.add(decoded, elem_len)",
            new="def abi_next_decoded(decoded: Nat, elem_len: Nat) -> Nat:\n  0n",
            description="Issue #269 decoded byte counter resets to 0 after each element",
        ),
        Mutant(
            name="abi-bool-ignores-high-bytes",
            rel_path="model.bend",
            old="def abi_bool_hi_ok(hi: List<&2, Nat>) -> Bool:\n  all_zero(hi)",
            new="def abi_bool_hi_ok(hi: List<&2, Nat>) -> Bool:\n  True{}",
            description="ABI strict bool decoder ignores non-zero upper 31 padding bytes",
        ),
        Mutant(
            name="abi-trailing-bytes-ignored",
            rel_path="model.bend",
            old="def abi_trailing_len_ok(repacked_len: Nat, raw_len: Nat) -> Bool:\n  Nat.is_eq(Nat.add(repacked_len, 4n), raw_len)",
            new="def abi_trailing_len_ok(repacked_len: Nat, raw_len: Nat) -> Bool:\n  Nat.is_le(Nat.add(repacked_len, 4n), raw_len)",
            description="ABI trailing-bytes check accepts raw payloads longer than repacked+4",
        ),
        Mutant(
            name="abi-dynamic-array-adds-head-offset",
            rel_path="model.bend",
            old="def abi_fixed_dyn_array_has_outer_offset() -> Bool:\n  False{}",
            new="def abi_fixed_dyn_array_has_outer_offset() -> Bool:\n  True{}",
            description="Zenon T[N] of dynamic elements prepends an extraneous outer offset word",
        ),
        Mutant(
            name="u256-mul-high-limb-dropped",
            rel_path="model.bend",
            old=(
                "      hi4 = Nat.add(Nat.mul(a1, b3), Nat.add(Nat.mul(a2, b2), Nat.mul(a3, b1)))\n"
                "      hi5 = Nat.add(Nat.mul(a2, b3), Nat.mul(a3, b2))\n"
                "      hi6 = Nat.mul(a3, b3)\n"
                "      hi_total = Nat.add(c4, Nat.add(hi4, Nat.mul(base, Nat.add(hi5, Nat.mul(base, hi6)))))"
            ),
            new="      hi_total = c4",
            description="u256_mul overflow flag ignores upper cross-product limbs hi4/hi5/hi6",
        ),
        Mutant(
            name="amount-78-digits-accepted",
            rel_path="model.bend",
            old="def max_amount_digits() -> Nat:\n  77n",
            new="def max_amount_digits() -> Nat:\n  78n",
            description="JSON amount decimal cap raised from MaxAmountDigits=77 to 78",
        ),
    ],
    "storage_overlay": [
        Mutant(
            name="delete-falls-through-to-base",
            rel_path="model.bend",
            old="def overlay_deleted_result(hot: List<&2, KVEntry>, base: List<&2, KVEntry>, k: Nat) -> Maybe<&2, Nat>:\n  None{}",
            new="def overlay_deleted_result(hot: List<&2, KVEntry>, base: List<&2, KVEntry>, k: Nat) -> Maybe<&2, Nat>:\n  overlay_fallback_get(hot, base, k)",
            description="FlatOverlay.Get ignores Deleted tombstone and falls through to hot/base store",
        ),
        Mutant(
            name="reset-wipes-pre-save-writes",
            rel_path="model.bend",
            old="def overlay_reset_steps(d: Nat, undo: List<&2, UndoEntry>) -> Nat:\n  d",
            new="def overlay_reset_steps(d: Nat, undo: List<&2, UndoEntry>) -> Nat:\n  List.length(&2, UndoEntry, undo)",
            description="FlatOverlay.Reset rewinds entire undoLog to 0 instead of checkpoint depth d",
        ),
        Mutant(
            name="done-discards-writes",
            rel_path="model.bend",
            old="def overlay_done_keep() -> Bool:\n  True{}",
            new="def overlay_done_keep() -> Bool:\n  False{}",
            description="FlatOverlay.Done rewinds and discards writes since Save instead of committing",
        ),
        Mutant(
            name="changes-unsorted",
            rel_path="model.bend",
            old="def patch_sort_enabled() -> Bool:\n  True{}",
            new="def patch_sort_enabled() -> Bool:\n  False{}",
            description="FlatOverlay.Changes omits canonical ascending key sort",
        ),
        Mutant(
            name="rollback-restores-post-value",
            rel_path="model.bend",
            old="def rb_entry_put_existing(k: Nat, prior: Nat, post: Nat) -> PatchEntry:\n  PPut{k, prior}",
            new="def rb_entry_put_existing(k: Nat, prior: Nat, post: Nat) -> PatchEntry:\n  PPut{k, post}",
            description="RollbackPatch records post-image value instead of prior value on overwrite",
        ),
        Mutant(
            name="rollback-misses-prior-value-on-overwrite",
            rel_path="model.bend",
            old="def rb_entry_put_existing(k: Nat, prior: Nat, post: Nat) -> PatchEntry:\n  PPut{k, prior}",
            new="def rb_entry_put_existing(k: Nat, prior: Nat, post: Nat) -> PatchEntry:\n  PDel{k}",
            description="RollbackPatch emits PDel instead of restoring prior value on overwrite",
        ),
        Mutant(
            name="native-delete-skips-rollback-entry",
            rel_path="model.bend",
            old="def rb_entry_del_existing(k: Nat, prior: Nat) -> List<&2, PatchEntry>:\n  [PPut{k, prior}]",
            new="def rb_entry_del_existing(k: Nat, prior: Nat) -> List<&2, PatchEntry>:\n  Nil{}",
            description="Native frontier Delete omits rollback restoration entry for deleted existing key",
        ),
        Mutant(
            name="cache-delete-removes-height-marker",
            rel_path="model.bend",
            old="def cache_delete_writes_zero() -> Bool:\n  True{}",
            new="def cache_delete_writes_zero() -> Bool:\n  False{}",
            description="ChainCache Delete removes entry instead of writing explicit zero-marker at height",
        ),
        Mutant(
            name="cache-prune-deletes-baseline",
            rel_path="model.bend",
            old="def prune_should_drop(has_later: Bool) -> Bool:\n  has_later",
            new="def prune_should_drop(has_later: Bool) -> Bool:\n  True{}",
            description="pruneAccountCache drops all entries <= ackHeight including newest baseline",
        ),
        Mutant(
            name="cache-find-returns-higher-height",
            rel_path="model.bend",
            old="def cache_height_ok(h: Nat, target: Nat) -> Bool:\n  Nat.is_le(h, target)",
            new="def cache_height_ok(h: Nat, target: Nat) -> Bool:\n  True{}",
            description="ChainCache findValue ignores height <= target bound and returns future heights",
        ),
        Mutant(
            name="set-frontier-included-in-block-hash",
            rel_path="model.bend",
            old="def exclude_own_set_frontier() -> Bool:\n  True{}",
            new="def exclude_own_set_frontier() -> Bool:\n  False{}",
            description="AccountBlock ChangesHash fails to exclude store's own SetFrontier keys",
        ),
        Mutant(
            name="account-set-frontier-dropped-in-mom",
            rel_path="model.bend",
            old="def keep_acct_set_frontier_in_mom() -> Bool:\n  True{}",
            new="def keep_acct_set_frontier_in_mom() -> Bool:\n  False{}",
            description="Momentum ChangesHash erroneously filters out confirmed account SetFrontier keys",
        ),
        Mutant(
            name="overwrite-same-key-duplicates-patch",
            rel_path="model.bend",
            old="def dedup_patch_enabled() -> Bool:\n  True{}",
            new="def dedup_patch_enabled() -> Bool:\n  False{}",
            description="FlatOverlay.Changes emits duplicate entries when a key is overwritten",
        ),
        Mutant(
            name="delete-nonexistent-corrupts-base",
            rel_path="model.bend",
            old="def rb_entry_del_absent(k: Nat) -> List<&2, PatchEntry>:\n  Nil{}",
            new="def rb_entry_del_absent(k: Nat) -> List<&2, PatchEntry>:\n  [PPut{k, 0n}]",
            description="Deleting a nonexistent key emits spurious rollback Put(k, 0) corrupting base",
        ),
        Mutant(
            name="pop-leaves-patch-entry",
            rel_path="model.bend",
            old="def pop_clean_patches(hps: List<&2, HeightPatch>, h: Nat) -> List<&2, HeightPatch>:\n  hp_remove(hps, h)",
            new="def pop_clean_patches(hps: List<&2, HeightPatch>, h: Nat) -> List<&2, HeightPatch>:\n  hps",
            description="VersionedStore.Pop leaves forward/rollback patch records at popped height",
        ),
        Mutant(
            name="hot-cache-serves-stale-after-pop",
            rel_path="model.bend",
            old="def pop_update_hot(rb: List<&2, PatchEntry>, hot: List<&2, KVEntry>) -> List<&2, KVEntry>:\n  apply_patch(rb, hot)",
            new="def pop_update_hot(rb: List<&2, PatchEntry>, hot: List<&2, KVEntry>) -> List<&2, KVEntry>:\n  hot",
            description="VersionedStore.Pop forgets to apply rollback patch to HotStateCache",
        ),
    ],
}


def get_suite_mutants(suite: str) -> List[Mutant]:
    if suite not in MUTANTS:
        known = ", ".join(sorted(MUTANTS.keys()))
        raise KeyError(f"unknown suite '{suite}' (known: {known})")
    return MUTANTS[suite]


def get_mutant(suite: str, name: str) -> Mutant:
    for m in get_suite_mutants(suite):
        if m.name == name:
            return m
    raise KeyError(f"unknown mutant '{name}' in suite '{suite}'")


def last_nonempty_line(text: str) -> str:
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    return lines[-1] if lines else ""


def is_bool_true(line: str) -> bool:
    return line in ("True{}", "True")


def is_bool_false(line: str) -> bool:
    return line in ("False{}", "False")


def read_text(path: str) -> str:
    with open(path, "r", encoding="utf-8") as fh:
        return fh.read()


def cmd_list(suite: str) -> int:
    for m in get_suite_mutants(suite):
        print(m.name)
    return 0


def cmd_count(suite: str) -> int:
    print(len(get_suite_mutants(suite)))
    return 0


def cmd_apply(src_root: str, suite: str, mutant_name: str, dest_root: str) -> int:
    mutant = get_mutant(suite, mutant_name)
    src_bend = os.path.join(src_root, "test", "bend")
    src_common = os.path.join(src_bend, "common")
    src_suite = os.path.join(src_bend, suite)
    if not os.path.isdir(src_suite):
        print(f"mutants.py: suite directory not found: {src_suite}", file=sys.stderr)
        return 2

    dest_bend = os.path.join(dest_root, "test", "bend")
    os.makedirs(dest_bend, exist_ok=True)
    if os.path.isdir(src_common):
        shutil.copytree(src_common, os.path.join(dest_bend, "common"), dirs_exist_ok=True)
    shutil.copytree(src_suite, os.path.join(dest_bend, suite), dirs_exist_ok=True)

    target = os.path.join(dest_bend, suite, mutant.rel_path)
    if not os.path.isfile(target):
        print(f"mutants.py: target file not found: {target}", file=sys.stderr)
        return 2

    original = read_text(target)
    matches = original.count(mutant.old)
    if matches != 1:
        print(
            f"mutants.py: ERROR applying {suite}/{mutant.name}: "
            f"expected exactly 1 occurrence in {mutant.rel_path}, found {matches}",
            file=sys.stderr,
        )
        return 2

    mutated = original.replace(mutant.old, mutant.new, 1)
    if mutated == original:
        print(
            f"mutants.py: ERROR applying {suite}/{mutant.name}: replacement was a no-op",
            file=sys.stderr,
        )
        return 2

    with open(target, "w", encoding="utf-8") as fh:
        fh.write(mutated)
    return 0


def cmd_judge_baseline(suite: str, witness_rc: int, witness_out_path: str) -> int:
    out = read_text(witness_out_path)
    val = last_nonempty_line(out)
    if witness_rc != 0 or not is_bool_true(val):
        print(
            f"  [ERROR]  {suite} baseline witness.bend: rc={witness_rc}, output={val!r} (expected True{{}})",
            file=sys.stderr,
        )
        return 2
    print(f"  [ok]     {suite} baseline witness.bend: {val}")
    return 0


def judge_mutant(
    suite: str,
    mutant_name: str,
    baseline_rc: int,
    baseline_out: str,
    proof_rc: int,
    proof_out: str,
    witness_rc: int,
    witness_out: str,
) -> Tuple[str, str, int]:
    """Return (status, message, exit_code) where status in {'caught', 'MISSED', 'ERROR'}."""
    base_val = last_nonempty_line(baseline_out)
    if baseline_rc != 0 or not is_bool_true(base_val):
        return (
            "ERROR",
            f"baseline witness invalid (rc={baseline_rc}, out={base_val!r})",
            2,
        )

    proof_passed = (proof_rc == 0) or ("ALL PROOFS CHECK" in proof_out)
    proof_has_fail_banner = "SOME PROOFS FAIL" in proof_out

    wit_val = last_nonempty_line(witness_out)
    wit_flipped = (witness_rc == 0) and is_bool_false(wit_val)
    wit_still_true = (witness_rc == 0) and is_bool_true(wit_val)

    if proof_passed:
        if wit_flipped:
            return (
                "MISSED",
                "PROOF.bend --check-only STILL PASSED (laws missed mutant; witness flipped True->False)",
                1,
            )
        return (
            "MISSED",
            f"PROOF.bend --check-only STILL PASSED and witness={wit_val!r} (rc={witness_rc})",
            1,
        )

    if not proof_has_fail_banner:
        snippet = last_nonempty_line(proof_out)[:160]
        return (
            "ERROR",
            f"PROOF.bend failed without `SOME PROOFS FAIL` banner (rc={proof_rc}, tail={snippet!r})",
            2,
        )

    if wit_still_true:
        return (
            "MISSED",
            "PROOF.bend failed (`SOME PROOFS FAIL`) BUT witness.bend stayed True{} (mutant unwitnessed)",
            1,
        )

    if not wit_flipped:
        snippet = last_nonempty_line(witness_out)[:160]
        return (
            "ERROR",
            f"witness.bend did not evaluate cleanly to False{{}} (rc={witness_rc}, out={snippet!r})",
            2,
        )

    return (
        "caught",
        f"proof=SOME PROOFS FAIL, witness={base_val} -> {wit_val}",
        0,
    )


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Apply and judge witnessed Bend model mutants for go-zenon-v1."
    )
    parser.add_argument("--list", metavar="SUITE", help="List mutant names for SUITE")
    parser.add_argument("--list-suites", action="store_true", help="List registered suites")
    parser.add_argument("--count", metavar="SUITE", help="Print mutant count for SUITE")
    parser.add_argument(
        "--apply",
        nargs=3,
        metavar=("SUITE", "MUTANT", "DEST_ROOT"),
        help="Copy test/bend/{common,SUITE} into DEST_ROOT and apply MUTANT",
    )
    parser.add_argument(
        "--src-root",
        default=".",
        help="Repository root containing test/bend (default: .)",
    )
    parser.add_argument(
        "--judge-baseline",
        action="store_true",
        help="Verify baseline unmutated witness.bend outputs True{}",
    )
    parser.add_argument(
        "--judge",
        action="store_true",
        help="Judge a mutant given baseline witness, mutated proof, and mutated witness outputs",
    )
    parser.add_argument("--suite", default=None)
    parser.add_argument("--mutant", default=None)
    parser.add_argument("--baseline-witness-rc", type=int, default=0)
    parser.add_argument("--baseline-witness-out", default=None)
    parser.add_argument("--proof-rc", type=int, default=None)
    parser.add_argument("--proof-out", default=None)
    parser.add_argument("--witness-rc", type=int, default=None)
    parser.add_argument("--witness-out", default=None)

    args = parser.parse_args(argv)

    if args.list_suites:
        for s in sorted(MUTANTS.keys()):
            print(s)
        return 0

    if args.list:
        return cmd_list(args.list)

    if args.count:
        return cmd_count(args.count)

    if args.apply:
        suite, mutant_name, dest_root = args.apply
        return cmd_apply(args.src_root, suite, mutant_name, dest_root)

    if args.judge_baseline:
        if not args.suite or args.witness_rc is None or not args.witness_out:
            parser.error("--judge-baseline requires --suite, --witness-rc, and --witness-out")
        return cmd_judge_baseline(args.suite, args.witness_rc, args.witness_out)

    if args.judge:
        required = (
            args.suite,
            args.mutant,
            args.baseline_witness_out,
            args.proof_rc,
            args.proof_out,
            args.witness_rc,
            args.witness_out,
        )
        if any(v is None for v in required):
            parser.error(
                "--judge requires --suite, --mutant, --baseline-witness-rc, "
                "--baseline-witness-out, --proof-rc, --proof-out, --witness-rc, --witness-out"
            )
        status, msg, rc = judge_mutant(
            suite=args.suite,
            mutant_name=args.mutant,
            baseline_rc=args.baseline_witness_rc,
            baseline_out=read_text(args.baseline_witness_out),
            proof_rc=args.proof_rc,
            proof_out=read_text(args.proof_out),
            witness_rc=args.witness_rc,
            witness_out=read_text(args.witness_out),
        )
        tag = f"[{status}]".ljust(8)
        stream = sys.stdout if rc == 0 else sys.stderr
        print(f"  {tag} {args.suite}/{args.mutant}: {msg}", file=stream)
        return rc

    parser.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
