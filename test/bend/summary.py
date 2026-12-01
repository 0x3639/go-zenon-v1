#!/usr/bin/env python3
"""Step 6 sharded exhaustive trace verifier for go-zenon-v1.

Parses stdout/logs from `go test -tags bendrules` exhaustive tests conforming
to spec/09-BEND-FORMAL-VERIFICATION.md §4.2:

    exhaustive: test=<TestName> shard=<i>/<n> depth=<d> steps=<k> compared=<c> names=<sha256_hex> different=<diff>

Verifies:
1. At least one exhaustive test record is present (never vacuously passes).
2. Every expected shard is present with zero missing or duplicate shards.
3. Every shard has `different=0`, `steps>0`, `compared>0`, and a valid 64-hex
   SHA-256 sequence-name digest.
4. Produces a deterministic aggregate SHA-256 digest per `(test, depth)` and
   optionally validates against a saved JSON baseline (`--baseline`).
"""

import argparse
import dataclasses
import hashlib
import json
import re
import sys
from typing import Dict, List, Optional, Tuple


EXHAUSTIVE_RE = re.compile(
    r"exhaustive:\s+"
    r"test=(?P<test>[A-Za-z0-9_./-]+)\s+"
    r"shard=(?P<shard>\d+)/(?P<total>\d+)\s+"
    r"depth=(?P<depth>\d+)\s+"
    r"steps=(?P<steps>\d+)\s+"
    r"compared=(?P<compared>\d+)\s+"
    r"names=(?P<names>[0-9a-f]{64})\s+"
    r"different=(?P<different>\d+)\b"
)


@dataclasses.dataclass(frozen=True)
class ShardRecord:
    test: str
    shard: int
    total: int
    depth: int
    steps: int
    compared: int
    names: str
    different: int


def parse_records(text: str) -> List[ShardRecord]:
    records: List[ShardRecord] = []
    for line in text.splitlines():
        m = EXHAUSTIVE_RE.search(line)
        if not m:
            continue
        records.append(
            ShardRecord(
                test=m.group("test"),
                shard=int(m.group("shard")),
                total=int(m.group("total")),
                depth=int(m.group("depth")),
                steps=int(m.group("steps")),
                compared=int(m.group("compared")),
                names=m.group("names"),
                different=int(m.group("different")),
            )
        )
    return records


def verify_records(
    records: List[ShardRecord],
    expected_shards: Optional[int] = None,
    expected_depth: Optional[int] = None,
    baseline: Optional[Dict[str, Dict[str, object]]] = None,
) -> Tuple[bool, Dict[str, Dict[str, object]], List[str]]:
    errors: List[str] = []
    summaries: Dict[str, Dict[str, object]] = {}

    if not records:
        errors.append("no `exhaustive:` lines found in input")
        return False, summaries, errors

    grouped: Dict[str, List[ShardRecord]] = {}
    for rec in records:
        grouped.setdefault(rec.test, []).append(rec)

    for test_name in sorted(grouped.keys()):
        recs = grouped[test_name]
        totals = {r.total for r in recs}
        depths = {r.depth for r in recs}
        if len(totals) != 1:
            errors.append(f"{test_name}: inconsistent shard totals {sorted(totals)}")
            continue
        if len(depths) != 1:
            errors.append(f"{test_name}: inconsistent depths {sorted(depths)}")
            continue

        total = next(iter(totals))
        depth = next(iter(depths))
        if total <= 0:
            errors.append(f"{test_name}: invalid shard total {total}")
            continue
        if expected_shards is not None and total != expected_shards:
            errors.append(
                f"{test_name}: shard total={total}, expected {expected_shards}"
            )
        if expected_depth is not None and depth < expected_depth:
            errors.append(
                f"{test_name}: depth={depth}, expected >= {expected_depth}"
            )

        seen_shards: Dict[int, ShardRecord] = {}
        dup = False
        for r in recs:
            if r.shard in seen_shards:
                errors.append(f"{test_name}: duplicate shard {r.shard}/{total}")
                dup = True
            seen_shards[r.shard] = r
        if dup:
            continue

        shard_ids = sorted(seen_shards.keys())
        zero_based = list(range(0, total))
        one_based = list(range(1, total + 1))
        if shard_ids != zero_based and shard_ids != one_based:
            errors.append(
                f"{test_name}: incomplete/invalid shards {shard_ids} for total={total}"
            )
            continue

        total_steps = 0
        total_compared = 0
        total_diff = 0
        hasher = hashlib.sha256()
        for sid in shard_ids:
            r = seen_shards[sid]
            total_steps += r.steps
            total_compared += r.compared
            total_diff += r.different
            if r.different != 0:
                errors.append(
                    f"{test_name}: shard {r.shard}/{total} reported different={r.different}"
                )
            hasher.update(f"{r.shard}/{r.total}:{r.names}\n".encode("ascii"))

        if total_compared == 0:
            errors.append(f"{test_name}: total compared=0 across all shards")
        if total_steps == 0:
            errors.append(f"{test_name}: total steps=0 across all shards")

        agg_digest = hasher.hexdigest()
        summaries[test_name] = {
            "shards": total,
            "depth": depth,
            "steps": total_steps,
            "compared": total_compared,
            "different": total_diff,
            "digest": agg_digest,
        }

        if baseline is not None:
            if test_name not in baseline:
                errors.append(f"{test_name}: missing from baseline digest file")
            else:
                b = baseline[test_name]
                if b.get("depth") == depth and b.get("shards") == total:
                    if b.get("digest") != agg_digest:
                        errors.append(
                            f"{test_name}: digest mismatch vs baseline "
                            f"(got {agg_digest}, expected {b.get('digest')})"
                        )
                    if b.get("compared") != total_compared:
                        errors.append(
                            f"{test_name}: compared count mismatch vs baseline "
                            f"(got {total_compared}, expected {b.get('compared')})"
                        )

    return len(errors) == 0, summaries, errors


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify Step 6 sharded exhaustive trace output from go test -tags bendrules."
    )
    parser.add_argument(
        "files",
        nargs="*",
        help="Log file(s) containing exhaustive: lines (reads stdin if omitted)",
    )
    parser.add_argument("--shards", type=int, default=None, help="Expected shard count")
    parser.add_argument("--depth", type=int, default=None, help="Minimum expected depth")
    parser.add_argument("--baseline", default=None, help="Optional JSON baseline digest file")
    parser.add_argument(
        "--write-baseline",
        default=None,
        help="Write computed summary digests to JSON file",
    )
    args = parser.parse_args(argv)

    chunks: List[str] = []
    if args.files:
        for path in args.files:
            with open(path, "r", encoding="utf-8") as fh:
                chunks.append(fh.read())
    else:
        chunks.append(sys.stdin.read())

    baseline: Optional[Dict[str, Dict[str, object]]] = None
    if args.baseline:
        with open(args.baseline, "r", encoding="utf-8") as fh:
            baseline = json.load(fh)

    records = parse_records("\n".join(chunks))
    ok, summaries, errors = verify_records(
        records,
        expected_shards=args.shards,
        expected_depth=args.depth,
        baseline=baseline,
    )

    for test_name, info in sorted(summaries.items()):
        print(
            f"  [ok] exhaustive {test_name}: shards={info['shards']} "
            f"depth={info['depth']} steps={info['steps']} "
            f"compared={info['compared']} different={info['different']} "
            f"digest={info['digest']}"
        )

    if errors:
        for err in errors:
            print(f"  [ERROR] summary: {err}", file=sys.stderr)
        return 1

    if args.write_baseline:
        with open(args.write_baseline, "w", encoding="utf-8") as fh:
            json.dump(summaries, fh, indent=2, sort_keys=True)
            fh.write("\n")

    print(f"summary: {len(summaries)} exhaustive test(s) verified cleanly (different=0)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
