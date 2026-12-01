#!/usr/bin/env python3
"""Bend `+` affine multiplicity helper for go-zenon-v1.

Runs `bend <file> --check-only` and diagnoses variables consumed more than once
without a `+` multiplicity annotation. With `--apply`, inserts `+` on matching
parameter, let-binding, or constructor-pattern declarations inside the reported
definition and re-checks iteratively until no linearity errors remain.
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
from typing import List, Optional, Tuple


LINEARITY_RE = re.compile(
    r"(?:observed\s*:\s*([A-Za-z_][A-Za-z0-9_]*)\s*\(consumed more than once\)"
    r"|variable\s+['`\"]?([A-Za-z_][A-Za-z0-9_]*)['`\"]?\s+(?:consumed|used)\s+more\s+than\s+once)",
    re.IGNORECASE,
)
LOCATION_RE = re.compile(r"^Location:\s*([A-Za-z_][A-Za-z0-9_.]*)", re.MULTILINE)
LINE_RE = re.compile(r"^\s*(\d+)>\|\s*(.*)$", re.MULTILINE)


def resolve_bend(explicit: Optional[str]) -> str:
    if explicit:
        return explicit
    home_bend = os.path.expanduser("~/.bend/bin/bend")
    if os.path.isfile(home_bend) and os.access(home_bend, os.X_OK):
        return home_bend
    found = shutil.which("bend")
    if found:
        return found
    raise FileNotFoundError("bend binary not found; pass --bend /path/to/bend")


def run_check(bend_bin: str, path: str) -> Tuple[int, str]:
    proc = subprocess.run(
        [bend_bin, path, "--check-only"],
        capture_output=True,
        text=True,
    )
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    return proc.returncode, combined


def parse_linearity_diagnostic(output: str) -> Optional[Tuple[str, Optional[str], Optional[int]]]:
    m = LINEARITY_RE.search(output)
    if not m:
        return None
    var = m.group(1) or m.group(2)
    loc_m = LOCATION_RE.search(output)
    loc = loc_m.group(1) if loc_m else None
    line_m = LINE_RE.search(output)
    line_no = int(line_m.group(1)) if line_m else None
    return var, loc, line_no


def find_def_span(lines: List[str], def_name: Optional[str], error_line: Optional[int]) -> Tuple[int, int]:
    """Return 0-based [start, end) line span of the enclosing def."""
    if def_name:
        short = def_name.split(".")[-1]
        pat = re.compile(r"^def\s+" + re.escape(short) + r"\b")
        for idx, ln in enumerate(lines):
            if pat.match(ln):
                end = len(lines)
                for j in range(idx + 1, len(lines)):
                    if lines[j] and not lines[j].startswith((" ", "\t", "#")):
                        end = j
                        break
                return idx, end
    if error_line is not None:
        idx = min(max(error_line - 1, 0), len(lines) - 1)
        start = idx
        while start > 0 and not lines[start].startswith("def "):
            start -= 1
        end = len(lines)
        for j in range(start + 1, len(lines)):
            if lines[j] and not lines[j].startswith((" ", "\t", "#")):
                end = j
                break
        return start, end
    return 0, len(lines)


def annotate_var_in_span(lines: List[str], start: int, end: int, var: str) -> Optional[Tuple[int, str, str]]:
    """Find the binding site of `var` inside lines[start:end] and insert `+`."""
    # 1. Parameter declaration in def header: `(a: T, var: T)` or multiline `  var: T,`
    param_pat = re.compile(r"(?<![+A-Za-z0-9_])(" + re.escape(var) + r")(\s*:\s*[^,)\n]+)")
    # 2. Let binding: `  var = expr`
    let_pat = re.compile(r"^(\s*)(" + re.escape(var) + r")(\s*=\s*.*)$")
    # 3. Pattern binder in `case ...:` line: `{var, ...}` or `var <>`
    case_pat = re.compile(r"(?<![+A-Za-z0-9_])(" + re.escape(var) + r")(?=\s*(?:[,}\)]|<>))")

    # Pass 1: def signature lines up to the first `:` ending the signature
    sig_end = start
    while sig_end < end:
        sig_end += 1
        if lines[sig_end - 1].rstrip().endswith(":"):
            break

    for i in range(start, sig_end):
        m = param_pat.search(lines[i])
        if m:
            before = lines[i]
            after = before[: m.start(1)] + "+" + before[m.start(1) :]
            return i, before, after

    # Pass 2: let-bindings inside body
    for i in range(sig_end, end):
        m = let_pat.match(lines[i])
        if m:
            before = lines[i]
            after = m.group(1) + "+" + m.group(2) + m.group(3)
            return i, before, after

    # Pass 3: case pattern bindings
    for i in range(sig_end, end):
        stripped = lines[i].lstrip()
        if stripped.startswith("case "):
            m = case_pat.search(lines[i])
            if m:
                before = lines[i]
                after = before[: m.start(1)] + "+" + before[m.start(1) :]
                return i, before, after

    return None


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Diagnose or apply Bend 2.0.40 `+` affine multiplicity annotations."
    )
    parser.add_argument("file", help="Path to the .bend file to check")
    parser.add_argument("--bend", default=None, help="Path to bend 2.0.40 executable")
    parser.add_argument(
        "--apply",
        action="store_true",
        help="Rewrite the file in-place to add `+` annotations iteratively",
    )
    parser.add_argument(
        "--max-iters",
        type=int,
        default=32,
        help="Maximum annotation iterations when --apply is set (default: 32)",
    )
    args = parser.parse_args(argv)

    if not os.path.isfile(args.file):
        print(f"plus.py: file not found: {args.file}", file=sys.stderr)
        return 2

    try:
        bend_bin = resolve_bend(args.bend)
    except FileNotFoundError as exc:
        print(f"plus.py: {exc}", file=sys.stderr)
        return 2

    edits = 0
    for step in range(1, args.max_iters + 1):
        rc, out = run_check(bend_bin, args.file)
        if rc == 0 and "ALL PROOFS CHECK" in out:
            print(f"plus.py: {args.file}: ALL PROOFS CHECK (edits={edits})")
            return 0

        diag = parse_linearity_diagnostic(out)
        if diag is None:
            print(f"plus.py: non-linearity failure in {args.file} (rc={rc}):", file=sys.stderr)
            print(out.strip(), file=sys.stderr)
            return 1

        var, loc, line_no = diag
        with open(args.file, "r", encoding="utf-8") as fh:
            lines = fh.read().splitlines()

        start, end = find_def_span(lines, loc, line_no)
        patch = annotate_var_in_span(lines, start, end, var)
        if patch is None:
            print(
                f"plus.py: could not locate binding for `{var}` in {loc or args.file}",
                file=sys.stderr,
            )
            return 1

        idx, before, after = patch
        print(f"plus.py: [{step}] {args.file}:{idx + 1} (`{var}` in {loc or '?'}):")
        print(f"  - {before}")
        print(f"  + {after}")

        if not args.apply:
            print("plus.py: dry-run (re-run with --apply to modify the file)")
            return 1

        lines[idx] = after
        with open(args.file, "w", encoding="utf-8") as fh:
            fh.write("\n".join(lines) + "\n")
        edits += 1

    print(f"plus.py: reached --max-iters={args.max_iters} without converging", file=sys.stderr)
    return 1


if __name__ == "__main__":
    sys.exit(main())
