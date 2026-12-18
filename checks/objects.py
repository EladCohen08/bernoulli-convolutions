#!/usr/bin/env python3
"""Fingerprint a retained verification build and optionally compare another one.

The hash list is for the recorded Lean release and platform. Different bytes
in another environment alone do not indicate a mathematical error.
"""
import argparse
from pathlib import Path
import sys

SOURCE = Path(__file__).resolve().parents[1] / "lean"
sys.dont_write_bytecode = True
sys.path.insert(0, str(SOURCE))
import verify


def fingerprint(root):
    names = verify.inventory(root)
    verify.require(verify.digest(root/"Audit.lean") == verify.digest(SOURCE/"Audit.lean"),
                   "Different audit module")
    paths = [verify.source(m).with_suffix(".olean") for m in [*names, "Audit"]]
    rows = []
    for path in paths:
        file = root/path
        verify.require(file.is_file() and not file.is_symlink(), f"Missing regular object {path}")
        rows.append(f"{verify.digest(file)}  {path.as_posix()}")
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("build", type=Path)
    ap.add_argument("--compare", type=Path)
    args = ap.parse_args()
    verify.inventory(SOURCE)
    rows = fingerprint(args.build)
    if args.compare:
        other = fingerprint(args.compare)
        if rows != other:
            mismatch = [a.split("  ", 1)[1] for a,b in zip(rows, other) if a != b]
            raise SystemExit(f"{len(mismatch)} object differences, starting with {mismatch[:5]}")
        print(f"All {len(rows)} compiled objects match across both builds.", file=sys.stderr)
    print("\n".join(rows))


if __name__ == "__main__":
    main()
