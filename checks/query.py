#!/usr/bin/env python3
"""Ask a completed build for the exact statements in the manuscript index."""
from pathlib import Path
import argparse
import contextlib
import hashlib
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "lean"))
import verify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="The new directory retained by lean/verify.py --keep")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--correspondence", action="store_true",
                      help="Match independently stated definitions and conclusions")
    mode.add_argument("--repeated", action="store_true",
                      help="Check every theorem type and proof term against the merged environment")
    args = parser.parse_args()
    build = args.build.resolve()
    env = os.environ.copy()
    name = "Correspondence" if args.correspondence else "Repeated" if args.repeated else "Statements"
    queries = ROOT / "checks" / (name + ".lean")
    with contextlib.redirect_stdout(sys.stderr):
        verify.inventory(ROOT / "lean")
        names = verify.inventory(build)
        verify.require(verify.digest(build/"Audit.lean") == verify.digest(ROOT/"lean/Audit.lean"),
                       "The query harness does not match this build")
        for name in names + ["Audit"]:
            path = build / verify.source(name).with_suffix(".olean")
            verify.require(path.is_file(), f"Missing compiled module {path}")
        libraries = verify.dependencies(env)
        verify.stamp("Query SHA-256 " + hashlib.sha256(queries.read_bytes()).hexdigest())
    env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *libraries]))
    subprocess.run(["lean", "-j2", "-DwarningAsError=true", queries],
                   check=True, cwd=build, env=env)


if __name__ == "__main__":
    main()
