#!/usr/bin/env python3
"""Negative controls for the verifier, using disposable inputs outside the project.

None of the fixtures is imported by the mathematical development.
Use --lean for additional tests of the actual Audit.lean command.
"""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(BASE/"lean"))
import verify


def command(args, *, reason=None, **kwargs):
    proc = subprocess.run(args, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, **kwargs)
    if reason is None:
        verify.require(proc.returncode == 0, proc.stdout)
    else:
        verify.require(proc.returncode != 0 and reason in proc.stdout,
                       f"Unexpected result for {args}, expected {reason}\n{proc.stdout[:800]}")
    return proc.stdout


def inventory_tests(tmp):
    clone = tmp/"copy"
    clone.mkdir()
    for row in (BASE/"lean/proof.sha256").read_text().splitlines():
        _, rel = row.split("  ", 1)
        dst = clone/rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(BASE/"lean"/rel, dst)
    for name in ("verify.py","proof.sha256"):
        shutil.copyfile(BASE/"lean"/name, clone/name)
    cmd = [sys.executable, "-B", "verify.py", "--sources-only"]
    command(cmd, cwd=clone)
    for name, reason in [("proof.sha256","Proof manifest changed"),
                         ("modules", "Checksum mismatch for modules"),
                         ("Renyi/FiBeta.lean","Checksum mismatch for Renyi/FiBeta.lean")]:
        f = clone/name
        before = f.read_bytes()
        if name == "modules":
            a, b, rest = before.split(b"\n", 2)
            f.write_bytes(b"\n".join([b,a,rest]))
        else:
            f.write_bytes(before+b"\n")
        command(cmd, cwd=clone, reason=reason)
        f.write_bytes(before)
    (clone/"Renyi/NotInSnapshot.lean").write_text("")
    command(cmd, cwd=clone, reason="Extra or missing Lean source")
    print("Inventory accepted a clean copy and rejected changed manifest, order, source and extra module.")
    query = [sys.executable, "-B", BASE/"checks/catalogue.py", "--check", "--transcript"]
    log = (BASE/"reports/signatures.log").read_text()
    for label, data, reason in [
        ("lost", log.replace("depends on axioms:", "omitted:", 1), "Missing or unexpected names"),
        ("dependency", log.replace("propext,", "Unapproved,", 1), "Unexpected dependency")]:
        f = tmp/(label+".log")
        verify.require(data != log, "Control failed to change transcript")
        f.write_text(data)
        command([*query, f], reason=reason)
    print("Catalogue rejected an omitted axiom report and an unapproved dependency.")


def lean_tests(tmp):
    # Exercise the actual audit code with tiny stand-ins for the 778 imports.
    code = (BASE/"lean/Audit.lean").read_text()
    code = "import Lean\nimport Example\n\n" + code[code.index("open Lean Elab Command in"):]
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(key, None)
    env["ELAN_TOOLCHAIN"] = (BASE/"lean/lean-toolchain").read_text().strip()
    env["LEAN_PATH"] = str(tmp)
    def lean(file, reason=None):
        return command(["lean","-j1","-DwarningAsError=true","-o",file+".olean",file+".lean"],
                       cwd=tmp, env=env, reason=reason)
    (tmp/"Check.lean").write_text(code)
    (tmp/"modules").write_text("Example\n")
    (tmp/"Outside.lean").write_text("axiom externalTest : True\n")
    lean("Outside")
    (tmp/"Example.lean").write_text("theorem ordinaryTest : True := True.intro\n")
    lean("Example")
    good = lean("Check")
    verify.require("Axiom audit passed for 1 theorem declarations in 1 modules." in good, good)
    (tmp/"modules").write_text("Example\nAbsent\n")
    lean("Check", "Expected 2 modules, got 1")
    (tmp/"modules").write_text("Example\n")
    (tmp/"Example.lean").write_text("axiom directTest : True\n")
    lean("Example")
    lean("Check", "Project axiom directTest")
    (tmp/"Example.lean").write_text("import Outside\ntheorem inheritedTest : True := externalTest\n")
    lean("Example")
    lean("Check", "Unapproved axiom externalTest in inheritedTest")
    print("Lean audit accepted an ordinary proof and rejected a missing module, a direct axiom and an indirect axiom.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="test-guards-") as folder:
        tmp = Path(folder)
        inventory_tests(tmp)
        if args.lean:
            lean_tests(tmp)


if __name__ == "__main__":
    main()
