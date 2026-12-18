#!/usr/bin/env python3
"""Check the frozen Lean theorems and their dependencies with two other kernels."""
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "lean"))
import verify


def sha(path):
    digest = hashlib.sha256()
    with path.open("rb") as contents:
        for chunk in iter(lambda: contents.read(2**20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="Retained Lean build")
    parser.add_argument("out", type=Path, help="New folder for large temporary files")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--correspondence", action="store_true",
                       help="Compile the independent reading file and check its five restatements")
    group.add_argument("--selected-only", action="store_true",
                        help="Limit the export to the indexed theorems and their dependencies")
    args = parser.parse_args()
    build = args.build.resolve()
    out = args.out.resolve()
    env = os.environ.copy()
    verify.inventory(ROOT/"lean")
    modules = verify.inventory(build)
    verify.require(verify.digest(build/"Audit.lean") == verify.digest(ROOT/"lean/Audit.lean"),
                   "Different audit module")
    verify.require(all((build/verify.source(name).with_suffix(".olean")).is_file()
                       for name in modules+["Audit"]), "Incomplete build")
    source = ROOT / "checks" / ("Correspondence.lean" if args.correspondence else "Statements.lean")
    queries = source.read_text()
    names = re.findall(r"^#check (\S+)$", queries, re.M)
    verify.require(names and names == re.findall(r"^#print axioms (\S+)$", queries, re.M),
                   "No targets or inconsistent queries")
    verify.require(len(set(names)) == len(names), "Duplicate targets")
    libs = verify.dependencies(env)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *libs]))
    prefix = Path(verify.output("lean", "--print-prefix", env=env))
    binaries = {name:prefix/"bin"/name for name in ("leanexport","nanoda_bin","con-ron")}
    for name, binary in binaries.items():
        verify.require(binary.is_file(), "Missing external tool " + name)
        verify.stamp(f"{name} SHA-256 {sha(binary)}")
    out.mkdir(parents=True, exist_ok=False)
    ndjson = out/"statements.ndjson"
    group = f"{len(names)} selected theorem targets" if args.selected_only else "all project theorem targets"
    work = build
    also_print = []
    if args.correspondence:
        group = "the five correspondence theorems"
        verify.require(len(names) == 5 and all(n.startswith("Reading.") for n in names),
                       "Wrong reading-check list")
        work = out
        (out/source.name).write_bytes(source.read_bytes())
        verify.stamp("Reading source SHA-256 " + sha(out/source.name))
        env["LEAN_PATH"] = str(out) + os.pathsep + env["LEAN_PATH"]
        subprocess.run(["lean", "-j2", "-DwarningAsError=true", "-o", "Correspondence.olean",
                        source.name], env=env, cwd=out, check=True)
        also_print = ["Reading." + n for n in re.findall(r"^def (\w+)", queries, re.M)]
    verify.stamp(f"Exporting {group} and dependencies for {verify.PIN}")
    for name in names:
        print("Target", name)
    targets = out / "targets.jsonl"
    if args.correspondence:
        cmd = [binaries["leanexport"], "Correspondence", "--", *names]
    elif args.selected_only:
        cmd = [binaries["leanexport"], "Audit", "--", *names]
    else:
        cmd = ["lean", "-j2", "-DwarningAsError=true", "--run",
               ROOT/"checks/ProjectExport.lean", targets]
    with ndjson.open("xb") as stream:
        subprocess.run(cmd, check=True, cwd=work, stdout=stream, env=env)
    verify.require(ndjson.stat().st_size > 0, "Empty export")
    verify.stamp(f"Export {ndjson.stat().st_size} bytes, SHA-256 {sha(ndjson)}")
    test = [sys.executable, "-B", ROOT/"checks/export_list.py", ndjson]
    if args.correspondence:
        test.append("--correspondence")
    elif not args.selected_only:
        test.extend(["--targets", targets])
    subprocess.run(test, check=True)
    config = out/"nanoda.json"
    config.write_text(json.dumps({
        "export_file_path":str(ndjson),
        "permitted_axioms":["propext","Classical.choice","Quot.sound"],
        "unpermitted_axiom_hard_error":True,
        "nat_extension":True, "string_extension":True, "num_threads":1,
        "pp_to_stdout":True, "pp_declars":also_print+names, "print_success_message":True,
    }))
    errors = []
    for name, extra in (("nanoda_bin", [config]), ("con-ron", ["--verified","--jobs=1",ndjson])):
        verify.stamp(f"Checking export with {name}")
        result = subprocess.run([binaries[name], *extra], cwd=out, env=env,
                                stderr=subprocess.STDOUT)
        verify.stamp(f"{name} exited with status {result.returncode}")
        if result.returncode:
            errors.append(name)
    verify.require(not errors, "Failed external checks " + " ".join(errors))
    verify.stamp(f"Both external checks passed for {group}.")


if __name__ == "__main__":
    main()
