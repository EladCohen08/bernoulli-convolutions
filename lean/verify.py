#!/usr/bin/env python3
"""Check a source-only snapshot with Lean 4 and replay the full environment."""
from pathlib import Path
from datetime import datetime, timezone
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = "d4ccd1c9393e2e7746c90bb053285d92eaec951f8a00041f077f5ef767f95b5b"

def require(ok, text):
    if not ok:
        raise SystemExit(text)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def stamp(msg):
    print(datetime.now(timezone.utc).isoformat(timespec="seconds"), msg, flush=True)

def source(module):
    return Path(*module.split(".")).with_suffix(".lean")

def inventory(root):
    manifest = root / "proof.sha256"
    require(digest(manifest) == PIN, "Proof manifest changed")
    names = (root / "modules").read_text().splitlines()
    require(len(set(names)) == len(names) == 778, "Wrong set of modules")
    require(all(re.fullmatch(r"[A-Za-z][A-Za-z0-9.]*", s) for s in names), "Invalid name")
    files = {source(s) for s in names}
    expected = files | {Path(s) for s in ["lean-toolchain","lake-manifest.json","lakefile.toml","modules"]}
    found = set()
    for line in manifest.read_text().splitlines():
        h, p = line.split("  ", 1)
        path = Path(p)
        require(path in expected and path not in found, "Unexpected manifest entry " + p)
        require(digest(root/path) == h, "Checksum mismatch for " + p)
        found.add(path)
    require(found == expected, "Incomplete checksum manifest")
    actual = {p.relative_to(root) for p in root.glob("*.lean") if p.name != "Audit.lean"}
    for folder in ("Astra", "Renyi", "Overlap", "Many"):
        actual.update(p.relative_to(root) for p in (root/folder).rglob("*.lean"))
    require(actual == files, "Extra or missing Lean source " + str(actual ^ files))
    seen = set()
    for name in names:
        path = source(name)
        text = (root/path).read_text()
        for dep in re.findall(r"^import +([^\n]+)", text, re.M):
            require(dep.startswith("Mathlib.") or dep == "Mathlib" or dep in seen,
                    f"Unlisted dependency or wrong order in {name} importing {dep}")
        # Heuristic screen in addition to the environment audit. Remove Lean comments,
        # including nested comments, before looking for short problematic tokens.
        stripped = re.sub(r"--[^\n]*", "", text)
        while "/-" in stripped:
            new = re.sub(r"/-(?:(?!/-|-/)[\s\S])*-/", "", stripped)
            if stripped == new:
                break
            stripped = new
        bad = re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by|run_cmd|extern|opaque)\b", stripped)
        require(bad is None, f"Unexpected token in {path} {bad}")
        seen.add(name)
    return names

def output(*args, cwd=ROOT, env=None):
    return subprocess.check_output(args, cwd=cwd, text=True, env=env).strip()

def dependencies(env):
    env.pop("LEAN_PATH", None)
    env.pop("LEAN_SRC_PATH", None)
    env.pop("LEAN_SYSROOT", None)
    env["ELAN_TOOLCHAIN"] = (ROOT/"lean-toolchain").read_text().strip()
    env["LEAN_NUM_THREADS"] = "2"
    version = output("lean","--version",env=env)
    require("version 4.36.0," in version, "Unexpected toolchain " + version)
    stamp(version)
    packages = json.loads((ROOT/"lake-manifest.json").read_text())["packages"]
    libraries = []
    for package in packages:
        path = ROOT/".lake"/"packages"/package["name"]
        require(path.is_dir(), f"Missing dependency {path}. First run lake exe cache get.")
        rev = output("git", "rev-parse", "HEAD", cwd=path)
        require(rev == package["rev"], f"Revision mismatch for {path}")
        subprocess.run(["git","diff","--quiet","HEAD","--","*.lean"],check=True,cwd=path)
        stamp(f"Pinned dependency {package['name']} {rev}")
        libraries.append((path/".lake"/"build"/"lib"/"lean").resolve())
    libraries.append(Path(output("lean","--print-prefix",env=env))/"lib"/"lean")
    # Resolve only third-party libraries. The project uses a fresh temporary directory.
    return libraries

def run(work, names, env, libraries, fresh):
    env["LEAN_PATH"] = os.pathsep.join(map(str, [work,*libraries]))
    for s in ["lean-toolchain","lakefile.toml","lake-manifest.json","modules","proof.sha256","Audit.lean"]:
        shutil.copyfile(ROOT/s,work/s)
    for name in names:
        p = source(name)
        (work/p).parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(ROOT/p,work/p)
    inventory(work)
    require(not any(work.rglob("*.olean")), "Pre-existing compiled module")
    stamp("Starting clean source build, two Lean threads, warnings as errors")
    for i, name in enumerate([*names, "Audit"], start=1):
        p = source(name)
        print(f"Checking {i}/{len(names)+1} {name}",flush=True)
        subprocess.run(["lean","-j2","-DwarningAsError=true","-o",str(p.with_suffix(".olean")),str(p)],
                       check=True,cwd=work,env=env)
    if fresh:
        stamp("Replaying project and transitive imports in a fresh kernel environment")
        subprocess.run(["leanchecker","--fresh","-v","Audit"],check=True,cwd=work,env=env)
    else:
        stamp("Explicitly omitted fresh kernel replay")
    inventory(work)
    stamp("Verification passed for proof manifest " + PIN)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only",action="store_true",help="Check hashes, imports and the source inventory without Lean")
    parser.add_argument("--skip-replay",action="store_true",help="Compile and audit without fresh kernel replay")
    parser.add_argument("--keep",type=Path,metavar="NEW_DIRECTORY",help="Retain build products in a new empty directory outside this tree")
    args = parser.parse_args()
    names = inventory(ROOT)
    stamp(f"Verified source inventory and import order for {len(names)} modules")
    stamp("Proof manifest " + PIN)
    if args.sources_only:
        return
    env = os.environ.copy()
    libs = dependencies(env)
    if args.keep:
        work = args.keep.resolve()
        require(work != ROOT and ROOT not in work.parents, "Choose an external output location")
        work.mkdir(parents=True,exist_ok=False)
        run(work,names,env,libs,not args.skip_replay)
    else:
        with tempfile.TemporaryDirectory(prefix="astra-release-") as d:
            run(Path(d),names,env,libs,not args.skip_replay)

if __name__ == "__main__":
    main()
