#!/usr/bin/env python3
"""Offline consistency checks for the 18 December preprint archive.

Uses only the Python standard library. This inspects the recorded build evidence
and reruns the small arithmetic checks. It does not invoke a proof kernel.
"""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT/"lean"
REPORTS = ROOT/"reports"
sys.dont_write_bytecode = True
sys.path.insert(0, str(SOURCE))
from catalogue import require
from export_list import project_targets
import publication
import verify


def run(*cmd):
    return subprocess.check_output([sys.executable, "-B", *cmd], cwd=ROOT, text=True)


def checksums():
    seen = set()
    for row in (ROOT/"SHA256SUMS").read_text().splitlines():
        expected,name = row.split("  ",1)
        rel = Path(name)
        require(name == rel.as_posix() and not rel.is_absolute() and ".." not in rel.parts
                and name not in seen, f"Invalid inventory path {name}")
        file = ROOT/name
        require(file.is_file() and not file.is_symlink(), f"Missing file {name}")
        require(verify.digest(file) == expected, f"File differs from the snapshot {name}")
        seen.add(name)
    require(len(seen) >= 800 and {"INDEX.md","README.md","REVIEW.md","lean/proof.sha256",
                                  "reports/rebuild.log","reports/external.log","reports/objects.sha256",
                                  "reports/reading-external.log","checks/Correspondence.lean",
                                  "VERIFICATION.md","pdf/collection.pdf"} <= seen,
            "Incomplete file inventory")
    print(f"All {len(seen)} files in SHA256SUMS match.")
    return seen


def internal_links(inventory):
    total = 0
    for name in sorted(inventory):
        if not name.endswith(".md"):
            continue
        file = ROOT/name
        for target in re.findall(r"\]\(([^)]+)\)",file.read_text()):
            if target.startswith(("https://","http://","#")):
                continue
            rel,_,loc = target.partition("#")
            tgt = (file.parent/rel).resolve()
            require(tgt.is_relative_to(ROOT) and (tgt.is_dir() or
                    tgt.relative_to(ROOT).as_posix() in inventory), f"Missing link {name} -> {target}")
            if loc and tgt.name == "INDEX.md":
                require(f'<a id="{loc}"></a>' in tgt.read_text(), f"Missing index section {target}")
            if loc.startswith("L") and loc[1:].isdigit():
                require(1 <= int(loc[1:]) <= len(tgt.read_text().splitlines()), f"Missing line {target}")
            total += 1
    print(f"All {total} local Markdown links resolve.")


def source_map(modules, workspace):
    with (REPORTS/"source-map.tsv").open(encoding="utf-8") as file:
        rows = list(csv.DictReader(file,delimiter="\t"))
    require([r["module"] for r in rows]==modules, "Inconsistent source map order")
    frontier = set(modules)
    for r in rows:
        rel = verify.source(r["module"])
        require(str(rel)==r["file"],f"Wrong source map path {rel}")
        text = (SOURCE/rel).read_text()
        require(len(text.splitlines()) == int(r["lines"]),f"Wrong line count {rel}")
        deps = [s for s in re.findall(r"^import +([^\n]+)",text,re.M) if not s.startswith("Mathlib")]
        require(",".join(deps)==r["project_imports"],f"Dependency list differs for {rel}")
        frontier.difference_update(deps)
        if workspace:
            original = (workspace/r["workspace_source"]).resolve()
            require(original.is_relative_to(workspace) and
                    verify.digest(original)==verify.digest(SOURCE/rel), f"Workspace differs at {rel}")
    imports = set(re.findall(r"^import (\S+)$",(SOURCE/"Audit.lean").read_text(),re.M))
    require(imports==frontier | {"Lean"}, "Audit imports differ from the roots of the dependency graph")
    lines = sum(int(r["lines"]) for r in rows)
    print(f"Verified {len(modules)} modules with {lines} lines and {len(frontier)} terminal imports.")
    if workspace:
        print("All mathematical sources agree byte for byte with the original workspace.")


def checked_transcript():
    print(run("checks/catalogue.py","--check","--transcript","reports/signatures.log").strip())
    log = (REPORTS/"correspondence.log").read_text()
    names = {"densityTests","twoCounts","multiplicity","limitExists","weighted"}
    expected = {"'Reading."+s+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for s in names}
    seen = {line for line in log.splitlines() if "depends on axioms:" in line}
    require(seen == expected and not re.search(r"\b(?:error|warning):", log),
            "Unexpected result of the correspondence tests")
    require(Counter(re.findall(r"^Reading\.(\w+)",log,re.M)) == Counter(names),
            "Missing reading-check signature")
    print("All five expanded statements have the expected axiom reports.")


def build(modules):
    logpath = REPORTS/"rebuild.log"
    log = logpath.read_text()
    require("version 4.36.0," in log and "Starting clean source build" in log, "Missing build setup")
    for p in json.loads((SOURCE/"lake-manifest.json").read_text())["packages"]:
        require(f"Pinned dependency {p['name']} {p['rev']}" in log, f"Wrong package {p['name']}")
    require(not re.search(r"\b(?:error:|warning:|sorryAx|Lean\.ofReduceBool|failed|panic)",log,re.I),
            "Unexpected build diagnostic")
    passes = re.findall(r"^Checking (\d+)/(\d+) (\S+)$",log,re.M)
    ordered = [*modules,"Audit"]
    require(passes == [(str(i),str(len(ordered)),m) for i,m in enumerate(ordered,1)],
            "Missing check or unexpected compilation order")
    objects = (REPORTS/"objects.sha256").read_text().splitlines()
    require(len(objects) == len(ordered), "Wrong number of compiled object checksums")
    for module, row in zip(ordered, objects):
        path = verify.source(module).with_suffix(".olean").as_posix()
        require(re.fullmatch(r"[0-9a-f]{64}  " + re.escape(path), row),
                f"Missing compiled object digest for {module}")
    milestones = [
        "Checking 779/779 Audit",
        "Axiom audit passed for 6791 theorem declarations in 778 modules.",
        "Replaying project and transitive imports in a fresh kernel environment",
        "replaying Audit with --fresh",
        "Verification passed for proof manifest " + verify.PIN,
    ]
    positions = [log.find(s) for s in milestones]
    require(min(positions)>=0 and sorted(positions)==positions,"Missing or out-of-order verification result")
    require(log.strip().endswith(milestones[-1]), "Unexpected end of build transcript")
    names = project_targets(REPORTS/"targets.jsonl", logpath)
    repeated = (REPORTS/"repeated.log").read_text().splitlines()
    require(repeated[-1]=="Matched types and proof terms for 6791 records under 6781 distinct names.",
            "Missing check for repeated names")
    seen = set()
    records = []
    for line in (REPORTS/"targets.jsonl").read_text().splitlines():
        module, fields = json.loads(line)
        if tuple(fields) in seen:
            records.append("Repeated "+".".join(map(str,fields))+" in "+module)
        seen.add(tuple(fields))
    require(Counter(records)==Counter(repeated[:-1]), "Mismatch in repeated theorem names")
    print(f"Build transcript covers all modules, the axiom audit and fresh replay. "
          f"Found {len(names)} distinct project theorem names.")
    return names


def external(names):
    selected = re.findall(r"^#check (\S+)$",(ROOT/"checks/Statements.lean").read_text(),re.M)
    require(len(selected)==91 and all(tuple(s.split(".")) in names for s in selected),
            "Missing indexed theorem in the full list")
    log = (REPORTS/"external.log").read_text()
    require("Target list SHA-256 "+verify.digest(REPORTS/"targets.jsonl") in log, "Different target list")
    kernel_transcript(log, "all project theorem targets", selected, 6781, 72511)
    print("The complete export, names, three axiom records and both external acceptance logs agree.")


def kernel_transcript(log, group, selected, targets, records):
    require("version 4.36.0," in log and "Export format 3.1.0" in log, "Wrong external toolchain")
    for binary in ("leanexport", "nanoda_bin", "con-ron"):
        require(re.search(r" " + binary + r" SHA-256 [0-9a-f]{64}$", log, re.M),
                f"Missing tool fingerprint for {binary}")
    for dep in json.loads((SOURCE/"lake-manifest.json").read_text())["packages"]:
        require(f"Pinned dependency {dep['name']} {dep['rev']}" in log, "Inconsistent dependency set")
    require(f"Exporting {group} and dependencies for " + verify.PIN in log,
            "Different source manifest in the external-check transcript")
    match = re.search(r"Export (\d+) bytes, SHA-256 ([0-9a-f]{64})",log)
    require(match and int(match[1])>0 and "Export SHA-256 "+match[2] in log, "Different exports")
    require(f"Found {targets} targets with proof values among {records} theorem records." in log and
            "Axiom records Classical.choice, Quot.sound, propext" in log, "Incomplete proof export")
    require(not re.search(r"\b(?:warning:|error:|failed|panic|sorryAx)",log,re.I),
            "Unexpected diagnostic in external-check transcript")
    require(re.findall(r"^Target (\S+)$",log,re.M)==selected, "Incorrect target list for printing")
    printed = re.findall(r"^theorem ([^ :{\n]+)",log,re.M)
    require(Counter(s.removesuffix(".") for s in printed)==Counter(selected),
            "Incomplete list of signatures printed by Nanoda")
    require(re.search(r"Checked \d+ declarations with no errors",log) and
            re.search(r"con-ron: accepted \d+ declarations \(--verified\)",log),
            "Missing external checker results")
    require(all(f"{tool} exited with status 0" in log for tool in ("nanoda_bin","con-ron")) and
            log.strip().endswith(f"Both external checks passed for {group}."),
            "External checker run failed or incomplete")


def reading():
    source = ROOT/"checks/Correspondence.lean"
    text = source.read_text()
    selected = re.findall(r"^#check (\S+)$", text, re.M)
    require(len(set(selected))==len(selected)==5, "Missing or duplicate reading check")
    log = (REPORTS/"reading-external.log").read_text()
    require("Reading source SHA-256 " + verify.digest(source) in log, "Wrong correspondence source")
    kernel_transcript(log, "the five correspondence theorems", selected, 5, 67266)
    tools = r" (leanexport|nanoda_bin|con-ron) SHA-256 ([0-9a-f]{64})$"
    require(re.findall(tools,log,re.M) ==
            re.findall(tools,(REPORTS/"external.log").read_text(),re.M), "Different external tools")
    defs = ["Reading."+s for s in re.findall(r"^def (\w+)",text,re.M)]
    seen = re.findall(r"^def (Reading\.\w+)", log, re.M)
    require(len(defs)==21 and Counter(defs)==Counter(seen), "Incomplete correspondence definitions")
    print("Both external checks cover all five restatements. All 21 definitions are printed.")


def examples():
    for script in ["prefixes","golden","transfer"]:
        require(run(f"checks/{script}.py")== (REPORTS/(script+".log")).read_text(),
                f"Arithmetic test output changed in {script}")
    controls = run("checks/guards.py")
    require((REPORTS/"guards.log").read_text().startswith(controls), "Guard test output changed")
    print("All three exact finite calculations and the offline verifier controls passed.")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workspace",type=Path,help="Optionally compare all files with their original sources")
    args = ap.parse_args()
    inventory = checksums()
    # The root checksum list exists, but cannot contain its own digest.
    internal_links(inventory | {"SHA256SUMS"})
    publication.main()
    source_map(verify.inventory(SOURCE),args.workspace.resolve() if args.workspace else None)
    checked_transcript()
    external(build((SOURCE/"modules").read_text().splitlines()))
    reading()
    examples()
    print("Review archive checks passed. For a fresh proof check follow lean/README.md.")


if __name__ == "__main__":
    main()
