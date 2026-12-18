#!/usr/bin/env python3
"""Cross-check target names, proof values and axiom records in an NDJSON export."""
import argparse
import hashlib
import json
import re
from pathlib import Path
from collections import Counter

BASE = Path(__file__).resolve().parents[1]
ALLOWED = {("propext",), ("Classical","choice"), ("Quot","sound")}


def project_targets(path, audit=None):
    """Use tuples of string and numeric segments to avoid ambiguities in names."""
    modules = (BASE/"lean/modules").read_text().splitlines()
    targets = set()
    occurrences = set()
    repeated = set()
    counts = Counter({name:0 for name in modules})
    for line in path.read_text().splitlines():
        mod, fields = json.loads(line)
        name = tuple(fields)
        if not name or (mod, name) in occurrences or mod not in counts:
            raise SystemExit(f"Invalid or repeated module target {mod} {name}")
        occurrences.add((mod, name))
        if name in targets:
            if name[-1] not in ("eq_1", "congr_simp"):
                raise SystemExit(f"Unexpected repetition {mod} {name}")
            repeated.add(name)
        targets.add(name)
        counts[mod] += 1
    if (len(occurrences), len(targets), len(repeated)) != (6791, 6781, 9):
        raise SystemExit("Wrong number of theorem records or distinct names")
    if audit:
        pairs = re.findall(r"^Audited (\S+) (\d+)$", audit.read_text(), re.M)
        if len(pairs) != len(modules) or {k:int(v) for k,v in pairs} != dict(counts):
            raise SystemExit("Audit and export have different per-module counts")
    return targets


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ndjson", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--targets", type=Path)
    mode.add_argument("--correspondence", action="store_true")
    parser.add_argument("--audit", type=Path, help="Also compare counts to a Lean audit transcript")
    args = parser.parse_args()
    if args.audit and not args.targets:
        parser.error("--audit requires --targets")
    source = "Correspondence.lean" if args.correspondence else "Statements.lean"
    queries = (BASE/"checks"/source).read_text()
    selected = {tuple(s.split(".")) for s in re.findall(r"^#check (\S+)$", queries, re.M)}
    targets = project_targets(args.targets, args.audit) if args.targets else selected
    if len(selected) != (5 if args.correspondence else 91) or not selected <= targets:
        raise SystemExit("Incomplete set of indexed target theorems")
    if args.targets:
        print(f"6791 project records under {len(targets)} distinct theorem names.")
        print("Target list SHA-256", hashlib.sha256(args.targets.read_bytes()).hexdigest())
    names = {0:()}
    seen, axioms = set(), set()
    count = 0
    digest = hashlib.sha256()
    with args.ndjson.open("rb") as file:
        for line in file:
            digest.update(line)
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":', b'{"meta":')):
                continue
            row = json.loads(line)
            if "meta" in row:
                print("Lean version", row["meta"]["lean"]["version"])
                print("Export format", row["meta"]["format"]["version"])
            elif "in" in row:
                node = row["str"] if "str" in row else row["num"]
                pre = names[node["pre"]]
                seg = node["str"] if "str" in row else node["i"]
                names[row["in"]] = pre+(seg,)
            elif "thm" in row:
                count += 1
                thm = row["thm"]
                name = names[thm["name"]]
                if name in targets:
                    if name in seen or thm.get("value") is None:
                        raise SystemExit(f"Invalid theorem record {name}")
                    seen.add(name)
            elif "axiom" in row:
                axioms.add(names[row["axiom"]["name"]])
    if targets != seen:
        raise SystemExit(f"Missing {len(targets-seen)} targets including {list(targets-seen)[:4]}")
    if axioms != ALLOWED:
        raise SystemExit(f"Unexpected axiom records {axioms}")
    print("Export SHA-256", digest.hexdigest())
    print(f"Found {len(seen)} targets with proof values among {count} theorem records.")
    print("Axiom records", ", ".join(sorted(".".join(n) for n in axioms)))


if __name__ == "__main__":
    main()
