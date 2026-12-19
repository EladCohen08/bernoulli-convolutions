#!/usr/bin/env python3
"""Link selected theorem statements to their source lines and create a Lean query."""
import argparse
import csv
import re
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]
QUERY_TITLES = {
    "criteria": "Entropy tests for densities of algebraic random series",
    "fourier": "Fourier decay of algebraic Bernoulli convolutions",
    "spectrum": "Exact sums and the dimension spectrum of a random series",
    "thirds": "Continuous densities at two thirds",
    "prefixes": "Counting prefixes of expansions with exact overlaps",
    "geometry": "Local dimensions and level sets of homogeneous random series",
    "process": "Exact sums and local dimension for dependent random series on the line",
}
TITLES = {
    "criteria": "Entropy criteria for biased Bernoulli convolutions and random series with algebraic contraction",
    "fourier": "Fourier decay of algebraic Bernoulli convolutions",
    "spectrum": "Exact sums and Rényi dimensions of homogeneous self-similar measures",
    "thirds": "Continuous densities for Bernoulli convolutions at two thirds",
    "prefixes": "Counting prefixes of expansions with exact overlaps",
    "geometry": "Local dimensions and level sets of homogeneous self-similar measures",
    "process": "Local dimension and entropy of random series with dependent digits"
}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def source_location(path, name):
    tail = name.split(".")[-1]
    match = list(re.finditer(
        r"^(?:noncomputable |protected )?(theorem|lemma|def|abbrev|structure) "
        r"(?:[\w']+\.)*" + re.escape(tail) + r"(?=\s|\(|$)",
        path.read_text(), re.M))
    require(len(match) == 1, f"Expected one source for {name} in {path}, found {len(match)}")
    return match[0][1], 1 + match[0].string.count("\n", 0, match[0].start())


def export(path, lines, check):
    data = "\n".join(lines) + "\n"
    if check:
        require(path.read_text() == data, f"Inconsistent generated file {path}")
    else:
        path.write_text(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Check the generated files")
    parser.add_argument("--transcript", type=Path, help="Validate Lean output and axiom reports")
    args = parser.parse_args()
    modules = set((BASE/"lean/modules").read_text().splitlines())
    rows = {key: [] for key in TITLES}
    seen = set()
    with (BASE/"checks/claims.tsv").open(encoding="utf-8") as file:
        for row in csv.DictReader(file, delimiter="\t"):
            stem, claim, module, name = (row[k] for k in ("paper","claim","module","declaration"))
            require(stem in TITLES and module in modules and name not in seen,
                    f"Unrecognized or duplicate entry {row}")
            seen.add(name)
            rel = Path("lean", *module.split(".")).with_suffix(".lean")
            kind, number = source_location(BASE/rel, name)
            rows[stem].append((claim, name, rel, number, kind))
    markdown = [
        "# Theorem and definition index", "",
        "Follow a file link to the proof or definition, or **Type** to the output printed by Lean. "
        "The letter labels refer to the individual manuscripts. An entry with a helper lemma "
        "identifies a proof step, and the surrounding argument may use additional lemmas.", "",
        "The [Lean transcript](reports/signatures.log) prints signatures with implicit hypotheses "
        "and unfolds the selected definitions. The [complete source map](reports/source-map.tsv) "
        "lists the 778 project modules in build order. See the [review notes](REVIEW.md) "
        "for differences between the papers and the checked statements.", "",
    ]
    query = ["import Audit", "", "/- Queries only. No proof module imports this file. -/",
             ""]
    theorems = set()
    definitions = set()
    transcript = (BASE/"reports/signatures.log").read_text().splitlines()
    for stem, title in TITLES.items():
        markdown.extend([f'<a id="{stem}"></a>', "", f"## [{title}](pdf/{stem}.pdf)", "",
                         f"[Article source](sources/{stem}/main.tex) · [All papers](README.md) · "
                         "[Verification](VERIFICATION.md)", "",
                         "Result or definition | Lean name | Source and statement", "---|---|---"])
        query.append("-- " + QUERY_TITLES[stem])
        for claim, name, rel, number, kind in rows[stem]:
            line = f"[{rel.stem} · {number}]({rel}#L{number})"
            marker = re.compile(r"^(?:(?:def|theorem|abbrev) )?" + re.escape(name) + r"\b")
            hits = [n for n, text in enumerate(transcript, 1) if marker.match(text)]
            require(len(hits) == 1, f"Missing or ambiguous printed declaration for {name}")
            line += f" · [Type](reports/signatures.log#L{hits[0]})"
            markdown.append(f"{claim} | `{name}` | {line}")
            if kind in ["theorem", "lemma"]:
                query.extend(["#check " + name, "#print axioms " + name])
                theorems.add(name)
            else:
                query.append("#print " + name)
                definitions.add(name)
        markdown.append("")
        query.append("")
    export(BASE/"INDEX.md", markdown, args.check)
    export(BASE/"checks/Statements.lean", query, args.check)
    print(f"Indexed {len(theorems)} theorem signatures and {len(definitions)} definitions in {len(rows)} papers.")
    if args.transcript:
        log = args.transcript.read_text()
        require(not re.search(r"\b(?:warning|error):", log), "Unexpected diagnostics")
        reports = {}
        for match in re.finditer(r"'([^'\s]+)' depends on axioms: \[([^\]]*)\]", log):
            reports[match[1]] = {s.strip() for s in match[2].split(",") if s.strip()}
        for name in re.findall(r"'([^'\s]+)' does not depend on any axioms", log):
            reports[name] = set()
        require(theorems == set(reports), f"Missing or unexpected names {theorems ^ set(reports)}")
        for name, deps in reports.items():
            require(deps <= {"propext","Classical.choice","Quot.sound"}, f"Unexpected dependency for {name}")
        for name in theorems | definitions:
            require(re.search(r"^(?:(?:def|theorem|abbrev) )?" + re.escape(name) + r"\b", log, re.M),
                    f"Missing signature for {name}")
        print("All selected names and axiom reports found in the Lean transcript.")


if __name__ == "__main__":
    main()
