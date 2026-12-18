# Reproducing the checks

**Exact sums and random series · Elad Cohen · Second review edition · 18 December 2026**

The [manuscript index](INDEX.md) points to the declarations to read. Use this guide to repeat the checks on those declarations and their dependencies. Commands start in the repository root, with paths relative to the folder containing this file. Build in a fresh clone to preserve the downloaded edition.

| Command | What it runs |
| --- | --- |
| <code>make check</code> | Offline checks on the mathematical sources, saved evidence, archives, metadata and links. This is the GitHub Actions check. |
| <code>make replay</code> | Fresh Lean build, axiom audit, kernel replay, controls and comparison of printed declarations. Requires elan, Git, Python 3 and a working mathlib cache or network access. |
| <code>make papers</code> | Rebuilds and replaces the article PDFs, source archives and volume, then compares every page. See §6 for dependencies. |

The [replay script](checks/replay.sh) removes the temporary project build on exit. To keep it for the external checks, use the commands below instead. The [recorded run](reports/rebuild.log) took about 2 hours 28 minutes for the build and Lean replay. Timing depends on the machine and the cache.

## 1. Quick check without Lean

Python 3.12 and its standard library suffice for this step. The first command is optional on systems without GNU coreutils.

```sh
sha256sum -c --quiet SHA256SUMS
python3 -B checks/check_release.py
```

The [archive check](checks/check_release.py) verifies the recorded files, local links, proof inventory, dependency order and consistency of the verification transcripts. It also runs three finite calculations and the offline controls below. These checks establish consistency with the saved evidence. A checksum stored in the same package has no independent authority over its origin. The [publication checks](checks/publication.py) compare each archive with its two TeX inputs, match titles and abstracts to the metadata and verify the citation keys.

## 2. Build every project module and replay it

This check needs Linux, Git, Python, [elan](https://github.com/leanprover/elan) and access to the dependencies or a pinned local cache. The recorded platform was x86-64 Linux with Lean 4.36.0 and Python 3.12.3. The [Lake manifest](lean/lake-manifest.json) fixes mathlib and eight other packages. These commands retain a clean build in a new directory beside the Lean sources. A shell with `pipefail` ensures that a failed verifier cannot be hidden by `tee`.

```bash
set -euo pipefail
(
  cd lean
  elan toolchain install "$(cat lean-toolchain)"
  lake exe cache get
  python3 -u -B verify.py --keep ../checked-build
) 2>&1 | tee checked-build.log
```

The [proof manifest](lean/proof.sha256) binds the mathematical sources, their order, the toolchain and the Lake files. Its digest is fixed in the [verifier](lean/verify.py). The [source map](reports/source-map.tsv) identifies every source and its direct project imports. Only the column giving the original workspace location requires the original tree. The remaining files are self-contained apart from external libraries and tools.

The verifier checks dependency revisions and tracked Lean source changes. It starts in a fresh directory with no compiled project files and compiles 778 project modules, then [Audit.lean](lean/Audit.lean), with warnings treated as errors. The audit inspects theorem dependencies and rejects project axiom declarations. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The final command inside the verifier is `leanchecker --fresh -v Audit`. It uses Lean’s kernel in a fresh environment.

The [build transcript](reports/rebuild.log) records about 2 hours 28 minutes with a warm external dependency cache, including about 56 minutes for the fresh replay. The import graph includes all of mathlib. The replay may print nothing until it finishes. Times are for the recorded run only. The counters include automatically generated theorems, equations and private helpers. The 6,791 theorem records represent 6,781 distinct names. Nine generated helper names recur, one of them three times. [Repeated.lean](checks/Repeated.lean) compares the universe parameters, types and proof terms of every record with the declaration of that name in the merged environment. The [comparison](reports/repeated.log) lists the extra occurrences.

### Build history

The first compilation completed all mathematical modules. The initial reporting script then failed to infer the type of its counters. Specifying natural-number counters fixed the audit. It ran on that first build, and the full source build was repeated in a separate clean directory with the corrected audit. No mathematical module changed. The recorded native rebuild uses the second directory. The independent kernel export uses the first. All 779 compiled objects were byte-identical across the two directories, including the corrected audit. The [object digests](reports/objects.sha256) identify those files. Both builds also gave identical statement, correspondence and repeated-name transcripts.

To compare two retained builds on the same platform, use the following command. The second directory is optional. Differences across platforms or tool releases require investigation before making a reproducibility claim.

```sh
python3 -B checks/objects.py checked-build --compare another-build > checked-objects.sha256
cmp checked-objects.sha256 reports/objects.sha256
```

## 3. Read back the statements

```bash
python3 -B checks/query.py checked-build > checked-signatures.log
python3 -B checks/catalogue.py --check --transcript checked-signatures.log
python3 -B checks/query.py --correspondence checked-build > checked-reading.log
python3 -B checks/query.py --repeated checked-build > checked-repeated.log
cmp checked-signatures.log reports/signatures.log
cmp checked-reading.log reports/correspondence.log
cmp checked-repeated.log reports/repeated.log
```

The [selection](checks/claims.tsv) includes 91 theorems and 51 definitions. [Statements.lean](checks/Statements.lean) prints the theorem signatures, axiom reports and definitions in the [transcript](reports/signatures.log). The [correspondence check](checks/Correspondence.lean) gives five further proofs for reading papers 01 and 05. It spells out the law as a pushforward from the infinite product, the collision probability as a double sum over words, and extension of a prefix by existence of an infinite coding. For the binary count it reads off both entropy limits directly from all finite words, checks the sharp upper bound and gives both equality tests. It also distinguishes the order of taking powers and summing probabilities. Its [results](reports/correspondence.log) have their own axiom reports. The five proofs are outside the 778-module count. They have a [separate export and independent checks](reports/reading-external.log).

## 4. Check the exported terms with two other kernels

The recorded Lean toolchain supplies LeanExport, Nanoda and Con-Ron. The [Lean external kernel reference](https://lean-lang.org/doc/reference/latest/External-Kernels/) describes these checks. Use a new directory for the large temporary files. The uncompressed project export takes about 889 MB. The optional second export takes about 790 MB. No compiled library or exported proof stream is required in the archive.

```bash
set -euo pipefail
python3 -u -B checks/external.py checked-build checked-export 2>&1 | tee checked-external.log
python3 -B checks/export_list.py checked-export/statements.ndjson \
  --targets checked-export/targets.jsonl --audit checked-build.log
```

[ProjectExport.lean](checks/ProjectExport.lean) calls the toolchain’s export library on all theorem names found in the mathematical modules. [The list](reports/targets.jsonl) stores each name in segments so numeric and private names survive intact. The [export check](checks/export_list.py) matches per-module counts, requires a proof value for each distinct target, and checks the axiom records. The export has 72,511 theorem records including dependencies. We matched its target list against the per-module counts of the second clean build. It is limited to the targeted proof terms and their dependencies.

The [external check](checks/external.py) runs Nanoda and Con-Ron in verified mode on the same file. Nanoda receives an explicit axiom allowlist and prints the 91 indexed statements. Con-Ron reports its treatment of the Lean syntax inductive block. Its generated records are checked as declarations. The two tools count declarations differently. Check each exit status and the export fingerprint in the [transcript](reports/external.log). The optional `--selected-only` mode checks a smaller export.

To repeat the separate check of the five expanded statements, run the following command. It compiles the reading file against the retained build, exports those five proofs and their dependencies, then runs both kernels. Nanoda prints the 21 definitions and five theorem statements. The [second transcript](reports/reading-external.log) includes the digest of the reading file and the fingerprints of the tools. This extra export shares dependencies with the project export. The two declaration counts overlap.

```bash
set -euo pipefail
python3 -u -B checks/external.py --correspondence checked-build reading-export 2>&1 | tee checked-reading-external.log
```

All these checks depend on software, including import and export infrastructure. They cannot decide whether a mathematical definition captures the intended question. The [review brief](REVIEW.md) details places where the written proof uses a different argument or a separate input.

## 5. Examples and controls

| Run | What is tested |
| --- | --- |
| `python3 -B checks/golden.py` | [Rational inequalities](reports/golden.log) at the square root of the golden ratio and at contractions 2/3 and 5/6. |
| `python3 -B checks/transfer.py` | [Polynomial bounds](reports/transfer.log) in the two-thirds calculation, including the endpoint slack, both numerical tables and the subdivision printed in article 04. |
| `python3 -B checks/prefixes.py` | [Direct and recursive enumeration](reports/prefixes.log) of extendible words, values, masses and signed orders at one finite example. |
| `python3 -B checks/guards.py --lean` | [Positive and negative controls](reports/guards.log) for the inventory, statement selection and Lean audit. |

The controls deliberately feed corrupted inputs and tiny axiom examples to isolated checks in temporary directories. None enters a mathematical proof. Finite tests illustrate conventions and detect calculation errors. The asymptotic conclusions rely on proofs.

## 6. Rebuild the articles

Use Python 3.12 with PyMuPDF, TeX Live with the AMS classes, Latin Modern, Palatino, microtype, TikZ, latexmk, and Poppler. This edition uses TeX Live 2023, latexmk 4.83, PyMuPDF 2.3 and Poppler 24.02. For example, in a Python virtual environment, install the [Python dependency](guide/requirements.txt) with <code>python3 -m pip install -r guide/requirements.txt</code>. Run from the directory containing this guide.

```sh
bash sources/build.sh
python3 -B guide/collect.py
python3 -B checks/pdfcheck.py
```

The [article script](sources/build.sh) checks the final LaTeX log for warnings, unresolved references, missing characters and bad boxes. The [collector](guide/collect.py) adds the [guide](guide/guide.tex), preserves the seven articles, relocates links and adds navigation between papers. The [PDF checks](reports/pdf.log) compare every article page with its counterpart in the volume in text and rendered pixels at 72 dpi. They also verify font embedding, Unicode maps and link targets. These checks do not certify the content of external websites. PDF bytes can vary with software versions.

The package preserves the formal sources and transcripts from the December 18 verification. Editorial changes include new titles, abstracts, exposition, reference updates and journal-style typesetting. The declaration index links each result to the printed type and to the source. The [original Lean query](checks/Statements.lean) retains the earlier titles in comments. The two-thirds arithmetic check reads its numerical tables directly from the revised article.

## 7. Scope of the freeze

The signed density tests and the prefix-count formulas are central results. The [review brief](REVIEW.md) identifies further hypotheses and outstanding cases in the other articles. During preparation, the abstract cell datum in paper 02 was corrected to require the lower bound on the discrepancy unconditionally. The window construction already provided it and the [Lean statement](lean/Astra/SparseGoal.lean) already required it. The factorial constant in the prose was also aligned with the formal estimate. These changes affect the exposition only. This edition adds Elad Cohen’s byline, author metadata and project-specific AI disclosures. The formal proofs are unchanged.
