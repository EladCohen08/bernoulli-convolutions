# Exact sums and random series

**Elad Cohen** · 18 December 2026 · Second review edition

[![Lean build](https://github.com/EladCohen08/bernoulli-convolutions/actions/workflows/lean.yml/badge.svg)](https://github.com/EladCohen08/bernoulli-convolutions/actions/workflows/lean.yml)

[**Read the collection**](pdf/collection.pdf) · [Theorem index](INDEX.md) · [Verification](VERIFICATION.md) · [Related work](REVIEW.md) · [Source archives](PUBLICATION.md)

How much information survives when different digit strings give exactly the same sum? These seven manuscripts study how the answer controls the existence and regularity of densities, the dimension of a measure and the number of expansions of a point.

Each paper links to its formal statements and describes how OpenAI’s GPT-6.3 Astra and Anthropic’s Claude contributed to the mathematics, Lean proofs and writing. See the [authorship statement and citations](PUBLICATION.md) for details.

## Two tests for a density

Let $X=\sum_{j\ge 0}\lambda^j D_j$, where the digits are independent copies of a real random variable with finite support. Set $\beta=1/|\lambda|>1$. Suppose that $\beta$ is algebraic and is neither Pisot nor Salem.

For the first $n$ digits, combine the probabilities of all strings giving the same sum. Write $h_1$ for the Shannon entropy rate of this distribution and $h_2$ for its collision entropy rate. The first measures the average information in the sum. The second measures how quickly the probability of two independent sums agreeing decreases.

| The law of $X$ has… | Exactly when | Proof |
| --- | --- | --- |
| a density | $h_1 > \log \beta$ | [Absolute continuity](lean/Renyi/YPublic.lean#L41) |
| a square-integrable density | $h_2 > \log \beta$ | [Square integrability](lean/Renyi/YPublic.lean#L49) |

Both inequalities are strict. At the first boundary the law is singular even though its dimension is one. At the second, a density can exist without being square-integrable. [Read the expanded theorem in Lean](checks/Correspondence.lean) or [inspect the statements Lean printed](reports/signatures.log#L1).

For a concrete example, take binary digits with probability $p$ of one and $\lambda=2/3$. At $p=1/5$ a density exists but its square is not integrable. At $p=1/4$ it is square-integrable. On the whole interval $0.402\le p\le0.598$, a separate Fourier argument gives a bounded continuous density.

## Papers

The [volume](pdf/collection.pdf) opens with a three-page guide and a diagram of the dependencies. Each article also stands alone. Follow **Lean** for the definitions, precise hypotheses and proof locations.

| | Paper | Main question | Files |
| --- | --- | --- | --- |
| 01 | [Entropy criteria for densities](pdf/criteria.pdf) | When does a density exist, and when is it square-integrable? | [Lean](INDEX.md#criteria) · [TeX](sources/criteria/main.tex) |
| 02 | [Fourier decay of algebraic Bernoulli convolutions](pdf/fourier.pdf) | How does contact with a sparse polynomial control decay? | [Lean](INDEX.md#fourier) · [TeX](sources/fourier/main.tex) |
| 03 | [Exact sums and Rényi dimensions](pdf/spectrum.pdf) | Which exact entropy rates determine dimensions at each order? | [Lean](INDEX.md#spectrum) · [TeX](sources/spectrum/main.tex) |
| 04 | [Continuous densities at two thirds](pdf/thirds.pdf) | How far can one bias the coin and still prove continuity? | [Lean](INDEX.md#thirds) · [TeX](sources/thirds/main.tex) |
| 05 | [Counting prefixes with exact overlaps](pdf/prefixes.pdf) | When do words grow faster in number than distinct values? | [Lean](INDEX.md#prefixes) · [TeX](sources/prefixes/main.tex) |
| 06 | [Local dimensions and level sets](pdf/geometry.pdf) | Which local exponents occur, including the endpoints? | [Lean](INDEX.md#geometry) · [TeX](sources/geometry/main.tex) |
| 07 | [Random series with dependent digits](pdf/process.pdf) | What survives when successive digits are dependent? | [Lean](INDEX.md#process) · [TeX](sources/process/main.tex) |

**Scope of the claims.** Paper 02 gives an alternative proof of a classification covered by [Hokanson’s stronger result](https://github.com/shok-ing/algebraic-dynamics). Paper 04 addresses continuity for biased coins after [Banthia’s fair-coin square-integrability bound](https://github.com/anotb/bernoulli-two-thirds). The [comparison by paper](REVIEW.md) identifies other overlaps, open cases and differences between written and formal proofs.

## Reproduce the checks

Run from the root of a fresh clone.

~~~sh
make check
~~~

This offline check uses Python 3.12 and Make. It checks the proof inventory, recorded transcripts, cross-references, submission sources and finite examples. The GitHub workflow runs this same check.

For an independent Lean build, install [elan](https://github.com/leanprover/elan) and run **make replay**. This downloads pinned dependencies, compiles the project in a new directory, audits axioms, replays the kernel and compares the printed statements. The [verification guide](VERIFICATION.md) also gives commands for Nanoda and Con-Ron and for rebuilding the PDFs.

The [recorded build](reports/rebuild.log) covers 778 mathematical modules with 6,791 theorem declarations under 6,781 distinct names. The [audit](lean/Audit.lean) permits only standard Lean axioms. The [external checks](reports/external.log) cover the exported proof terms. These counts include helpers and generated declarations.

[How to cite this edition and obtain the submission files](PUBLICATION.md)
