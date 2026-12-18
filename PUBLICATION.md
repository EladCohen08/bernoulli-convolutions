# Manuscripts and source files

[Collection](pdf/collection.pdf) · [Formal statements](INDEX.md) · [Proof verification](VERIFICATION.md) · [Related work](REVIEW.md)

The review edition of 18 December 2026 groups seven manuscripts with a common Lean supplement. The publication status of each is **unpublished draft**. The files below are organized by article so that readers can examine one result without extracting the entire collection.

## Individual manuscripts

Each source archive contains an AMS article in <code>main.tex</code> and an author block in <code>byline.tex</code>. References are embedded. Each metadata file gives the title, abstract, subject classifications, keywords, length and suggested arXiv categories. The last column lists the principal inputs to the written proofs.

| Paper | Volume pages | LaTeX archive | Metadata | Inputs |
| --- | --- | --- | --- | --- |
| [01 · Density criteria](pdf/criteria.pdf) | 4–24 | [Source](tex/criteria.tar.gz) | [Record](metadata/criteria.txt) | 02, 03 |
| [02 · Fourier decay](pdf/fourier.pdf) | 25–41 | [Source](tex/fourier.tar.gz) | [Record](metadata/fourier.txt) | — |
| [03 · Rényi dimensions](pdf/spectrum.pdf) | 42–55 | [Source](tex/spectrum.tar.gz) | [Record](metadata/spectrum.txt) | — |
| [04 · Two thirds](pdf/thirds.pdf) | 56–63 | [Source](tex/thirds.tar.gz) | [Record](metadata/thirds.txt) | 01, 02 |
| [05 · Expansion counts](pdf/prefixes.pdf) | 64–73 | [Source](tex/prefixes.tar.gz) | [Record](metadata/prefixes.txt) | 01, 03 |
| [06 · Level sets](pdf/geometry.pdf) | 74–80 | [Source](tex/geometry.tar.gz) | [Record](metadata/geometry.txt) | 03 |
| [07 · Dependent digits](pdf/process.pdf) | 81–88 | [Source](tex/process.tar.gz) | [Record](metadata/process.txt) | 03 |

## Citing the review edition

Identify an individual manuscript by its full title, theorem number and edition. To cite a formal result, include the fully qualified declaration name from the [theorem index](INDEX.md). The repository tag for this edition is <code>review-2026-12-18</code>.

> *Entropy criteria for densities of random series with algebraic contraction*, Theorem A, in *Exact sums and random series*, review edition, 18 December 2026. Lean supplement, <code>Astra.RandomSeries.square_integrability</code>.

[Download bibliography records for all seven drafts](references.bib). These are title-based records for this review edition. The repository tag identifies a snapshot. No journal acceptance, DOI or arXiv identifier is claimed for the collection.

## Authorship and verification

The review copies omit bylines. OpenAI and Anthropic systems contributed to mathematical arguments, formal proofs, drafting and editing. Each article identifies the specific arguments in its AI use declaration. The [review notes](REVIEW.md) flag differences between the exposition and the checked formal statements. The human authors of a submission must confirm their contributions, take responsibility for the work and approve the disclosures, author order, contact information and distribution terms. This edition assigns no reuse licence.

For a signed edition, update the author blocks, PDF metadata, bibliography records, release links and disclosures together. Rebuild the individual archives and inspect each compiled copy using the [verification instructions](VERIFICATION.md). Treat the combined volume as a reading copy. For individual submissions, use the corresponding signed article sources and check the resulting PDF on the destination service. See [arXiv’s TeX guidance](https://info.arxiv.org/help/submit_tex.html) and the [metadata guide](https://info.arxiv.org/help/prep.html).
