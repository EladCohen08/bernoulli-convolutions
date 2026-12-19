# Manuscripts and source files

[Collection](pdf/collection.pdf) · [Formal statements](INDEX.md) · [Proof verification](VERIFICATION.md) · [Related work](REVIEW.md)

**Elad Cohen** · *Exact sums and random series* · Second review edition, 18 December 2026.

The seven manuscripts share a Lean supplement. All seven are unpublished drafts.

## Individual manuscripts

Each source archive contains an AMS article in <code>main.tex</code> and an author block in <code>byline.tex</code>. References are embedded. Each metadata file gives the title, author, abstract, subject classifications, keywords, length and suggested arXiv categories. The last column lists the principal inputs to the written proofs.

| Paper | Volume pages | LaTeX archive | Metadata | Inputs |
| --- | --- | --- | --- | --- |
| [01 · Density criteria](pdf/criteria.pdf) | 4–25 | [Source](tex/criteria.tar.gz) | [Record](metadata/criteria.txt) | 02, 03 |
| [02 · Fourier decay](pdf/fourier.pdf) | 26–42 | [Source](tex/fourier.tar.gz) | [Record](metadata/fourier.txt) | — |
| [03 · Rényi dimensions](pdf/spectrum.pdf) | 43–56 | [Source](tex/spectrum.tar.gz) | [Record](metadata/spectrum.txt) | — |
| [04 · Two thirds](pdf/thirds.pdf) | 57–64 | [Source](tex/thirds.tar.gz) | [Record](metadata/thirds.txt) | 01, 02 |
| [05 · Expansion counts](pdf/prefixes.pdf) | 65–74 | [Source](tex/prefixes.tar.gz) | [Record](metadata/prefixes.txt) | 01, 03 |
| [06 · Level sets](pdf/geometry.pdf) | 75–81 | [Source](tex/geometry.tar.gz) | [Record](metadata/geometry.txt) | 03 |
| [07 · Dependent digits](pdf/process.pdf) | 82–89 | [Source](tex/process.tar.gz) | [Record](metadata/process.txt) | 03 |

## Citing the review edition

For an individual manuscript, cite Elad Cohen, the full title, the theorem number and the edition. To cite a formal result, include the fully qualified declaration name from the [theorem index](INDEX.md). The repository tag for this edition is <code>review-2026-12-18-v2</code>.

> Elad Cohen, *Entropy criteria for biased Bernoulli convolutions and random series with algebraic contraction*, Theorem A, in *Exact sums and random series*, second review edition, 18 December 2026. Lean supplement, <code>Astra.RandomSeries.square_integrability</code>.

[BibTeX for individual papers](references.bib) · [Citation for the complete collection](CITATION.cff)

## Authorship and AI assistance

Elad Cohen is the sole author of the seven papers. He used OpenAI’s GPT-6.3 Astra and Anthropic’s Claude to generate mathematical arguments, Lean proofs and manuscript drafts, to edit the exposition and to check references. Each article’s AI use declaration identifies the arguments and sections where these tools contributed. The [review notes](REVIEW.md) explain differences between the written and formal proofs.

## Status

The [verification records](VERIFICATION.md) concern the formal statements and the reproducibility of this edition. Independent mathematical review and the choice of distribution terms remain open. The combined volume is a reading copy. The individual archives contain the source files for each article. See [arXiv’s TeX guidance](https://info.arxiv.org/help/submit_tex.html) and the [metadata guide](https://info.arxiv.org/help/prep.html).
