# Lean proof snapshot

This directory contains all 778 project modules needed for the seven papers on random series. It includes their local dependencies. Neither a checkout of the wider Astra workspace nor a separate statement of a conjecture is needed.

## Verify the source inventory

From this directory, use Python 3 and the standard library.

```sh
python3 verify.py --sources-only
sha256sum proof.sha256
```

The SHA-256 of the [proof manifest](proof.sha256) is `d4ccd1c9393e2e7746c90bb053285d92eaec951f8a00041f077f5ef767f95b5b`. The manifest fixes the proof files, build order, toolchain, Lake configuration and dependency manifest. The audit and verification scripts are separate from the mathematical sources. They are covered by the archive checksums.

The source-only check hashes the files, checks imports against [the build order](modules) and runs a text screen. It does not check a proof.

## Build, audit and replay

The recorded platform uses Linux on x86-64, Python 3, Git, elan, Lean 4.36.0 and mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The complete dependency list is in [lake-manifest.json](lake-manifest.json). With [elan](https://github.com/leanprover/elan) on the path, run the following in a fresh extraction.

```sh
elan toolchain install "$(cat lean-toolchain)"
lake exe cache get
python3 -u verify.py
```

Lake fetches the pinned external packages and mathlib cache. A local cache at the same revisions also works. The recorded verification reused pinned third-party packages. It started with no project object files. The verifier checks the git revisions and tracked Lean source changes of the dependencies. It trusts the toolchain and its external libraries.

To retain the build for inspection, use the following in place of the final command. The given build directory must be new and outside this source directory.

```sh
python3 -u verify.py --keep ../checked-build
```

The verifier copies the pinned sources into a clean directory, restricts Lean's import path to that directory and external libraries, and compiles each module with two threads and warnings as errors. [Audit.lean](Audit.lean) imports all terminal modules. It rejects project axiom declarations and computes the transitive axiom dependencies of each theorem declaration in the project. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The declaration count includes generated theorems and helpers.

Finally the verifier runs `leanchecker --fresh -v Audit` over the imported environment. This replays compiled declarations in a fresh Lean kernel environment. It uses the Lean toolchain itself. It supplies neither a separate implementation of the kernel nor a review of the prose. The optional `--skip-replay` flag omits this last step and gives a weaker check.

## Where to start

- [Renyi/YPublic.lean](Renyi/YPublic.lean) states the signed absolute continuity and square-integrability tests. [Overlap/Statements.lean](Overlap/Statements.lean) states the positive binary classification with the Pisot case included.
- [Astra/Sahlsten.lean](Astra/Sahlsten.lean) combines the arithmetic estimates for Fourier decay.
- [Renyi/SpectrumStatement.lean](Renyi/SpectrumStatement.lean) defines the dimension transform. [Renyi/FullSpectrum.lean](Renyi/FullSpectrum.lean) proves the result.
- [Renyi/XInterval.lean](Renyi/XInterval.lean) gives the interval of biases at two thirds.
- [Renyi/FiBeta.lean](Renyi/FiBeta.lean), [Renyi/FiCollision.lean](Renyi/FiCollision.lean) and [Renyi/FiNames.lean](Renyi/FiNames.lean) give the counting theorems.
- [Renyi/MFEndpoints.lean](Renyi/MFEndpoints.lean) states the local dimension conclusions with the possible exception explicit.
- [Renyi/StationaryStatement.lean](Renyi/StationaryStatement.lean) and [Renyi/CutStatement.lean](Renyi/CutStatement.lean) separate the hypotheses needed for a stationary source from the dependence bound used at higher moments.
