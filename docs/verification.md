# Reproducing the Lean checks

[Reviewer’s guide](review.md) · [Theorem index](theorems.md) · [Selected statements](../checks/statements.txt) · [Source checksums](../checks/proofs.sha256) · [Combined imports](../TorusReview.lean)

## Scope of this release

**All 3,114 Lean proof modules passed a clean build from source.** [The compiler log](../checks/build.txt) runs from 2026-12-22 23:00:07 UTC to 2026-12-23 00:04:47 UTC. Each row gives the finish time, module, process exit status and elapsed time. The compiler checks the proof terms when building each module. This run used Lean 4.37.0 with `-j1 -M21500 -DwarningAsError=true` per process and up to six workers. A previous attempt with eight workers was interrupted because of memory pressure. The completed run started in new directories and reused none of the project objects from that attempt.

[The isolated build script](../tools/clean_build.py) checked the inventory before and after the run. Only the toolchain and external dependencies, including the pinned mathlib cache, were reused. The package version in `lakefile.toml` changed from `1.5.0-review` to `1.5.0` after the build. No proof file, dependency or compiler option changed. The [inventory check](../tools/review.py) reconstructs the earlier version line to verify the original digest recorded by the compiler script.

[The declaration audit](../checks/audit.txt) imported `TorusReview` using the new objects. For every project module, [the audit program](../tools/audit.lean) rejects new axiom declarations and computes the axiom dependencies of each declaration. The only dependencies it found were `propext`, `Classical.choice` and `Quot.sound`. Each row gives the module name, declaration count and theorem declaration count. The totals of **36,325 declarations** and **26,960 theorem declarations** include internal and compiler-generated names. These counts do not measure independent mathematical results.

[TorusReview.lean](../TorusReview.lean) imports 3,113 modules through its dependency tree. [The 13 selected statements and axiom lists](../checks/statements.txt) come from the clean run. The separate [audit program](../tools/audit.lean) and [executable demonstration](../graph-work/evaluate.lean) are outside the 3,114-module proof closure.

### Earlier checks

The [earlier kernel replay](../checks/replay.txt) passed on 22 December 2026 using compiled project dependencies. The command `leanchecker --fresh -v TorusReview` returned status zero. It replayed the imported declarations in an empty kernel environment. Two source comments in `TorusClosed.lean` were subsequently clarified. The clean build above checked the updated source. The separate replay was not repeated for the new objects.

Three earlier targeted checks re-elaborated **48 distinct source files** using compiled dependencies. They covered [the 12 source files containing the selected statements and the combined entry point](../checks/selected-modules.txt), [21 files for definitions and supporting arguments](../checks/definitions.txt) and [14 files after removing trailing spaces](../checks/formatting.txt). Those transcripts contain 76 axiom reports for 65 distinct declarations.

## Fast inventory check

With Python 3.11 or newer, from the repository root, run

```sh
python tools/review.py
```

This uses only the standard library. It checks normalized SHA-256 digests, the import closure, Lake’s module lists, case collisions, selected proof-placeholder tokens outside comments, the clean build record, the audit totals, the selected axiom reports, local Markdown file targets and the line links in the theorem index. It does not test external URLs or heading anchors. A static scan alone cannot certify a proof.

## Numerical cross-checks

### Python only

Use Python 3.11 or newer. These commands need no extra packages, Lean or Node.js.

```sh
python cap.py 243
python cap.py 729
python cap.py 58 --csv
python tools/check_cap.py
python tools/check_counts.py
```

The [Python calculator](../cap.py) implements the same rules as [cap.mjs](../cap.mjs). Both distinguish the height of the general construction from the least period. At width 243 these are $P(243)=4\,782\,969$ and $L(243)=531\,441$. Both print bounds at 729 and 625. The `--csv` option streams two points per column at $P(m)$. Trial division is intended for moderate widths.

The [Python checks](../tools/check_cap.py) test [50 exact outputs and two intervals](../checks/period-cases.csv), check the coordinate ranges and sizes of 16 constructions and reproduce the [sample at 58](../output/width58.csv). There is also a small exhaustive search independent of the formulas for the least period. It lists translates of cyclic subgroups, then searches point subsets. The [proved gcd reduction](../TorusPeriod.lean) lets us recover the entire sequence from the divisor heights of the known period $P(m)$. Taking the smallest cyclic shift gives the last column.

| Width | Divisor heights of $P(m)$ | Maxima found in order | Least shift |
| ---: | --- | --- | ---: |
| 2 | 1, 2 | 2, 4 | 2 |
| 3 | 1, 3, 9 | 2, 4, 6 | 9 |
| 4 | 1, 2, 4, 8 | 2, 4, 6, 8 | 8 |

For the [comparison with prior work on measurements](counting-precedents.md), `tools/check_counts.py` checks all 64 deterministic tests and all 256 candidate sheets in the binary example. This enumeration concerns the abstract count condition only.

### Optional Node.js checks

With Node.js, run these two commands from the repository root. No npm packages or Lean installation are needed.

```sh
node graph-work/check-periods.mjs
node graph-work/check.mjs
```

[The JavaScript calculator test](../graph-work/check-periods.mjs) reads the same saved cases. [The configuration test](../graph-work/check.mjs) compares its collinearity test with cyclic subgroup enumeration on all tori up to 10 by 10. After the 41 earlier examples it reads the coordinate tables for [side 27](../proofs/Lifts/TorusFiveArborPlateTwenty.lean) and [width 30](../proofs/Lifts/TorusFiveArborDoubleThirty.lean) directly from Lean. It checks a further 35,360 triples, the 900 tilted columns and the five pairs that rule out a split into two sheets at width 30.

With both runtimes available, `python tools/check_cap.py --compare-node` also compares 158 reports and 16 complete CSV outputs. The [numerical transcript](../checks/examples.txt) includes this comparison and the nine JavaScript checks. Examples can catch transcription or programming errors. These checks do not prove the general theorems.

## Independent build

Use the version in [lean-toolchain](../lean-toolchain) and the [pinned mathlib revision](../lakefile.toml). With Elan, Git and a clean checkout, run these commands from the repository root.

```sh
lean --version
lake exe cache get
lake build TorusReview
lake env lean -DwarningAsError=true tools/audit.lean
lake env leanchecker --fresh -v TorusReview
```

The expected Lean release is 4.37.0. Mathlib is pinned at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Keep `lake-manifest.json` unchanged. The cache step fetches dependencies. An initial build can take substantial time and memory. A successful replay exits with status zero. The checker may be silent while it runs.

To rebuild every project module in fresh directories even if you have already run Lake, use [the isolated build script](../tools/clean_build.py) after installing the dependencies. It copies only the inventoried project sources, writes new objects under `tmp/` and excludes the project’s existing build artifacts from Lean’s search path. It leaves a status log and one compiler transcript per module. The build reuses the toolchain and external dependencies. Set the worker count according to available memory.

```sh
lake env python tools/clean_build.py --workers 2
```

Add `--replay` to perform a separate fresh kernel replay of that build. The isolated script keeps its objects in a new directory, so subsequent ordinary `lake env` commands use the Lake build. To check a single file with its dependencies and automatically discard the temporary build products, see the sequential option below.

The target `TorusBase` was also built and checked separately with Lake using cached packages at the pinned revisions. This small build tests the setup.

For a sequential build in a temporary directory, run the following after fetching the mathlib cache. This is an alternative to the Lake build and replay commands.

```sh
lake env python tools/review.py --build TorusReview
```

To examine one argument, replace `TorusReview` with a module name. For instance `TorusFiveDensityPeriod` checks the polynomial bound result, `TorusFiveOrbitAll` the large two-prime formula, `TorusFiveArborLoneCount` width 243, and `TorusFiveArborOrbitPeriod` the criterion at 729. Each target requires its imported dependencies. The build script re-elaborates them with a single Lean thread per process, stops on a nonzero exit status, and runs `leanchecker --fresh` on the target.

## Source layout and historical logs

| Location | Role |
| --- | --- |
| Repository root | 419 earlier modules plus the combined entry point, 420 in total |
| `proofs/Factors` | 715 additional files, including prime factors, thresholds and distribution bounds |
| `proofs/Growth` | 698 additional files, including refined estimates and the proof at 81 |
| `proofs/Geometry` | 650 files on ternary powers, projections, line counts and related results |
| `proofs/Lifts` | 631 files on completions, obstructions and extensions |

These are separate Lake source directories. The original module names and imports are preserved. [The note index](index.md) is the easier way to navigate by subject.

The older [PowerShell verifier](../verify.ps1), [verification transcript](../verification.txt) and [original module log](../output/module-checks.txt) concern the **v1.4.0 subset**. They do not certify the later files. Scripts in [experiments](../experiments/README.md) are optional and have no role in the Lean check.

## Reading or rebuilding the paper

The [37-page manuscript](../output/pdf/Torus-periods.pdf) is included in the repository. The [rendering script](../paper/render.py) was run on Windows with Python 3.12.16, ReportLab 4.4.10 and the Cambria and Calibri fonts. With those available, `python paper/render.py` writes the PDF. The page layout is designed for those fonts. Reading the paper and checking the proofs require no typesetting software.

## Trust boundary

The Lean kernel checks terms for the declared statements. The reader should separately check the model, the statement translations and the literature comparison. [The review checklist](review.md) points to the main definitions. No classification at width 729 or general short formula for all widths is asserted.
