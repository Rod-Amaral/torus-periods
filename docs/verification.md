# Reproducing the Lean checks

[Reviewer’s guide](review.md) · [Theorem index](theorems.md) · [Selected statements](../checks/statements.txt) · [Source checksums](../checks/proofs.sha256) · [Combined imports](../TorusReview.lean)

## Scope of this release

**Lean 4.37.0 rebuilt all 5,466 proof modules from source, then replayed the full proof collection in a fresh kernel environment.** The proof inventory is identical to the one checked. The [build log](../checks/build.txt) records the source digest, process flags, module names, return codes, elapsed seconds and replay result.

| Check | Start | Finish | Elapsed time (h:mm:ss) |
| --- | --- | --- | --- |
| Source build | 2026-12-23 17:23:25 UTC | 2026-12-23 19:38:15 UTC | 2:14:50 |
| [Fresh kernel replay](../checks/replay.txt) | 2026-12-23 19:38:15 UTC | 2026-12-23 21:08:10 UTC | 1:29:55 |

An initial attempt found that two later modules reused file names from v1.5. The release keeps the earlier modules and gives the later ones distinct names, [WeftFullCost](../proofs/Depth/TorusFiveArborWeftFullCost.lean) and [ChordDigitCode](../proofs/Depth/TorusFiveArborChordDigitCode.lean). That first attempt was discarded.

**The recorded build ran in two stages.** It started with [the isolated build script](../tools/clean_build.py) and empty project directories. After 5,169 successful compilations, a file in a different argument could not find a definition. Two arguments in the working directory had also used the same filenames. The two recovered sources now have the distinct names [TangentTagPair](../proofs/Depth/TorusFiveArborTangentTagPair.lean) and [TangentHeightBound](../proofs/Depth/TorusFiveArborTangentHeightBound.lean). Two imports were updated. The [first stage log](../checks/interrupted.txt) and [its original inventory](../checks/first.sha256) are included for comparison.

Before resuming, each of the 5,169 source files was compared byte for byte with the copy used by the compiler and checked against both inventories. Their imports were confined to other completed modules and the pinned external dependencies. Only these successful objects were carried forward into a new directory. The remaining 297 modules were compiled there, including the recovered sources, both corrected importers, their dependents and the combined entry point. The [combined log](../checks/build.txt) lists the successful compilations and the point where work resumed. The elapsed time includes the interruption.

The original working objects were excluded throughout. The toolchain and external packages were reused at their pinned revisions. Both stages ran up to seven concurrent workers with `-j1 -M21500 -DwarningAsError=true` for every Lean process. The final source bytes were compared with the checked inputs. Then `leanchecker --fresh -v TorusReview` replayed all 5,466 modules together and returned status zero. To repeat the entire check in one run on this corrected source tree, use the isolated build command below.

The [declaration audit](../checks/audit.txt) imported those same objects. For every project module, [the audit program](../tools/audit.lean) rejects new axiom declarations and computes the axiom dependencies of each declaration. Only `propext`, `Classical.choice` and `Quot.sound` occurred. The totals of **66,872 declarations** and **47,318 theorem declarations** include internal and compiler-generated names. They do not measure independent mathematical results.

[TorusReview.lean](../TorusReview.lean) imports the other 5,465 modules through its dependency tree. The [29 selected statements and axiom lists](../checks/statements.txt) come from the clean run. Three additional Lean files use the newly compiled objects for checks outside the proof collection. They are the audit program, the [supplementary statements](../tools/examples.lean) with their [output](../checks/numerical.txt), and the [executable demonstration](../graph-work/evaluate.lean) with its [output](../checks/demo.txt).

### Historical material

The [targeted reports](../checks/targeted/README.md) cited in the notes were collected during development. Original checks from the v1.5 review cover [selected statements](../checks/selected-modules.txt), [definitions](../checks/definitions.txt) and [formatting edits](../checks/formatting.txt). Those three transcripts concern 48 source files and are included for context. The project-wide log above supersedes them.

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

The [Python calculator](../cap.py) implements the same rules as [cap.mjs](../cap.mjs). Both distinguish the height of the general construction from the least period. At width 243 these are $P(243)=4\,782\,969$ and $L(243)=531\,441$. Both print bounds at 625, 729, 2874 and 2994. The [sixteen added cases](examples.md) are matched against the printed Lean statements. The `--csv` option streams two points per column at $P(m)$. Trial division is intended for moderate widths.

The [Python checks](../tools/check_cap.py) test [64 exact outputs and four intervals](../checks/period-cases.csv), check the coordinate ranges and sizes of 16 constructions and reproduce the [sample at 58](../output/width58.csv). There is also a small exhaustive search independent of the formulas for the least period. It lists translates of cyclic subgroups, then searches point subsets. The [proved gcd reduction](../TorusPeriod.lean) lets us recover the entire sequence from the divisor heights of the known period $P(m)$. Taking the smallest cyclic shift gives the last column.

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

With both runtimes available, `python tools/check_cap.py --compare-node` also compares 174 reports and 16 complete CSV outputs. The [numerical transcript](../checks/examples.txt) includes this comparison and the JavaScript checks of periods and configurations. Examples can catch transcription or programming errors. These checks do not prove the general theorems.

## Independent build

Use the version in [lean-toolchain](../lean-toolchain) and the [pinned mathlib revision](../lakefile.toml). With Elan, Git and a clean checkout, run these commands from the repository root.

```sh
lean --version
lake exe cache get
lake build TorusReview
lake env lean -DwarningAsError=true tools/audit.lean
lake env lean -DwarningAsError=true tools/examples.lean
lake env lean -DwarningAsError=true graph-work/evaluate.lean
lake env leanchecker --fresh -v TorusReview
```

The expected Lean release is 4.37.0. Mathlib is pinned at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Keep `lake-manifest.json` unchanged. The cache step fetches dependencies. An initial build can take substantial time and memory. A successful replay exits with status zero. The checker may be silent while it runs.

To rebuild every project module in fresh directories even if you have already run Lake, use [the isolated build script](../tools/clean_build.py) after installing the dependencies. It copies only the inventoried project sources, writes new objects under `tmp/` and excludes the project’s existing build artifacts from Lean’s search path. It leaves a status log and one compiler transcript per module. The build reuses the toolchain and external dependencies. Set the worker count according to available memory.

```sh
lake env python tools/clean_build.py --workers 2 --replay
```

The `--replay` option runs the fresh kernel replay immediately after compilation. The isolated script keeps its objects in a new directory, so subsequent ordinary `lake env` commands use the Lake build. To check a single file with its dependencies and automatically discard the temporary build products, see the sequential option below.

To repeat the supplementary checks on the isolated build, prepend the absolute path of the new `lib` directory to the external package paths in `LEAN_PATH`. Run the three `lean` commands above in that environment, omitting the `lake env` prefix. The ordinary Lake instructions above also suffice in a clean checkout.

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
| `proofs/Depth` | 913 files on digit bounds, prime powers, mixed examples and consequences of width 729 |
| `proofs/Orbit` | 847 files on binary tests, mixed widths and finite reductions |
| `proofs/Branch` | 592 files on the ternary cases and related counting results |

These are separate Lake source directories. The original module names and imports are preserved. [The note index](index.md) is the easier way to navigate by subject.

The older [PowerShell verifier](../verify.ps1), [verification transcript](../verification.txt) and [original module log](../output/module-checks.txt) concern the **v1.4.0 subset**. They do not certify the later files. Scripts in [experiments](../experiments/README.md) are optional and have no role in the Lean check.

## Reading or rebuilding the paper

The [41-page manuscript](../output/pdf/Torus-periods.pdf) is included in the repository. The [rendering script](../paper/render.py) was run on Windows with Python 3.12.16, ReportLab 4.4.10 and the Cambria and Calibri fonts. With those available, `python paper/render.py` writes the PDF. The page layout is designed for those fonts. Reading the paper and checking the proofs require no typesetting software.

## Trust boundary

The Lean kernel checks terms for the declared statements. The reader should separately check the model, the statement translations and the literature comparison. [The review checklist](review.md) points to the main definitions. No classification at width 729 or general short formula for all widths is asserted.
