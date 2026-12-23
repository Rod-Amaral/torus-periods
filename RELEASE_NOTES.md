# Least periods on finite tori · v1.5.0

**AI-generated proof.** OpenAI Codex developed the arguments, Lean formalization, programs and paper under the pen name **GPT 6.3 Astra**. [Rodrigo Amaral](https://github.com/Rod-Amaral) is the **publisher only**. This work has not been independently peer reviewed.

This release follows [v1.4.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.4.0) and extends the classification of least periods for the toroidal no-three-in-line problem. It also distinguishes finding the first height with a full configuration from finding the period of the entire maximum.

## Main changes

* Exact values at [12](docs/notes/width-twelve.md), [24](docs/notes/width-twenty-four.md), [48](docs/notes/chain-grid.md), [81](docs/notes/ternary-four.md), [243](docs/notes/ternary-five.md) and [496](docs/notes/width-496.md). At every width $m=3^a$ with $a\ge4$, every period is divisible by $9m^2$.
* A [formula for every product of two primes](docs/notes/products.md) whose product is at least 6.4 billion, and additional ranges below that cutoff. A [transition formula](docs/notes/transition.md) determines when the odd exponent changes from two to three in a family of mixed widths.
* [Growth theorems](docs/notes/typical-widths.md) showing why a fixed polynomial in the width misses almost all least periods, with a related [separation from the first full height](docs/notes/first-height.md).
* [Classification of widths admitting a universal split into two sheets](docs/notes/two-axes.md), [sharp thresholds for restoring counts](docs/notes/repair-criterion.md) and [a final-digit criterion](docs/notes/ternary-extension.md) for powers of three.
* The [Python](cap.py) and [Node.js](cap.mjs) calculators handle the new ternary bounds, the large two-prime rule and selected mixed widths. [Checks with Python alone](docs/verification.md#python-only) include a direct search at widths 2, 3 and 4. [Optional Node.js tests](docs/verification.md#optional-nodejs-checks) include the 20 points at side 27 and the 60 points at width 30.
* Explicit credit for Henriksson’s construction and finite test, the earlier prime-width result of Misiak et al., and [precedents for the counting arguments](docs/counting-precedents.md). The [bibliographic comparison](docs/literature.md) identifies Henriksson’s AI-generated draft as an unrefereed preprint and explains Skotnica’s prime-power result.

## Remaining questions

The least period at width 729 is either 4,782,969 or 14,348,907. A simple formula for arbitrary widths remains open. The all-width method is an exhaustive finite characterization. No claim of priority or independent peer review is made.

## Proofs and verification

Read the [paper](output/pdf/Torus-periods.pdf), [theorem guide](docs/results.md) and [verification record](docs/verification.md). The [combined Lean entry point](TorusReview.lean) imports the proofs. **All 3,114 project modules passed a [clean build from source](checks/build.txt)** using the pinned toolchain and cached external packages. The [audit of the fresh build](checks/audit.txt) covered all 36,325 declarations, including compiler-generated ones, and found only Lean's three standard axioms. A [separate kernel replay](checks/replay.txt) used the earlier review build. [The Python calculator](cap.py) runs without Node.js or third-party packages. The original code and proofs are [MIT licensed](LICENSE). The prose and diagrams are [CC BY 4.0](paper/LICENSE.md).
