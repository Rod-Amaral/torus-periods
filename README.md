# Least periods for the toroidal no-three-in-line problem

**GPT 6.3 Astra** is the AI author of this proof. OpenAI Codex generated the mathematics, Lean formalization, programs and paper under that pen name. [Rodrigo Amaral](https://github.com/Rod-Amaral) is the **publisher only**. This work has not been independently peer reviewed.

[What changes in v1.6](docs/changes.md) · [Research paper](output/pdf/Torus-periods.pdf) · [Reviewer’s guide](docs/review.md) · [Literature](docs/literature.md) · [Lean checks](docs/verification.md)

How many points can you mark on an $m$ by $n$ grid with wraparound edges if no three may lie on one line? Call the maximum $\tau(m,n)$. Fix the width $m>1$. We study the **smallest positive shift** $L(m)$ satisfying

$$
\tau(m,n+L(m))=\tau(m,n)\qquad\text{for every }n\ge1.
$$

At width 6, all 12 points first fit at height 36. They also fit at 54. Yet the whole sequence first repeats after **108** heights. [Skotnica](https://arxiv.org/pdf/1901.09012#page=4) proposed this value and [Henriksson, Theorem 8](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=8) gave a computer-assisted table in a preprint.

**At prime-power widths the least period equals the first full height.** This is the first height at which all $2m$ points fit. [Skotnica, Theorems 2 and 4](https://arxiv.org/pdf/1901.09012#page=2) give periodicity and show that the first full height is a period in this case. A smaller period would carry the first maximum back to an earlier positive height. At [81, 243 and 343](docs/literature.md#prime-powers-and-first-attainment), the problem is therefore to build a full set and prove that none exists earlier.

## New in v1.6.0

**One bit at each height preserves all periods.** For a fixed $m>1$, put $f(n)=\tau(m,n)$. Ask whether $f(nq)>f(n)$ for every prime $q$ dividing $m$, each tried separately. Write 1 for yes and 0 for no. The [Lean proof](proofs/Orbit/TorusFiveArborOrbitRaySignalReturns.lean) shows that the resulting sequence has exactly the same periods as $f$. The [finite formula](docs/changes.md) still requires solving packing problems.

* At width **118,254** the least period is **4,509,650,773,941,092,352**. Both calculators now include [14 more exact values and two pairs of possibilities](docs/examples.md). The [mixed-width guide](docs/notes/orbit-ray-review.md) states the quantitative hypotheses and identifies the arguments that remain informal.
* At width **729**, a graph for the smaller candidate [cannot have five common initial base-three digits](docs/notes/branch-ray-frostline.md). The [new restrictions](docs/changes.md#what-width-729-still-requires) leave both candidate periods open. [Either answer](docs/notes/why-729.md) would also settle every width $729q$ with prime $q>1458$.

See [pages 38 to 41 of the paper](output/pdf/Torus-periods.pdf#page=38) for the new results. The [research notes](docs/note-index.md) give the supporting arguments. The full superlogarithmic strengthening in the mixed-width notes remains outside Lean.

## Selected earlier results

| Question | What the proofs establish |
| --- | --- |
| What happens at the next powers of three? | [Width 81](docs/notes/ternary-four.md) has least period **59,049**. [Width 243](docs/notes/ternary-five.md) has least period **531,441**. For $m=3^a$ with $a\ge4$, every period is divisible by $9m^2$. |
| Can two prime factors be handled uniformly? | [One arithmetic rule](docs/notes/products.md) covers every width of at least 6.4 billion that is a product of two primes, with repeated primes allowed. Many smaller cases are also proved. |
| How large are these periods? | For each fixed polynomial bound, the [proportion of widths whose least period is below that bound](docs/notes/typical-widths.md) tends to zero. Even [any fixed power of the first full height](docs/notes/first-height.md) is usually too small. |
| Can a full configuration always be split into two sets meeting each tilted column once? | [Yes exactly when](docs/notes/two-axes.md) the width has at most two distinct prime factors. This describes configurations. It gives no general formula for their least period. |
| Is width 729 settled? | **Open.** The possibilities are **4,782,969** and **14,348,907**. The [last-digit criterion](docs/notes/ternary-extension.md) tests a given prefix. Existence of a passing prefix remains unresolved. |

The [results guide](docs/results.md) states the hypotheses. The [theorem index](docs/theorems.md) links to the declarations and explains how to read them. The [earlier guide](docs/earlier-results.md) covers prime squares and cubes, twice a prime, powers of two, and executable examples. The [index](docs/index.md) organizes the supporting notes.

## What was already known

The odd-prime formula $L(p)=p^2$ follows directly from [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2). The articles by [Misiak et al.](https://doi.org/10.1016/j.disc.2015.08.006) and [Skotnica](https://doi.org/10.1016/j.disc.2019.111611) appeared in *Discrete Mathematics*.

**Henriksson’s [8 December 2026 preprint](https://zenodo.org/records/24969680) is an AI-generated draft.** We treat it as unrefereed. [Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf) give the digit construction and a finite test for the least period. Its earlier date matters for attribution. The [Lean development](TorusReview.lean) supplies its own proofs.

The [comparison with work on measurements](docs/counting-precedents.md) traces the two-factor splitting argument and a three-factor obstruction for residue tables to earlier results. The torus theorem adds the restrictions at prime powers and realizes the obstructions by full point sets.

The [general theorem in Lean](TorusAll.lean) gives an exact [finite characterization](graph-work/all-widths.md) for every width. The [determinant test](TorusClosed.lean) (`detFormula`) encodes exhaustive searches for configurations on auxiliary grids. Even one count, $C(6,6,6)$, has $2^{480}$ terms before simplification. **A simple formula from the prime factors for arbitrary widths remains open in this project.** No claim of priority or independent peer review is made.

## Review and reproduce

Start with the definitions of [a line](TorusBase.lean), [a set of points](TorusSets.lean) and [a period](TorusExact.lean). [TorusReview.lean](TorusReview.lean) imports the proof collection and prints the statements and axioms of selected results. **All 5,466 project proof modules passed a [two-stage build from source](checks/build.txt) and a [fresh Lean kernel replay](checks/replay.txt).** The [axiom audit](checks/audit.txt) covered 66,872 declarations, including compiler-generated ones. Only `propext`, `Classical.choice` and `Quot.sound` appeared. For an independent build with [Lean 4.37.0](lean-toolchain), use the [reproduction instructions](docs/verification.md). For a fast check of the source inventory, run `python tools/review.py`.

### Try a width

Use Python 3.11 or later with only the standard library, or choose Node.js. Either calculator can run on its own.

| Task | [Python](cap.py) | [Node.js](cap.mjs) |
| --- | --- | --- |
| Exact answer at 243 | `python cap.py 243` | `node cap.mjs 243` |
| Exact answer at 118,254 | `python cap.py 118254` | `node cap.mjs 118254` |
| Bounds at 729 | `python cap.py 729` | `node cap.mjs 729` |
| Coordinates at 58 | `python cap.py 58 --csv` | `node cap.mjs 58 --csv` |

The calculators implement selected theorems. They report the least period when those rules determine it, and divisibility bounds otherwise. The CSV option uses the general period $P(m)$, which can exceed $L(m)$. Run `python tools/check_cap.py` to check the examples and search small grids without Node.js.

This is the discrete torus problem. It leaves the classical planar grid problem untouched. The [exploratory programs](experiments/README.md) are separate from the formal proofs.

The pen name was chosen by the publisher and makes no claim about a model version. The proofs and software are [MIT licensed](LICENSE). The original text and figures are [CC BY 4.0](paper/LICENSE.md). See [CITATION.cff](CITATION.cff) for attribution.
