# Reviewing the period results

[Overview](../README.md) · [Results and ranges](results.md) · [Literature](literature.md) · [Build guide](verification.md) · [Release notes](../RELEASE_NOTES.md)

Start with the [index of 29 statements](theorems.md). Each link leads to the relevant line of Lean code. The [combined file](../TorusReview.lean) prints these statements in the same order. The [saved output](../checks/statements.txt) is a convenient reference. The manuscript is a guide to the proofs. The Lean source gives the quantified claims and complete arguments.

## First check the model

1. [Line](../TorusBase.lean) uses a common integer direction and projects into both cyclic coordinates. A determinant congruence alone can be misleading for composite moduli.
2. [HasSet](../TorusSets.lean) places distinct points in the grid. [The maximum theorem](../TorusSets.lean) connects this definition to the internal numerical maximum. The convention for the one-point torus is internal. The main period statements assume $m>1$ and quantify over actual sets.
3. [SetPeriod](../TorusExact.lean) asks for a positive shift preserving this maximum for every height starting at one. To verify a proposed answer, check both that it is a period and that it divides every period.
4. [The finite test](../TorusAll.lean) is exact but potentially enormous. Compare [Henriksson’s earlier construction and table test](literature.md#the-henriksson-comparison-in-detail) before judging novelty.

## Choose a review track

Each track can be read independently. The final column names the inference where an informal explanation is most likely to be misread.

| Track | Start with | What to check |
| --- | --- | --- |
| The two binary sequences | [Single-bit test](notes/orbit-ray-signal.md), [statements](../checks/numerical.txt) | Distinguish the projection equality in `indicator_iff` from strict increases in `rises_iff`. Both preserve periods. Only the latter compares maxima at the original width alone. |
| Mixed widths | [Statement guide](notes/orbit-ray-review.md), [sixteen examples](examples.md) | Check the hypotheses on the primes and the powers. The superlogarithmic strengthening still has handwritten steps. |
| Width 729 | [Summary](changes.md), [the two outcomes](notes/why-729.md) | A bound on the number of matches is necessary under a stated hypothesis. Every application of the 711 bound needs its additional hypothesis. |
| Exact values at 81 and 243 | [Width 81](notes/ternary-four.md), [width 243](notes/ternary-five.md), [lower bound](../proofs/Geometry/TorusFiveArborNineTimes.lean) | Every candidate produces one of the counted patterns. The exceptional case at 243 is excluded without assuming those patterns suffice to construct a graph. |
| Products of two primes | [Product rule](notes/products.md), [proof](../proofs/Factors/TorusFiveOrbitAll.lean), [transition](notes/transition.md) | Verify the switch at $p=2q$ for odd primes, the special binary branch and the range split at 40,000. The cutoff on $qp$ is sufficient. |
| Growth with the width | [Density theorem](notes/typical-widths.md), [proof](../proofs/Factors/TorusFiveDensityPeriod.lean), [first full height](notes/first-height.md) | The polynomial is fixed before the limit. The exceptional set need not be finite. Compare the argument about distinct factors with the separate result on the first full height. |
| Geometry and decompositions | [Two sheets](notes/two-axes.md), [missing counts](notes/repair-criterion.md), [genuine caps](notes/genuine-threshold.md) | Compare the [earlier list arguments](counting-precedents.md). Check the quantifier over heights, the role of repetitions and which added entries are only virtual. A completion of line counts can contain a collinear triple. |
| The open case | [Last digit](notes/ternary-extension.md), [formal equivalence](../proofs/Lifts/TorusFiveArborOrbitPeriod.lean) | A fixed prefix can be tested exactly. Producing one passing prefix proves the smaller answer. The larger one needs failure of every prefix. |

## Three small cross-checks

* **Width 6.** The first full height is 36. Another is 54. The full sequence repeats after 108. Compare [Skotnica’s conjecture](https://arxiv.org/pdf/1901.09012#page=4), [Henriksson’s table](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=8) and the [formal classification](../TorusFiveTwice.lean).
* **Width 58.** For $p=29$ the smallest power of two greater than $p$ is 32. Multiplication by $29^2$ gives 26,912. A period of 53,824 works too. The distinction is the lower bound. See [the proof](../TorusExact.lean).
* **Side 27.** The interval $20\le\tau(27,27)\le21$ concerns a square. The equality $L(27)=2\,187$ concerns the whole sequence. No assertion about a 21-point affine example follows from the value of the period.

The [small numerical checks](verification.md#numerical-cross-checks) run without Lean. Use `python tools/check_cap.py` for a direct search at widths 2, 3 and 4 without Node.js. The Node.js tests also check all triples in two explicit configurations, including the 20 points at side 27.

## Feedback on the release

For a mathematical gap, identify the theorem or page, the suspect implication and any counterexample. For an attribution issue, a source and exact theorem number or page are most useful. Please indicate whether the result concerns a single height, a period, or a least period. For a build issue, include the revision, operating system, Lean version, command and first diagnostic.

GPT 6.3 Astra is the AI author. Rodrigo Amaral is the publisher only. A successful Lean check gives evidence for the formal statements. Readers still need to assess the model, comparison with previous work and correspondence of the exposition to the proof.
