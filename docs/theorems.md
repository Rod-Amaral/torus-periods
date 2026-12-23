# Finding the statements in Lean

[Review checklist](review.md) · [Results and ranges](results.md) · [Combined file](../TorusReview.lean) · [Saved output](../checks/statements.txt)

The links below jump to the exact declarations on GitHub. In an extracted copy, open the linked file and search for the declaration name. The names appear in the same order as in the saved output, where the full namespaces are printed.

## Start with the definitions

1. [`Line`](../TorusBase.lean#L22) says that both displacements from one point are integer multiples of one common direction, modulo the two side lengths. [`Cap`](../TorusBase.lean#L26) tests triples of distinct indices.
2. [`HasSet`](../TorusSets.lean#L16) asks for an actual set of distinct points of the given cardinality. [`tau_isGreatest`](../TorusSets.lean#L87) identifies the numerical maximum for $m>1$ and $n>0$.
3. [`SetPeriod`](../TorusExact.lean#L38) compares the maximum at every positive height with its value after a positive shift. [`period_iff_formula_dvd`](../TorusAll.lean#L27) says exactly which shifts qualify.

## Thirteen statements to inspect

| Declaration | What to check | Key definition or detail |
| --- | --- | --- |
| [`closed_all_widths`](../TorusAll.lean#L20) | Every width above one has an exact finite test. | [`detFormula`](../TorusClosed.lean#L37) |
| [`product_least`](../proofs/Factors/TorusFiveOrbitAll.lean#L51) | The arithmetic rule applies when $q\le p$ are primes and $qp\ge6\,400\,000\,000$. | [`productRule`](../proofs/Factors/TorusFiveOrbitAll.lean#L7) and [`prediction`](../proofs/Factors/TorusFiveWaveWindow.lean#L5) |
| [`polynomial_failure`](../proofs/Factors/TorusFiveDensityPeriod.lean#L32) | A fixed polynomial bounds a set of widths of density zero. | Choose $C,K,D$ before the cutoff $M$. For $D>0$ the exceptional proportion is eventually at most $1/D$. |
| [`width81`](../proofs/Growth/TorusFiveWingExact.lean#L49) | The least period at 81 is 59,049. | Look for `IsLeast` and the following divisibility statement. |
| [`width243`](../proofs/Geometry/TorusFiveArborLoneCount.lean#L93) | The least period at 243 is 531,441. | Look for `IsLeast` and the following divisibility statement. |
| [`ternaryLower`](../proofs/Geometry/TorusFiveArborNineTimes.lean#L8) | At width $3^a$ with $a\ge4$, the exponent is at least $2a+2$. | [`heightIndex`](../TorusFiveHeights.lean#L14) |
| [`pairPeriod`](../proofs/Geometry/TorusFiveArborPairTimes.lean#L67) | For $a=4,5$ and prime $p>2\cdot3^a$, the periods at width $3^ap$ are specified by divisibility. | `Nat.clog 3 (p + 1)` is the least $j$ with $3^j\ge p+1$. |
| [`classification`](../proofs/Lifts/TorusFiveArborDoubleLaw.lean#L50) | Every full cap splits into two sheets exactly for widths with at most two distinct prime factors. | [`Always`](../proofs/Lifts/TorusFiveArborDoubleLaw.lean#L11) |
| [`sharp`](../proofs/Lifts/TorusFiveArborBellFinal.lean#L35) | For $k\ge2$ the completion threshold for lists with missing counts is sharp. | [`Universal`](../proofs/Lifts/TorusFiveArborBellFinal.lean#L32) and [`Thin`](../proofs/Lifts/TorusFiveArborRectJoin.lean#L38) |
| [`interval_square`](../proofs/Lifts/TorusFiveArborPlateTwenty.lean#L29) | On the 27 by 27 square the maximum is 20 or 21. | Compare the [20 points](../proofs/Lifts/TorusFiveArborPlateTwenty.lean#L17) with the upper bound. This is separate from $L(27)$. |
| [`realization`](../proofs/Lifts/TorusFiveArborChordGraph.lean#L42) | With distinct primes $p,q$ and $q>24(n+1)^3$, a prescribed lift can encode proper $p$-colorings of a graph on $n$ vertices. | [`Ordered`](../proofs/Lifts/TorusFiveArborChordCode.lean#L9), [`Proper`](../proofs/Lifts/TorusFiveArborChordEdge.lean#L10) and [`Lifts`](../proofs/Geometry/TorusFiveArborRepairPeriod.lean#L15) |
| [`periods729`](../proofs/Geometry/TorusFiveArborNineTimes.lean#L38) | At width 729 only 4,782,969 and 14,348,907 remain possible. | [`exactFormula`](../TorusFormula.lean#L27) and [`all_widths`](../TorusAll.lean#L13) |
| [`width729`](../proofs/Lifts/TorusFiveArborOrbitPeriod.lean#L53) | The smaller value at 729 occurs exactly when a suitable prefix exists. | [`Prefix`](../proofs/Lifts/TorusFiveArborOrbitPeriod.lean#L37) and the converse case [`larger729`](../proofs/Lifts/TorusFiveArborOrbitPeriod.lean#L56) |

For the last two statements, `exactFormula` is a natural number proved equal to the least period. The last equivalence quantifies over *all* proposed prefixes. It supplies no witness. The [last-digit note](notes/ternary-extension.md) explains why this distinction matters.

All 13 statements have [recorded axiom lists](../checks/statements.txt). The [verification guide](verification.md) explains which checks were run and how to repeat them.
