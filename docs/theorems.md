# Finding the statements in Lean

[Review checklist](review.md) · [Results and ranges](results.md) · [Combined file](../TorusReview.lean) · [Saved output](../checks/statements.txt)

The links below jump to the exact declarations on GitHub. In an extracted copy, open the linked file and search for the declaration name. The names appear in the same order as in the saved output, where the full namespaces are printed.

## Start with the definitions

1. [`Line`](../TorusBase.lean#L22) says that both displacements from one point are integer multiples of one common direction, modulo the two side lengths. [`Cap`](../TorusBase.lean#L26) tests triples of distinct indices.
2. [`HasSet`](../TorusSets.lean#L16) asks for an actual set of distinct points of the given cardinality. [`tau_isGreatest`](../TorusSets.lean#L87) identifies the numerical maximum for $m>1$ and $n>0$.
3. [`SetPeriod`](../TorusExact.lean#L38) compares the maximum at every positive height with its value after a positive shift. [`period_iff_formula_dvd`](../TorusAll.lean#L27) says exactly which shifts qualify.

## Thirteen statements from the earlier work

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

## Sixteen additions in v1.6

For the width-729 rows below, take a hypothetical graph for the smaller candidate. Its output is written as $3z(x)$, and the trits are the base-three digits of $z(x)$, starting at the units place.

| Declaration | What to check | Key definition or detail |
| --- | --- | --- |
| [`indicator_iff`](../proofs/Orbit/TorusFiveArborOrbitRaySignalExact.lean#L22) | A binary sequence recording equality in some prime-power projection has exactly the full periods. | [Saturation and repetition](../proofs/Orbit/TorusFiveArborOrbitRaySignal.lean#L8) |
| [`indicator_least`](../proofs/Orbit/TorusFiveArborOrbitRaySignalExact.lean#L25) | The same binary sequence has least period $L(m)$. | For the strict-increase bit see [rises_iff](../proofs/Orbit/TorusFiveArborOrbitRaySignalReturns.lean). |
| [`width118254`](../proofs/Orbit/TorusFiveArborOrbitRayWider.lean#L16) | The least period at 118,254 is 4,509,650,773,941,092,352. | [Exact values](examples.md) |
| [`width28699674`](../proofs/Orbit/TorusFiveArborOrbitRayLarge.lean#L17) | The least period at 28,699,674 is 16,523,855,859,450,429,417,745,022,976. | [Exact values](examples.md) |
| [`unbounded`](../proofs/Orbit/TorusFiveArborOrbitRayEmberUnbounded.lean#L11) | For every fixed nonnegative coefficient and every $N$, some $q>N$ admits $N$ exceptional primes $p>N$ on common powers. | This concerns one specific family of inequalities. See [the precise hypotheses](notes/orbit-ray-review.md). |
| [`three`](../proofs/Depth/TorusFiveArborHorizonAll.lean#L30) | For $p\ge5$ at exponent $2a+1$, a common prefix of $a-1$ digits forces at least three values at digit $a$. | Here $a=m+2\ge2$ in Lean. The common prefix is a hypothesis. |
| [`no_five`](../proofs/Branch/TorusFiveArborBranchRayFrostlineConclusion.lean#L81) | At width 729 and exponent 14 the first five output trits cannot all be common. | [Exclusion proof](notes/branch-ray-frostline.md) |
| [`high729`](../proofs/Branch/TorusFiveArborBranchRayGateConclusion.lean#L102) | Four common trits force a fifth-trit value with at least 315 matches. | [Counting argument](notes/branch-ray-gate.md) |
| [`mass675`](../proofs/Branch/TorusFiveArborBranchRayHarborConclusion.lean#L107) | Under the four-trit hypothesis, a constant fifth trit on one group of 243 forces at least 675 matches overall. | [Group hypothesis](notes/branch-ray-harbor.md) |
| [`varies`](../proofs/Branch/TorusFiveArborBranchRayHorizonConclusion.lean#L102) | In that case two matching inputs outside the group differ at the sixth trit. | [Exterior variation](notes/branch-ray-horizon.md) |
| [`gap729`](../proofs/Branch/TorusFiveArborBranchRayInletRange.lean#L126) | Inside that group every sixth-trit count in each subgroup of 81 is at most 54 or at least 75. | [The forbidden interval](notes/branch-ray-inlet.md) |
| [`exceptional`](../proofs/Branch/TorusFiveArborBranchRayIsleSplit.lean#L104) | With a sixth-trit constant terminal trio inside that group, at least 711 inputs match at the fifth trit. | The extra condition is essential to [this implication](notes/branch-ray-isle.md). |
| [`twoHundredSixteen`](../proofs/Depth/TorusFiveArborAnchorPairEight.lean#L47) | When the first trit varies, take two distinct rows with the same first output trit. At least one row has 216 or more matches through the fourth trit. | [The single exceptional group](notes/anchor-pair.md) |
| [`mixed`](../proofs/Depth/TorusFiveArborDeltaSixMixed.lean#L10) | For each prime $q>1458$, $L(729q)=L(729)\,3^{\lceil\log_3(q+1)\rceil-1}q^2$. | [Consequences of either value](notes/why-729.md) |
| [`low`](../proofs/Depth/TorusFiveArborDeltaSixFork.lean#L10) | The smaller candidate would imply $h(6+2k)\le14+5k$ for every $k\ge0$. | $h(a)$ denotes the exponent of $L(3^a)$. |
| [`upper`](../proofs/Depth/TorusFiveArborDeltaSixFork.lean#L28) | The larger candidate would force every graph at width 243 and exponent 12 to use every final direction. | [Direction argument](notes/why-729.md) |

All 29 statements have [recorded axiom lists](../checks/statements.txt). The [supplementary output](../checks/numerical.txt) includes the one-bit criterion `rises_iff`, the finite formula `rising_formula`, the mixed-width bound `Dusk.least`, the 27-input result `Forest.solid27` and all sixteen [calculator cases](examples.md). The [verification guide](verification.md) explains how to repeat the checks.
