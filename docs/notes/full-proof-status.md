# What remains for a simple formula for the least period

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

For a fixed width $m>1$, let $L(m)$ be the smallest positive shift of the height that always preserves the maximum number of points with no three on one wraparound line. We want an expression for $L(m)$ from the arithmetic of $m$, with a Lean proof.

**In brief**, the exact answer can be found by a finite search at any width. The simple formula is still open. Two questions matter most. How fast does the period grow as we add copies of the same odd prime? Which extra prime powers are forced when different primes occur together? [Width 729](#the-new-result-at-243) is a concrete test of the first question. [Width 58](#what-would-finish-the-original-problem) shows why the second question matters.

The [repair theorem](repair-criterion.md) gives an exact arithmetic limit for filling missing counts on projected lists at every width. For actual caps it increases the number of exceptions we can handle. The extra positions may create collinear triples, so a period formula still needs a geometric argument.

## What we have

* [The all-width theorem](../../graph-work/all-widths.md) gives an exact finite characterization, building on Henriksson's construction and finite test. Evaluating it can still require an exhaustive search over point arrangements.
* Every period is a multiple of $m^2/\gcd(m,2)$. There are exact formulas for all powers of two, all prime squares and [all prime cubes](../../graph-work/all-prime-cubes.md), alongside [several families of mixed widths](transition.md). We have an [arithmetic rule for products of two primes](products.md) at every such width of at least 6.4 billion, with many smaller cases covered too. The exceptional cube $L(125)=5^8$ shows why a rule for most primes can fail at a small prime.
* [Width 81](ternary-four.md) is settled at $59\,049$. See the [verification guide](../verification.md) for the combined proof and replay instructions.
* There is a [general growth theorem](typical-widths.md). For any fixed exponent $k$, the fraction of widths up to $N$ with $L(m)\le m^k$ tends to zero as $N$ grows. Any proposed simple formula must account for this growth.

## The new result at 243

**$L(243)=531\,441$.** [The Lean theorem](../../proofs/Geometry/TorusFiveArborLoneCount.lean) proves this number is a period and divides every period. It reports only Lean's three standard axioms. See the [verification guide](../verification.md) for the checks on this release.

The smaller candidate was $177\,147$. At that height, a set of 486 points would require an auxiliary graph with 243 inputs. We showed that eight of the nine input groups have to agree through three base-three digits. The ninth group must differ already at the second digit. [The final argument](ternary-five.md) uses the space remaining on lines through the eight ordinary groups to show that this arrangement is impossible.

## A bound for an infinite family

**For every $A\ge4$, every period at width $m=3^A$ is divisible by $9m^2$.** The [proof](../../proofs/Geometry/TorusFiveArborNineTimes.lean) extends [the argument at 243](ternary-five.md) by working with groups of 729 and controlling how many neighboring points can use each direction. The result is exact at 81 and 243. For larger powers of three the available upper bound is higher.

| Width | Least period or remaining possibilities |
| --- | --- |
| 3 | 9 |
| 9 | 243 |
| 27 | 2,187 |
| 81 | 59,049 |
| 243 | 531,441 |
| 729 | 4,782,969 or 14,348,907 |

[The decision at 729](../../proofs/Geometry/TorusFiveArborNineTimes.lean) is equivalent to whether a compatible graph exists at height $3^{14}$. A construction gives the smaller answer. An impossibility proof gives the larger one. The known upper bound $3^{\lfloor5A/2\rfloor}$ is exact for $1\le A\le5$. A proof of the matching lower bound at every $A$ would settle this family.

The [automatic repair test](variable-repair.md) chooses a different number of preserved digits in each group. It succeeds whenever any choice of strict majorities and precisions can meet the local line condition and allow separation. A successful test would prove the smaller candidate at 729. No such input has been found.

At powers of three the [last digit criterion](switch-directions.md) determines exactly which final directions can be freed in an existing feasible graph. It gives a repair even when the stability test fails in a checked example on $9$ by $243$.

At any prime, the [projection criterion](projected-repairs.md) allows independent changes in any number of bundles if certain line projections are preserved. For primes greater than five congruent to two modulo three, a single swap always suffices for a bundle of three with one external direction when the requested missing direction is absent externally.

The [active-line test](active-majorities.md) at 729 uses ten agreeing digits in each group, asking for eleven only where a projected line crosses three input classes modulo 81. At three there is an exact local test for a repair preserving the selected digits under these counts. On a checked example of 27 inputs every group lacks the higher majority and the previous automatic repair fails, yet this test succeeds.

The [bundle mean equations](bundle-means.md) remove the eleventh-digit vote at every group, including those on active lines. Given the ten-digit choices, repair at three is equivalent to local checks and a system with one unknown per bundle. At every odd prime a necessary equality comes from an interpolation formula for the only possible missing sum. A second 27-input example succeeds even though the earlier active-line test fails.

The [direct last-digit criterion](ternary-extension.md) works at width 729 itself. Fix twelve output digits on 729 inputs. The smaller period is attainable with those digits exactly when the lower triples, external directions and shared mean equations pass. No majority or reusable block is required. The existence of such a prefix is open.

### A new restriction at 729

[The Lean theorem](../../proofs/Geometry/TorusFiveArborSixthCommon.lean) limits the smaller candidate to [three possible patterns](ternary-six.md). Arrange the 729 inputs in three rows of three cells each, with 81 inputs per cell. At least one of the following must hold.

* Two rows, totaling 486 inputs, have all their outputs equal modulo 27.
* Eight cells, totaling 648 inputs, have all their outputs equal modulo nine.
* Four cells, two in each of two rows, have **all 324 outputs equal modulo 243**.

The proof first forced [four common digits](../../proofs/Geometry/TorusFiveArborReachStrong.lean). It then forced agreement on a fifth digit within each pair, first for [135 outputs](../../proofs/Geometry/TorusFiveArborReachFive.lean) and then for [all 162](../../proofs/Geometry/TorusFiveArborFifthPaired.lean). A parallel-line count and a final comparison at width nine force that digit to agree between the pairs. The final count needs at least 109 units when only 108 are available. The argument still leaves all three patterns open.

### A stronger bound on directions

The new [direction-gap theorem](gap27.md) applies to every power of three starting at 27. It raises a lower bound on unused capacity from $5/3$ to $16/9$ of one direction’s capacity. The proof compares three rows of nine inputs. Equality in the old bound would force their line counts to be incompatible. At width 729 this excludes a disagreement between the two pairs of cells. Such a disagreement would demand 108 units of line capacity when only 99 remain. The previous estimate allowed exactly 108. The [Lean theorem](../../proofs/Geometry/TorusFiveArborGainUniform.lean) and the recent width-729 restrictions passed targeted checks.

### Every direction level at every prime

Let $L(p^a)=p^{h_a}$. For a graph on $p^m$ inputs, fix a direction level $0\le d\le m-2$ with $n\le h_{m-d}+2d$. **Every nonzero direction at that level must reach at least half the capacity somewhere.** [The proof](every-direction.md) removes the previous limits on level, prime and excess height. At two, [every input reaches full capacity](../../proofs/Geometry/TorusFiveArborLevelAllPrimes.lean). At width 729, the [sharper divisibility bound](../../proofs/Geometry/TorusFiveArborLevel729.lean) raises the guarantee at level two from 122 to 135 out of 243 in each nonzero direction if the smaller period works. It rises to 162 if the first digit varies and 243 if the first digit is fixed but the second varies.

For odd primes there is also a [reduction independent of height](../../proofs/Geometry/TorusFiveArborLevelZoom.lean). If the first varying digit is $D-1$ with $1\le D<m$, a whole input class modulo $p^D$ contains a feasible graph on $p^{m-D}$ inputs at exponent $n-2D$. This gives the lower bound $h_{m-D}+2D\le n$. If only $b\le D$ input digits are needed to determine that digit, then $n\ge h_{m-b}+D+b$. At equality with $m-b\ge2$, a [single class contains full witnesses](../../proofs/Geometry/TorusFiveArborLevelClear.lean) for every nonzero direction at level $D$. This leaves the position of the first variation undetermined.

[The last-digit count](block-variation.md) gives a growing height bound on a class of ternary graphs. Variation between distinct groups of three is sufficient even when every individual group is constant in color. The bound also permits up to one completely constant block in 36.

### Counting the levels together

[The joint direction bound](peak-levels.md) applies at every height. At any odd prime, at least $m$ of the $n-m$ levels reach half capacity in every nonzero direction. At two, at least $m-1$ do. At width 729 and exponent 14 this forces at least six out of eight, with at most one exception in the first six. A failure at level three would force [a complete optimal width-27 graph](../../proofs/Geometry/TorusFiveArborPeaks729.lean) inside the larger one. A failure at level three or four also forces full capacity in both nonzero directions at the next level.

[The repetition theorem](repeat-directions.md) says that a graph of width $p^m$ and height $p^n$ with any one direction missing throughout its final level gives $h_{tm+k}\le tn+h_k$ for all $t\ge0,k\ge1$. At 27 this proves all three final directions occur in every optimal graph. At 243 a missing final direction would settle the smaller value at 729. Such a graph has not been found.

### Matching input digits to levels

The [matching theorem](order-matching.md) assigns a distinct direction level to each input digit at every odd prime. All the nonzero directions at the assigned level can reach half capacity using only pairs whose first difference is at that digit. Their anchors lie in one common input class. At two, one of the last two digits can take the horizontal direction instead. For width 729, [each of the 243 groups of three](../../proofs/Geometry/TorusFiveArborOrderClasses.lean) has a level at which only members of that group can contribute to nonzero directions there.

### Reversing the construction

The [splitting theorem](reverse-blocks.md) characterizes graphs in which every pair first differing after an input cut gains more output digits than every pair differing before it. It lifts hypothetical lines one digit at a time. At width 729 and exponent 14 the only possible cut is after five digits. [Such a cut exists](../../proofs/Geometry/TorusFiveArborDivideExample.lean) exactly when an optimal width-243 graph misses a final direction. The case where the gains overlap at every cut remains open.

An [earlier extension](../../proofs/Geometry/TorusFiveArborLocal729.lean) allows one exception. In a feasible graph at the smaller candidate, group the inputs into 243 triples of the form $x,x+243,x+486$. If at least 242 triples each agree internally through twelve output digits, a repeatable width-243 graph exists. The proof fixes one point on a possible line and adjusts the other two. Whether such a graph exists is still open.

[The independent representative theorem](independent-groups.md) allows an unbounded number of exceptional groups. Test each representative against groups whose internal gains are at least as large as its own group's. If every group has a representative that works, the choices combine, and at odd primes the graph can be rebuilt with a clean split at the same height. A [family at every odd prime](../../proofs/Geometry/TorusFiveArborExampleAll.lean) shows this can succeed when every group misses the old threshold and the original representatives fail. At 729, this particular test requires at most 729 individual representative checks for a given graph.

[The conflict graph theorem](conflict-pairs.md) goes further. Allow failing pairs as long as they cross first-digit classes and contain no triangle. The proof fixes two points and moves just one. [For every odd prime](../../proofs/Geometry/TorusFiveArborPivotMatch.lean), an example passes with $(p-1)/2$ failing pairs even though no independent choice works at any cutoff. At 729 the absence of a repeatable block would force either a conflict within a first-digit class or a triangle in every selection whose gains are below seven. Finding or excluding a feasible graph still remains open.

[The majority theorem](majority-lines.md) gives another way to handle failing pairs. At width 729, two members of each triple agreeing through **eleven** output digits suffice if their repeated values pass the separation test. All 243 groups can have an outlier. More generally, count how many members of each group agree with its representative at the gain of each pair. A count above half on both sides allows the pair. This works for arbitrary primes and tail lengths. [An example at width nine](../../proofs/Geometry/TorusFiveArborRayStrict.lean) defeats the earlier conflict test for every selection.

The [three-group theorem](three-groups.md) permits triangles of failing pairs. It gives an exact rounding test for three group sizes in the auxiliary line problem at any odd prime and any number of discarded digits. At three, more than one third matching in each group rules out the three-way conflicts. Pairs in the same first-digit class still need checking. The [new restriction at 729](../../proofs/Geometry/TorusFiveArborWord729.lean) applies to 81 groups of nine inputs. The theorem leaves open how to make the earlier choices work across all groups simultaneously.

[The unequal-agreement theorem](offset-groups.md) now allows any pair to share extra initial digits. Check only triples whose three gains are equal. The local size criterion is exact, with a closed expression for the equal-size case involving $v_2(p-1)$. At 729, four matches per group of nine through eight digits and gains at most four force [a tightly constrained triple](../../proofs/Lifts/TorusFiveArborOffset729.lean). If its closest pair shares one extra digit, the two matching counts must be four and four, and the third is at most six. These local results leave the global compatibility question open.

[The pooled line theorem](pooled-lines.md) combines all matching groups on one projected line. When $q=p^k$ and $k\ge2$, a digit-packing test is exact for the auxiliary graph problem above $2q+2-p^{\lfloor k/2\rfloor}-p^{\lceil k/2\rceil}$ points, assuming two first digits occur. The threshold is sharp, [even on genuine tori](../../proofs/Lifts/TorusFiveArborPoolPeak.lean) at sufficient heights. On the $729$ by $3^{14}$ torus, 15 points in a section $Y\equiv3^5 X\bmod 3^9$ with two first digits force the packing condition. [A compatible partial cap of 14 points can violate it](../../proofs/Lifts/TorusFiveArborPoolActualBound.lean). This leaves open whether every column can be filled.

[The nine-column restriction](square-nine.md) limits how concentrated the outputs can be at the same eleven digits. For any one of the 81 classes modulo 81, at most seven of its nine inputs have the same output modulo $3^{11}$. The proof uses the sharp maximum of seven occupied columns on a nine by nine torus.

[The correction theorem](correcting-representatives.md) gives another way to relax the assumptions. If the three members of each group agree through eleven digits, only test separation between representatives in different classes modulo 81. A correction to the eleventh digit fixes every remaining pair. At width nine [a checked example](../../proofs/Geometry/TorusFiveArborStretchExample.lean) requires changing the representatives, since all possible selections fail. With just two votes through ten digits, [a system of linear equations](last-digit.md) describes the remaining conflicts.

[The mixed-width theorem](mixed-decomposition.md) compresses and expands grouped caps even when the remaining width contains arbitrarily many prime factors. [The labeling formula](pack-labels.md) gives the exact extra height needed to guarantee that every cap can be made suitable for expansion. It uses a binomial sum. This yields an upper bound on the growth of period exponents. The period problem requires the best possible cap at each of a finite set of heights, so the sharp cost for arbitrary caps can overestimate the least period.

## Consequences for mixed widths

The [mixed-width theorems](../../proofs/Geometry/TorusFiveArborPairTimes.lean) show that for every width $m$ divisible by 81, **$9m^2\mid 2L(m)$**. They also give the following exact formula for $a=4,5$ and primes $p>2\cdot3^a$.

$$
L(3^a p)=3^{2a+1+\lceil\log_3(p+1)\rceil}p^2 .
$$

For every prime $p\ge41$, including those below this cutoff, the power of three in this formula is exact. The only remaining ambiguity is between $p^2$ and $p^3$ for the other factor.

For widths $6p$ with prime $p\ge41$, let $A,B$ be the smallest powers of two and three respectively at least $p+1$. The [count across groups](balanced-six.md) gives $L(6p)=18ABp^2$ whenever $2A+5B<9(p+1)$ and $3(p+1)\le2A$. [The new proof](../../proofs/Geometry/TorusFiveArborWeftPeriod.lean) gives $L(438)=994\,519\,296$ and $L(3846)=5\,520\,978\,413\,568$.

## A structure theorem for all widths

[The new projection theorem](nonlinear-projections.md) works even at heights below full size. If equality holds in a projection bound, every congruence-preserving choice of column from height picks the same number of entries as a straight line. The proof splits the list at a prime-power factor into graphs, each gaining one digit of agreement, and uses a fixed-point argument. The [Lean criterion for each prime exponent](../../proofs/Geometry/TorusFiveArborTiltPeriod.lean) reduces the search to these tables. It still requires determining which tables avoid collinear triples.

The [extension to near equality](near-projections.md) proves that a loss of at most $d$ points from the projection bound $mk$ keeps every such selection between $k-d$ and $k$ when $d^2$ is smaller than every prime dividing $m$. It applies for arbitrary $k$ and any number of prime factors.

A [coding-theory argument](nonlinear-caps.md) shows that the cap property itself survives for a full $mp$ by $np^2$ configuration, $p\ge5$ prime and $p\nmid mn$, when selecting modulo $m$. Even a family of points that can only be selected **pair by pair** using affine rules projects to a cap on $p$ by $p^2$. The [underlying linear identity](../../proofs/Geometry/TorusFiveArborTiltLinear.lean) applies at every modulus.

## A recursive test at every width

The [digit-by-digit test](window-tree.md) determines whether a proposed prime exponent is large enough in the least period. For a width factor $p^a$ it only needs to consider the next $a$ height digits at a time. When $a=1$, the problem becomes a coloring problem. At two, a given list on an odd-by-odd grid lifts after doubling the width and adding sufficiently many binary height digits precisely if every sublist with a collinear triple admits **two different partitions into two caps**, up to exchange. [Changing between any two proper colorings](../../proofs/Geometry/TorusFiveArborWindowSwitch.lean) costs at most one digit. Finding the best projected list remains open.

[The one-digit lifting theorem](last-digit.md) gives a separate algebraic test at every width. For any fixed list at height $n$, on passing to height $pn$ every collinear triple either persists unconditionally or forbids one affine equation over the field of $p$ elements. If no lift exists, some minimal cover of the assignment space has a distance constraint. Any simultaneous change of digits affects either zero or at least $p$ of its members. A [count over the linear dependencies](flow-count.md) gives the exact number of choices. For doubling, every active condition is an agreement or a difference between two bits. A consistent graph of such requirements gives two choices per connected component if there is no permanent conflict. Choosing the earlier digits remains open.

## Which widths always split into sheets?

The [new classification](two-axes.md) says every full cap at every height splits into two sheets if and only if the width has at most two distinct prime factors. A sheet meets every tilted column once. The result holds with any number of layers for indexed lists with uniform tilted-column counts. The [Lean proof](../../proofs/Lifts/TorusFiveArborDoubleLaw.lean) gives an explicit family of counterexamples for all widths with three or more distinct prime factors. At width 30, a [specific 60-point example](../../proofs/Lifts/TorusFiveArborDoubleFail.lean) fails to split at height 202,500. None of these examples gives a least-period value.

There are sharp limits to relaxing the height hypotheses. [At any even width](../../proofs/Lifts/TorusFiveArborDoubleBorder.lean), setting the exponent of two in the height to its individual minimum forces a split by row parity, regardless of all the other exponents. At widths $3rs$ with $3,r,s>1$ pairwise coprime, the minimum exponent at three can coexist with failure of the split. Taking $r,s$ to be prime powers shows that the general theorem with one unrestricted prime cannot be extended to two without extra assumptions.

### A unique split at simultaneous minima

At any width, if all prime-power components are at their own minimum full heights, a cap of size $2m$ has a [unique split into two layers](two-sheets.md), up to exchanging them. Each allowed selection meets each layer once. [Two points are on the same layer](../../proofs/Geometry/TorusFiveArborBoxSide.lean) exactly when their height difference has a common prime factor with $m$. No collinear triple can cross between two layers satisfying these rules. The split still [exists with one unrestricted prime](../../proofs/Geometry/TorusFiveArborBoxFree.lean) when the remaining width is greater than one. This extension asserts existence without the arithmetic test.

## The cost of repeating smaller configurations

The [projection theorem](copy-cost.md) gives the exact extra height needed to repeat a maximum configuration on a smaller grid with every position repeated equally across a new prime-power width. A larger support can reach the same size earlier. For example, at width 58 and height 26,912 the 116 points of a full cap give exactly 87 or 116 distinct positions modulo $(29,841)$. Both possibilities occur. The [complete list](../../proofs/Lifts/TorusFiveArborCopiesSpectrum.lean) applies to every width $2p$ with $p\ge23$ prime at heights $2^b p^2$.

There is now an [all-height classification for the projection](whole-parabolas.md) from width $mp$ and height $np^2$ with $p\nmid mn$. When $m>1$ and $p\ge(16m^2+4)^4$ is prime, every full cap at every such height projects to a multiple of $p$ distinct positions if and only if $m$ is a prime power. With two or more prime factors in $m$, [one pair can merge](../../proofs/Lifts/TorusFiveArborAntiClass.lean) at a suitable height for every prime $p\ge2m$. This gives 155 surviving positions out of 156 at width 78.

The [height restriction](height-digits.md) applies at every width and leaves any one height exponent unrestricted. In particular, if $m=q^a r^b$ has two distinct prime factors, a failure of agreement requires $p<(576m^2(e+1)^2+4)^4$, where $e=\min(v_q(n),v_r(n))$. The argument uses the [selection lemma](../../proofs/Lifts/TorusFiveArborBranchAll.lean) with a new set of exceptional points at each digit.

## Directions and the cost of exceptions

The [direction count](direction-frequency.md) works at every level. For instance, if 243 of the 729 inputs agree on the first seven output digits at the smaller candidate height, each final direction occurs in at least 14 pairs among them. The [rectangle estimate](tall-directions.md) counts disjoint pairs below the final level too. With five common digits on all 729 inputs there must be 149 disjoint pairs per direction at level five. Both are restrictions on hypothetical solutions.

[At most 21 points fit on a 27 by 27 square](twenty-seven-square.md). In the 729-input problem, at least six of the 27 inputs in each class modulo 27 have to disagree with any proposed common ten-digit value of $z$.

The [last-digit groups](last-groups.md) give a logarithmically growing lower bound on extra height for a restricted family of graphs at odd prime powers. At powers of three and with a long common prefix it allows all but one group per block of fixed size to be exceptional. The unrestricted growth problem remains open.

Two different coloring arguments describe how to divide a configuration into layers. For [selected directions](layer-directions.md) the largest mutually conflicting set gives the exact number of layers for every configuration if at most two directions are selected or at most two omitted. The [variable threshold theorem](threshold-layers.md) works with an individual tolerance at every point. It gives the optimal number of layers even for weights, and allows conflicting pairs to stay together under the additional geometric conditions in that note.

## Missing positions at every width

The [sharp reconstruction theorem](missing-positions.md) gives exact limits on the number of missing entries in a list for which the counts in all tilted columns can always be restored. For a bound of two entries per tilted column the guaranteed deficit is at most $p-2$ at each odd prime $p$ dividing the width, and at most one if four divides the width. A single factor of two is unrestricted. Partition into two partial sheets also requires at most two distinct prime factors. The version for every column bound uses [a polynomial argument with a Wronskian](wronskian-bound.md).

These classifications concern all lists obeying the count bound. They give sufficient conditions for genuine caps. Adding virtual entries restores counts and can introduce a collinear triple. The remaining period problem requires genuine caps.

## Sharp thresholds for genuine caps

For [prime powers](genuine-threshold.md) $m=p^a>2$ the first possible failure of splitting into two partial sheets is exactly $D=p^{\lfloor a/2\rfloor}+p^{\lceil a/2\rceil}-2$ missing points. The maximum is even whenever it is greater than $2m-D$. A cap at width 729 with 1,407 or more points always splits. At 1,406 there is a genuine counterexample at height $3^{21}$. The first failure across all heights need not occur at either candidate for the least period.

The [first mixed theorem](genuine-mixed.md) allowed at most one prime divisor at most $d$. The [stronger theorem](repair-criterion.md) works for any number of factors when the deficit $d$ lies below each prime-power threshold (omitting the power 2 itself) and satisfies $d+2<p+q$ for every distinct pair of prime divisors. A [two-factor count](crossing-cost.md) first rules out compatible choices taking three points. One list of virtual points then restores every count. A split is guaranteed exactly when the width has at most two distinct primes. At width 675 the theorem permits 5 missing points, at $19^3 23^2$ it permits 39.

For lists already passing every compatible test at bound $k\ge2$, **the pair condition alone is necessary and sufficient for a universal guarantee of completion**. [Four carefully chosen selections](bell-positions.md) rule out completion at equality. These counterexamples are lists. Sharpness for actual caps at mixed widths remains open.

## The effect of height on missing positions

The [height-digit theorem](height-precision.md) gives a split by parity for width $r2^a$ at $v_2(n)=2a-1$ with any odd $r$, $a\ge2$, and fewer than $D(2,a)$ points missing. For instance, 61 points may be missing at width $1024r$. For $r=1$, existence of such a cap is equivalent to existence of a full one and to divisibility of $n$ by the least period.

The same argument bounds how many initial height digits can agree in a jointly selectable pair at each repeated prime. The [height-dependent test](height-pairs.md) increases the allowed deficit for compatible selections across arbitrary numbers of prime factors. At width 91,125 with $v_3(n)\le15$ it guarantees that no compatible selection takes three points when at most 13 points are missing.

For any width with at most two prime factors, [completing the counts is equivalent to splitting into partial sheets](partial-sheets.md) at every deficit and for every number of sheets. At width 91,125 the 13 missing points can be handled in both senses when $v_3(n)\le15$.

The [new height inequality](prefix-height.md) has no condition on color variation. At width $3^A$ and height exponent $2A+c$, any compatible graph with $t$ common output digits satisfies $3+2A<4\cdot3^{3(A-1+c-t)+4}$. It rules out a bounded extra height for graphs whose prefix falls a bounded number of digits short of $A-1$.

The [jump count](jump-distribution.md) applies at all odd primes with no common-prefix assumption. At height exponent $2A+c$ it bounds the number of successful cuts in one graph, allowing different exceptional groups at every cut. The average number of strict increases in minimum gain per input is at most $pc$, with an explicit binomial bound on its distribution.

The [improved packing construction](denser-packing.md) reaches full size at the first possible binary height for $2^a r$ using an odd height factor $r^{10}$ whenever $r\le2^{47}$ and $\gcd(6,r)=1$. Five shorter periods of the whole sequence have been checked. Their odd exponents are upper bounds.

## A gap below full size

The [parity theorem](near-parity.md) shows that the maximum at a prime-power width $m=p^a$ is even whenever it is greater than $2m-p$. At every positive height $n$, a cap of size $2m-1$ exists exactly when $L(m)\mid n$. The result concerns existence, and the proof can replace points. At width 729, finding 1,457 points at the smaller candidate height would therefore decide the period.

For every factorization $m=rp^a$ with $p\nmid r$, failure of $L(p^a)\mid n$ costs at least $2r$ points from full size at width $m$. The [projection argument](../../proofs/Geometry/TorusFiveArborTiltMissing.lean) works at any number of distinct prime factors.

The [geometric test for extra equations](extra-equations.md) detects exactly two types of nonpermanent obstructions after suitable reductions. For unrestricted prescribed lists, [one-digit lifts can encode every finite graph coloring problem](graph-lifts.md), even with just two primes in the width. This leaves open a simple arithmetic rule for optimal lists.

## What would finish the original problem

The two main gaps concern prime powers and products of different primes.

First determine the exact powers $p^{h_a}$ at all prime-power widths $p^a$. At odd primes, matching upper and lower bounds means finding a construction at the predicted height and proving that a smaller exponent fails. The [two-step construction](two-digit-threshold.md) and [growth bounds](../../graph-work/power-step.md) give some of the necessary inequalities.

Second, determine when other factors of a width force an extra power of a prime in the period. For example $L(2)=2$ and $L(29)=841$, while $L(58)=26\,912=32\cdot841$. Knowing the individual answers does not determine the answer by multiplication. The [first full height theorem](first-height.md) shows that the least period exceeds every fixed power of the first full height on a set of widths of density one for that power. The rule must also predict changes at heights where fewer than $2m$ points fit. A proof dealing only with the first height reaching $2m$ would leave that question open.

A direct theorem for general widths could address both parts at once. In either approach the final Lean theorem should show the proposed expression is a period and divides every period, for each $m>1$. Current checks are listed in the [verification guide](../verification.md).

[Text license](../../paper/LICENSE.md) · [Code license](../../LICENSE)
