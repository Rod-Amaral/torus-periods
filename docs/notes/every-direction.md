# A direction bound at every level

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $L(p^a)=p^{h_a}$ for a prime $p$. Use the [graph criterion](two-digit-threshold.md) and [direction counts](partial-directions.md). A feasible graph consists of the points $(x,pz(x))$ on the $p^m$ by $p^n$ torus, one per input $0\le x<p^m$, with no collinear triple. The function $z$ respects congruences modulo powers of $p$.

For a nonzero residue $r$ modulo $p$, the load $L_x(d,r)$ gives each partner $y\ne x$ of $x$ weight $p^j$, where $j=v_p(y-x)$, if
$$
z(y)-z(x)\equiv p^d r(y-x)\pmod {p^{j+d+1}}.
$$
Every such load is at most $H=p^{m-1}$.

## The result

**For every prime and every $0\le d\le m-2$**, if the graph is feasible and $n\le h_{m-d}+2d$, then
$$
\forall r\ne 0\quad \exists x\quad 2L_x(d,r)\ge H.
$$
The input can depend on the direction. At $p=2$ the load equals $H$ at **every** input. See [allDirections and binaryEvery](../../proofs/Geometry/TorusFiveArborLevelAllPrimes.lean). This settles the question left by the [five-level argument](half-five.md), the [two-height argument](half-all-levels.md) and the [third height at three](half-third.md).

## A smaller graph inside the original one

Suppose $p$ is odd. Number the digits of $z$ from zero at the units place. Suppose the first digit that varies is $D-1$ with $1\le D<m$. There is a residue class $u$ modulo $p^D$ and a feasible graph $w$ with $m-D$ input digits and height exponent $n-2D$ satisfying
$$
z(u+p^D y)-z(u+p^D x)=p^{2D}(w(y)-w(x))
$$
for all inputs $x,y$ of $w$. Thus $n\ge h_{m-D}+2D$. This part requires **no upper bound on the height**. The two statements are [firstZoom and firstCost](../../proofs/Geometry/TorusFiveArborLevelZoom.lean).

Here is how this yields the direction theorem. If all $z$ agree modulo $p^d$, then $n\le h_m+d$ by the one-step lower bound $h_{a+1}\ge h_a+1$. The [earlier result with a common prefix](../../proofs/Factors/TorusFivePeakGap.lean) applies. Otherwise take $D\le d$ as above. Apply induction at level $d-D$ in $w$. A partner there with weight $p^j$ counts in the original graph with weight $p^{D+j}$. Capacity increases by the same factor $p^D$. The [formal proof for odd primes](../../proofs/Geometry/TorusFiveArborLevelEvery.lean) runs these reductions inside a single induction. For $p=2$, the height bound is $2m-1$. The sum of the allowed direction capacities exactly equals the total weight of all partners at each input, forcing equality throughout.

## Early prediction and the equality case

More generally, suppose $1\le b\le D$ and $b<m$. If the first varying digit $D-1$ is determined by the first $b$ input digits, the search can stop at depth $b$. Indeed by then the color is constant in each node. The same proof gives
$
z(u+p^b y)-z(u+p^b x)=p^{D+b}(w(y)-w(x)),\qquad
n\ge h_{m-b}+D+b.
$
This is [earlyZoom and earlyCost](../../proofs/Geometry/TorusFiveArborLevelZoom.lean). It removes the second entry in the minimum in the [previous delay estimate](digit-delay.md). When $m-b\ge2$ it implies $D-b\le n-2m-1$. In particular, at exponent $2m+1$ an early prediction is impossible, however many digits there are.

Suppose $m-b\ge2$ and the new bound is an equality. Then there is a **single** $u<p^b$ for which both of the following hold.

* For each nonzero direction $r$ at level $D$, some input $x\equiv u\bmod p^b$ with $z(x)\equiv z(u)\bmod p^{D+b}$ has load $H$.
* For every input $y$ with $j=v_p(y-u)<b$, we have $v_p(z(y)-z(u))\ne j+D$, taking $v_p(0)=+\infty$.

The reason is that the reduced graph has least possible height. Each nonzero unit direction must be full somewhere. The internal partners alone use the entire capacity after rescaling. A point outside the class at the forbidden order would contribute at the full witness in the corresponding direction. These are [earlyFull and firstFull](../../proofs/Geometry/TorusFiveArborLevelClear.lean), using [the transfer of witnesses](../../proofs/Geometry/TorusFiveArborLevelFilled.lean).

## Why the smaller graph exists

At a node, split the inputs by their next digit. Restricting to one child divides input and output differences by $p$. This lowers both exponents by one and preserves feasibility. In each direction the load is the contribution from other children plus $p$ times the load in the chosen child. A node is silent through level $D-1$ if all nonzero directions at levels $0,\ldots,D-1$ are absent. One can then divide its output differences by $p^D$, lowering the height exponent by $D$ more. It suffices to find such a node after $D$ restrictions. Silence persists on every further restriction.

Two earlier facts explain how to force silence.

* If at each of the first $D$ levels some nonzero direction stays strictly below capacity everywhere, then the node is silent through level $D-1$. Apply the level-zero result, divide the output by $p$, and repeat. See [spareChain](../../proofs/Geometry/TorusFiveArborLevelPocket.lean).
* If outputs agree modulo $p^e$ and some nonzero direction at level $e$ is absent everywhere, the node is silent through level $e$. See [prefixSilent](../../proofs/Geometry/TorusFiveArborLevelSplit.lean).

Assume no suitable node exists. Color each input by the first varying digit of the original output. At depth $b<D$ its local position is $t=D-1-b$. Consider a node with more than one color. Call a color retained if it occurs and **at some level from $t+1$ to $D-1$ every nonzero direction attains capacity somewhere on that color**. At the root the range is empty.

The [induction on the remaining digits](../../proofs/Geometry/TorusFiveArborLevelFirstPocket.lean) proves that each varying node retains a color. For the induction to work it also proves the following stronger statement. If only $U$ is retained, a different color $V$ forms a strict majority. At any level $e$ from $t+1$ to $D-1$ where the $V$ outputs agree modulo $p^e$, each nonzero direction at $e$ has positive load somewhere on $V$.

1. If every child has a single color, take two children of different colors. Each supplies a whole direction of external load at level $t$ to the other. Inside each child that direction must therefore be absent. Its outputs agree modulo $p^t$ after restriction. If its color were not retained, the higher levels would each have a direction below capacity, forcing silence through $D-1$ by the two facts above. Thus there are at least two retained colors. This covers $t=0$ by compatibility.
2. If a child varies, any retained color there passes up unless every other child has that same color throughout. Indeed, a different color outside spends positive capacity in one fixed direction at the parent's level $t$ at every input of the chosen color inside. This rules out that level as the child's witness. The remaining levels pass up. If the child has a unique retained color, [the stronger statement in that child](../../proofs/Geometry/TorusFiveArborLevelGuard.lean) forces any single-color sibling to agree with its other, majority color. Hence some color always passes up.
3. Suppose only $U$ is retained in the parent. If another retained color is blocked in a child, it fills every sibling and is the majority $V$. Otherwise every varying child retains only $U$. Their majorities agree by the previous step if there is a single-color sibling. If all children vary, each contains $U$. Distinct majorities would give a nonhorizontal line in the digit plane through both majorities and a point of color $U$ in a third child. Those two majorities would together overload one direction there. In all cases [the majority $V$ occurs in every child](../../proofs/Geometry/TorusFiveArborLevelCoverage.lean).
4. Suppose the $V$ outputs agree modulo $p^e$ and some nonzero direction $r$ is absent on $V$. Subtract a common output, divide by $p^e$, take the next digit and subtract $ri$ in child $i$. The resulting $p$ nonempty sets of residues are pairwise disjoint since a collision would give a partner in direction $r$. Each is a singleton. Thus [agreement through $e$ digits and absence both survive restriction](../../proofs/Geometry/TorusFiveArborLevelBlank.lean). In a child filled with $V$, the two silence facts again give a contradiction since $V$ is not retained. If all children vary, the stronger statement in a child supplies the contradiction.

The root would now retain a color in an empty range of levels. This proves [firstPocket](../../proofs/Geometry/TorusFiveArborLevelFirstPocket.lean). Performing the divisions gives the smaller graph.

## Sharper bounds from divisibility

For every compatible graph, feasible or otherwise, and $0\le d<m$, each load at level $d$ is a multiple of $p^{m-1-d}$. To count the partners outside the first input digit class of the anchor we only need their first $d+1$ input digits. Each contribution therefore comes in groups of $p^{m-1-d}$. For partners inside the class, restrict and multiply the resulting load by $p$. This gives the same divisibility by induction. See [load_divisor](../../proofs/Geometry/TorusFiveArborLevelDivisor.lean).

At odd primes the number $p^d$ of such groups in a full direction is odd. The theorem therefore yields
$
\max_x L_x(d,r)\ \ge\ \frac{H+p^{m-1-d}}{2}.
$
This is [roundedDirections](../../proofs/Geometry/TorusFiveArborLevelRound.lean). If the first varying digit of $z$ is $D-1$ with $1\le D\le d$, then the stronger bound is
$
\max_x L_x(d,r)\ \ge\ \frac{H+p^{m-1-d+D}}{2}.
$
Indeed, the smaller graph at level $d-D$ has fewer groups in its capacity, so applying the rounded estimate there and restoring the weights gives [improved](../../proofs/Geometry/TorusFiveArborLevelImproved.lean). At $D=d$ the estimate is full capacity.

For the smaller period candidate at width 729 this gives the following [checked bounds](../../proofs/Geometry/TorusFiveArborLevel729.lean) for each nonzero direction at level two. Capacity is 243.

| Hypothesis on $z$ | Guaranteed maximum load |
| --- | ---: |
| No further assumption | 135 |
| The first digit varies | 162 |
| The first digit is fixed and the second varies | 243 |

Each load in the table is a multiple of 27. In particular any proposed graph with even one of the two maxima below 162 must have **all outputs equal modulo nine**.

The new modules passed targeted Lean checks. Current checks are listed in the [verification guide](../verification.md). The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
