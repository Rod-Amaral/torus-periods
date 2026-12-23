# Pooling groups on a line and a sharp packing threshold

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

## What changes at width 729

Consider a partial graph on the $729$ by $3^{14}$ torus. Look at points satisfying
$$
Y\equiv3^5 X\pmod{3^9}.
$$
Assume that at least two residues of $X$ modulo three occur. We can test a whole collection of points together.

* If the collection has **at least 15 points**, there are exactly two first digits. In each of these two classes, count the points by second digit. For counts $s_0,s_1,s_2$ one must have $\lceil s_0/3\rceil+\lceil s_1/3\rceil+\lceil s_2/3\rceil\le3$.
* At **14 points** this can fail, even with no three on any torus line, distinct columns, and the required digit agreement between columns and heights. The example uses seven points above column $0\bmod81$, one above $3\bmod81$ and six above $1\bmod81$. The first class needs $3+1=4$ where the test allows three.
* This is a local obstruction. The example is a partial graph. It leaves open whether a feasible graph on **all 729 inputs** exists at this height.

Lean checks [the count test](../../proofs/Lifts/TorusFiveArborPoolSeats.lean), [the torus construction](../../proofs/Lifts/TorusFiveArborPool729.lean) and [the maximum size of a packing failure](../../proofs/Lifts/TorusFiveArborPoolActualBound.lean). The maximum theorem uses two specified marked points, with residues $0$ and $1$. The upper bound works with any two distinct first digits. The test for 15 or more points follows from the same argument for all heights.

## The local line problem

Let $q=p^k$ for a prime $p$, $k\ge2$. Each point in a finite indexed list $E$ has a prescribed integer label $L_i$, known through $e+1$ low base-$p$ digits. Choose integers $U_i,V_i$ with $U_i\equiv L_i\bmod p^{e+1}$. Require that every graph
$$
V=tU+c\bmod q
$$
contains at most two indices. Call such a choice feasible in the local problem. We assume throughout that two labels differ modulo $p$.

The connection with a larger torus uses the following general situation. The projected points have coordinates
$$
X_i-X_0\equiv L_i D_X\bmod p^a,\qquad
Y_i-Y_0\equiv L_i D_Y\bmod p^{a+d}.
$$
Assume $p^b\mid D_X$, $v_p(D_Y)=b+d$, $b+e<a$. The original width is $p^{a+k}$ and the original height is $p^n$. Extra coprime factors $r,s$ are allowed on width and height if the same points all lie on a common line in the complementary $r$ by $s$ factor. A cap on the original torus gives a feasible local choice. Indeed one can write
$$
X_i-X_0=U_iD_X+p^aV_i,\qquad Y_i-Y_0\equiv U_i D_Y\bmod p^n.
$$
A common graph in the local coordinates would lift to a forbidden line. This is [Span.fits](../../proofs/Lifts/TorusFiveArborPoolSpan.lean). It allows the entire collection of matching points to be used in a single calculation.

## A sharp formula

Define
$$
B(p,k)=p^{\lfloor k/2\rfloor}+p^{\lceil k/2\rceil},\qquad
M(p,k)=2p^k+2-B(p,k).
$$
For $|E|>M(p,k)$ the [following test](../../proofs/Lifts/TorusFiveArborPoolThreshold.lean) is **necessary and sufficient** for the local line problem.

1. Exactly two different residues of $L_i$ modulo $p$ must occur.
2. In each residue class, choose its representative $w$, truncate all $L_i$ to their least nonnegative residues modulo $p^{e+1}$, subtract $w$ and divide by $p$. Run [the digit-packing recurrence](pack-labels.md) on this list of integer columns, to depth $k$. The answer must be at most one in each class.

Equivalently, start with the counts at the leaves of the low-digit tree. At every parent add the child values and divide by $p$, rounding up. At depth two the test reduces to the ceiling sums above.

| Prime | Tail digits | Slots $q$ | Largest possible failure $M$ | Test exact from |
|---:|---:|---:|---:|---:|
| 2 | 2 | 4 | 6 | 7 |
| 3 | 2 | 9 | 14 | 15 |
| 3 | 3 | 27 | 44 | 45 |
| 5 | 2 | 25 | 42 | 43 |
| 5 | 4 | 625 | 1,202 | 1,203 |

The test remains sufficient at smaller sizes. For any $p,k$ the bound is sharp as a uniform guarantee over the available precision. A failure at equality already occurs with $e+1=k$.

## Why the threshold is balanced

For each point $i$, every point with a different first digit takes a distinct slope through $i$. They therefore number at most $q$. If $|E|>3q/2$, three first-digit classes cannot occur, since each nonempty class has size at least $|E|-q$. The inequality $M\ge3q/2$ follows from $(p^{\lfloor k/2\rfloor}-2)(p^{\lceil k/2\rceil}-2)\ge0$.

Write $I,J$ for the two classes. Each then has size at most $q$ and greater than $q/2$. Suppose two points of $I$ meet on a graph. We show that
$$
(q-|I|)+(q-|J|)\ge \min_{0\le h\le k}(p^h+p^{k-h}-2)=B(p,k)-2.
$$

Examine a subset $S\subseteq I$ in which both $U$ and $V$ agree through $h$ digits. At the root $h=0$ the first input digit is already fixed. Whenever the next $U$ digit is fixed, split by the next $V$ digit. Points on a common graph stay together. At $h=k$ there can be at most one point, because identical coordinates use all slopes, leaving none for $J$.

If the next $U$ digit takes two or more values, choose an anchor in each of two different branches. Each partner in another branch consumes $p^h$ slopes, since the $U$ difference has order exactly $h$ and the $V$ difference is divisible by $p^h$. Counting at both anchors gives
$$
2|J|+p^h |S|\le 2q.
$$
Consequently $|S|\le p^{k-h}$. This bound also holds at an unsplit parent by summing the child bounds. At a mixed node $h>0$, $|S|\ge2$ and $p^h\ge2$ imply
$$
(p^{k-h}-|S|)+(q-|J|)\ge p^{k-h}+p^h-2.
$$
All siblings have nonnegative deficits. Adding these deficits while returning to the root gives the claim.

See [the slope injection](../../proofs/Lifts/TorusFiveArborPoolMany.lean), [the two-anchor count](../../proofs/Lifts/TorusFiveArborPoolCell.lean), [the induction](../../proofs/Lifts/TorusFiveArborPoolBounds.lean) and [the optimal balance](../../proofs/Lifts/TorusFiveArborPoolMinimum.lean).

Above $M$ no two points in the same class can meet on any graph. For a pair this means their $V$ coordinates separate before their $U$ coordinates, counting through $k$ digits. That is precisely the earlier packing condition after stripping the common first digit. Truncating $U$ to the prescribed precision preserves this property. Conversely choose such a packing on both sides. Any three points contain two on the same side, so no graph contains all three. See [the equivalence for one side](../../proofs/Lifts/TorusFiveArborPoolPacking.lean) and [the construction on both](../../proofs/Lifts/TorusFiveArborPoolDesign.lean).

## Other consequences

* Suppose four disjoint groups each have size at least $(q-1)/2$ for an odd prime with $q\ge5$, and each has a fixed label through $e+1$ digits. If two first digits occur, [the groups must form two pairs](../../proofs/Lifts/TorusFiveArborPoolFour.lean). The labels in each pair agree through $\min(k,e+1)$ digits. A fifth such group is impossible.
* The [unequal three-group rule](offset-groups.md) permits pooling all the groups with unit coordinates into the first class when the other two classes match its hypotheses. There is also a [single comparison](../../proofs/Lifts/TorusFiveArborRadixCost.lean) for the ceiling test. Write the $k$ digits of each of $\lfloor(A-1)/p^h\rfloor,B-1,C-1$ in base $p$, and read each digit string in base $2p$. Their sum must be strictly less than the string of $k$ copies of the digit $p-1$ in that base. This assumes positive group sizes at most $q$. The larger base ensures that the most significant unequal digit decides the comparison.
* When a list is less than $p$ points short of a full packing, [checking each depth independently](../../proofs/Lifts/TorusFiveArborPoolTest.lean) suffices. For a capacity of $n p^k$ and list size greater than $n p^k-p$, at depth $j$ round each cell size up to a multiple of $p^{k-j}$. The sum must be at most $n p^k$ at every depth. If the list is full, [each of these sums must be exact](../../proofs/Lifts/TorusFiveArborPoolTwo.lean).

## Why equality really can fail

Take $h=\lfloor k/2\rfloor$ and $r=k-h$. In coordinates $(U,V)$ use
$$
\begin{array}{c|l}
 U&\text{values of }V\text{ among }0,\ldots,q-1\\ \hline
 0&0\text{ and all nonmultiples of }p^h\\
 p^h&0\\
 1&\text{all nonmultiples of }p^r .
\end{array}
$$
This has $M$ points. A graph through the middle point and one in the first column must have intercept zero and slope divisible by $p^r$. It misses the last column. A packing would need to avoid **all** meetings between the first two columns. It would have to omit one complete residue class of $V$ modulo $p^h$ from the first column, leaving at most $q-p^r$ choices there. We used one more. Lean verifies [the construction](../../proofs/Lifts/TorusFiveArborPoolClear.lean), [the failure](../../proofs/Lifts/TorusFiveArborPoolFail.lean) and [sharpness](../../proofs/Lifts/TorusFiveArborPoolSharp.lean).

### Lifting to the original torus

For positive integers $a,b,m,n$, suppose $am\mid tn$. The map
$$
(v,u)\longmapsto (x+av+tu,\ y+bu)
$$
from an $m$ by $n$ torus to an $am$ by $bn$ torus [preserves collinearity in both directions](../../proofs/Lifts/TorusFiveArborPoolEmbed.lean). The maximum in this section is [exactly $\tau(m,n)$](../../proofs/Lifts/TorusFiveArborPoolSection.lean), using the project's internal convention for $\tau$ on the one-point grid.

Return to prime powers. Put $H_k=v_p(L(p^k))$. Choose a feasible graph $(v,pz(v))$ at width $p^k$ and height exponent $H_k$. For $a\ge k$ and $d\ge0$, replace each $(U,V)$ in the example by
$$
X=U+p^a(V+pz(V)),\qquad Y=p^d(U+p^a pz(V)).
$$
The width is $p^{a+k}$ and the height exponent can be any $n\ge a+H_k+d$. Every point obeys $X\equiv U\bmod p^a$ and $Y\equiv p^dU\bmod p^{a+d}$.

For triples using three different columns, a height difference is a unit after removing $p^d$. Any line would give the forbidden graph in the auxiliary coordinates. For exactly two equal columns, the agreement of the lifted heights is too long for a line to the third. For three equal columns the smaller feasible graph supplies the contradiction. The column map $v\mapsto v+pz(v)$ preserves digit agreements exactly. Thus all columns are distinct, and $X_i\equiv X_j\bmod p^s$ implies $Y_i\equiv Y_j\bmod p^{s+d}$.

Lean verifies [the three cases](../../proofs/Lifts/TorusFiveArborPoolLayout.lean), [the coordinate formula](../../proofs/Lifts/TorusFiveArborPoolReal.lean), [column compatibility](../../proofs/Lifts/TorusFiveArborPoolPartial.lean) and [the maximum at all sufficient heights](../../proofs/Lifts/TorusFiveArborPoolPeak.lean). The displayed example settles sharpness for a partial cap subject to these projection conditions. The maximum is over sections whose prescribed labels **fail** the packing test. Arbitrary sections can hold more points.

[The combined dependency check](../../proofs/Lifts/TorusFiveArborPoolReview.lean) covers 49 results. All work here has been checked incrementally in Lean.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
