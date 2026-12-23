# Gaps below the maximum at prime-power widths

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the maximum number of distinct points avoiding collinear triples on the $m$ by $n$ torus, and $L(m)$ for its least period in $n$. Let $p$ be any prime, $a\ge1$, $m=p^a$, and $n\ge1$.

## Theorems

**If fewer than $p$ points are missing from $2m$, then the maximum is even.**

$$
2m-\tau(m,n)<p\quad\Longrightarrow\quad 2\mid\tau(m,n).
$$

See [evenMaximum](../../proofs/Geometry/TorusFiveArborTiltDense.lean), stated for the greatest size of genuine point sets. At width 49, for example, no height has maximum 97, 95 or 93.

**The least period can be tested by asking for one point less.** The following conditions are equivalent.

* A set of $2m-1$ points exists.
* A set of $2m$ points exists.
* $L(m)\mid n$.

The [Lean statements](../../proofs/Geometry/TorusFiveArborTiltMissing.lean) do not require the larger set to contain the given smaller set. At width 729 this says that finding even 1,457 points at height 4,782,969 would settle the smaller candidate. If the larger period is correct, at most 1,456 points fit at that height. Neither alternative has been established. See [limit729](../../proofs/Geometry/TorusFiveArborTiltExamples.lean).

There is also a consequence for arbitrary widths. For $r\ge1$ coprime to $p$, [missingBlock](../../proofs/Geometry/TorusFiveArborTiltMissing.lean) gives

$$
L(p^a)\nmid n\quad\Longrightarrow\quad \tau(rp^a,n)\le 2rp^a-2r.
$$

Indeed the projection bound gives at most $r$ times the maximum at the prime power, after separating the $p$-part of the height. For $p=3$, $a\ge4$, this applies whenever $9(3^a)^2\nmid n$ by [nineGap](../../proofs/Geometry/TorusFiveArborTiltExamples.lean).

## A single missing point in a projection

The following argument works for every modulus $M>0$. Consider a list of $Mk-1$ points $(X_i,Y_i)$ for which no choice of $t,c$ selects more than $k$ indices by $X_i-tY_i\equiv c\bmod M$. At every $t$, one position has $k-1$ entries and all the others have $k$. Summing the residues of the occupied positions, with repetitions, identifies the missing position as
$$
c(t)=k\sum_{c\in\mathbb Z/M}c-\sum_i X_i+t\sum_i Y_i.
$$
It is affine in $t$. Append the single virtual point with coordinates $k\sum_c c-\sum_i X_i$ and $-\sum_i Y_i$. All selection counts are exactly $k$ by [fillOne](../../proofs/Geometry/TorusFiveArborTiltVirtual.lean). By [the nonlinear selection identity](nonlinear-projections.md), for **every** column choice respecting congruences at divisors of $M$, the original list has $k$ selected indices less one if that choice selects the virtual point. This applies to every coprime product one point below a projection bound by [oneShort](../../proofs/Geometry/TorusFiveArborTiltShort.lean).

At $M=p^a$, $k=2$, the completed list splits into two layers. Each contains one point per column, with agreement of the first $j$ input digits forcing agreement of at least $j+1$ height digits. [At least one layer avoids the virtual entry](../../proofs/Geometry/TorusFiveArborTiltAvoid.lean). It is therefore a cap. It supplies [a compatible graph](../../proofs/Geometry/TorusFiveArborTiltShortPower.lean). The earlier [doubling argument](../../TorusFiveHeights.lean) constructs a full cap from this graph. No assumption that the virtual point can itself be added to the cap is needed.

In detail, one can first strip the prime-to-$p$ part of $n$ without changing $\tau$, using [the coprime reduction](../../TorusCRT.lean). At height $p^b$ the horizontal counting bound $2p^b$ forces $b\ge a$ if $2m-1$ points fit. The full-height criterion at prime powers gives the equivalence with divisibility. See [powerGap](../../proofs/Geometry/TorusFiveArborTiltGap.lean).

## Several missing points

Let $N=2m-d$ with $0\le d\le p-2$. We show that **any list** with at most two entries in each of the tilted columns above splits into two partial layers. This is [splitDense](../../proofs/Geometry/TorusFiveArborTiltDense.lean). The graph condition on height digits holds within each layer, and some columns can be absent.

Group the points according to their height modulo $p$. At an anchor, sum over all $m$ tilts the number of partners with the same tilted column. There are at most $m$ hits. Every point in a different group contributes exactly one hit. A partner in the same group contributes either zero or at least $p$ hits, since the number of solutions for the tilt, when positive, is the greatest common divisor of the height difference and $m$. See [farBound](../../proofs/Geometry/TorusFiveArborTiltFar.lean).

Every occupied group therefore has at least $N-m=m-d$ points. If at least two groups occur, no point can have a hit from its own group, since $m-d+p>m$. Zero hits between two points mean that their height difference is divisible by a strictly higher power of $p$ than their column difference, whose order is less than $a$. Thus [each group is a partial layer](../../proofs/Geometry/TorusFiveArborTiltMixed.lean).

* For $a\ge2$ three groups would require $3(m-d)\le2m-d$, impossible since $2d<m$.
* For $a=1$ the same elementary argument works when $2d<p$. For the remaining cases the polynomial argument below rules out three groups.
* If only one group occurs, separate the columns by first digit, then remove the common column and height digits inside each part. Each part still has at most two indices in every tilted column. Its deficit relative to $2p^{a-1}$ is at most the original $d$, because the deficits add. [Induct](../../proofs/Geometry/TorusFiveArborTiltLane.lean) and join the two colors of the partial layers across all the parts. Points from different parts already have the required extra height digit. The induction begins at width one, where two individual indices suffice.

Now use a maximizing cap and take the larger of the two partial layers. A [translated copy](../../proofs/Geometry/TorusFiveArborTiltClone.lean) plus the original layer gives a cap at the same height, since the height difference within a layer always gains a digit and the height difference across layers is a unit. The height exponent is at least $a$ by the horizontal bound. This forces the two layers to have equal sizes by maximality. For the last case $d=p-1$, parity follows immediately for odd $p$ and from the single-missing-point theorem for $p=2$.

## The plane argument

Take $p+2$ points in $\mathbb F_p^2$ with at most two on each line $x=ty+c$. We show that only two heights can occur. The argument applies also to indexed lists. If three heights occur, the hit bound above already excludes coincident points. Any larger list with three heights would contain such a sublist. See [plotIn](../../proofs/Geometry/TorusFiveArborTiltCoincide.lean) and [planarRows](../../proofs/Geometry/TorusFiveArborTiltPlanar.lean).

The proof adapts the project's polynomial calculation for [missing directions](../../TorusPencilSlopes.lean). Suppose there are at least three heights. Write $r_y$ for the multiplicity of an occupied height $y$. At each point at most $p$ points of different height can occur, so every occupied height has multiplicity at least two. Consequently $r_y<p$.

At each point $(u,y)$ the $p+2-r_y$ ratios $(u-x_i)/(y-y_i)$ for $y_i\ne y$ are distinct. Their complement in the field has size $r_y-2$. The product of $1-vT$ over all field elements $v$ is $1-T^{p-1}$. Thus the coefficient of $T^{r_y-1}$ in
$$
\prod_{y_i\ne y}\left(1-\frac{u-x_i}{y-y_i}T\right)^{-1}
$$
vanishes. As a polynomial in $u$ it has degree at most $r_y-1$ and vanishes at $r_y$ distinct columns. Its leading coefficient is therefore zero. This says that the coefficient of $(X-y)^{-1}$ in the partial fraction expansion of $1/F(X)$ vanishes, where
$$
F(X)=\prod_i(X-y_i).
$$
See [the complement calculation](../../proofs/Geometry/TorusFiveArborTiltAbsent.lean) and [Plot.residue](../../proofs/Geometry/TorusFiveArborTiltPlot.lean).

Every pole order is below $p$. With the simple poles gone we can integrate the partial fractions term by term. This gives a proper rational function $H/F$ with derivative $1/F$, where $H$ vanishes at each occupied height. The [local contributions](../../proofs/Geometry/TorusFiveArborTiltResidue.lean) and [their assembly](../../proofs/Geometry/TorusFiveArborTiltPrimitive.lean) give
$$
F H'-F'H=F.
$$
The numerator $H$ is nonzero and has degree $h$ with $3\le h<p+2$. The left side has degree $p+2+h-1$ because $h-(p+2)$ is nonzero modulo $p$. This contradicts the right side's degree $p+2$ and proves [Plot.impossible](../../proofs/Geometry/TorusFiveArborTiltPlot.lean).

The new Lean modules passed targeted checks. The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
