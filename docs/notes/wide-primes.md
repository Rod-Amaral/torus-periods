# Products of two primes with $p\ge4q$

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $\tau(m,n)$ be the largest size of a set of distinct points on the $m$-by-$n$ torus with no three on the image of one integer line. Write $L(m)$ for its least positive period in the height, starting at height one.

**Theorem.** For primes $q\ge29$ and $p\ge4q$,
$$
\boxed{L(qp)=q^{1+\lceil\log_q(p+1)\rceil}p^2.}
$$
Under primality the formal lower cutoff 25 is equivalent to 29. The [Lean proof](../../proofs/Factors/TorusFiveBridgeWide.lean) gives exactly the positive multiples as periods. It includes $L(29\cdot127)=393{,}370{,}181$ and $L(43\cdot173)=2{,}379{,}565{,}003$.

Combining this with the [nearby-prime proof](twin-primes.md), the only range left by these two arguments for primes $43\le q<p$ is $2q<p<4q$. These two arguments concern products of two distinct primes. The stronger hypotheses of the [prime-power product theorem in v1.4.0](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/graph-work/linear-range.md) still apply to that theorem.

## Reduction

We use [Henriksson's construction and finite test](https://zenodo.org/records/24969680/files/Torus-Periods.pdf), the odd-prime values from [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2) and the project's prime-by-prime characterization. The result above follows from v1.4.0 for $p\ge12q+4$. In the gap $4q\le p<12q+4$ we have $2p\le q^2$. The large prime contributes exactly $p^2$, and the exponent of $q$ is at most three. If it were at most two, the amplification criterion would give
$$
\tau(qp,q^2p)=q\tau(p,p)=q(p+1).
$$
We will rule this out. See [the reduction](../../proofs/Factors/TorusFiveBridgePeriod.lean).

## Counting common points

Write the coordinates in the two components as $(x,u+qY)$ and $z\in\mathbb F_p^2$. Suppose there are $q(p+1)$ points. Every section $x-tu=c$ lies on one line of the first component. Its projection to the second plane therefore contains at most $p+1$ points, counted with multiplicity. For fixed $t$, equality in the total makes every section project bijectively to an oval, a set of $p+1$ points with no three collinear. See [the section calculation](../../proofs/Factors/TorusFiveBridgePlane.lean).

Let $S$ be the oval at $x=0$. Every label $z$ in the second plane determines a unique $u$ wherever it occurs, since two occurrences with different $u$ would share a section for a suitable slope $t$. Some label must be outside $S$. Otherwise all columns use exactly the same oval. Two of its labels must share a value $u$, and their $2q$ occurrences project after removing that digit to a planar arc of size at most $q+1$, impossible. See [the fixed digit](../../proofs/Factors/TorusFiveBridgeSlice.lean) and [the outside label](../../proofs/Factors/TorusFiveBridgeOutside.lean).

Among the $p+1>4q$ points at $x=0$ at least five have the same $u=u_0$. Every point with $u\ne u_0$ lies on a section through those five. The oval of this section has at least five points in common with $S$ and must equal $S$ by the [oval intersection bound](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusOverlap.lean). Thus every outside label occurs at $u_0$.

Now take a point with an outside label. Each of the $q$ sections through it has at most four labels from $S$. Together they cover every point with $u\ne u_0$. Hence the number $M$ of points with $u=u_0$ satisfies
$$
M\ge q(p+1)-4q=q(p-3).
$$
See [the two pencils of sections](../../proofs/Factors/TorusFiveBridgeHeavy.lean).

## Counting sparse lines

On the $M$ points remove the common digit $u_0$. The two projections are now to the ordinary affine planes of orders $q$ and $p$. Each of the $p(p+1)$ lines of the second plane contains at most $q+1$ of our points, counted with multiplicity. Summing the deficits from this upper bound gives $(p+1)(p(q+1)-M)$.

Choose a representative at each occupied point of the $q$-plane. Each extra point determines a line of the $p$-plane with its representative. A third member on this line would give a forbidden triple, since the first two have identical projection to the $q$-plane. Distinct extras force distinct lines, and every such line contributes at least $q-1$ to the deficit. Hence
$$
(M-q^2)(q-1)\le(p+1)(p(q+1)-M).
$$
See [the line count](../../proofs/Factors/TorusFiveBridgeBudget.lean) and [the choice of representatives](../../proofs/Factors/TorusFiveBridgePair.lean).

Substitute $M\ge q(p-3)$. This requires
$$
(qp-3q-q^2)(q-1)\le(p+1)(p+3q).
$$
The left side minus the right side is a concave quadratic in $p$, strictly positive on $[4q,12q+4]$ when $q\ge21$ by its endpoint values. This [contradiction](../../proofs/Factors/TorusFiveBridgeCost.lean) finishes the proof.

These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean proofs are under the [MIT license](../../LICENSE).
