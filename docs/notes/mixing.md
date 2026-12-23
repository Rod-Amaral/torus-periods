# Mixing the two orders of a labeled product

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the maximum size of a set with no three distinct points on the reduction of one integer line on the $m$-by-$n$ torus. Write $L(m)$ for its least positive period in $n$ from height one onward, and $v_q$ for the exponent of $q$.

## An example where one label matters

For $p=1093$ the previous [large-prime bounds](adding-a-prime.md) allow four periods at width $6558=6p$. The calculation here leaves two. The exact power of three dividing the period is $3^8$. The two possibilities are
$$
16\,052\,412\,598\,272 \quad\text{and}\quad 32\,104\,825\,196\,544.
$$
See [the two candidates](../../proofs/Factors/TorusFiveMixForm.lean).

To see why one label matters, consider a prime plane with $p+1=1094$ points in a maximum set. At one stage of the old upper bound the binary component duplicates these points, giving $2188$ labels to encode in the ternary component. There is room for $3^7=2187$. We can treat one of the original labels in the reverse order, reducing the ternary requirement to $2187$. That uses two extra labels in the binary component, which has room for $2^{11}=2048$ and needs just $1096$.

More generally, for **every prime $p\ge41$ with $2p+1=3^s$**, the [theorem](../../proofs/Factors/TorusFiveMixRepunit.lean) gives
$$
v_3(L(6p))=s+1,\qquad
L(6p)=p^2\,3^{s+1}2^b,\qquad
\lceil\log_2(p+1)\rceil\le b\le\lceil\log_2(3(p+1))\rceil.
$$
This does not assume infinitude of such primes. See also [the general form](../../proofs/Factors/TorusFiveMixForm.lean).

## 1. Mixing labels

Say the $m$-by-$n$ grid supports $t$ labels when one can choose $m$ indexed points of each of $t$ labels so that any three distinct indices on a line have three different labels. This is the condition in the [universal test](universal.md). The projection argument, labeled product construction and finite period test are due to [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf).

Take grids $m$ by $n$ and $r$ by $s$ with $\gcd(mn,rs)=1$. Let $u,v$ be nonnegative integers. Suppose the first grid supports $u+vr$ labels and the second supports $um+v$ labels. Then the $mr$-by-$ns$ grid supports **$u+v$ labels**.

For each of the $u$ labels of the first kind, take a label on the first grid and use each of its $m$ points to select a different label on the second grid. Each second label supplies $r$ points. For each of the $v$ labels of the second kind do the same with the order reversed. Keep the local labels used for different original labels disjoint on each grid. Combine coordinates by the Chinese remainder theorem.

Suppose two of three distinct indices have the same original label. Name the grids in the order used for that label. If the two use the same point index on the first grid, they have different point indices on the second grid under the same local label. A third collinear index would have to repeat one of these two local indices on the second grid. This would recover the original label and the first point index as well, so it would repeat an entire index. If the two first indices differ, the third index must repeat one of them for collinearity on the first grid. It therefore has the same original label. We are back in the previous case, now with the repeated pair of first indices. See [the combinatorial proof](../../proofs/Factors/TorusFiveMixTile.lean) and [the product](../../proofs/Factors/TorusFiveMixSplice.lean).

## 2. A period criterion

Take distinct primes $r,q,p$ with $R=r^c$, $Q=q^a$, $a,c\ge1$, $2RQ<p$. For each of $l=r,q$ assume $l=2$ and $p\ge17$, or $p\ge12l+4$. Set $t=p+1$, $B=r^{\lceil\log_r t\rceil}$, and $e=v_q(L(Q))$.

Suppose that for some $k\ge0$ and $u+v=t$,
$$
2R\le q^{k+1},\qquad u+vQ\le B,\qquad uR+v\le q^{k+1}.
$$
Suppose also that at every $j\ge0$,
$$
\tau(Rp,r^jp)=Rt \quad\text{or}\quad \tau(Rp,r^jp)\le q^{k+1}. \tag{1}
$$
Then $v_q(L(RQp))\le e+k$. If $q^k<t$, equality holds. See [the upper bound](../../proofs/Factors/TorusFiveMixUpper.lean) and [the equality](../../proofs/Factors/TorusFiveMixExact.lean).

Indeed apply the [amplification test](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusAmplify.lean) to the factor $Q$. At height $r^jp$ in the second alternative of (1), the component $Q$ by $q^{e+k}$ supports as many labels as needed. In the first alternative the [sharp plane threshold](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusLinearThreshold.lean) and [label capacity](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusPowerLabels.lean) give $B$ available labels on the $R$-by-$r^j$ component. Apply Section 1 with $R$ first and $Q$ second. The resulting product supports $t$ labels, enough for a maximum set in the prime plane by [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2). See [the plane product](../../proofs/Factors/TorusFiveMixPlane.lean).

At complementary heights with no factor $p$, stripping leaves at most $2R$ labels. At complementary heights divisible by $p^2$, multiply by $Q$ before adding the large prime, exactly as in the earlier upper bound. These steps cover every divisor needed by the finite test. See [the height calculation](../../proofs/Factors/TorusFiveMixHeight.lean) and [the divisor reduction](../../proofs/Factors/TorusFiveMixMore.lean). The lower bound is $e+\lceil\log_q t\rceil-1$ by passing to the coprime divisor $Qp$.

## 3. When (1) is automatic

If $Rt=q^{k+1}+1$, (1) holds since the maximum is an integer at most $Rt$. Choose $u=p$, $v=1$. Then $uR+v\le q^{k+1}$ because $R\ge2$. The remaining capacity condition is $p+Q\le B$. This proves the [one-label saving](../../proofs/Factors/TorusFiveMixExact.lean) when $q^k<t$.

For $R=2$, $Q=3$ and $2p+1=3^s$ we have $k=s-1$. The power of two $B$ is at least $p+3$. Indeed $p+1$ is even, and equality $B=p+1$ would make $3^s+1=2B$ divisible by eight, impossible modulo eight. This gives the formula at the start of the note.

| Width | $R$ | $Q$ | $p$ | Exact power of $q$ dividing $L(RQp)$ |
| ---: | ---: | ---: | ---: | ---: |
| 6,558 | 2 | 3 | 1,093 | $3^8$ |
| 117,628 | 4 | 7 | 4,201 | $7^6$ |
| 279,772 | 4 | 23 | 3,041 | $23^4$ |
| 923,056 | 16 | 31 | 1,861 | $31^4$ |

The [example proofs](../../proofs/Factors/TorusFiveMixExamples.lean) concern one prime exponent in each period. A [geometric argument](almost-full.md) establishes (1) in further cases.

These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
