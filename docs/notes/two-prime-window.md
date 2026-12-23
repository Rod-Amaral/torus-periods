# Products of two primes outside a shrinking relative interval

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $\tau(m,n)$ be the largest size of a subset of the $m$-by-$n$ torus with no three distinct members on the reduction of an integer line. Write $L(m)$ for its least positive period in $n$ from height one onward.

**Theorem.** For primes $43\le q<p$, put
$$
F(q,p)=q^{1+\lceil \log_q(p+1)\rceil}\,p^{2+[p<2q]}.
$$
Here the bracket is 1 when the inequality holds and 0 otherwise. Then $L(qp)=F(q,p)$ if any one of the following holds.

* $q<p<2q$
* $p\ge4q$
* $p>2q$ and $(p+1-2q)^3>2(38p+6)^2$

The last two ranges already hold for $q\ge29$. Every period is a positive multiple of $F(q,p)$ in the stated cases. The interval still in question for $q\ge43$ lies entirely within
$$
2q<p<2q+36q^{2/3}.
$$
In particular for each positive integer $k$ the result holds when $q\ge 36^3 k^3$ and $p\ge (2+1/k)q$. This covers any fixed positive margin above the ratio two once $q$ is sufficiently large. The constants are conservative. The interval can still contain many primes. We do not settle the whole product-of-two-primes case.

The [combined result](../../proofs/Factors/TorusFiveWaveWindow.lean) uses integer inequalities to express the window and margin. See also the [sharper cubic condition](../../proofs/Factors/TorusFiveWaveBeyond.lean), [nearby primes](twin-primes.md) and [wide range](wide-primes.md).

| $q$ | $p$ | $qp$ | $L(qp)$ |
| ---: | ---: | ---: | ---: |
| 10,007 | 37,003 | 370,289,021 | 1,372,099,388,444,896,379,087 |
| 1,000,003 | 2,300,003 | 2,300,009,900,009 | 5,290,061,410,276,030,596,430,615,600,243 |

Both [examples](../../proofs/Factors/TorusFiveWaveExamples.lean) use $2q<p<4q$. The second uses the sharper cubic condition.

## 1. The setup and a uniform row count

Assume $2q<p<4q$. We use [Henriksson's digit construction and finite test](https://zenodo.org/records/24969680/files/Torus-Periods.pdf), the odd-prime values of [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2), and the [earlier reduction](../../proofs/Factors/TorusFiveBridgePeriod.lean). It suffices to exclude a cap of size $N=q(p+1)$ on the torus of width $qp$ and height $q^2p$. Indeed $2p\le q^2$ here, so the claimed value is $q^3p^2$.

Suppose such a cap exists. In the $q$-component write its points as $(x,u+qY)$, and call their coordinates $z$ in the $p$-plane their labels. A cell fixes $(x,u)$, and a row fixes $u$. Each section $x-tu=c$ projects bijectively to an oval of $p+1$ labels. A label occurs in only one row. See the [earlier section argument](wide-primes.md).

Let $M_u$ count points on row $u$. Sum the $q$ section sizes through a fixed cell on that row. The count takes all $N-M_u$ points off the row once, and takes the points in the cell $q$ times each. The total is $N$. Thus every cell of that row has the [same size](../../proofs/Factors/TorusFiveWaveCensus.lean) $w_u=M_u/q$. We have $\sum w_u=p+1$. The [earlier heavy-cell argument](../../proofs/Factors/TorusFiveBridgeHeavy.lean) gives $w_u\le 4$ since the [numerical condition](../../proofs/Factors/TorusFiveWaveBeyond.lean) holds in this range.

## 2. Bound on repetitions

Let $n_z$ count occurrences of a label and let $E=\sum_z n_z^2$. Fix a column with oval $S$. There is an outside label since all columns using the same oval would violate the plane bound. Choose an occurrence of that outside label, in row $u$. Each of the $q$ sections through it intersects $S$ in at most four labels by the [oval intersection bound](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusOverlap.lean). Together those sections account for every occurrence outside row $u$. The row itself has at most $4q$ points. Hence $\sum_{z\in S}n_z\le8q$. Summing over the $q$ columns gives
$$
E\le 8q^2.
$$
See [one column](../../proofs/Factors/TorusFiveWaveMutual.lean) and [all columns](../../proofs/Factors/TorusFiveWaveEnergy.lean).

## 3. Lines occupied by only one row

Write $m_L$ for the number of occurrences on an affine line $L$ of the $p$-plane and $m_{L,u}$ for the contribution from row $u$. Let $K_u$ count the nonempty lines occupied exclusively by row $u$, and put $K=\sum K_u$. Count ordered pairs on lines. Two different labels lie together on one line. Two occurrences of the same label lie together on $p+1$. This gives the [second moment](../../proofs/Factors/TorusFiveWaveSecond.lean) and its [row version](../../proofs/Factors/TorusFiveWaveRows.lean),
$$
\sum_L m_L^2\le N^2+pE,\qquad
\sum_{L,u}m_{L,u}^2\le4qN+pE.
$$
The second bound uses $\sum M_u^2\le 4qN$. For an exclusive line we have
$$
2(m_L-q)^2+2\sum_u m_{L,u}^2=q^2+(2m_L-q)^2\ge q^2.
$$
On every other line the left side is nonnegative. Now sum over all $p(p+1)$ lines and use $\sum_L m_L=(p+1)N$. Substitution gives
$$
q^2 K\le 4pE+6q^2(p+1),\qquad K\le 38p+6.
$$
See [the line count](../../proofs/Factors/TorusFiveWaveTotal.lean).

## 4. Every label in a large cell needs two such lines

If $w_u\ge3$, pick a point in any cell of row $u$ and two other points of that cell. Their labels form a triangle since they occur in one oval. Each of the two lines through the chosen label and one of its companions is exclusive to row $u$. Otherwise a point on another row would share a section with the cell and give three collinear labels. See [the chord argument](../../proofs/Factors/TorusFiveWaveChord.lean).

Let $D_u$ count distinct labels on that row and $E_u$ be its contribution to $E$. Each label has at least two ordered pairs of different lines through it, by reversing the two lines just found. A pair of different intersecting lines identifies a unique point. Thus $2D_u\le K_u^2$. Also $M_u^2\le D_uE_u$ by Cauchy–Schwarz. See [the two counts](../../proofs/Factors/TorusFiveWaveMark.lean).

Let $e_u=\max(w_u-2,0)$. For $w_u=3,4$ the two counts give
$$
4q^2e_u^3\le 2q^2w_u^2\le K_u^2 E_u.
$$
For smaller $w_u$ the outer inequality is immediate. Taking cube roots and summing by Hölder's inequality yields
$$
4q^2(p+1-2q)^3 \le 4q^2\left(\sum_u e_u\right)^3 \le K^2 E.
$$
The [integer proof](../../proofs/Factors/TorusFiveWaveCube.lean) uses weighted arithmetic and geometric means to avoid roots. Applying the bounds from Sections 2 and 3 proves the [necessary inequality](../../proofs/Factors/TorusFiveWaveScarcity.lean)
$$
(p+1-2q)^3\le 2(38p+6)^2.
$$
This contradicts the third hypothesis of the theorem. Since $p<4q$ implies $38p+6\le152q$ and $2\cdot152^2<36^3$, the simpler window follows as well.

These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean proofs are under the [MIT license](../../LICENSE).
