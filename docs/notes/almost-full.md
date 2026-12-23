# A gap near the plane bound

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $\tau(m,n)$ be the largest size of a set with no three distinct points on the reduction of one integer line on the $m$-by-$n$ torus. Fix primes $r<p$ and put $t=p+1$. The upper bound $\tau(rp,r^jp)\le rt$ holds at every $j\ge0$. This follows from [Henriksson's projection argument](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=3) and [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2).

**Example.** At width 16,805 and every height $3361\cdot5^j$, if the maximum is at least 16,807 then it is 16,810. This rules out three values of the maximum. It makes no claim that a given set of 16,807 points can be enlarged while preserving all of its points.

## Statement

Take $0\le d<r$. Put $H=7d+10$. Assume
$$
2r(2rH+4)+H<t.
$$
Any cap of size at least $rt-d$ projects to labels lying on a **single oval** in the $p$-plane. At least $t-d$ labels occur in every column modulo $r$. See [agreement](../../proofs/Factors/TorusFiveNearAgree.lean) and [the retained labels](../../proofs/Factors/TorusFiveNearKept.lean).

Assume in addition that $r=2$ and $p\ge17$, or $p\ge12r+4$, and that
$$
r^{\lceil\log_r t\rceil-1}+d<t.
$$
Then the [gap theorem](../../proofs/Factors/TorusFiveNearJump.lean) gives, for every $j\ge0$,
$$
\tau(rp,r^jp)\ge rt-d\quad\Longrightarrow\quad \tau(rp,r^jp)=rt.
$$

## 1. One full column

Write a point in the small component as $(x,Y)$ modulo $(r,r^j)$, and call its projection to the $p$-plane its label. Each column $x$ contains at most $t$ points, so each contains at least $t-d\ge3$. The labels in a column are distinct and form an arc. As $d<r$, some column has size $t$. Write $S$ for its set of labels, an oval. See [the column counts](../../proofs/Factors/TorusFiveNearGrid.lean).

Assume an outside label occurs. Pick a column containing one. Its arc of labels meets $S$ in at most $2d+4$ points by the [oval intersection bound](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusOverlap.lean). Write $X$ for the labels of this column outside $S$. We have $|X|\ge t-3d-4$.

## 2. Paying for exceptions only once

Fix $z\in X$. The other $|X|-1$ points of $X$ use distinct lines through $z$. The number of unused lines is $p+2-|X|\le3d+5$. Remove from all columns every label of $S$ on one of these unused lines. At most $2(3d+5)$ labels are removed, since each such line contains at most two points of $S$. Write $V$ for the remaining indices. Each column has at least $t-H$ of them. Every remaining label in $S$ lies on a line through two outside labels from the same column, one of them $z$. See [the line count](../../proofs/Factors/TorusFiveNearRay.lean), [the loss bound](../../proofs/Factors/TorusFiveNearCore.lean) and [the selection](../../proofs/Factors/TorusFiveNearFind.lean).

This choice of $V$ works at every digit. Discarding another set of exceptions after each digit would introduce a dependence on the height.

## 3. Agreement of all height digits

Suppose all indices of $V$ have the same $Y$ modulo $r^b$. For $b=0$ this is automatic. Write $D$ for the next digit. For each $c$ in the field of order $r$, the sets with
$$
x-cD=e
$$
lie on lines in the small component by the [tilt lemma](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusPowerSlope.lean). For fixed $c$ these $r$ sets partition $V$. Each has at most $t$ indices, so each has at least $t-rH$.

Fix an index with outside label. Each of the $r$ sets through it has at most $2rH+4$ points labeled in $S$, again by the intersection bound. Every index in $V$ with label in $S$ and digit differing from the chosen index occurs in one of these sets, since we can solve for $c$. If two outside indices have different digits, the two collections of sets cover the retained part of the full column. This would give $t-H\le2r(2rH+4)$, contrary to the hypothesis. Thus **every outside index has the same next digit**. See [the intersection estimate](../../proofs/Factors/TorusFiveNearHit.lean) and [the covering argument](../../proofs/Factors/TorusFiveNearApart.lean).

Each retained index with a label in $S$ has two outside witnesses in one column from Section 2. Their digit agrees. If the retained index had a different digit, solving for $c$ would put it in a set together with both witnesses. Their three labels are collinear, a contradiction. This proves the [induction step](../../proofs/Factors/TorusFiveNearFix.lean).

At $b=j$, all of $V$ lies on a horizontal line of the small grid. It has at most $t$ points. But $|V|\ge r(t-H)>t$. This rules out any outside label.

## 4. From a common oval to a gap

The sum over columns of the numbers of labels missing from $S$ is at most $d$. Thus at least $t-d$ labels are common to every column. Choose one point per column for each such label. A triple using at most two labels is collinear in the $p$-plane, so it cannot be collinear in the small component. This gives [support for $t-d$ labels](../../proofs/Factors/TorusFiveNearShare.lean) on the $r$-by-$r^j$ component. By the rounding hypothesis, $\lceil\log_r(t-d)\rceil=\lceil\log_r t\rceil$. Hence [label capacity](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusPowerLabels.lean) and the [sharp plane threshold](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusLinearThreshold.lean) give the full maximum. This completes the proof.

## 5. Periods of products with three prime divisors

Use the notation of the [mixed product criterion](mixing.md), with $R=r$, $Q=q^a$, and $r<q$. Retain its size and primality hypotheses. Suppose
$$
rp<q^{k+1}<r(p+1), \qquad p+Q\le r^{\lceil\log_r(p+1)\rceil}.
$$
If the gap theorem applies at $d=r-2$, then every maximum below $rt$ is at most $rt-r+1=rp+1\le q^{k+1}$. This supplies condition (1) of the criterion. Using $u=p$, $v=1$ gives $v_q(L(rQp))=v_q(L(Q))+k$ where $L$ denotes the least positive period in the height. See [the theorem](../../proofs/Factors/TorusFiveNearRounded.lean) and [the examples](../../proofs/Factors/TorusFiveNearExamples.lean).

| Width | $r$ | $q$ | $p$ | Exact power of $q$ dividing the period |
| ---: | ---: | ---: | ---: | ---: |
| 117,635 | 5 | 7 | 3,361 | $7^6$ |
| 3,418,715 | 5 | 43 | 15,901 | $43^4$ |
| 2,476,061 | 7 | 19 | 18,617 | $19^5$ |
| 69,343,883 | 7 | 37 | 267,737 | $37^5$ |

These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
