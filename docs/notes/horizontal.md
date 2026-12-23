# Why a line with many labels meets only two rows

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

**Plane lemma.** Let $q$ be a prime. In the affine plane over $\mathbb F_q$, take at least $q+2$ distinct points. Suppose any line containing three of them is horizontal. Then all the points lie on at most two rows.

This is the polynomial step used to determine least periods of products of two large primes. It adapts the project's [slope argument](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/graph-work/digit-slopes.md) to a set with arbitrary first coordinates. No restriction is needed on the number of horizontal triples.

## 1. Reciprocal coefficients

If three rows are occupied, we can retain a set of exactly $q+2$ points still meeting three rows. Write these points as $(x_i,y_i)$. At any point $i$ the quantities
$$
\frac{x_i-x_j}{y_i-y_j}\qquad (y_j\ne y_i)
$$
are distinct, so there are at most $q$ of them. Every occupied row has at least two points. Since there are at least two other rows, its size $m$ satisfies $2\le m\le q-2$.

Fix an occupied row $v$ and consider
$$
P(X)=[T^{m-1}]
\prod_{y_j\ne v}\left(1-T\frac{X-x_j}{v-y_j}\right)^{q-1}.
$$
For each $x_i$ on row $v$, the $q+2-m$ fractions in this product are distinct, leaving $m-2$ unused elements of the field. The product over the entire field of $1-Ts$ is $1-T^{q-1}$. Also $A(T)^q\equiv 1\bmod T^q$ for any polynomial with constant term one. Through degree $q-2$, raising the product to the power $q-1$ therefore gives the product over the unused elements. Its degree is at most $m-2$. See the [coefficient identity](../../proofs/Factors/TorusFiveNeedleArray.lean).

Thus $P$ has $m$ distinct roots but degree at most $m-1$. Its leading possible coefficient is zero. In other words
$$
[T^{m-1}]\prod_{y_j\ne v}\left(1-\frac{T}{v-y_j}\right)^{q-1}=0 .
$$
See [the row calculation](../../proofs/Factors/TorusFiveNeedleZero.lean).

## 2. Integrate the partial fractions

Let $F(X)=\prod_i(X-y_i)$, $B_v(X)=F(X)/(X-v)^m$. The last identity says the coefficient of degree $m-1$ in the expansion of $1/B_v$ about $v$ vanishes. This follows by the same reciprocal identity with $T=v-X$ and a nonzero constant factor. The [local expansion](../../proofs/Factors/TorusFiveNeedleLocal.lean) gives constants $c_{vj}$ with
$$
K_v=B_v\sum_{j=0}^{m-2} c_{vj}(X-v)^j\equiv1\pmod{(X-v)^m}.
$$
Each $K_v$ vanishes at all other occupied heights with their full multiplicities. Consequently $F$ divides $\sum_v K_v-1$, which has degree below $q+2$. Hence $\sum_v K_v=1$.

The missing coefficient is precisely the one that would prevent termwise integration of $K_v/F$. The [local primitive](../../proofs/Factors/TorusFiveNeedlePiece.lean) is obtained by setting
$$
H_v=B_v\sum_{j=0}^{m-2}\frac{c_{vj}}{j+1-m}(X-v)^{j+1}.
$$
All the denominators are nonzero in the field. The sum $H=\sum_v H_v$ has degree at most $q+1$ and vanishes on all occupied heights. Differentiating and clearing denominators gives
$$
FH'-F'H=F .
$$

## 3. The degree obstruction

The equation implies $H\ne0$. At least three distinct roots give $3\le d=\deg H\le q+1$. The coefficient of $X^{q+2+d-1}$ on the left is the leading coefficient of $H$ times $d-(q+2)$, which is nonzero modulo $q$. On the right the degree is only $q+2$. This [contradiction](../../proofs/Factors/TorusFiveNeedleTop.lean) proves the [plane lemma at size $q+2$](../../proofs/Factors/TorusFiveNeedleImplode.lean).

## 4. Application to the torus

Suppose $q<p$ are odd primes and there are $q(p+1)$ points on the $qp$ by $q^2p$ torus with no collinear triple. Write their projections as $(x,u+qY)$ on the first component and as labels in the $p$-plane. On a given line of that plane, if three or more different $u$ occur, all projected pairs $(x,u)$ on the line are distinct. Indeed a repeated pair together with any point of a different $u$ shares a section $x-tu=c$ and would give a forbidden triple. For the same reason any collinear triple of these pairs must be horizontal.

Thus **any line of labels carrying more than $q+1$ occurrences meets at most two rows**, counting a label repeatedly whenever it occurs more than once. It cannot meet just one row, since on a single row the $(x,Y)$ projection of its occurrences is an arc on the $q$-plane with at most $q+1$ points. See [the reduction](../../proofs/Factors/TorusFiveNeedleTriad.lean) and [the row bound](../../proofs/Factors/TorusFiveBridgeBudget.lean).

The first application of this lemma in the archive gives the two-prime formula for all $10^{14}\le q<p$ in [the period theorem](../../proofs/Factors/TorusFiveNeedlePeriod.lean). The later counting argument in the same project reduces that cutoff substantially.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
