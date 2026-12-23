# Reaching the plane bound at width $6p$

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the maximum number of points with no three on the image of an integer lattice line on the $m$-by-$n$ torus. Write $L(m)$ for its least period in height from height one onward.

**Example.** At width $282=6\cdot47$, consider every height containing exactly one factor of 47. The maximum is 288 precisely at the multiples of 730,944 among these heights. The yes-or-no sequence asking whether the maximum is 288 at heights $47+47^2 k$, $k\ge0$, has least period 15,552. The full sequence of maxima can require a longer period. See the [examples](../../proofs/Factors/TorusFiveDuplexExact.lean).

## 1. One check controls all the heights with one factor of $p$

Let $p\ge41$ be prime. Set
$$
t=p+1,\quad A=2^{\lceil\log_2 t\rceil},\quad B=3^{\lceil\log_3 t\rceil},\quad D=3AB.
$$
Write $C$ for the single statement $\tau(6p,Dp)=6t$. For any positive integer $n$ coprime to $p$, the [height theorem](../../proofs/Factors/TorusFiveDuplexHeight.lean) is
$$
\boxed{\tau(6p,np)=6t \iff D\mid n \text{ and } (C\text{ or }2D\mid n\text{ or }3D\mid n).}
$$
In particular **if $A+B\ge3t$ then $C$ holds**. In that case the rule is simply $D\mid n$.

The [least period](../../proofs/Factors/TorusFiveDuplexPeak.lean) of the indicator of $\tau(6p,p+p^2k)=6t$ is $D$ if $C$ holds and $6D$ otherwise. Multiplying that period by $p^2$ gives a divisor of $L(6p)$. In the second case the [period alternatives](../../proofs/Factors/TorusFiveDuplexExact.lean) are therefore
$$
L(6p)\in\{6Dp^2,12Dp^2\}.
$$
If in addition $2A\ge3t$, then $L(6p)=6Dp^2$. These last statements are conditional. The construction below does not give a converse to $A+B\ge3t$.

## 2. A small pattern that saves one binary value

Use the [label condition](universal.md). On a grid of width 6, each label needs six indexed points. A collinear triple of distinct indices must have three different labels. Work on the coprime grids of dimensions $(2,2^a)$ and $(3,3^{b+1})$ and combine by the Chinese remainder theorem. The available binary values are the residues modulo $2^a$. The ternary values are prefixes modulo $3^b$, with a final trit left over.

Give one label two distinct binary values $s_0,s_1$ and one ternary prefix $e$. Its six indices are the cells $(x,u)$ for $x=0,1$ and $u=0,1,2$. Assign the points $(x,s_{c(u)})$ and $(u,e+3^b w(x,u))$ using this table.

| $u$ | $c(u)$ | $w(0,u)$ | $w(1,u)$ |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 1 |
| 1 | 0 | 0 | 2 |
| 2 | 1 | 1 | 1 |

If two binary coordinates have distinct columns and equal heights, the third height of a collinear triple must be the same. In the ternary component a collinear triple at a common prefix must have zero determinant modulo three after removing that prefix. No triple of distinct cells in the table satisfies both necessary conditions. Lean checks the table by [finite kernel computation](../../proofs/Factors/TorusFiveDuplexCell.lean) using the [two coordinate lemmas](../../proofs/Factors/TorusFiveDuplexDigit.lean).

A second kind of label takes one binary value and two different ternary prefixes, one per $x$. Its binary height is constant and its final trit is $c(u)$. Among any three cells two share $x$. If they are distinct, their ternary columns differ. Collinearity forces the third prefix to agree, so all three have the same $x$. This is impossible because the three pairs $(u,c(u))$ are noncollinear over the field of order three.

Use disjoint sets of binary values and disjoint sets of ternary prefixes for different labels. Two distinct cells of the first kind either have different $u$ and the same ternary prefix, or different $x$ and the same binary value. Two of the second kind either have different $x$ and the same binary value, or different $u$ and the same ternary prefix. In all cases a collinear third cell would have to belong to the same label. The individual patterns rule this out. See the [combined proof](../../proofs/Factors/TorusFiveDuplexFamily.lean).

For $d$ labels, $v$ of the first kind and $d-v$ of the second, we require $d+v$ binary values and $2d-v$ ternary prefixes. Setting $v=\max(0,2d-3^b)$ proves the [supply rule](../../proofs/Factors/TorusFiveDuplexSupply.lean)
$$
d\le 2^a,\qquad d\le 3^b,\qquad 3d\le 2^a+3^b.
$$
At $p=47$ one can take $v=15$ and $d-v=33$. That needs just 63 of 64 binary values and all 81 ternary prefixes. The previous [mixture of the two product orders](mixing.md) would require at least 78 binary values under the same ternary budget.

## 3. From the pattern to the height rule

The projection bound and labeled product method are due to [Henriksson, Lemma 3 and Theorem 4](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=3). The prime-plane maximum is $t$ by [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2).

Strip the prime factors of $n$ other than two and three. If the upper bound $6t$ is reached, the two complementary projections must also reach $2t$ and $3t$. By the [prime-power threshold](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusLinearThreshold.lean), this requires $D\mid n$. Conversely, if $2D\mid n$ or $3D\mid n$, both budgets are at least $t$ and at least one is at least $2t$. Apply the supply rule with $d=t$ and combine with a maximum set on the prime plane. Only the single pair of minimum exponents is left to check. See the [bounds](../../proofs/Factors/TorusFiveDuplexHit.lean) and [equivalence](../../proofs/Factors/TorusFiveDuplexCorner.lean).

## 4. Least period of the indicator

On the sampled heights take $n=1+pk$. The height rule depends only on the residue of $n$ modulo $6D$. Because $p$ is coprime to $6D$, all residues occur. A shift $T$ in $k$ induces a shift $pT$ in $n$. Every shift preserving the rule must be divisible by $D$ in $n$, since it preserves success at $2D$. If $C$ holds, that suffices. Otherwise on the multiples $n=Dr$ the rule asks whether two or three divides $r$. Its least period is six, as checked by the [cyclic argument](../../proofs/Factors/TorusFiveDuplexCycle.lean). Coprimality cancels $p$ in both cases.

The full sampled sequence has least period $L(6p)/p^2$ by the [progression theorem](universal.md). This proves divisibility. Combine with the [existing period bounds](adding-a-prime.md) for the conditional conclusions in Section 1.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
