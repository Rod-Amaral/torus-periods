# One prime power times a prime

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the maximum number of points with no three on the image of an integer lattice line on the $m$-by-$n$ torus, and $L(m)$ for its least positive period in the height starting at one. Use $v_q$ for the exponent of $q$ in a positive integer. Put $e_a=v_q(L(q^a))$ and $k=\lceil\log_q(p+1)\rceil$.

## Exact exponents

For distinct primes $q<p$, the following formulas extend the known ranges in the [v1.4.0 calculation](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/graph-work/linear-range.md).

| Width | Assumptions | Exponent of $q$ in the least period |
| --- | --- | --- |
| $2^a p$ | $q=2,\ a\ge1,\ p\ge17$ | $2a-2+k$ |
| $q^2p$ | $q$ odd, $p\ge12q+4$ | $5+k-1$ |
| $q^3p$ | $q$ odd, $p\ge12q+4,\ p\ge2q^2$ | $e_3+k-1$, with $e_3=7$ except $e_3=8$ at $q=5$ |

[The binary proof](binary-prime.md) works with four groups. [The odd-prime proofs](../../proofs/Factors/TorusFiveBlockCases.lean) work with $2q$ or $2q^2$ groups. Earlier work in this project established the lower bound without the condition $p>2q^a$, and proved equality under that additional condition. The present extension concerns the exponent of $q$. The exponent of $p$ must be determined separately.

In any row of the table, if $2q^a\le p^2$ and the indicated exponent is $t$, the **only remaining possibilities** are
$$
L(q^a p)=q^t p^2\quad\text{or}\quad q^t p^3.
$$
This size assumption is automatic in the last two rows. The [Lean proof](../../proofs/Factors/TorusFiveBlockOptions.lean) applies the transfer bound of v1.4.0. When $2q^a<p$, v1.4.0 already gives the first answer.

## Why one full configuration suffices for the exponent of $q$

The finite period method is due to [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf). In this project the [amplification criterion](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusAmplify.lean) applies that method separately at each prime. Assume either $q=2,\ p\ge17$ or $p\ge12q+4$, and put $K=e_a+k-1$. Then
$$
v_q(L(q^a p))=K
\quad\Longleftrightarrow\quad
\tau(q^a p,q^K p^2)=2q^a p.
$$

Indeed the complementary heights are $1,p,p^2$. The [plane bound](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusLinearThreshold.lean) forces $K$ at height $p$ and gives the required equality there. The primary graph gives the needed size at height 1. The value at height $p^2$ must reach the full size because $\tau(p,p^2)=2p$ by [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2). See [the equivalence](../../proofs/Factors/TorusFiveBlockJump.lean).

## Combining two blocks of digits

Here is a sufficient condition for that last configuration. Split $a=b+d$ with $b,d\ge1$. Suppose that there is a set of $2q^b$ points $(X_j,Y_j)$ on $q^b\times q^c$ with no collinear triple and with **all heights different modulo $q^c$**. Also suppose
$$
e_{b+d}=c+e_d,\qquad 2q^b\le p .
$$
Then $v_q(L(q^{b+d}p))=e_{b+d}+k-1$.

Choose a compatible graph $(u,qz(u))$ for the first full height at width $q^d$, as in the [graph criterion](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusFiveHeights.lean). Compatibility means that congruences of the inputs modulo powers of $q$ are preserved by $z$. In the component of width $p$ and height $p^2$ choose $p$ points in each of $2q^b$ groups indexed by $j$, using the [labeled construction](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusDigits.lean). Index them by $(j,i)$ with $0\le i<p$. A line through three distinct indices must have three different groups. For each $(j,i)$ take all $0\le u<q^d$ and use the following coordinates on the $q$-component.
$$
X_j+q^b u,\qquad Y_j+q^c\big(i+q^k z(u)\big).
$$
The new height exponent is $c+k+e_d-1$. Combine components by the Chinese remainder theorem.

For three different pairs $(j,i)$, collinearity in the $p$-component forces three different groups $j$. Reducing the $q$-component modulo the original dimensions gives a forbidden triple. If two indices share $(j,i)$ and the third has a different group, the third vertical difference has order less than $c$. When the horizontal difference of the repeated pair has order $b+l$, the vertical difference has order at least $c+k+l\ge c+b+l$ since $b\le k$. Integer lifts cannot have zero determinant. Within one group divide the horizontal differences by $q^b$ and the vertical differences by $q^c$. Different labels $i$ cannot meet a repeated pair by compatibility. For three equal labels one is left with the chosen graph after removing common powers of $q$.

See [separation](../../proofs/Factors/TorusFiveBlockSeparate.lean), [projection](../../proofs/Factors/TorusFiveBlockProject.lean), [the assembled configuration](../../proofs/Factors/TorusFiveBlockFull.lean) and [the period consequence](../../proofs/Factors/TorusFiveBlockJump.lean).

## Which starting sets work?

* For odd $q$, take $b=1,\ c=3$. Use heights $s+q((x^2\bmod q)+qx)$ for $s=0,1$, $0\le x<q$. The extra digit $x$ distinguishes the two square roots. The map is Henriksson's odd-prime digit construction. This handles any step $e_{d+1}=e_d+3$, including $d=1$ for every odd prime and $d=2$ for five.
* For $q\ge7$, take $b=2,\ c=5$. The [two-digit code](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/graph-work/prime-cubes.md) has distinct outputs modulo $q^4$. Multiply by $q$ and add $s=0,1$. For $q=3$, the [ternary table](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/graph-work/ternary.md) has the same property. This handles any step $e_{d+2}=e_d+5$ when $2q^2\le p$.

The [general two-copy argument](../../proofs/Factors/TorusFiveBlockWord.lean), [one-digit and two-digit cases](../../proofs/Factors/TorusFiveBlockSeeds.lean) and [ternary case and corollaries](../../proofs/Factors/TorusFiveBlockCases.lean) verify these assertions.

## The other prime

Let $q\ne p$ be primes, $p$ odd, $N=q^a$, $a\ge1$. For any $j,d\ge0$ with $\tau(N,q^d)\le p^{j+1}$, the [shortened test](../../proofs/Factors/TorusFiveBlockWindow.lean) is
$$
v_p(L(Np))\le 2+j
\ \Longleftrightarrow\
\tau(Np,q^i p^{2+j})=p\tau(N,q^i)
\quad\text{for all } d<i\le e_a.
$$

Lower heights have few enough points for the labeled construction, by monotonicity under divisibility. At and above $e_a$ the complementary component is full. A successful construction at the first full height remains full at all its multiples.

For $q=2,\ a\ge2$, the [counting theorem](binary-counting.md) at height $2^{2a-2}$ gives $\tau(N,2^{2a-2})\le (2a+1)N/(a+1)$. Thus if $(a+1)p^{j+1}\ge (2a+1)N$, a **single test** remains, at $i=2a-1$. [Lean checks this reduction](../../proofs/Factors/TorusFiveBlockLast.lean).

For instance $496=16\cdot31$. The only candidates are $1{,}968{,}128$ and $61{,}011{,}968$. The first holds exactly when $\tau(496,123008)=992$. The [line constraints](paired-lines.md) and [quadratic graph argument](width-496.md) now exclude that configuration, so the second candidate is exact.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
