# The exact power of two in the least period at width $2^a p$

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $\tau(m,n)$ be the largest size of a set of points on the $m$-by-$n$ torus with no three on the image of an integer lattice line. Let $L(m)$ denote the least positive period of this maximum in the height, starting at height one. Write $v_2(M)$ for the number of times a positive integer $M$ can be divided by two.

For **every** $a\ge1$ and prime $p\ge17$, set $b=\lceil\log_2(p+1)\rceil$. Then

$$
\boxed{v_2(L(2^a p))=2a-2+b.}
$$

The [earlier result](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/graph-work/linear-range.md) determined both prime factors for $p>2^{a+1}$ and $p\ge17$. Its lower bound on $v_2$ already works for every $a$. The new [upper bound](../../proofs/Factors/TorusFiveBinaryExactTwo.lean) works even for $p=5,7,11,13$. At these four primes we make no general assertion of equality. At $p=5,a=1$ the inequality is strict.

For example, at width $2^{10}\cdot17=17{,}408$, the exact exponent of two is $18+5=23$. The result leaves the exponent of 17 undetermined in that example.

## What has to be constructed

The finite period method goes back to [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf). By the [amplification criterion](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusAmplify.lean), an upper bound $v_2(L(2^a p))\le K$ follows once

$$
\tau(2^a p,2^K s)=2^a\tau(p,s)\quad(s=1,p,p^2).
$$

Take $K=2a-2+b$. For $s=1,p$ the standard labeled product has enough room because $\tau(p,s)$ is respectively $2,p+1$ and $2^b\ge p+1$. The last case asks for $2^{a+1}p$ points. At $s=p^2$ the ordinary product would have to provide $2p$ distinct labels with $2^b$ available. The [prime-height values](https://arxiv.org/pdf/1406.6713#page=2) are due to Misiak et al., Theorem 1.2.

## A construction with four groups

Start with the four corners of a $2\times2$ grid. Name a corner $l=2X+s$ with $X,s\in\{0,1\}$. In the component of width $p$ and height $p^2$, place $p$ points for each $l$, with the property that a line through any three of the $4p$ points uses three different values of $l$. This is precisely the [local labeled construction](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusTransferProduct.lean) since $4\le p$.

For point $i\in\{0,\ldots,p-1\}$ of group $l$, use binary coordinates

$$
(X,d\bmod 2^b),\qquad d=4i+l .
$$

Combine the two components by the Chinese remainder theorem. A collinear triple would use three distinct corners on reduction to $2\times2$, which is impossible. This gives [the starting configuration](../../proofs/Factors/TorusFiveBinarySeed.lean) of $4p$ points on $2p\times 2^bp^2$.

Keep the two extra digits of $d$. These integers are distinct, are less than $2^{b+2}$, and agree with the old heights modulo $2^b$. Furthermore equal $d$ modulo $2^{b+1}$ implies equal $X$, because $b\ge1$ and $X$ is the second binary digit of $d$. These are exactly the hypotheses of the [lifting lemma](../../proofs/Factors/TorusFiveBinaryTiles.lean) explained in the [width 48 note](width-forty-eight.md). Replace each point by $2^{a-1}$ points. The height is multiplied by $2^{2(a-1)}$. This produces the full size $2^{a+1}p$ at the required height.

Thus the upper bound follows. The [plane obstruction](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusFiveRepeatRange.lean) supplies the reverse inequality for $p\ge17$. See the [combined proof](../../proofs/Factors/TorusFiveBinaryExactTwo.lean) for the theorem `Torus.BinaryLift.exact_two`.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
