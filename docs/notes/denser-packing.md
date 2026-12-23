# More binary information in each odd digit

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $N=2^a$, $H=2^{2a-1}$, $a\ge1$. Let $r$ be any positive odd integer and $t$ a nonnegative integer with $r\le2^t$. Write $\tau(m,n)$ for the maximum number of points with no three on an integer line reduced to the $m$ by $n$ torus. Set
$$
T(h)=h+\max(1,\lceil h/2\rceil).
$$
Choose either of the following exponents $B$.

* For any odd $r$, take $B=1+k$ with $T^k(0)+1\ge 2t$.
* For $\gcd(6,r)=1$, take $B=b+k$ with $b\ge1$ and $T^k(2b-1)+1\ge 2t$.

Here $T^k$ means iteration. At every positive multiple $n$ of $r^B$,
$$
\boxed{\tau(Nr,n)=2Nr\quad\Longleftrightarrow\quad H\mid n.}
$$
In the sample index $j$ the indicator of full size at heights $jr^B$ has least period exactly $H$. This is a sufficient bound on $B$. See [the general statements and examples](../../proofs/Lifts/TorusFiveArborDenseRange.lean).

| Starting value | Successive values of $h$ | Application |
| --- | --- | --- |
| $0$ | $1,2,3,5,8,12,18,27,41,62,93$ | $B=11$ up to $2^{31}$ and $B=12$ up to $2^{47}$ |
| $3$ | $5,8,12,18,27,41,62,93$ | $B=10$ up to $2^{47}$ when $r$ is coprime to six |

## The extra factor of two

Use the construction in [packing](packing.md), with the same indices $e\in\{0,1\}$, $0\le x<N$, $0\le j<r$ and the same integer $U=3(E(x)+2E(j))$, where $E$ places successive binary digits in the even positions. On the binary rectangle the coordinates are $(x,e+2U)$. Use $e$ as the first odd digit, or use the first $b$ base-four digits of $e+2U$ on the [second route](quad.md). Combine the grids by the Chinese remainder theorem as in [Henriksson's product method](https://zenodo.org/records/24969680/files/Torus-Periods.pdf).

Consider a hypothetical common line through three points. Suppose $e$ is fixed, the three $U$ agree through $h$ bits, and the previous digits have been removed from the odd height. Use the block $c=\lfloor U/2^h\rfloor\bmod 2^{T(h)-h}$ for the next digit. As before, the determinant of the three pairs $(j,c)$ is divisible by $r$. All $j$ agree through $\lfloor h/2\rfloor$ bits.

**Two of the three $U$ agree through $h+1$ bits.** Their $j$ agree through $\lceil h/2\rceil$ bits and their $c$ have equal parity. Use one member of this pair as the origin of the determinant. One product has the close column difference as a factor. The other has the even block difference and an ordinary column difference as factors. Both products are divisible by $2^{\lceil h/2\rceil}$. The determinant in absolute value is at most the product of the horizontal and vertical ranges, hence strictly less than $r2^{\lceil h/2\rceil}$. Coprimality forces integer equality to zero. See [the area argument](../../proofs/Lifts/TorusFiveArborDenseArea.lean).

The [existing proof for an integer determinant](../../proofs/Factors/TorusFivePackSame.lean) forces agreement through the whole block. [Iterate](../../proofs/Lifts/TorusFiveArborDenseRead.lean) until $h+1\ge2t$. Now the three binary heights agree through $2t$ bits, so two agree through $2t+1$ bits. This is impossible by the [binary pair restriction](../../proofs/Growth/TorusFiveQuadCap.lean). See the [ordinary](../../proofs/Lifts/TorusFiveArborDenseEven.lean) and [two-stage](../../proofs/Lifts/TorusFiveArborDenseHybrid.lean) constructions.

An independent [binary digit and parabola proof](../../proofs/Lifts/TorusFiveArborZipFull.lean) also gives full caps for odd primes at exponent $2t+2$. Its exponent is larger than the one in [the earlier construction](interleaving.md).

## Periods starting at height one

For primes $p\ge5$, use $r=p$ and $B\ge2$ in either construction. If $a\ge3$ and $2a2^a\le(a+1)p^{B-1}$, the [earlier period argument](../../proofs/Growth/TorusFiveQuadPeriod.lean) gives a period $2^{2a-2+\lceil\log_2(p+1)\rceil}p^B$ of the whole maximum. The following [five shifts](../../proofs/Lifts/TorusFiveArborDensePeriod.lean) use $b=2$. Each saves a factor $p$ over directly assigning distinct labels. The least period divides the displayed period. Equality of the odd exponents remains open.

| Width | Working period |
| --- | --- |
| $2^{40}\cdot293$ | $2^{87}293^6$ |
| $2^{41}\cdot337$ | $2^{89}337^6$ |
| $2^{66}\cdot2297$ | $2^{142}2297^7$ |
| $2^{67}\cdot2579$ | $2^{144}2579^7$ |
| $2^{71}\cdot4093$ | $2^{152}4093^7$ |

The [25 named results](../../proofs/Lifts/TorusFiveArborDenseReview.lean) passed targeted Lean checks and reported only standard axioms. The [independent construction](../../proofs/Lifts/TorusFiveArborZipReview.lean) was checked separately.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
