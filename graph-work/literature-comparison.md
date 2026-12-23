# Prior work and the Lean results

[Expanded literature review](../docs/literature.md) · [Current results](../docs/results.md)

At a fixed width $m$, write $\tau(m,n)$ for the maximum number of distinct points with no three on one line and $L(m)$ for its least positive period in $n$. This comparison covers the results through [v1.4.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.4.0). Priority has not been established.

## The construction and the finite test

[Adam Henriksson’s preprint](https://zenodo.org/records/24969680) already gives both parts of the general method. It identifies itself as an AI-generated draft. We treat it as unrefereed. See the [publication status and sources](../docs/literature.md#source-status).

* [Lemma 3 and Theorem 4, pp. 3–4](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=3) give the digit graph and the labeled product construction. The odd-prime digit map in [our product lemma](periods.md) agrees with his equation (5). At two the encoded part differs by multiplication by the unit three. We save one digit when the binary factor of the width is exactly two.
* [Theorem 1](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=1) reduces the height by taking its gcd with a known period $U$. [Corollary 6, p. 7](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=7) determines the exponent of $p$ in $L(m)$ from the largest $v_p(d)$ for which $d\mid U$, $p\mid d$ and $\tau(m,d)\ne\tau(m,d/p)$, taking zero if there is no change.

The [Lean characterization](all-widths.md) tests when all required sizes at the complementary width grow by the full factor $p^a$. Its determinant sum recovers attainability by exhaustive counting. Even the direct expansion for $C(6,6,6)$ has $2^{480}$ terms.

The main results to compare with other work are the [lower divisor](higher-odd-powers.md), the proofs of minimality for [prime cubes](all-prime-cubes.md) and [twice a prime](twice-prime.md), the [mixed-width formula](linear-range.md) and the [bounds between successive prime powers](power-step.md). The references below identify previously reported cases.

## Repeated prime factors

The [odd-square formula](odd-prime-squares.md) distinguishes two assertions. Substitution in the general period gives $p^5$ at width $p^2$ for an odd prime. The strict inequality $\tau(p^2,p^4)<2p^2$ proves minimality. The [higher-power argument](higher-odd-powers.md) similarly excludes $2p^a$ points at height $p^{2a}$ whenever $a\ge2$.

At width $343$, both $P(m)$ below and Henriksson's displayed period give $7^8=5764801$. The [two-digit construction](seven-powers.md) supplies $7^7=823543$ as a period and [the lower divisor](../TorusOddPowers.lean) forces minimality. This comparison concerns the stated upper bounds in those works. We have not established priority for the new arguments.

The [prime-cube proof](prime-cubes.md) replaces the fixed table at seven with a finite-field construction for every prime $p\ge7$. It gives a period of $p^{\lfloor5a/2\rfloor}$ at width $p^a$, strictly shorter than $P(p^a)=p^{3a-1}$ for $a\ge3$. At $a=3$ the lower bound above proves minimality. At larger exponents the argument supplies an upper bound.

## What was already public

- [Misiak et al., Discrete Mathematics 339 (2016), 217–221](https://doi.org/10.1016/j.disc.2015.08.006) proved $\tau(m,n)\le 2\gcd(m,n)$ and determined the answer when the gcd is prime. For odd prime width $p$, [Theorem 1.2(1) and (3)](https://arxiv.org/pdf/1406.6713#page=2) immediately imply $L(p)=p^2$. The values $2,p+1,2p$ depend only on $\gcd(n,p^2)$, and only multiples of $p^2$ give $2p$.
- [Skotnica, Discrete Mathematics 342 (2019), Theorems 2–4](https://arxiv.org/pdf/1901.09012#page=2) proved periodicity for every fixed width $m>1$. For $m=p^a$ he gave the period $p^{(a-1)p+2}$. His [2019 slides, p. 11](https://kam.mff.cuni.cz/~dsemweb/1920/skotnica.slides.pdf#page=11) also give full attainment at $2^{2a-1}$ for width $2^a$.
- [Stępień, Annals of Combinatorics 24 (2020), Theorem 2.4](https://link.springer.com/article/10.1007/s00026-020-00503-6#Sec2) excluded $2p+2$ points on the $2p$ by $2p$ square for primes $p\ge7$. This settles the negative case $q=2,k=1$ over a wider prime range than our threshold theorem.
- [Henriksson, *An explicit period and a polynomial formula for no three in line on finite tori* (8 December 2026)](https://zenodo.org/records/24969680/files/Torus-Periods.pdf) is a public preprint that identifies itself as an AI-generated draft. [The archive](https://zenodo.org/records/24969680) lists it under the short title *tp2*. [Theorem 8](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=8) gives the least period 108 at width 6. The paper's separate polynomial evaluation formula is outside our Lean proof.

## The determinant sum in context

[Liu, Tran and Yoshinaga, *G-Tutte polynomials and abelian Lie group arrangements*, Theorem 5.4](https://arxiv.org/pdf/1707.04551#page=17) give a general count for the complement of an arrangement over a finite abelian group. Take $\Gamma=\mathbb Z^k$, $G=\mathbb Z/u\times\mathbb Z/v$ and the list of [primitive triple relations](../TorusCount.lean). A homomorphism sends the coordinate generators to an ordered list of torus points. Avoiding the listed kernels is exactly the no-three-in-line condition on distinct indices. The count $C(u,v,k)$ is therefore an instance of their general result. The Lean proof derives the integer counts directly and uses them to compute the prime exponents of the least period.

## Comparing the explicit periods

Let $U(m)$ denote the period printed in Henriksson's equation (1) and $P(m)$ the period in [our Lean definition](../TorusPeriod.lean). The odd-prime terms coincide. At $2^a\parallel m$ the two additive exponent terms are $\max(a,2a-2)$ and $2a-2$ respectively. Hence

$$
P(m)=\begin{cases}
U(m)/2 & m\equiv 2\pmod 4,\\
U(m) & \text{otherwise}.
\end{cases}
$$

For $p\ge5$ and $a\ge2$ both formulas improve the exponent in Skotnica's article by $(p-3)(a-1)$. For $p=3$ they match it.

| Width | Henriksson's $U(m)$ | Our $P(m)$ | Our proved least period |
|---|---:|---:|---:|
| $58=2\cdot29$ | 107,648 | 53,824 | 26,912 |
| $669=3\cdot223$ | 108,757,323 | 108,757,323 | 36,252,441 |

The first two columns of results evaluate general formulas. Neither claims minimality. The third follows from [Torus.exact_set_period](../TorusExact.lean).

## Where the sharp result enters

Let $q<p$ be primes, with $q=2,\ p\ge29$ or $q>2,\ p>8q^3$. Write $L=\lceil\log_q(p+1)\rceil$ and take $K=L$ for $q=2$ and $K=L+1$ for odd $q$. The [formal threshold theorem](../TorusExact.lean) gives

$$
\tau(qp,q^kp)=q(p+1)\quad\Longleftrightarrow\quad k\ge K.
$$

Applying Henriksson's Theorem 4 to the group $\mathbb F_p^2$ of cap size $p+1$ gives sufficiency at $k\ge L+1$ for both branches. The Lean result also gives sufficiency one exponent earlier when $q=2$. The main distinction is the proof that **every smaller exponent fails** in the stated ranges. At width 58, height $29\cdot2^4=464$ falls short of 60 points, and height $29\cdot2^5=928$ attains 60.

The [row argument](../TorusRows.lean) forces the same oval across all rows at equality. The [label bound](../TorusLabels.lean) then forces $k\ge K$. The [period argument](../TorusExactArithmetic.lean) uses strict increases to force both $q^K$ and $p^2$ to divide every period. Their product is itself a period.

The [oval intersection bound](../TorusOverlap.lean) also follows from [Ball and Lavrauw, *Planar arcs*, Theorem 1](https://web.mat.upc.edu/simeon.michael.ball/planararcs.pdf#page=2) and Bézout's theorem over a prime field. The Lean proof derives it directly by interpolation.

The [kernel log](../verification.txt) records the Lean checks. Establishing priority would require a separate historical review.
