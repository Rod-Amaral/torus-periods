# Why every fixed polynomial fails at almost all widths

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $L(m)$ be the least positive shift in height preserving the maximum number of points with no three in line on the width-$m$ torus, at every positive height. We consider $m>1$.

**Theorem.** For any fixed nonnegative integers $C,K$ the fraction of $m\le N$ satisfying
$$
L(m)\le C m^K
$$
tends to zero as $N$ tends to infinity. Thus a polynomial bound can hold on infinitely many widths and still miss almost all of them. For example $L(p)=p^2$ for every odd prime $p$, by [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2).

The [Lean statement](../../proofs/Factors/TorusFiveDensityPeriod.lean) quantifies over genuine periods. For every integer $D>0$, from some point onward there are at most $N/D$ widths in $[2,N]$ admitting **any** period that small. This is equivalent to the assertion about the least period by [the all-widths finite test](https://github.com/Rod-Amaral/torus-periods/tree/v1.4.0). The construction and the method of testing divisors of a known period are due to [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf).

## The geometric input

Consider $q,p$ odd primes dividing $m$, each exactly once, with $p\ge12q+4$. By the [mixed-width theorem](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusLinearPrime.lean) and [coprime divisibility](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusCoprimePeriods.lean),
$$
q^{\lceil\log_q(p+1)\rceil}\mid L(qp)\mid L(m).
$$
Every distinct eligible $q$ therefore forces a separate factor greater than $p$ into the least period. With $r$ such primes this yields $p^r\le L(m)$. Importantly, the same large prime can be used in every comparison. See [the product argument](../../proofs/Factors/TorusFiveDensityGain.lean).

Fix $D\ge2$ and $K\ge1$. We will bound the sample with $L(m)\le m^K$ by $4N/D$. We may drop any width divisible by $d^2$ for some integer $d>D$, at a cost of at most $N/D$ widths. This follows by [summing the telescoping bound](../../proofs/Factors/TorusFiveDensitySquare.lean)
$$
\lfloor N/(d+1)^2\rfloor\le\lfloor N/d\rfloor-\lfloor N/(d+1)\rfloor .
$$

## How often are all the prime factors small?

Suppose $T\subseteq [1,N]$ consists of integers with all prime factors at most $Y\ge1$. Then
$$
\left(\prod_{m\in T}m\right)^Y\mid(Y!)^{4N}.
$$
Indeed, the product divides $N!$. At each prime $p\le Y$ we have $v_p(N!)\le 2N/p$ and $v_p(Y!)\ge\lfloor Y/p\rfloor\ge Y/(2p)$. At larger primes the product has valuation zero. This proves [the factorial comparison](../../proofs/Factors/TorusFiveDensityProduct.lean).

If also $m^2\ge N$ throughout $T$ and $Y^r\le N^K$ with $r>0$ and $N>1$, raising the comparison to power $2r$ gives
$$
N^{rY|T|}\le (Y!)^{8rN}\le N^{8KNY}.
$$
Thus $r|T|\le 8KN$. For $r=8KD$ and $N\ge D^2$, restoring the small integers with $m^2<N$ gives a total of at most $2N/D$ integers with all prime factors at most $Y$. See [the estimates](../../proofs/Factors/TorusFiveDensitySmooth.lean).

## A finite supply of prime divisors

We use the second-moment method of Turán for counting prime divisors, described in [Zhao, §4.4](https://yufeizhao.com/pm/fa20/probmethod_notes.pdf#page=50). The [Hardy–Ramanujan theorem](https://ramanujan.sirinudi.org/Volumes/published/ram35.html) motivates the approach. Here we prove the estimates needed using elementary counts.

For $y\ge2$ take $N_0=y^{32}$, $Y=y$, $K=1$, and $D=4$ in the preceding estimate. At least half the integers up to $N_0$ have a prime divisor in $(y,y^{32}]$. Consequently the sum of $\lfloor N_0/q\rfloor$ over this block of primes is at least $N_0/2$. This gives [as many disjoint blocks as needed](../../proofs/Factors/TorusFiveDensityBlock.lean) above any fixed cutoff.

Take $8r$ consecutive blocks above $D$ and let $S$ be the resulting finite set of primes. At any positive multiple $X$ of their product, the total $M=\sum_{q\in S}\lfloor X/q\rfloor$ is at least $4rX$, by rescaling each block. Let $f(m)$ count the primes in $S$ dividing $m$. Then
$$
\sum_{m\le X} f(m)=M,\qquad
\sum_{m\le X} f(m)^2\le M+M^2/X.
$$
For distinct primes $q,q'$ the joint count is $X/(qq')$, giving the second inequality. On the set $f<r$ the squared distance to $M/X$ is at least half the squared mean. Thus this set has size at most $2X^2/M$. For sufficiently large $N$, round up to such a multiple $X\le2N$. This costs at most $N/D$ widths with $f<r$. See [the frequency bound](../../proofs/Factors/TorusFiveDensityFrequency.lean).

## Putting the bounds together

Consider a remaining width $m$ with $L(m)\le m^K$. If $p\mid m$ is prime and $p\ge12(D+\max S)+4$, the geometric input gives $p^r\le m^K\le N^K$. The same last bound $p^r\le N^K$ holds for the smaller primes once $N$ is large, since $S$ is fixed. Now take the largest $Y\le N$ satisfying $Y^r\le N^K$. All prime factors of $m$ are at most $Y$. These widths cost at most $2N/D$ by the factorial comparison, for [a total of at most $4N/D$](../../proofs/Factors/TorusFiveDensityCount.lean).

Take $D$ arbitrarily large. For the coefficient $C$ use $Cm^K\le m^{K+1}$ as soon as $m\ge C$ and absorb the finite initial segment.

This growth result leaves the problem of a simple exact formula open. In particular it excludes formulas that would imply a fixed polynomial upper bound, while allowing many other possibilities.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
