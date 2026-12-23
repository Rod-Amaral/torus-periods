# Adding one large prime to any fixed width

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $L(m)$ for the shortest shift in height preserving the maximum number of points with no three in line on the width-$m$ torus. Fix a positive integer $m$ and vary a prime $p$. The number of distinct prime factors of $m$ is $\omega(m)$.

**The period at width $mp$ has growth order $p^{2+\omega(m)}$.** For instance, at width $6p$ the power is four. We get a list of possible answers of bounded length, independent of how large $p$ becomes. We have yet to determine which entry in that list is right in general.

## An example with three primes

For every prime $p\ge41$ we have

$$
L(6p)=p^2\cdot2^{\lceil\log_2(p+1)\rceil}
                \cdot3^{1+\lceil\log_3(p+1)\rceil}\cdot d,
\qquad d\mid12.
$$

At $p=83$ the more precise bounds below leave $d=1$ or $2$. Thus $L(498)$ is either **642,826,368** or **1,285,652,736**. These are alternatives allowed by the inequalities. Neither has been established as the answer. See [the two Lean statements](../../proofs/Factors/TorusFiveThreePrimes.lean).

## How the coprime rule enters the proof

The [coprime divisor theorem in v1.4.0](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusCoprimePeriods.lean) gives the following rule. If $d,r>1$ and $\gcd(d,r)=1$, then

$$
L(d)L(r)\mid L(dr).
$$

To see this, reduce the height at width $d$ to a divisor $n$ of the known period $P(d)$. All prime factors of this divisor occur in $d$, so $n$ is coprime to $r$. The extra factor $r$ in the width can be removed without changing the maximum by transposing the torus and stripping a coprime cyclic factor. For a period $M$ at width $dr$, the maximum at this height depends only on $\gcd(n,M)$. The same stripping argument applies at that smaller height. Hence $M$ is also a period at width $d$. Interchanging $r$ and $d$ proves the other divisibility. The two least periods are coprime since each is supported on the prime divisors of its width.

For example, $L(6)=108$ and $L(125)=390625$, so every period at width $750$ is divisible by $42{,}187{,}500$. See [the application to arbitrary periods](../../proofs/Factors/TorusFiveUnitaryFactor.lean) and [the examples](../../proofs/Factors/TorusFiveProductLower.lean).

There is also a partial monotonicity result when a prime is repeated. For fixed $r$ coprime to $q$, the exponent of $q$ in $L(rq^a)$ cannot decrease when $a$ increases. Partition the columns by their residue modulo $u$ and divide within each part to get $\tau(ru,n)\le u\tau(r,n)$. Equality at the amplification target for the larger width forces equality at the smaller one. See [the slicing proof](../../proofs/Factors/TorusFiveStretchWidth.lean).

## The bounds

Suppose $p>2m$. For each prime $q$ dividing $m$, suppose either $q=2$ and $p\ge17$, or $p\ge12q+4$. For each maximal prime power $q^a\parallel m$, write $r_q=m/q^a$ and $E_q=v_q(L(q^a))$. Define

$$
B(m,p)=p^2\prod_{q\mid m}q^{E_q+\lceil\log_q(p+1)\rceil-1},
\qquad
U(m,p)=p^2\prod_{q\mid m}q^{E_q+\lceil\log_q(r_q(p+1))\rceil-1}.
$$

Products here and below run over distinct prime divisors. Then

$$
B(m,p)\mid L(mp)\mid U(m,p).
$$

The new prime contributes exactly $p^2$ by the large-prime theorem. For each old prime $q$, descend to the coprime factor $q^ap$ and apply the mixed-width theorem of v1.4.0. This gives the lower bound.

To prove the upper bound, fix $q$ and write $r=r_q$. The amplification criterion asks when the factor $q^a$ can multiply every attainable maximum at width $rp$ by $q^a$. Take a height $sp^i$ coprime to $q$, with $p\nmid s$. Let $k=\lceil\log_q(r(p+1))\rceil-1$. We show that the extra height factor $q^{E_q+k}$ suffices.

* At $i=0$ the prime $p$ can be stripped. There are at most $2r$ labels.
* At $i=1$ partition by the $r$ horizontal coordinates in the complementary component. Each part projects to at most $p+1$ points on the $p$-by-$p$ plane. The total is at most $r(p+1)\le q^{k+1}$, so the label construction applies.
* At $i\ge2$ the factor $p$ already multiplies the maximum by $p$ at both widths $r$ and $rq^a$ because $p>2m$. First add $q^a$ at width $r$, where $2r$ labels suffice. Then add $p$.

The proof uses the plane maximum of Misiak et al., [Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2), also proved in the Lean project. See [the three cases](../../proofs/Factors/TorusFiveLargeStep.lean), [the prime exponents](../../proofs/Factors/TorusFiveLargeUpper.lean) and [the products](../../proofs/Factors/TorusFiveBigProduct.lean).

## Why the number of candidates stays bounded

Put $K(m)=\prod_{q\mid m}q^{\lceil\log_q r_q\rceil}$. The ceiling of a sum is at most the sum of the ceilings, so $U(m,p)$ divides $B(m,p)K(m)$. Consequently $L(mp)=B(m,p)d$ for some divisor $d$ of $K(m)$. This [fixed list of multipliers](../../proofs/Factors/TorusFiveFixedBound.lean) gives $K(6)=12$ and $K(q^a)=1$.

Each factor $q^{\lceil\log_q(p+1)\rceil-1}$ is at most $p$, and multiplying it by $q^{E_q}$ gives at least $p$ since $E_q\ge1$. Thus, for every prime $p\ge12m+4$,

$$
p^{2+\omega(m)}\le L(mp)
\le \left(K(m)\prod_{q\mid m}L(q^a)\right)p^{2+\omega(m)}.
$$

[Lean checks these inequalities](../../proofs/Factors/TorusFiveGrowthAll.lean) with explicit constants. The result includes $m=1$ via the empty product. The formulas rely on known least periods of the fixed prime-power components. Those components still require a finite test in general.

[Text license](../../paper/LICENSE.md) · [Code license](../../LICENSE)
