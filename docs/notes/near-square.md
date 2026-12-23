# How close is the first full height to a square?

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $F(m)$ be the smallest positive height at which $2m$ points can be placed on an $m$ by $n$ torus with no three on the image of an integer line. Let $L(m)$ denote the least period of the whole sequence of maxima. Assume $m>1$.

## Two statements about the same fraction

Write $B_k(N)$ for the number of widths $m$ between 2 and $N$ with $F(m)\le m^{2+1/k}$.

* For **each** positive integer $d$, there is a positive integer $k$ such that $d B_k(N)\le N$ for all sufficiently large $N$. See [the upper bound](../../proofs/Factors/TorusFiveBurstPower.lean).
* For **each** positive integer $k$ and $N\ge4^{1158k}$, we have $N\le24704 k B_k(N)$. See [the lower bound](../../proofs/Factors/TorusFiveBurstPositive.lean).

Thus one can make the fraction as small as desired by taking $k$ sufficiently large. It stays bounded away from zero at each fixed $k$. Neither result asserts that the fraction converges at fixed $k$. The explicit constants serve the proofs and give very weak estimates for practical cutoffs.

The lower bound depends on the freedom to choose a height that gives the maximum. Requiring a period of the whole sequence is much stronger. See [the separation theorem](first-height.md).

## 1. Restricting the primes at any full height

If $n$ gives $2m$ points, [projection](../../proofs/Factors/TorusFiveCoreFloor.lean) gives $2n=m^2 c$ for some positive integer $c$. The same applies to every period, since $F(m)$ divides every period and full size persists at multiples. Whenever an odd prime divides $m$ at least twice, it must divide $c$, by the prime-power obstruction.

Choose any subset of the primes $p\ge43$ dividing $m$ but missing from $c$. Their product $u$ is coprime to $m/u$. Slice down to width $u$ and strip the coprime factor $(m/u)^2 c$ from height $2n$. This gives full size at $(u,u^2)$, so the chosen primes, in increasing order, must each be at least twice the product of their predecessors by [the spacing theorem](spaced-primes.md). See [the subset proof](../../proofs/Factors/TorusFiveCoreSelect.lean).

Let $T$ contain all such primes up to $P\ge2$ and let $s=|T|$. Twice their running product at least squares at every step. The final product times two is at most the square of the last prime, with the empty case immediate. Consequently
$$2^{2^s}\le 2\prod_{p\in T}p\le P^2.$$
Every remaining prime divisor of $m$ in $[43,P]$ divides $c$. Multiplication now gives
$$\boxed{\quad m^2\!\!\prod_{\substack{43\le p\le P\\p\mid m,\ p\ {\rm prime}}}\!p\le P^2 n.\quad}$$
In particular, for a squarefree width with all primes at least 43 and largest prime $P$, we get $F(m)\ge m^3/P^2$. See [the product bound](../../proofs/Factors/TorusFiveCoreLower.lean) and [the count](../../proofs/Factors/TorusFiveCoreScarcity.lean).

More sharply, $k+1$ such primes in $[R,P]$ give $(2R)^{2^k}\le P^2$. Thus **at most three** prime divisors of $m$ from 43 through one million can have exactly their exponent in $m^2$ at a full height or a period. The full-height count is attained by $43\cdot89\cdot7681$ at its square. See [the interval bounds](../../proofs/Factors/TorusFiveCoreInterval.lean).

## 2. Why sufficiently small powers leave few widths

Fix $D\ge64$. If $2F(m)\le Dm^2$, every prime divisor of $m$ above $D$ misses $c$. On every interval $d<p\le d^{32}$ with $d\ge D$, at most six such primes occur since $(d^{32})^2<(2d)^{64}$.

Take $t$ consecutive intervals, starting at $D$ and finishing at $Y=D^{32^t}$. In each choose a set $S$ of primes supplied by the [elementary prime count](../../proofs/Factors/TorusFiveBurstBands.lean). Write $A_S(M)=\sum_{p\in S}\lfloor M/p\rfloor$. The sets have $2A_S(d^{32})\ge d^{32}$ and $4A_S(M)\ge M$ whenever $M\ge d^{32}$. Also $A_S(M)\le64M$ for all $M$.

For $1\le m\le N$ write $w_S(m)$ for the number of ordered choices of seven distinct members of $S$ dividing $m$, and put $H_S=\sum_{m\le N} w_S(m)$. Counting ordered choices with seven members has two advantages. It vanishes on all the widths under consideration, and the sum over all widths admits elementary estimates. In particular for $N\ge Y^7$,
$$N/8^7\le H_S\le64^7 N.$$
Sum over the first prime and repeat in the remaining set at cutoff $\lfloor N/p\rfloor$. Each deleted prime costs at most $M/64$ in the mass at cutoff $M$, leaving at least $M/8$ throughout the lower estimate. See the [recursion](../../proofs/Factors/TorusFiveBurstMoment.lean) and [lower estimate](../../proofs/Factors/TorusFiveBurstLower.lean).

If $z$ is the number of primes of $S$ dividing $m$, then $w_S(m)=(z)_7$, using falling factorials. Splitting at $z=28$ gives $(z)_7^2\le28^{14}+2^{14}(z)_{14}$. Hence $\sum w_S^2\le C N$ with $C=28^{14}+2^{14}64^{14}$ by the same upper estimate. For different sets $S,T$,
$$N\sum_{m\le N} w_S(m)w_T(m)\le (H_S+|S|^7)H_T.$$
Indeed, two ordered choices have coprime products $a,b$. Count multiples of $ab$ using $N\lfloor N/(ab)\rfloor\le(\lfloor N/a\rfloor+1)\lfloor N/b\rfloor$ and sum. See the [single interval](../../proofs/Factors/TorusFiveBurstBlock.lean) and [two intervals](../../proofs/Factors/TorusFiveBurstCross.lean).

Put $W=\sum_S w_S$ and $H=\sum_{m\le N}W(m)$. Summing gives the [variance bound](../../proofs/Factors/TorusFiveBurstVariance.lean) for $N\ge tY^7$,
$$N\sum_{m\le N} W(m)^2\le H^2+(C+64^7)tN^2.$$
Each zero of $W$ contributes $H^2$ to the sum of $(NW(m)-H)^2$. Combining this observation with $H\ge tN/8^7$ gives
$$t\,\#\{2\le m\le N:2F(m)\le Dm^2\}\le (8^7)^2(C+64^7)N.$$
See [the zero count](../../proofs/Factors/TorusFiveBurstLoss.lean).

Take $t=(8^7)^2(C+64^7)(d+1)$ for the desired tolerance $1/d$, $b=8\cdot32^t$ and $k=2b$. For $N\ge(64+t)^b$ choose $D$ with $D^b\le N<(D+1)^b$. This ensures $D\ge64+t$ and $tY^7\le N$. Since $4(D+1)\le D^2$, every $m\le N$ with $F(m)^k\le m^{2k+1}$ satisfies $2F(m)\le Dm^2$. The upper bound follows.

## 3. Why some widths always remain

Fix $k\ge1$ and let $4^n\le N<4^{n+1}$, with $n\ge1158k$. For each $3\le i\le n/(193k)$ take widths $4^{i-1}<r\le4^i$ with $F(r)\le r^{96}$. The [earlier estimate](first-height.md) supplies at least $4^i/2$ of them. There are also at least $4^{n-i}/(8n)$ primes $p$ in $(2^{n-i},4^{n-i}]$ by [an elementary bound](../../proofs/Factors/TorusFiveTailPrimes.lean).

Then $r^{96k}<p$, so $p$ is coprime to $rF(r)$ and $2r<p$. The [product construction](../../proofs/Factors/TorusFiveBurstJoin.lean) gives $F(rp)\le F(r)p^2$, hence $F(rp)^k\le p^{2k+1}\le(rp)^{2k+1}$. These widths are at most $N$. The prime $p>r$ is uniquely determined by $rp$ and then so is $i$. See [the distinctness argument](../../proofs/Factors/TorusFiveBurstCandidates.lean).

Each interval contributes at least $4^n/(16n)$ widths. There are $\lfloor n/(193k)\rfloor-2\ge n/(386k)$ intervals. Using $N<4\cdot4^n$ gives the stated fraction.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
