# How rare are very large least periods?

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $L(m)$ be the least period from height one of the no-three-in-line maximum on tori of width $m>1$. Let $\omega(m)$ count the distinct prime divisors of $m$. Count the widths with an unusually large period by
$$
E_r(N)=\#\{2\le m\le N : L(m)>m^{r+2}\}.
$$
Equivalently, every positive period of a counted width must exceed $m^{r+2}$. The [formal equivalence](../../proofs/Growth/TorusFiveSurgeSharp.lean) connects this definition to sets of distinct points.

## 1. Two limiting results

Take any integer sequences $N\to\infty$ and $r\ge0$ such that
$$
\frac{r}{\log\log N}\longrightarrow\infty,\qquad
\frac{r\log r}{\log N}\longrightarrow0.
$$
Only the eventual values matter. All logarithms in the limit statements are natural. Then $E_r(N)>0$ eventually and
$$
\boxed{\displaystyle
\frac{\log\big(N/E_r(N)\big)}{r\log\big(r/\log\log N\big)}
\longrightarrow 1.}
$$
[Lean proves the real limit](../../proofs/Growth/TorusFiveSurgeLimit.lean) and [eventual positivity](../../proofs/Growth/TorusFiveSurgeMeasure.lean). The earlier [integer bounds](rare-periods.md) had different constants and applied on a narrower range. The result gives the leading term of the logarithm. It leaves the multiplicative error in the count undetermined.

For instance if $r=\lfloor(\log N)^{1/2}\rfloor$, the logarithm of the reciprocal frequency is asymptotic to $\tfrac12\sqrt{\log N}\log\log N$. This example follows by elementary substitution.

Now sample uniformly from the counted widths. In probability under this sampling,
$$
\frac{\omega(m)}r\longrightarrow1,\qquad
\frac{\log L(m)}{(\omega(m)+2)\log m}\longrightarrow1 .
$$
Here is the [precise integer form proved in Lean](../../proofs/Growth/TorusFiveSurgeTypical.lean). For every fixed pair of positive integers $d,K$, eventually all but at most $E_r(N)/K$ of the counted widths satisfy both inequalities
$$
r<\omega(m)\le(1+1/d)r,\qquad
m^{d(\omega(m)+2)}<L(m)^{d+1}\le m^{(d+1)(\omega(m)+2)}.
$$
Thus the upper exponent $\omega(m)+2$ is relatively accurate in this selected group. These results concern the distribution of periods. A simple formula for the exact value at an arbitrary width remains open.

## 2. The finite estimate

Write $t=\lfloor\log_{32}\lfloor\log_2 N\rfloor\rfloor$. For $s\ge2$ an integer, assume
$$
64(s+3)^2\le t,\qquad 2^{30s}t\le r,\qquad (32r)^{256sr}\le N .
$$
Then the [integer bound](../../proofs/Growth/TorusFiveSurgeSharp.lean) is
$$
r^{(s-1)r} E_r(N)^s\le t^{(s-1)r}N^s,\qquad
t^{(s+3)r}N^s\le r^{(s+3)r} E_r(N)^s.
$$
Equivalently, the quotient with denominator $r\log(r/t)$ lies between $1-1/s$ and $1+3/s$. The explicit constants make this a theoretical result at very large scales.

By [comparison of the scales](../../proofs/Growth/TorusFiveSurgeScale.lean), $\log\log N/t\to\log32$. Hence replacing $t$ by $\log\log N$ in the denominator changes the inner logarithm by a bounded amount. The hypotheses on the sequences ensure that this logarithm tends to infinity and [the numerical requirements](../../proofs/Growth/TorusFiveSurgeGrowth.lean) hold eventually for each fixed $s$. See the [logarithmic inequalities](../../proofs/Growth/TorusFiveSurgeLog.lean) and [first limit](../../proofs/Growth/TorusFiveSurgeIndex.lean).

## 3. Upper bound

The geometric input is the [product bound](typical-growth.md) $L(m)\le m^{\omega(m)+2}$ based on the period method of [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf). Thus $\omega(m)>r$ at every counted width. The earlier factorial moment bound gives
$$
r! E_r(N)\le(64(t+1)+2)^rN.
$$
The binomial coefficient $\binom{2r}{r}$ lies between $r^r/r!$ and $4^r$. Therefore $r^rE_r(N)\le(1024t)^rN$. Absorb $1024^s$ using the separation of $r$ from $t$. See the [factorial estimate](../../proofs/Growth/TorusFiveSurgeFactor.lean) and [upper calculation](../../proofs/Growth/TorusFiveSurgeCoarse.lean).

## 4. Lower bound by choosing many small factors

The second geometric input is [the large-prime growth theorem](adding-a-prime.md). For $m\ge1$ and prime $p>16m$,
$$
L(mp)\ge p^{2+\omega(m)} .
$$
The proof uses the maximum in a prime plane from [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2).

Choose $h=r+\lfloor(r+2)/s\rfloor+1$, so $r+2+sr\le sh\le(s+2)r$ and $h\le2r$. Choose $u=\lfloor t/4\rfloor+1$ when $r\le2^t$, and $u=1$ otherwise. Set $Y=(16h)^{32^u}$ and $P=Y^{hs}$. Use widths $mp\le N$ with $\omega(m)=h$, $m\le Y^h$ and $p>P$ prime. Indeed $m^s<p$ implies
$$
(mp)^{s(r+2)} < p^{(1+s)(r+2)}\le p^{s(2+h)}\le L(mp)^s.
$$
See [the period inequality](../../proofs/Growth/TorusFiveSurgeLarge.lean).

The main issue is counting these widths without losing a factor of order $t^r$. The [prime block estimate](../../proofs/Factors/TorusFiveScaleBlocks.lean) gives primes between $16h$ and $Y$ with total weight $\sum_q\lfloor Y/q\rfloor\ge uY/4$. For every $X\ge Y$, even after removing up to $h$ chosen primes, the remaining set $S$ satisfies
$$
\sum_{q\in S}\lfloor X/q\rfloor\ge uX/16 .
$$
Indeed passing from $Y$ to $X$ loses a factor of at most two in the normalized sum. Each removed prime costs at most $X/(16h)$. See [the uniform estimate](../../proofs/Growth/TorusFiveSurgeReserve.lean).

With $k$ factors left to choose, take $q$ from $S$, delete it, and replace $X$ by $\lfloor X/q\rfloor$. The remaining primes exceed the same lower cutoff. At $k=0$ we still have $X\ge4P^2$. The [elementary prime count](../../proofs/Factors/TorusFiveTailPrimes.lean) supplies at least $X/32^{t+2}$ choices of final prime exceeding $P$. Each resulting width with $k$ small factors is [counted at most $k$ times](../../proofs/Growth/TorusFiveSurgeSteps.lean) in the sum over its possible first factors. Consequently [induction](../../proofs/Growth/TorusFiveSurgeCount.lean) gives
$$
u^h N\le 16^h h!\,32^{t+2} E_r(N)\le (2^{25})^r r^h E_r(N).
$$
The [size conditions](../../proofs/Growth/TorusFiveSurgeBand.lean) ensure $4P^2Y^h\le N$ in both regimes. In the first regime $u$ is comparable to $t$. In the second, the growth of $r$ absorbs the missing powers of $t$. More precisely [both estimates](../../proofs/Growth/TorusFiveSurgeRoom.lean) give $(2^{25})^s t^{s+3}\le r u^{s+2}$. This proves the claimed [lower inequality](../../proofs/Growth/TorusFiveSurgeAbsorb.lean).

## 5. Conditional concentration

Fix $d\ge1$, set $s=5d+1$ and let $C$ count the exceptional widths in $E_r(N)$ with $d\omega(m)>(d+1)r$. Apply the same factorial moment estimate at $k=r+\lfloor r/d\rfloor+1$. Since $(s-1)k\ge(s+4)r$, [the upper calculation](../../proofs/Growth/TorusFiveSurgeExcess.lean) gives $r^{(s+4)r} C^s\le t^{(s+4)r} N^s$. The lower inequality of Section 2 yields
$$
2^r C^s\le E_r(N)^s
$$
eventually, using $r\ge2t$. The remaining widths have $\omega(m)$ in the stated interval, and $L(m)>m^{r+2}$ gives the claimed comparison with the upper exponent. See [the count](../../proofs/Growth/TorusFiveSurgeMeasure.lean) and [the statement about least periods](../../proofs/Growth/TorusFiveSurgeTypical.lean).

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
