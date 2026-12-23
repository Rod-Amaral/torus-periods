# Counting exceptionally large periods

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $L(m)$ be the least period in height of the maximum at width $m>1$. Write
$$
E_r(N)=\#\{2\le m\le N:L(m)>m^{r+2}\}.
$$
For integers $t\ge0$, $k\ge32$, $(64t+2)^2\le k$ and $k^{157k}\le N\le 2^{32^t}$, the [two-sided estimate](../../proofs/Factors/TorusFiveTailLaw.lean) is
$$
\boxed{\frac{N}{k^{54k}}< E_{4k}(N)\le \frac{N}{k^k}.}
$$

This places the logarithm of the reciprocal frequency between $k\log k$ and $54k\log k$ in the stated range. The bounds apply to very large thresholds and leave a wide gap in the constants. They complement the [typical scale](typical-growth.md) and [record scale](record-periods.md). All the formal statements use integers and clear denominators.

## Upper bound by counting ordered choices

Put $D=64t+2$. For any $N\le 2^{32^t}$ and any $r\ge0$ the [upper estimate](../../proofs/Factors/TorusFiveTailUpper.lean) gives $r!\,E_r(N)\le D^rN$.

The inequality $L(m)\le m^{2+\omega(m)}$ follows from the [product bound](../../proofs/Factors/TorusFiveScaleUpper.lean), based on [Henriksson's product method](https://zenodo.org/records/24969680/files/Torus-Periods.pdf). Each counted width has at least $r$ distinct prime factors and contributes at least $r!$ ordered choices of $r$ such factors. For any set of primes up to $2^{32^t}$, count the choices for all positive integers up to $N$. After the first prime $p$ has been chosen, remove $p$ from the set and use the same count on integers up to $\lfloor N/p\rfloor$. Induction with the earlier bound $\sum_p\lfloor N/p\rfloor\le DN$ gives at most $D^rN$ choices. This is the [factorial moment argument](../../proofs/Factors/TorusFiveTailMoment.lean). Apply it at $r=4k$, using $(4k)!\ge k^{3k}$ and $D^{4k}\le k^{2k}$.

## Lower bound by constructing many widths

Write $s(r)=(4(3r+4)^2)^{3r+4}$. If $4096s(r)^3\le N\le 2^{32^t}$, then $N<32\cdot32^t s(r) E_r(N)$.

Take an integer $q\le s(r)$ with at least $3r+4$ distinct prime factors from the [record construction](../../proofs/Factors/TorusFiveRecordSeed.lean). Choose the largest power $X=4^a\le N/q$. Then $6\le a\le32^t$ and $2^a>16q$. There are more than $X/(8a)$ primes $p$ in $(2^a,X]$. To see this, $\binom{X}{X/2}>2^{X/2}$ and each prime-power factor is at most $2^{2a}$, so there are more than $X/(4a)$ distinct prime divisors. Discard at most $2^a$ of them, using $8a\le2^a$. See the [prime count](../../proofs/Factors/TorusFiveTailPrimes.lean).

Every such $p$ has $p>12q+4$ and $p^3>4Xq>N$. The [mixed-width theorem](adding-a-prime.md) gives
$$
L(qp)\ge p^{2+\omega(q)}\ge(p^3)^{r+2}>N^{r+2}.
$$
Thus the [distinct widths](../../proofs/Factors/TorusFiveTailMany.lean) $qp\le N$ all contribute to $E_r(N)$. This proves the claimed lower estimate since $N<4Xq$. At $r=4k$, use $s(4k)\le k^{52k}$ and $32\cdot32^t\le k^{2k}$.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
