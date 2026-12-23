# Record least periods

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $L(m)$ be the least period in height of the no-three-in-line maximum at width $m>1$. Let $R(N)=\max_{2\le m\le N} L(m)$ and $B(k)=(4k)^{4k}$.

Whenever $k\ge4$ and $B(k)\le N<B(k+1)$,
$$
\boxed{N^{k+2}<R(N)^2,\qquad R(N)\le N^{8k+9}.}
$$
In fact, [some width in the last part of the range](../../proofs/Factors/TorusFiveRecordLower.lean) satisfies $N/32<m\le N$ and $N^{k+2}<L(m)^2$. The [two-sided bound and existence of a suitable band](../../proofs/Factors/TorusFiveRecordUpper.lean) are formalized in Lean. In real-variable notation these inequalities give
$$
\log R(N)=\Theta\!\left(\frac{(\log N)^2}{\log\log N}\right)
$$
by taking logarithms of the inequalities for $B(k)$. This last change of notation is informal. The constants in the integer bounds leave a gap. The growth scale is much larger than the [typical one](typical-growth.md).

## Upper bound

If $m<b^b$ for an integer $b>1$, then fewer than $2b$ distinct primes divide $m$. Otherwise, discarding the primes smaller than $b$ leaves at least $b$ factors of size at least $b$. Thus $L(m)\le m^{\omega(m)+2}$ from [the general product bound](../../proofs/Factors/TorusFiveScaleUpper.lean) yields the claim at $b=4(k+1)$. The product method and finite period test are due to [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf).

## Lower bound

We need an integer $s$ with at least $k$ distinct prime factors and $s\le(4k^2)^k$. There are enough primes among the divisors of the central binomial coefficient $\binom{2n}{n}$ for $n=2k^2$. Indeed the coefficient exceeds $2^n$ and each of its prime-power factors is at most $2n\le 2^{2k}$. Multiply any $k$ distinct prime divisors. See [the seed construction](../../proofs/Factors/TorusFiveRecordSeed.lean).

To choose the final prime the proof uses an elementary weak form of Bertrand's postulate. For $a\ge6$ there is a prime $4^a/8<p\le4^a$. Here are details of the [prime estimate](../../proofs/Factors/TorusFiveRecordPrime.lean). Set $2n=4^a$. The prime-power factors of $\binom{2n}{n}$ at primes up to $2^a$ have product at most $(2n)^{2^a}$. Each larger prime occurs only once. If all these primes were at most $2^{2a-3}$ their product would be bounded by $4^{2^{2a-3}}$, by [induction on dyadic intervals](../../proofs/Factors/TorusFiveRecordDyadic.lean) using the primes in $(u,2u]$ dividing $\binom{2u}u$. The combined product is at most $2^n$ since $8a\le2^a$, a contradiction.

We have $4096s^2\le N$. Take the largest power $4^a\le N/s$. The resulting $p$ satisfies $N/32<sp\le N$, $p>12s+4$ and $p^2>N$. The [mixed-width growth estimate](adding-a-prime.md) now gives
$$
L(sp)^2\ge (p^2)^{2+\omega(s)}>N^{k+2}.
$$
The mixed-width step uses the geometry of the prime plane, whose maximum is given by [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2).

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
