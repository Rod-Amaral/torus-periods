# A width-only bound for products of two primes

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $L(m)$ denote the least period in height of the no-three-in-line maximum on a torus of width $m$, starting at height one. Let $c(q,p)$ be the smallest integer $j$ for which $q^j\ge p+1$.

**Theorem.** Suppose $m=qp\ge 6\,400\,000\,000$ for primes $q\le p$. Then
$$
L(m)=
\begin{cases}
q^5 & q=p,\\
2^{c(2,p)}p^2 & q=2,\\
m^3 & 2<q<p<2q,\\
q^{1+c(q,p)}p^2 & 2<q,\ p>2q .
\end{cases}
$$
Every period is a positive multiple of this number. In the third case $p+1\le 2q\le q^2$ so $c(q,p)=2$. The [formal rule and its least-period proof](../../proofs/Factors/TorusFiveOrbitAll.lean) use `prediction` from [the two-prime argument](../../proofs/Factors/TorusFiveWaveWindow.lean).

To check the cutoff, first handle the odd squares and the products with $2$ by the formulas in v1.4.0. Suppose $2<q<p$. If $q\ge40\,000$, apply [the two-prime theorem](two-large-primes.md). Otherwise $p\ge4q$, since $4q^2<6\,400\,000\,000$. For $q\ge25$ use [the widely separated case](wide-primes.md). For $q<25$ the inequality $p\ge12q+4$ follows from the width bound, and the [mixed-width theorem](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusLinearPrime.lean) applies.

This is a sufficient cutoff. It does not specify the smallest width beyond which the rule holds. The proof uses the [finite period reduction of Henriksson](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=7) in the underlying theorems. Evaluating this rule once the two primes are given only requires integer arithmetic.

These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
