# Shorter periods from the interleaving construction

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

At width $40{,}960=2^{13}\cdot5$ a shift by **10,485,760,000,000** in the height preserves the largest number of points with no three in line, starting at height one. This is $2^{27}5^7$. The [earlier upper bound on the binary exponent](../../proofs/Factors/TorusFiveBinaryExactTwo.lean) combined with the [ordinary transfer bound](blocks.md) gave $2^{27}5^8$. The improvement concerns a working period. The least period could be smaller still.

## The statement

Write $L(m)$ for the least period and $\tau(m,n)$ for the maximum. Let $p$ be an odd prime. Suppose $a\ge3$, $k\ge\lceil\log_2 p\rceil$, and
$$
2a\,2^a\le (a+1)p^{k+1}.
$$
Then
$$
v_p(L(2^a p))\le k+2.
$$
This saves one power of $p$ over the ordinary transfer bound when $p^{k+1}<2^{a+1}$. For $p\ge5$ a period is
$$
2^{2a-2+\lceil\log_2(p+1)\rceil}p^{2+k}.
$$
The [proof about actual sets of distinct points](../../proofs/Factors/TorusFiveInterleaveShift.lean) includes the example above and the period $2^{103}19^{13}$ at width $2^{50}\cdot19$.

## Counting below the first full height

Put $N=2^a$. At height $2^{a+h}$, if $K$ points form a cap with $2K>3N$, [the binary counting estimate](binary-counting.md) gives
$$
P_a(\lceil K/2\rceil)\le(h+1)N/2
$$
where $P_0(m)=\max(m-1,0)$ and $P_{a+1}(m)=\lfloor m/2\rfloor+2P_a(\lceil m/2\rceil)$. The inequality
$$
(a+1)m\le2P_a(m)+2^a
$$
follows by induction. At the step use $2\lfloor m/2\rfloor+2\lceil m/2\rceil=2m$ and $2\lceil m/2\rceil\ge m$. Consequently $(a+1)K\le2(h+2)N$. For $h=a-2$ the conclusion also holds below the cutoff $2K\le3N$ because $a\ge3$. Thus [the final height below the binary threshold](../../proofs/Factors/TorusFiveInterleaveDensity.lean) satisfies
$$
(a+1)\tau(2^a,2^{2a-2})\le2a\,2^a .
$$

## Testing the remaining heights

The finite period test and product construction originate with [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf). Use the [amplification test](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusAmplify.lean). More generally take $a\ge1$, $k\ge\lceil\log_2 p\rceil$ and any $j\ge0$ such that $\tau(2^a,2^j)\le p^{k+1}$. Then
$$
v_p(L(2^a p))\le k+2
\quad\Longleftrightarrow\quad
\tau(2^a p,2^i p^{2+k})=p\,\tau(2^a,2^i)
\quad\text{for every }j<i<2a-1.
$$
At the low end $i\le j$, the usual product construction has enough labels. At the high end $i\ge 2a-1$, [interleaving](interleaving.md) supplies a full configuration even at $i=2a-1$. This removes that last test for every $k$ in the stated range.

Under the numerical hypothesis at the start of the note, take $j=2a-2$. The interval of tests is empty. See [the general equivalence and its consequence](../../proofs/Factors/TorusFiveInterleaveSave.lean). For the binary exponent use the earlier bound and multiply the two powers. All prime factors of the least period divide the width.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
