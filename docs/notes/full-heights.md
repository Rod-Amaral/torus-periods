# Reaching full size at every width

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

For an integer $m>1$ set
$$
K(m)=\max\left(27,\;4\lceil\log_2\lceil\log_2 m\rceil\rceil+18\right).
$$
For **every positive multiple $n$ of $m^{K(m)}$**, the maximum size of a set of points on the $m$ by $n$ torus with no three on the image of one integer line is
$$
\boxed{\tau(m,n)=2m.}
$$
See [the Lean statements](../../proofs/Factors/TorusFiveGlobalAll.lean) for the numerical maximum and the actual sets. Two points per column is the upper bound. This gives a sufficient exponent of order $\log\log m$ with no restriction on the prime divisors. At many widths a much smaller exponent suffices. The least period of the sequence of maxima can depend on the values at heights where fewer than $2m$ points fit. This theorem leaves that problem open.

## Why two different digit systems help

Use the [binary construction](packing.md) when $m$ is even. For odd $m$ write $m=q^a r$ with $q$ an odd prime, $a\ge1$, and $r$ coprime to $q$. The [earlier construction](odd-blocks.md) first paid $8\lceil\log_2 q\rceil$ digits on the $r$ grid to establish enough common digits for an integer determinant argument. Combined with the general period bound this already gives [an exponent of order square root of the logarithm](../../proofs/Factors/TorusFiveGlobalSize.lean). Here we replace that initial step.

Index the points as before by $(e,x,j)$ with $e=0,1$, $0\le x<q^a$, $0\le j<r$. Put $h_0=0$ and $h_{i+1}=h_i+\max(1,\lfloor h_i/2\rfloor)$. Take $k$ minimal with $h_k\ge4\lceil\log_2(q^8)\rceil$ and set $d=\lfloor h_k/2\rfloor$. Then
$$
q^{16}\le2^d,\qquad 2^{d+1}\le q^{26}.
$$
* On the $q$ grid use the original column $x$. Reserve the first 26 height digits for the integer $e+2(j\bmod 2^d)$. Follow it by the same $3a-2$ digits as in the previous odd construction after its initial $e$.
* On the $r$ grid use column $j$ and first height digit $e$. Write $j=\sum j_i 2^i$ in binary. Form $U=6\sum j_i4^i$. Use $k$ base-$r$ digits, one per block of bits of $U$ at positions $h_i$ through $h_{i+1}-1$, taken as an integer with the lowest bit first. Follow them with one digit for the entire four-position block $V$ of [the odd construction](odd-blocks.md), starting at position zero. Continue with the usual enlarging blocks beginning at position four. When $r=1$ the second grid can be omitted.

The [distinct-index argument](../../proofs/Factors/TorusFiveGlobalJoin.lean) works in three steps.

1. For a collinear triple, two matching $e$ and a third different one force equal columns $j$ on the matching pair by the determinant modulo $r$. Whenever a pair agrees in $e,j$, the third must agree in the entire initial 26-digit integer on the $q$ grid. Indeed, agreement of $i$ low $x$ digits of this pair gives agreement of at least $26+i$ height digits. If the third had a differing prefix, the line equation would successively force every $x$ digit of the pair to agree, contradicting distinctness. This is the [matching lemma](../../proofs/Factors/TorusFiveGlobalMark.lean). Thus all $e$ agree. A repeated $j$ already forces all three $j$ to agree modulo $2^d$.
2. With three distinct $j$, the binary block test applies even with the binary horizontal input fixed to zero. Formally we use a width-one auxiliary grid on which the line equation is automatic. The proof of [the stream lemma](../../proofs/Factors/TorusFiveGlobalStream.lean) reads all $h_k$ low bits and strips these digits, preserving the line equation on the remaining heights. A repeated $j$ gives the same bit agreement directly, by step 1. Thus in either case the three $j$ agree modulo $2^d$ and the $q$ grid's common prefix can be removed.
3. For the new four-position digit $V$, the determinant of $(j,V)$ is divisible by $2^d$ and by $r$. The numbers are coprime since $r$ is odd. Its absolute value is less than $2^d r$ since $0\le V<q^{16}\le 2^d$. It vanishes as an integer. Now the [first four positions](../../proofs/Factors/TorusFiveGlobalNext.lean) agree in both coordinates by the two parabola tests. The remaining blocks work exactly as in the odd construction, until the three indices would have to coincide.

The [resulting height](../../proofs/Factors/TorusFiveGlobalFinish.lean) is
$$
q^{26+3a-2}\, r^{k+2+4\lceil\log_2\lceil\log_q r\rceil\rceil},
$$
where the last logarithmic term is taken as zero at $r=1$. The exponent of $q$ is at most $27a$. The growth of $h_i$ gives [the bound](../../proofs/Factors/TorusFiveGlobalSelect.lean) $k\le2\lceil\log_2\lceil\log_2 q\rceil\rceil+10$. To control both terms together put $C=\lceil\log_2 q\rceil$, $J=\lceil\log_q r\rceil$, $B=\lceil\log_2 m\rceil$. For $r>1$,
$$
2^{(C-1)J}\le q^J\le qr\le m,\quad CJ\le 2B,
\quad 2^{\lceil\log_2 C\rceil+\lceil\log_2 J\rceil}\le 4CJ\le 8B .
$$
Also $J\le B$. This yields [the stated exponent](../../proofs/Factors/TorusFiveGlobalCost.lean). Finally one uses monotonicity under divisibility of the height. The basic product construction and finite period test are due to [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf).

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
