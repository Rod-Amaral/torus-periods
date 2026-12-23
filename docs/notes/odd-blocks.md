# A construction for odd prime factors at all powers

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $q$ be an odd prime, $a\ge1$, $r\ge1$, $\gcd(q,r)=1$. On the $q^a r$ by $m$ torus, the largest possible number of points with no three on an integer line reduced to the torus is at most $2q^a r$. The following height is sufficient for equality.

Take $t=\lceil\log_2 q\rceil$ and let $k_0=4$, $k_{i+1}=k_i+\lfloor k_i/4\rfloor$. For any $n$ such that $r\le q^{k_n}$,
$$
\boxed{q^{3a-1}r^{8t+n+1}\mid m
\quad\Longrightarrow\quad
\tau(q^a r,m)=2q^a r.}
$$
This holds for positive $m$, including when $r$ is composite. The [construction and set theorem](../../proofs/Factors/TorusFiveJointFull.lean) require no order condition on $q$ or the prime factors of $r$.

For fixed $q$ the exponent on $r$ can be taken to be $O(\log\log r)$ uniformly in $a$. Indeed $k_{i+4}\ge 2k_i$, so for $r>1$ one may take $n=4\lceil\log_2\lceil\log_q r\rceil\rceil$. For $r=1$ take $n=0$. See the [formal growth bound](../../proofs/Factors/TorusFiveJointRate.lean). The companion [binary construction](packing.md) works at the sharp binary height. The exponent $3a-1$ here need not be sharp. Neither the smallest full height nor a least period for unrestricted widths follows from this sufficient condition.

## Two projections with different digit orders

Index the points by $(e,x,j)$ with $e=0,1$, $0\le x<q^a$ and $0\le j<r$. Write $x_i,j_i$ for their base-$q$ digits from the units place and $d(u)=(u^2\bmod q)+qu$. On the prime-power grid use
$$
\left(x,\ e+q\sum_{i=0}^{a-1}q^{3i}(d(x_i)+q^2j_i)\right).
$$
The digits of the sum repeat in the order $x_i^2\bmod q,x_i,j_i$. This inserts the second coordinate into the gap in the [earlier prime-power construction](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusDigits.lean). The original labeled product and finite period arguments are due to [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf).

On the $r$ grid the column is $j$. For $r>1$ the first base-$r$ height digit is $e$. For $i=0,1,2,3$ use the next $2t$ digits for the $t$ binary digits of $x_i$ followed by those of $j_i$, in order from the low bit. Each bit occupies one base-$r$ digit. Now start with $k=4$ and repeat $n$ times. Set $b=\lfloor k/4\rfloor$, use the next single base-$r$ digit for the integer
$$
V=\sum_{i=0}^{b-1}q^{4i}(x_{k+i}+q\,d(j_{k+i})),
$$
and increase $k$ by $b$. Inside this integer the order of the four base-$q$ digits is $x_{k+i},j_{k+i}^2\bmod q,j_{k+i},0$. If some block starts after $q^k\ge r$ one may stop there and pad the remaining height by zeros. Otherwise $0\le V<q^{4b}\le q^k<r$. For $r=1$ the second grid can be ignored. Combine the two projections by the Chinese remainder theorem.

## Why the leading bits work

On a line, if the three $e$ values differ, the two matching ones have the same $j$ by the determinant modulo $r$. Their $x$ values must differ. If they agree through $s$ base-$q$ digits the difference of the first heights is divisible by $q^{3s+1}$. A third point with different $e$ has a unit vertical difference. The [line calculation](../../proofs/Factors/TorusFiveJointMarks.lean) then forces agreement of every digit of the two $x$ values, impossible.

Remove the common $e$. If three $x_0$ are distinct, the first projection gives a line through three points on the parabola $y=x^2$ over the field of order $q$, impossible. If two indices share $j$ and $x_0$, the third has to share both $x_0$ and $j_0$. This follows from the step in the next section with identical $j$ in the close pair.

In particular, when two $j$ values agree, the third $x_0$ is one of their two $x_0$ values. Thus, if the three next bits differ, the two with a matching bit are forced to share $j$ by the second determinant. That makes the third bit match too. After all bits of $x_0$ agree, the same argument applies to $j_0$. Remove the common digits and repeat. See [the bit test](../../proofs/Factors/TorusFiveJointBinary.lean) and [the four steps](../../proofs/Factors/TorusFiveJointPrefix.lean).

## Why a packed digit works

Suppose a common prefix of $k$ digits of each coordinate is known. Write $X,J$ for the remaining parts of $x,j$. The prime-power grid can be reduced to the same form by removing the common prefixes and three output digits per position. Once the first coordinate is exhausted it vanishes. All original $j$ differences are $q^k$ times the corresponding differences in $J$.

The determinant of the three integer pairs $(j,V)$ is divisible by both $r$ and $q^k$. Its absolute value is strictly less than $rq^k$ by the rectangle area bound. The [integer equation](../../proofs/Factors/TorusFiveJointLimit.lean) follows, and division gives collinearity of $(J,V)$ over the integers. This forces the next $b$ digits to agree in both coordinates, as follows.

* Three distinct residues of $X$ are impossible by the first parabola. If two agree and the third differs, the integer equation forces the two matching $X$ values to have matching $J$ residues as well, since $V\equiv X\pmod q$.
* If all $X$ residues agree, subtract that residue from $V$ and divide by $q$. The leading digit is now $J^2\bmod q$, so three distinct $J$ residues are impossible by the second parabola. See [the two field arguments](../../proofs/Factors/TorusFiveJointConic.lean).
* In either case, suppose two distinct points agree in both residues and the third differs. If the pair agrees for $i\ge1$ digits of both coordinates, their first height difference after removing $e$ is divisible by $q^{3i}$ and their $V$ difference by $q^{4i}$, even if the block has ended. The far $V$ difference has order at most two, by the first three digits of $V$. The integer equation gains one further digit in $J$. In the first projection, if the third $X$ residue differs, the far vertical difference has order at most one. Otherwise its order is at most two and the far horizontal difference is divisible by $q$. Either way, $3i\ge i+2$ suffices for the determinant of lifted differences to gain a digit in $X$ until that coordinate is exhausted. This is the [simultaneous divisibility step](../../proofs/Factors/TorusFiveJointRaise.lean). It would force the original pair to coincide. With identical $J$ on the pair, no second equation is needed.
* All three therefore agree in both residues. Divide and repeat by the [one-position reduction](../../proofs/Factors/TorusFiveJointStep.lean). The [block theorem](../../proofs/Factors/TorusFiveJointBoard.lean) follows by induction.

After all the blocks, all three $j$ agree. The second determinant now vanishes at every precision, so the block theorem forces the $x$ values to coincide as well. This contradicts distinct indices. The [iteration](../../proofs/Factors/TorusFiveJointRun.lean) and [final proof](../../proofs/Factors/TorusFiveJointClear.lean) implement this argument.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
