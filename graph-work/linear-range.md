# A linear bound on the separation of primes

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

This note extends [v1.3.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.3.0). It makes no claim of priority.

Let $\tau(m,n)$ be the largest size of a set of grid points with no three on one wraparound line. For $m>1$, let $L(m)$ be the smallest positive shift of the height that preserves this maximum at every height $n\ge1$.

## Result

Let $q,p$ be primes and $a\ge1$. Suppose $p>2q^a$ and either $q=2,\ p\ge17$ or $p\ge12q+4$. Then

$$
\boxed{L(q^ap)=L(q^a)\,q^{\lceil\log_q(p+1)\rceil-1}p^2.}
$$

The [Lean proof](../TorusLinearPrime.lean) gives exactly the positive multiples of this number as periods. In words, multiply the period at width $q^a$ by the square of $p$ and by the largest power of $q$ strictly below $p+1$.

The [previous proof](https://github.com/Rod-Amaral/torus-periods/blob/v1.3.0/graph-work/linear-range.md) required $p\ge20q-4$ or the special case $q=2,\ p\ge29$. With $q=3$ we can now start at $p=41$ for $a=1,2$. With $q=7$ and $a=2$, the size condition $p>98$ suffices. For example, $L(49)=7^5$ and $7^2<102\le7^3$, so $L(49\cdot101)=7^7\cdot101^2=8{,}400{,}962{,}143$.

| Width | Factors | Least period |
| ---: | --- | ---: |
| 68 | $2^2\cdot17$ | 36,992 |
| 123 | $3\cdot41$ | 408,483 |
| 184 | $2^3\cdot23$ | 270,848 |
| 369 | $3^2\cdot41$ | 11,029,041 |
| 4,949 | $7^2\cdot101$ | 8,400,962,143 |
| 531 | $3^2\cdot59$ | 22,838,841 |
| 1,593 | $3^3\cdot59$ | 205,549,569 |
| 2,425 | $5^2\cdot97$ | 735,078,125 |
| 6,713 | $7^2\cdot137$ | 15,457,078,567 |
| 10,511 | $23\cdot457$ | 2,541,065,783 |
| 30,371 | $11^2\cdot251$ | 1,227,711,260,171 |
| 237,013 | $7^3\cdot691$ | 134,876,564,367,769 |

The [new examples](../TorusFivePeakWidths.lean) and [earlier examples](../TorusLinearCases.lean) use $L(q)=q^2$ for odd primes, a direct consequence of [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2), along with the prime-square and prime-cube results.

## How the geometric count works

Write $P=p+1$. As in the [induction on the power](derivations/repeated-prime.md), the $q$ groups of rows have ovals $S_r$ of size $P$ in the affine plane over the field of $p$ elements. Each tag $(r,z)$ consists of a group and a point $z\in S_r$. The aim is to prove that all the ovals coincide. Suppose that two are different.

**Discard only the points common to every oval.** Distinct ovals have at most four points in common by the [intersection theorem](../TorusOverlap.lean). Each group retains at least $P-4$ tags. More precisely, whenever $S_u\ne S_r$, at least $P-4$ tags of group $u$ are outside $S_r$ and every such tag is retained. A point on several ovals can still be useful as long as it is missing from some oval. See [the retained sets](../TorusLinearRows.lean).

Suppose all retained occurrences agree in the first few vertical digits, beginning with zero digits. By the [division argument](../TorusRepeatDigit.lean), all copies of a retained tag have a common next digit $d$. For any slope $c$ over the field of $q$ elements, partition the retained tags by $r-cd$. Each part has at most $P$ tags. When it has at least three, its plane points are distinct and form an arc by the [tilted partition argument](../TorusRepeatTilt.lean).

### Count through a largest group

Assume first that $p\ge12q+4$. Group tags by their row $r$ and next digit $z$. Choose a largest group, of size $A$, and put $N=q-1$. For each nonzero $c$ consider the part indexed by $r-cz$, containing this entire group. If it has $P-D_c$ entries call $D_c$ its deficit.

The key [estimate on the sum of deficits](../TorusFiveBeams.lean) is

$$
\sum_{c\ne0}D_c\le 4N.
$$

Indeed each of the $N$ other rows contributes at least $P-4-A$ tags of digit different from $z$. Each of these meets our group in a part at a unique nonzero slope, obtained by solving $u-cd=r-cz$. The total size of the parts is therefore at least $NA+N(P-4-A)=N(P-4)$.

Choose a row $u$ whose oval is different from $S_r$. Such a row exists under our assumption. Let $B_c$ count the tags in our part that come from $u$ and have plane point outside $S_r$. Only one digit of row $u$ contributes at each slope, so $B_c\le A$. At least $P-4$ tags of $u$ are outside $S_r$ and at most $A$ of those have digit $z$. Thus

$$
P\le A+4+\sum_{c\ne0} B_c.
$$

At each of the $T$ slopes with $B_c>0$ the [intersection theorem](../TorusOverlap.lean) yields $A\le 2D_c+4$, since the part includes a point outside $S_r$. For a part of size at most two this inequality holds directly. Counting just our two groups gives $A+B_c+D_c\le P$. Consequently, for $U=\sum B_c$,

$$
U\le TA,\qquad TA\le8N+4T,\qquad 3TA+2U\le T(2P+4).
$$

### Why the group fills nearly the whole row

We have $P>12N+16$. If $T=1$, the last inequality together with $P\le A+4+U$ gives $A\le12$. Then $P\le 2A+4\le28$, impossible since $N\ge1$. If $2\le T\le N$, the first two inequalities force $A>4N+12-4T$. Multiplication by $T$ gives a contradiction because

$$
T(4N+12-4T)-(8N+4T)=4(T-2)(N-T)\ge0.
$$

Thus $T=0$ and $A\ge P-4$. The [arithmetic lemma](../TorusFiveConcentration.lean) proves this calculation and the [geometric lemma](../TorusFiveMajor.lean) supplies its hypotheses.

The total deficit across the $q$ parts of any tilt is at most $4q$. Since $P-4>8q+4$, a part containing the largest group cannot include an outside point. Every retained tag outside $S_r$ must therefore have digit $z$. Each distinct oval $S_u$ now has at least $P-4$ tags of that same digit. Applying the same argument to each such oval covers every retained tag, because each one is missing from some oval. This proves [agreement on the next digit](../TorusFivePeakDigit.lean).

### The three extra binary primes

At $q=2$ and $p=17,19,23$ the [twice-prime proof](twice-prime.md) gives a separate route. In a tilted part, three different collinear plane points are forbidden. Hence if two private points from one oval have the same bit and their line contains a private point of the other oval, the third bit must agree. The [repeated-row argument](../TorusFiveRepeatRows.lean) proves this even when each point has many occurrences. The [finite incidence checks](../TorusFiveRepeatFixed.lean) and the overlap bound force a constant bit for all private points. The proof at 29 and above is already covered by $p\ge12q+4$.

In both arguments, iteration to the full height puts all retained occurrences on one local line. Their number contradicts the arc bound because $q(P-4)>P$. This proves [equality of the ovals at every power](../TorusLinearInduct.lean).

## Scope

Let $e$ be the exponent of $q$ in $L(q^a)$, and put $K=e+\lceil\log_q(p+1)\rceil-1$. The [sharp capacity for repeated labels](derivations/power-prime.md) now gives the [transition](../TorusLinearThreshold.lean)

$$
\tau(q^a p,q^k p)=q^a(p+1)\quad\Longleftrightarrow\quad k\ge K.
$$

This transition only needs the condition on $q$ and $p$. It holds even when $p\le 2q^a$. Under that weaker assumption the exponent of $q$ in the period lies in $\{K,K+1\}$ by the [mixed-width bounds](mixed-widths.md). The exact period formula above uses both inequalities.

The [prime-cube classification](all-prime-cubes.md) gives a closed expression when $a=3$. For primes $p>2q^3$ the range condition is automatic. At $q=2$ we have $p>16$, and for $q\ge3$ we have $2q^3\ge18q\ge12q+4$. With $e(2)=5$, $e(5)=8$ and $e(q)=7$ for all other primes, the [formal corollary](../TorusFiveCubeProduct.lean) gives

$$
L(q^3 p)=q^{e(q)+\lceil\log_q(p+1)\rceil-1}p^2.
$$

For example, at $q=5,p=251$ the period is $5^{11}\cdot251^2=3{,}076{,}220{,}703{,}125$. The additional factor of five at width 125 remains present at this mixed width.

For $q\ge7$ and $a\ge2$ we have $2q^a\ge14q\ge12q+4$, so [the size condition alone suffices](../TorusFivePeakWidths.lean). For arbitrary $a$ the result still requires the value at the prime power $q^a$. A simple expression for all widths remains open in this project.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../LICENSE).
