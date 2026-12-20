# A linear bound on the separation of primes

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

This note extends [v1.2.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.2.0). It makes no claim of priority.

Let $\tau(m,n)$ be the largest size of a set of grid points with no three on one wraparound line. For $m>1$, let $L(m)$ be the smallest positive shift of the height that preserves this maximum at every height $n\ge1$.

## Result

Let $q,p$ be primes and $a\ge1$. Suppose $p>2q^a$ and either $q=2,\ p\ge29$ or $p\ge20q-4$. Then

$$
\boxed{L(q^ap)=L(q^a)\,q^{\lceil\log_q(p+1)\rceil-1}p^2.}
$$

The [Lean proof](../TorusLinearPrime.lean) gives exactly the positive multiples of this number as periods. In words, multiply the period at width $q^a$ by the square of $p$ and by the largest power of $q$ strictly below $p+1$.

The bound $p\ge20q-4$ improves the [quadratic bound](derivations/wider-range.md). For width $27p$ the smallest prime meeting both inequalities is now 59. Here [the width-27 construction](ternary.md) gives $L(27)=2187$. Since $27<60\le81$ the resulting period is $2187\cdot27\cdot59^2=205{,}549{,}569$.

| Width | Factors | Least period |
| ---: | --- | ---: |
| 531 | $3^2\cdot59$ | 22,838,841 |
| 1,593 | $3^3\cdot59$ | 205,549,569 |
| 2,425 | $5^2\cdot97$ | 735,078,125 |
| 6,713 | $7^2\cdot137$ | 15,457,078,567 |
| 10,511 | $23\cdot457$ | 2,541,065,783 |
| 30,371 | $11^2\cdot251$ | 1,227,711,260,171 |
| 237,013 | $7^3\cdot691$ | 134,876,564,367,769 |

The [examples](../TorusLinearCases.lean) use $L(q)=q^2$ for odd primes, a direct consequence of [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2), along with the prime-square and prime-cube results.

## What changes in the proof

Write $P=p+1$. As in the [induction on the power](derivations/repeated-prime.md), the $q$ groups of rows have ovals $S_r$ of size $P$ in the affine plane over the field of $p$ elements. Each tag $(r,z)$ consists of a group and a point $z\in S_r$. The aim is to prove that all the ovals coincide. Suppose that two are different.

**Discard only the points common to every oval.** Distinct ovals have at most four points in common by the [intersection theorem](../TorusOverlap.lean). Each group retains at least $P-4$ tags. More precisely, whenever $S_u\ne S_r$, at least $P-4$ tags of group $u$ are outside $S_r$ and every such tag is retained. A point on several ovals can still be useful as long as it is missing from some oval. See [the retained sets](../TorusLinearRows.lean).

Suppose all retained occurrences agree in the first few vertical digits, beginning with zero digits. By the [division argument](../TorusRepeatDigit.lean), all copies of a retained tag have a common next digit $d$. For any slope $c$ over the field of $q$ elements, partition the retained tags by $r-cd$. Each part has at most $P$ tags. When it has at least three, its plane points are distinct and form an arc by the [tilted partition argument](../TorusRepeatTilt.lean).

A part of size $n$ containing a point outside $S_r$ contains at most $B(n)=2(P-n)+4$ tags of group $r$. The total deficit of the $q$ parts is at most $4q$, so $B(n)\le8q+4$. By the [averaging lemma](../TorusAverage.lean) with loss four, there is a tag $j$ for which the sum of $B(n)$ over the parts containing $j$ at the $q-1$ nonzero slopes is at most $12(q-1)$.

Choose an oval $S_r$ missing the point of $j$. For any tag of group $r$ whose digit differs from $d_j$, a nonzero slope brings that tag into the part of $j$. At least

$$
P-4-12(q-1)>8q+4
$$

tags of group $r$ therefore have digit $d_j$. The strict inequality uses $p\ge20q-4$. A tag outside $S_r$ with any other digit would meet this entire collection in one part, contradicting the bound $8q+4$.

Now every group $u$ with $S_u\ne S_r$ has at least $P-4$ tags outside $S_r$, all with digit $d_j$. That group forces the same digit on every tag outside $S_u$. Every retained tag is missing from at least one oval, so this covers every retained tag. This is the [common digit lemma](../TorusLinearDigit.lean).

Iterating to the full height puts all retained occurrences on one local line. Their number contradicts the arc bound because $q(P-4)>P$. This proves [equality of the ovals at every power](../TorusLinearInduct.lean). The binary case uses the earlier two-group argument.

## Scope

Let $e$ be the exponent of $q$ in $L(q^a)$, and put $K=e+\lceil\log_q(p+1)\rceil-1$. The [sharp capacity for repeated labels](derivations/power-prime.md) now gives the [transition](../TorusLinearThreshold.lean)

$$
\tau(q^a p,q^k p)=q^a(p+1)\quad\Longleftrightarrow\quad k\ge K.
$$

This transition only needs the condition on $q$ and $p$. It holds even when $p\le 2q^a$. Under that weaker assumption the exponent of $q$ in the period lies in $\{K,K+1\}$ by the [mixed-width bounds](mixed-widths.md). The exact period formula above uses both inequalities.

The [prime-cube classification](all-prime-cubes.md) gives a closed expression when $a=3$. For primes $p>2q^3$ the range condition is automatic at $q\ge3$. At $q=3$, $p>54$ excludes 55 since it is composite. At $q\ge4$, $2q^3\ge32q$. For $q=2$ retain the condition $p\ge29$. With $e(2)=5$, $e(5)=8$ and $e(q)=7$ for all other primes, the [formal corollary](../TorusFiveCubeProduct.lean) gives

$$
L(q^3 p)=q^{e(q)+\lceil\log_q(p+1)\rceil-1}p^2.
$$

For example, at $q=5,p=251$ the period is $5^{11}\cdot251^2=3{,}076{,}220{,}703{,}125$. The additional factor of five at width 125 remains present at this mixed width.

For arbitrary $a$ the result still requires the value at the prime power $q^a$. A simple expression for all widths remains open in this project.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../LICENSE).
