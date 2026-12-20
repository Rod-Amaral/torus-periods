# Reducing the separation required between the two primes

> **Research history.** This note records an earlier stage of intermediate results. Its progress statements describe that stage. For the final result see the [current mixed-width formula](../linear-range.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

In the [prime-power times prime theorem](repeated-prime.md) the condition $p>8q^3$ for odd $q$ can be replaced by

$$
p\ge(4q-2)^2.
$$

In particular the first eligible prime at $q=3$ drops from 223 to 101. For primes $q,p$, $a\ge1$, assume $p>2q^a$ and either $q=2,\ p\ge29$ or $p\ge(4q-2)^2$. The [formula](../../TorusWidePrime.lean) is

$$
L(q^a p)=L(q^a)\,q^{\lceil\log_q(p+1)\rceil-1}p^2 .
$$

At $q=2$ the earlier threshold of 29 still applies. The following [examples](../../TorusWideCases.lean) use the improvement for odd $q$.

| Width | Factors | Least period |
| --- | --- | ---: |
| 909 | $3^2\cdot101$ | 200,786,283 |
| 2,727 | $3^3\cdot101$ | 1,807,076,547 |
| 8,275 | $5^2\cdot331$ | 42,797,265,625 |
| 237,013 | $7^3\cdot691$ | 134,876,564,367,769 |

The [threshold at heights $q^k p$](../../TorusWideThreshold.lean) still holds without $p>2q^a$. For any $a$ the exponent of $q$ in the period at width $q^ap$ is then one of two consecutive integers, as in the preceding note. Even in the stated range the evaluation requires $L(q^a)$. The simple formula for unrestricted widths remains open.

## Counting tilted parts through a single point

Keep the notation for the $q$ groups in the [preceding proof](repeated-prime.md). Set $P=p+1$, $L_0=4(q-1)$ and $D=qL_0$. Suppose there are distinct group ovals. Retain the tags private to their own oval. There are at least $P-L_0$ retained tags in each group and at least $q(P-L_0)$ in total. Write $r$ for the group index of a tag, $d$ for its next vertical digit.

For any nonzero slope $c$ the parts given by $r-cd$ are arcs whenever they contain at least three tags. Each part has size $n\le P$, and $P-n\le D$. If it contains a tag outside the oval $A$, it contains at most

$$
B(n)=2(P-n)+4
$$

tags from $A$. This is precisely the [intersection theorem](../../TorusOverlap.lean) when $n\ge3$, and trivial for smaller parts.

Choose a retained tag uniformly. At a fixed slope, a part of size $n$ has probability proportional to $n$ of containing the chosen tag. Its expected deficit is at most the unweighted mean deficit, hence at most $L_0$. To see this without probability, put $N=P-L_0$. The inequality

$$
nB(n)+2Nn\le n(2L_0+4)+2N^2
$$

is equivalent to $2(n-N)^2\ge0$. Sum over the $q$ parts and use $\sum n\ge qN$. Now sum over the $q-1$ nonzero slopes. There exists a tag $j$ for which the sum of $B(n)$ over the parts containing $j$ is at most $(q-1)(2L_0+4)$. This is the [averaging lemma](../../TorusAverage.lean).

Take a group $r$ with an oval different from that of $j$. Every tag of this group with $d\ne d_j$ lies in one of those parts, at the slope determined by the two tags. In each such part, $j$ is external to the group oval. Thus at least

$$
P-L_0-(q-1)(2L_0+4)
$$

tags of $r$ have digit $d_j$. This quantity exceeds $2D+4$, because

$$
L_0+(q-1)(2L_0+4)+2D+4=(4q-2)^2 < P.
$$

No tag from a different oval can have another digit. Otherwise it would share a tilted part with all these tags, violating the intersection bound. In particular the entire retained group of $j$ has digit $d_j$. That group is also larger than $2D+4$, so the same argument forces all remaining tags to have that digit. See [the common digit lemma](../../TorusAverageDigit.lean).

The [group argument](../../TorusWideRows.lean) now applies this at every digit. The [induction](../../TorusWideInduct.lean) handles all powers of $q$. This argument makes no priority claim.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../../LICENSE).
