# Exact least periods at a prime power times a prime

> **Research history.** This note records an earlier stage of intermediate results. Its progress statements describe that stage. For the final result see the [current mixed-width formula](../linear-range.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

This note extends [v1.2.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.2.0). It includes [the width-27 construction](../ternary.md), [bounds for mixed widths](../mixed-widths.md) and [the first proof for widely separated factors](power-prime.md). It makes no claim of priority.

For width $m>1$, let $L(m)$ be the shortest positive shift that preserves the maximum number of points with no three on a wraparound line for every height starting at one. Take primes $q,p$ and $a\ge1$. Suppose $p>2q^a$ and either

- $q=2$ and $p\ge29$, or
- $q$ is odd and $p>8q^3$.

Then

$$
\boxed{L(q^a p)=L(q^a)\,q^{\lceil\log_q(p+1)\rceil-1}p^2.}
$$

In words, start with the period at the smaller width. Multiply by $p^2$ and by the largest power of $q$ strictly below $p+1$. The [formal theorem](../../TorusRepeatPrime.lean) gives all periods as positive multiples of that answer.

| Width | Factors | Least period |
| --- | --- | ---: |
| 116 | $4\cdot29$ | 107,648 |
| 232 | $8\cdot29$ | 430,592 |
| 2,007 | $9\cdot223$ | 978,815,907 |
| 6,021 | $27\cdot223$ | 8,809,343,163 |

Lean checks these [four evaluations](../../TorusRepeatCases.lean). For example, $3^4<224<3^5$ and $L(27)=2187$, so the last answer is $2187\cdot81\cdot223^2$.

The result gives an arithmetic formula whenever the prime-power factor is known. In particular $L(2^a)=2^{2a-1}$, $L(q^2)=q^5$ for odd primes, and $L(q^3)=q^7$ for $q=3$ or $q\ge7$. For $a=1$ the result specializes to the [earlier two-prime formula](../../TorusExact.lean). The odd-prime period $L(q)=q^2$ follows directly from [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2).

## Why the threshold depends on the prime

Write $w=q^a$, $e=v_q(L(w))$ and $K=e+\lceil\log_q(p+1)\rceil-1$. The [transition theorem](../../TorusRepeatThreshold.lean) is valid **even without $p>2w$**. It says

$$
\tau(wp,q^k p)=w(p+1)\quad\Longleftrightarrow\quad k\ge K.
$$

By the Chinese remainder theorem the torus here is the product of a local grid $w$ by $q^k$ and the affine plane over the field of $p$ elements. Each fixed horizontal residue of the local grid gives at most $p+1$ points. At equality the projections in each such row form an oval, a maximum set with no three collinear in the plane.

The main step proves that all $w$ rows have the same oval. The [first argument](power-prime.md) compared all $w$ ovals at once and assumed $p>8w^3$. The following induction compares only $q$ ovals at a time.

### Group the rows

With one row there is nothing to prove. At width $qW$ with $W$ a power of $q$, group the rows by their low digit $r$ modulo $q$. Within a group subtract $r$ and divide the horizontal coordinates by $q$. Any local line on the smaller grid lifts to a line on the original grid. The induction hypothesis gives a common oval $A_r$ within that group. Thus a pair $(r,z)$, where $z\in A_r$, occurs exactly $W$ times. Call this pair a tag.

Suppose two group ovals differ. Retain the tags whose plane point belongs to no different group oval. Each group loses at most $4(q-1)$ tags by the [intersection theorem](../../TorusOverlap.lean). Every retained tag still has all $W$ copies.

### Why copies cannot split

Suppose the vertical coordinates of all retained points agree modulo $m=q^j$, initially $m=1$. The next digit of each tag is common to its $W$ copies. To see this, work within one group. Divide horizontal differences by $q$ and vertical differences by $m$. Use vertical modulus $q^k$ for the quotient, which is sufficient because every such line lifts. Each group has at least three retained tags. Any line containing two copies of one tag and a third occurrence would give a forbidden triple, since the two equal plane projections are collinear with any third projection. Thus the [label counting argument](../../TorusPowerLabels.lean) applies. In particular the quotient vertical coordinates of a fixed tag agree modulo $q$. The case $W=1$ is immediate. See [the division lemma](../../TorusRepeatDigit.lean).

### Why the tilted groups remain arcs

Write $d$ for the common next digit of a tag. Partition the retained tags by $r-cd$ modulo $q$, for any $c$ modulo $q$. Consider a part of $t$ tags. Its $tW$ occurrences can be partitioned into $W$ finer parts by the value of

$$
x-c\lfloor y/m\rfloor\pmod{qW}.
$$

There are only $W$ possible values because the low digit is fixed. Each finer part lies on a single local line, with direction $(c,m)$. Some fine part has at least $t$ occurrences. If $t\ge3$, their plane projections are distinct and form an arc. As every projection belongs to the original $t$ tags, the fine part contains the entire projected set of those tags and has exactly $t$ points. Hence the coarse part also projects injectively to an arc. In all cases $t\le p+1$. See [the counting lemma](../../TorusRepeatSlice.lean) and [the tilted partition](../../TorusRepeatTilt.lean).

### Force equality of the next digit

For odd $q$, every coarse part has at least $p+1-4q(q-1)$ tags, by the total number discarded. Each lies on a single original oval by the [intersection argument](power-prime.md) applied with just $q$ groups. For $q=2$ the two rows retain equally many tags, at least $p-3$. A larger part therefore lies on one oval by the same intersection bound, since $24<p-3$. Its tags can only come from the corresponding group, so it takes that entire retained group. The other part takes the other group.

Consequently two retained tags from different ovals have the same next digit. Otherwise there is a $c$ in the field of $q$ elements making their tilted residues coincide. Comparison with a tag from another oval gives equality within each oval too. Repeating this argument forces all retained vertical coordinates to agree modulo $q^k$. That places more than $p+1$ points on a single local line, a contradiction. See [the group proof](../../TorusRepeatRows.lean) and [induction on the power](../../TorusRepeatInduct.lean).

The common oval supplies exactly $p+1$ labels, each appearing once in every row. The [sharp label capacity](../../TorusPowerLabels.lean) now gives the claimed transition. The final reduction from the transition to the least period uses $p>2w$ and the [three complementary heights](power-prime.md).

## What remains open

If the prime conditions hold but $p$ need not exceed $2q^a$, the exponent of $q$ in $L(q^ap)$ is either $K$ or $K+1$. The lower bound follows from the transition. The [transfer bound](../mixed-widths.md) gives the upper bound since $2p\le q^{1+\lceil\log_q(p+1)\rceil}$. The theorem [one_gap](../../TorusRepeatCases.lean) records this conclusion. A simple formula for arbitrary widths remains open in this project.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../../LICENSE).
