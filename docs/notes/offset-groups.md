# Three groups with unequal digit agreement

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

[The first three-group theorem](three-groups.md) handled three different residues. In the new result, **two groups may agree for any number of extra digits**. The rule is exact for the auxiliary problem about lines of the form $v=tu+c$. On the original torus it gives a sufficient test for decomposing a configuration.

## The exact rule

Fix a prime $p$, $k\ge1$ and an offset $h\ge1$. The points have integer coordinates $(u,v)$ and belong to three groups of positive sizes $A,B,C$.

* In the first group $p\nmid u$.
* In the second group $u=0\bmod p^{h+1}$.
* In the third group $u=\delta p^h\bmod p^{h+1}$, with the same nonzero digit $\delta$ throughout.

The last two conditions refer to the integer representatives even when $h\ge k$. Require each graph $v=tu+c\bmod p^k$ to contain at most two indices. Higher digits of $u$ are free.

Such groups exist **if and only if** $A\le p^k$ and some $0\le e<k$ satisfies
$$
\boxed{\left\lceil A/p^{h+e}\right\rceil+
       \left\lceil B/p^e\right\rceil+
       \left\lceil C/p^e\right\rceil\le p^{k-e}+1.}
$$
See [the exact theorem](../../proofs/Lifts/TorusFiveArborOffsetExact.lean). It allows $p=2$. For $h=0$ use [the earlier theorem](../../proofs/Geometry/TorusFiveArborWordExact.lean) for three distinct residues at odd primes. The condition $A\le p^k$ is then automatic.

For $p=3,k=2$ these are [checked boundary cases](../../proofs/Lifts/TorusFiveArborOffsetEqual.lean).

| Offset | Three sizes | Possible |
|---:|---|---|
| 1 | 6, 4, 4 | Yes |
| 1 | 7, 4, 4 | No |
| 1 | 4, 4, 5 | No |
| 2 | 9, 4, 5 | Yes |

## A closed expression for equal groups

Put $M=p^h$, $r=\min(k,1+h\,v_2(p-1))$, where $v_2$ counts factors of two. For $h\ge1$ the largest common group size is
$$
\boxed{p^{k-r}\left\lfloor\frac{M(p^r+1)}{2M+1}\right\rfloor.}
$$

To see why two enters the answer, write $D=2M+1$. At a fixed scale $j=k-e$ the candidate is $p^{k-j}$ times the nearest integer to $Mp^j/D$. While rounding goes down, passing to any finer scale cannot reduce the candidate. Once rounding goes up, no finer scale can improve it. These [two comparisons](../../proofs/Lifts/TorusFiveArborOffsetRound.lean) follow by multiplying the rounded integer by a power of $p$ and using monotonicity of rounding.

Let $R_j=p^j\bmod D$. Odd $R_j$ gives downward rounding, and positive even $R_j$ gives upward rounding. For odd $R_j$ we have
$$
R_{j+h}=(D-R_j)/2,\qquad
3R_{j+h}-D=-(3R_j-D)/2.
$$
Write $v=v_2(p-1)$. For $1\le j\le h$, $3R_j-D=3(p^j-1)-2(p^h-1)$ is divisible by $2^v$. At $j=1$ the valuation is exactly $v$. Iterating the identity proves that every $R_j$ through $vh$ is odd, and $R_{vh+1}$ is positive even. This includes $p=2$, when $v=0$. Lean verifies [the walk through the remainders](../../proofs/Lifts/TorusFiveArborOffsetWalk.lean), [the optimum](../../proofs/Lifts/TorusFiveArborOffsetOpt.lean) and [the final equivalence](../../proofs/Lifts/TorusFiveArborOffsetEqual.lean).

## Why the unequal rule is sharp

For necessity, fix a point in the second group. Every point in the first gives a distinct slope to it, so $A\le p^k$. For the rounding test we adapt [the vector compression argument](three-groups.md). For the first $h$ digits we keep the whole first group and sort the other two by the next digit of the intercept. Subsequently we follow the line through $\ell$ digits in the first group and $\ell+h$ in the other two. One new slope digit and one new intercept digit give a zero-sum test on three digit labels. This works even when the coordinates within a group vary. The first group counts with weight $\lceil A/p^h\rceil$, which is subadditive under splitting. At the final step the unused slope digits can meet any surviving point in the first group while preserving the other two. This yields [the inner induction](../../proofs/Lifts/TorusFiveArborOffsetInner.lean) and [the outer induction](../../proofs/Lifts/TorusFiveArborOffsetOuter.lean).

For sufficiency use $u=1,0,p^h$ in the three groups. A graph through one point in each would force
$$
v_C=(1-p^h)v_B+p^h v_A\bmod p^k.
$$
At a successful scale $e$, put $q=p^{k-e}$, $m=p^{\min(h,k-e)}$, $n=q/m$. Write
$$
T(j)=\lfloor j/n\rfloor+m(j\bmod n)\quad(0\le j<q).
$$
This is a permutation. If $T(y)=T(x)+ms\bmod q$, then $y\le x+s$. Indeed reducing modulo $m$ fixes the quotient by $n$, while the remainder can increase by at most $s$.

Number the points from zero within each group. Modulo $q$, assign $(1-p^h)v_B=T(\lfloor j/p^e\rfloor)$ and $v_C=T(q-1-\lfloor l/p^e\rfloor)$. Use the discarded $e$ digits to distinguish equal labels modulo $q$. The multiplier $1-p^h$ is invertible. In the first group rotate the last $\min(h+e,k)$ low digits into the high positions. This gives $p^h v_A=m\lfloor i/p^{h+e}\rfloor\bmod q$. The hypothetical graph now requires
$$
q-1-\lfloor l/p^e\rfloor\le\lfloor j/p^e\rfloor+\lfloor i/p^{h+e}\rfloor,
$$
contradicting the rounding inequality. See [the permutation](../../proofs/Lifts/TorusFiveArborOffsetTurn.lean), [the arithmetic obstruction](../../proofs/Lifts/TorusFiveArborOffsetAvoid.lean) and [the construction](../../proofs/Lifts/TorusFiveArborOffsetClear.lean).

## Consequences for decomposition

Start with a feasible graph $(x,pz(x))$ on width $p^{a+k}$. Group the inputs by their first $a$ digits, read from the least significant end. Select one output $w_i$ from each group $i$. For a pair of different groups define
$$
g_{ij}=v_p(w_i-w_j)-v_p(i-j).
$$
Suppose each gain is at most $d$. For any $g$ let $m_i(g)$ count the members whose output agrees with $w_i$ modulo $p^{a+g}$.

Only triples with all three gains equal to the same $g$ need attention. Order them as $x,y,l$ so the input orders are $b,b,b+h$ with $y,l$ the closest pair. Use the test above on $m_x(g),m_y(g),m_l(g)$. If **no such triple** satisfies the rounding inequality, the representatives give a repeatable block on width $p^a$ at height exponent $a+d+1$. This removes the earlier blanket restriction on pairs with the same initial input digit. See [the shape of a projected line](../../proofs/Lifts/TorusFiveArborOffsetShape.lean) and [the projection theorem](../../proofs/Lifts/TorusFiveArborOffsetBlock.lean).

There is a [mixed-width projection theorem](../../proofs/Lifts/TorusFiveArborOffsetCounts.lean) for groups constant in the complementary factor and separated representatives. One tests triples collinear in that factor, with the closest pair determined by the orders of the height differences. A [conditional period theorem](../../proofs/Lifts/TorusFiveArborOffsetPeriod.lean) applies to all tails once suitable grouped configurations exist at the required complementary heights.

At width 729 and exponent 14, suppose each of 81 groups of nine has at least four matches through eight digits, and the representatives have gains at most four. Then [some triple must pass the size test](../../proofs/Lifts/TorusFiveArborOffset729.lean) with $2\le g\le4$ and $h>0$. The closer pair has counts summing to at most nine. For $h=1$ these are both four and the third count is at most six. For a different cut, into 243 groups of three, representatives of gains at most six with no passing triple would prove $L(729)=3^{14}$. Existence of such a graph remains open.

The local construction enforces only the stated graph-line conditions. The original torus has other lines and links between overlapping triples. Establishing compatibility across the whole configuration is a separate problem.

[Lean dependency checks](../../proofs/Lifts/TorusFiveArborOffsetReview.lean) cover the main results. These are local incremental checks.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
