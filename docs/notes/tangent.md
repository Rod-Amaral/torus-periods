# Counting missing slopes at five and at general primes

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $m\ge0$. Consider a compatible graph $(x,5z(x))$ without three collinear points, with one point per column at width $5^{m+1}$ and height $5^{2(m+1)+c}$. Suppose $z$ is constant modulo $5^m$. As in [last-digit groups](last-groups.md), group $u<5^m$ consists of $u+5^m a$ for $0\le a<5$. Color a point by digit $m$ of $z$, with the units digit numbered 0.

Write $L$ for the number of groups with two outputs $z$ agreeing modulo $5^{2m+1}$ and $E$ for the number with only one color. The [Lean count and height bounds](../../proofs/Depth/TorusFiveArborTangentHeight.lean) give
$$5^m\le125L+625E.$$

* If $E=0$ then $5+4(m+1)<4\cdot5^{c+6}$.
* If $1250E\le5^m$ then $5+4(m+1)<8\cdot5^{c+6}$.

Both follow from the previous [rectangle estimate](../../proofs/Lifts/TorusFiveArborLastLimit.lean) once we count the long agreements. The result requires a common prefix and a bound on constant groups. It leaves the unrestricted least periods at powers of five open.

## Why losing just one direction is inconclusive

At any node of the input tree, let $S_i$ be the set of colors used in child $i\in\mathbb F_p$. A line through $(i,A)$ with $A\in S_i$ and nonzero slope $r$ is private if $A+r(j-i)\notin S_j$ for every $j\ne i$. Call the child marked if it has such a line.

The [five-row example](../../proofs/Depth/TorusFiveArborTangentExample.lean) has $S_0=S_1=\{0,2\}$ and $S_2=S_3=S_4=\{0,1\}$. Every row has a private line through color zero, with respective slopes $1,4,2,2,3$. This is a counterexample to the abstract unmarked-child rule at five. We make no assertion that these supports are realized by a feasible torus graph.

## An incidence inequality for every prime

If all $p$ children are marked then
$$2\sum_i |S_i|<p(p+1).$$

Choose one private line per child. A missing cell in row $j$ hit $u$ times accounts for $u(u-1)$ ordered collisions, at least $2(u-1)$. The row receives $p-1$ hits, all among $p-|S_j|$ missing cells. Thus there are at least $2(|S_j|-1)$ ordered collisions in the row. Each ordered pair of distinct chosen lines meets at most once. At least one pair is parallel, since the $p$ lines use only $p-1$ slopes. This proves the [strict inequality](../../proofs/Depth/TorusFiveArborTangentAverage.lean).

If each child uses at least two colors and one cell has $p-2$ private slopes, every other row uses exactly two colors. Each private line in such a row must have a different slope from all those $p-2$ lines. Indeed its $p-2$ hits in the remaining rows lie on distinct lines of the first family. Thus there is at most one available slope there. This is the [saturation argument](../../proofs/Depth/TorusFiveArborTangentTight.lean).

## What happens at a branch

The [selection argument](../../proofs/Depth/TorusFiveArborTangentRoute.lean) handles these possibilities at five.

1. If all children are unmarked, retain all of them. A counted pair in each child lifts by another digit, using the [single-pair argument](../../proofs/Lifts/TorusFiveArborLastGood.lean).
2. A child with one color consists entirely of exceptional groups. Its fraction $1/5$ accounts for the weight five placed on each such group.
3. If all children have at least two colors and one has exactly two, we can choose a two-color child with at most two private slopes per color, by saturation. At least three of the five points in each of its groups have one color. If the path below this child has no missing slope, their three pairs agree up to the penultimate required digit. Each pair that separates there needs a private slope at the parent. Since all three pairs meet one another at endpoints and each uses the full directional capacity there, the three slopes would have to be distinct. The [triangle argument](../../proofs/Depth/TorusFiveArborTangentTriangle.lean) forces one long agreement. Within a two-color subtree [the unblocked count](../../proofs/Depth/TorusFiveArborTangentBinary.lean) pays for an entire subtree, with the same weight five for exceptions.
4. Otherwise, when some child is marked and every child uses at least three colors, there is an unmarked child using strictly fewer colors than the parent. To see this, write $k$ for the parent palette size. A private line forces at least $k-1$ other children to omit a parent color. Suppose every child with fewer colors is marked. Then $k\ge4$. Choose such a child $i$ and use a private line there to find at least $k-1$ more such children. By the strict incidence inequality there is an unmarked child $h$ with all $k$ colors. Project the other marked lines onto rows $h,i$. Each must land in a pair of missing cells, and the pair determines the line. There are at most $(5-k)(5-3)\le2$ pairs for at least three lines, a contradiction. See [the two-row bound](../../proofs/Depth/TorusFiveArborTangentHoles.lean).

In cases 3 and 4 we can pay a factor of five by reducing the number of colors. The [induction](../../proofs/Depth/TorusFiveArborTangentReduction.lean) uses at most three such factors. It proves $5^m\le5^b(L+5E)$ whenever at most $b+2$ colors occur.

The [targeted checks](../../checks/targeted/TorusFiveArborTangentCheck.lean.txt) are listed in [the axiom log](../../checks/targeted/tangent-axioms.txt).
