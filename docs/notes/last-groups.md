# Last-digit groups and a growing height bound

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> For the later criterion without a decomposition assumption, see [Choosing the last digit](ternary-extension.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write the width as $p^{m+1}$ for an odd prime $p$. Consider a compatible graph $(x,pz(x))$ without a collinear triple at height $p^{2(m+1)+c}$, $c\ge0$. The input group at $u<p^m$ consists of $u+p^m i$ for $0\le i<p$. Its colors are the values of digit $m$ of $z$ on these inputs, with digit 0 the units digit.

Assume all outputs $z$ agree modulo $p^m$. We have the following necessary bounds.

| Further hypothesis | Conclusion |
|---|---|
| Two different colors each occur in every group | $p+(m+1)(p-1)<4p^{c+3}$ |
| $p=3$, every group has at least two colors | $3+2(m+1)<12\cdot3^{c+3}$ |
| $p=3$, at most $1/36$ of the groups have just one color | $3+2(m+1)<16\cdot3^{c+3}$ |

In particular for these families $c$ grows at least logarithmically in $m$ at fixed $p$. The first result is [common](../../proofs/Lifts/TorusFiveArborLastCommon.lean), the others are [varies and exceptions](../../proofs/Lifts/TorusFiveArborLastThird.lean). These restrictions concern a class of graphs. They give no unconditional growing lower bound on $h_{m+1}-2(m+1)$.

A [subsequent count](prefix-height.md) removes every color restriction at powers of three, with a larger constant in the height bound.

## Allowing many exceptional groups

At $p=3$, write $m=k+a$ with $k,a\ge0$. Fix any $a$ low input digits. Of the $3^k$ last-digit groups in that block, suppose **just one or more** uses two colors, for every block. Then

$3+2(m+1)<12\cdot3^{k+c+3}.$

This [block estimate](../../proofs/Lifts/TorusFiveArborLastBlocks.lean) allows $3^k-1$ exceptions in every block of $3^k$ groups. With blocks of nine, for instance, eight of the nine can be exceptional. The location condition matters.

In fact [at least $3^a/3$ groups](../../proofs/Lifts/TorusFiveArborLastEnough.lean) contain a pair agreeing through $2m+1$ output digits. Stop the tree argument below when $k$ digits remain. Each remaining block supplies one pair by the [unconditional pair theorem](ternary-squares.md). Each unmarked step back up the tree adds another required digit by [carry](../../proofs/Lifts/TorusFiveArborLastCarry.lean). If a branch is blocked at a node, some other unmarked branch omits a color, which rules out all further blocks down to the stopping depth in that branch.

## How long agreements are scarce

Take $S$ containing at most one input per group. Suppose every $x$ in $S$ has another member $y$ of its own group with $z(x)\equiv z(y)\pmod{p^{2m}}$. For each pair, the input difference has order $m$. Put it into a direction at level $m+i$ where $0\le i\le c$, using the first nonzero digit of the normalized slope, or direction zero at the last level if necessary. Its contribution is $p^m$, [the entire capacity](../../proofs/Lifts/TorusFiveArborLastAlone.lean) for that direction at $x$. Two selected inputs assigned the same direction and level therefore cannot meet each other in that direction.

In fact the [general estimate](../../proofs/Lifts/TorusFiveArborLastRatio.lean) works at width $p^{m+1}$ and height $p^{m+1+(c+t)+1}$ for any $t\ge0$. Assume the selected outputs agree through $t$ digits and each has a partner in its group agreeing through $m+t$ digits. Apply the [rectangle bound](tall-directions.md) to each direction at level $t+i$ with $h=c-i$, partitioning the selected inputs into at most $p^i$ classes by the additional output digits. Summing gives

$$
[p+(m+1)(p-1)]|S|
\le p^{m+3}\sum_{i=0}^c p^i(c-i+2).
$$

The sum is [strictly less than](../../proofs/Lifts/TorusFiveArborLastLimit.lean) $4p^c$. In particular $p^m\le b|S|$ implies $p+(m+1)(p-1)<4bp^{c+3}$.

## How short agreements force colors to be missing

Return to $t=m$. In each group [some color repeats](../../proofs/Lifts/TorusFiveArborLastRepeat.lean). Otherwise the colors would give an injective arc over the odd field. If such a pair separates before $2m$ digits, its direction $r$ is nonzero and its level $d$ satisfies $1\le d<m$. Write $j=m-d$ and let $a$ be its common color. For each nonzero $\xi\in\mathbb F_p$, every group at $v$ with

$$v-u\equiv p^j\xi\pmod {p^{j+1}}$$

must [omit color](../../proofs/Lifts/TorusFiveArborLastMissing.lean) $a+r\xi$. Otherwise the full direction at $u$ would have another partner. Call a group blocked if such an omission pattern exists at any $0\le j<m$, allowing any color $a$ of the group. Each unblocked group contributes a [long agreement](../../proofs/Lifts/TorusFiveArborLastCost.lean). Two different colors common to all groups immediately preclude blocking.

## The ternary count

For $p=3$ write $U$ for the number of unblocked groups, $Q$ for the number of single-color groups. The [tree count](../../proofs/Lifts/TorusFiveArborLastThird.lean) gives $3^m\le3U+9Q$ for arbitrary colorings.

Read the group digits from low to high. A branch containing a group of at least two colors can omit at most one color. At a node with three such branches, a block at that node would force the other two branches to omit two distinct colors. If the entire node already omits a color, that is impossible. Also [all three branches cannot be blocked at this node](../../proofs/Lifts/TorusFiveArborLastThree.lean). The three nonhorizontal lines that would witness this must agree in pairs at the third branch. The field has only two nonzero slopes, forcing two coincident lines, which would forbid a color used at their own anchors.

Give one unit to each unblocked group and three further units to each single-color group. A node with one missing color has at least its size in total units by [induction](../../proofs/Lifts/TorusFiveArborLastMass.lean). Either one whole branch is single-color group by group, or no branch can be blocked at this node and the induction sums. For an unrestricted node, if any branch is blocked at this node, an unblocked branch with one missing color supplies a third of the node's size. If none are blocked here, sum the induction over the children. This proves the claimed count, hence both ternary estimates.

[Lean checks for these results](../../proofs/Lifts/TorusFiveArborLastReview.lean) were run incrementally. The bounds here are asymptotic and leave both height candidates open at width 729.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
