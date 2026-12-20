# A restriction on every block of 25 entries at width 125

> **Research history.** This note records an earlier stage of the width-125 proof. Its progress statements describe that stage. For the final result see the [completed prime-cube classification](../all-prime-cubes.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

A [finite theorem](../finite-test.md) reduces the width-125 problem to a table with 125 entries. The table must obey [compatibility and direction conditions](../../TorusPencilFinite.lean). A valid table would give a least period of $78{,}125$. If no valid table exists, the least period is $390{,}625$.

**New local result.** Pick the 25 inputs with any one remainder modulo five. Their outputs cannot all have the same remainder modulo 625. There is also a restriction when the outputs agree modulo 25 or 125. Both conclusions follow from the original definition of a valid table. See [the two statements in Lean](../../TorusFiveVaries.lean).

The [computational argument](width-125.md) favors $390{,}625$. The exclusion of every valid table still needs a Lean proof. A simple formula covering all widths is open in this project.

## Statements

Fix $x\in\{0,1,2,3,4\}$ and write the inputs of this block as $x+5i+25k$, with $i,k$ also ranging from 0 to 4. Think of one row for each $i$. Suppose the outputs have the form

$$
T(x+5i+25k)=a+5^{n+2}Z_{ik}
$$

with $0\le n\le2$. Let $f_i(k)$ be the remainder of $Z_{ik}$ modulo five.

1. Some row contains three or more occurrences of the same value of $f_i$. This is the theorem `triple125`.
2. The case $n=2$ is impossible. This is the theorem `varies125`.

## Why some value must occur three times

In a fixed row the graph of $f_i$ in $\mathbb F_5^2$ cannot have three points on a line of nonzero slope. [The congruence calculation](../../TorusFiveBand.lean) would put two different partners in the same forbidden direction from an anchor. The [ten possible triples](../../TorusFiveRange.lean) then give at most three distinct values. To see the size of this check, subtract the value at zero. There are only $5^4$ remaining functions.

Suppose every row has all multiplicities at most two. The counts in each row are then $2,2,1$. Starting from the singleton $(k,c)$, let $a',b'$ be the two repeated values. Multiply the horizontal offsets of the two inputs of color $a'$ by $(b'-c)/(a'-c)$. The resulting inputs cannot have color $c$ by uniqueness. They cannot have color $b'$ either, since then we have a forbidden triple. This dilation therefore exchanges the two inputs of color $a'$. Its multiplier is $-1$. The two repeated values are symmetric about $c$, and their positions are $k\pm r$ and $k\pm 2r$ for some nonzero $r$. See [the symmetry proof](../../TorusFiveSymmetry.lean).

An inclined line in the $(i,f_i(k))$ plane selects a set of entries from each row. [Projecting to the next digit](../../TorusFiveSubcounts.lean) gives restrictions on these five counts. They hold before we know anything about agreement on that digit. They force [eleven possible arrangements](paired-rows.md) up to translation and scaling. For all eleven, [each line of nonzero slope through a double cell reaches another row](../../TorusFiveReach.lean). A partner in that row uses a direction which the pair can no longer use. Since this happens for all four nonzero slopes, [the two entries of each pair agree modulo 25 in $Z$](../../TorusFiveAgree.lean).

This supplies the last hypothesis of the [earlier paired-row obstruction](paired-rows.md). Its application [rules out the five rows together](../../TorusFiveNoSmall.lean). The argument uses no enumeration of the next digits of the pairs.

## Why agreement modulo 625 is impossible

When $n=2$ the [projection bound](../../TorusFiveSubcounts.lean) applies even at slope zero. Take a cell containing at least three points. Suppose every row is nonconstant. Each line through this cell meets at most two other rows. If it meets two, they contribute at most three points in total. If it meets one, that row contributes at most four. The [bound and equality case](../../TorusFiveTripleBound.lean) follow from the three-column and four-column restrictions.

The 20 points in the other four rows are distributed across five slopes. Every slope must therefore take exactly four points from one row. Every row would have size divisible by four, yet each has size five. Thus [some row is constant](../../TorusFiveForce.lean).

A constant row leaves only one digit free. Its five points must use all five slopes in this final digit. Indeed, subtract any linear function from the digit. The tilted graph still has no inclined triple, hence has at most three distinct heights. A repeated height gives the chosen slope. But any point in another row uses one fixed slope from all five points of the constant row, leaving that slope unavailable inside the row. This is the [terminal contradiction](../../TorusFiveTerminal.lean).

## Other work in this archive

The bundle includes [the heavy group obstruction](heavy-groups.md), [width 27](../ternary.md), [a formula for separated primes](../linear-range.md), and [the general finite criterion](../finite-test.md). This work extends [v1.2.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.2.0). No claim of publication priority is made.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../../LICENSE).
