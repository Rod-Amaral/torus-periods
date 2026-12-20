# At least 105 of the 125 entries agree modulo 25

> **Research history.** This note records an earlier stage of the width-125 proof. Its progress statements describe that stage. For the final result see the [completed prime-cube classification](../all-prime-cubes.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

A [valid table](../finite-test.md) would give the smaller of the two remaining candidates for the least period at width 125. We show that such a table must have the same second digit in at least 21 of its 25 rows. We also obtain a bound on the number of slopes available to the rows that could still differ.

Write each input as $x+5i+25k$, where $x$ labels a block, $i$ a row, and $k$ a position. Each ranges over the five residues. The output has digits $a,F,A,B,C,D$ starting at the least significant end. [The digit $a$ is constant](first-digit.md), and $F$ depends only on the block and row.

## Why at least 21 rows agree

By [the previous theorem](constant-block.md), all five rows of one block have a common $F$ value, say $b$. [The new theorem](../../TorusFiveEvery.lean) says that no block can have constant output modulo 125. Indeed such agreement would rule out every nonzero slope at the first level inside the block. The [locking result](../../TorusPencilLock.lean) then forces a second block to agree with it modulo 25, which [uniqueness](unique-block.md) forbids.

Suppose some other block has a row with $F$ different from $b$. In the constant block that exterior row gives a nonzero slope. As a result the frequencies of $A$ are [identical in each row](../../TorusFiveWhole.lean). Some value occurs at least three times per row, and the previous paragraph excludes five. The [possible frequencies](../../TorusFiveBinary.lean) are therefore four and one or three and two. The same two values occur in every row.

Fix a different value $c$ of $F$ in another block, and let $s$ be the nonzero slope between the two blocks in the $(x,F)$ plane. Project the next digit to $A-si$. In the first block a row with the more frequent value and a different row with the less frequent value can be chosen to coincide in this projection. The two counts add to five. By the [pair bound](../../TorusFivePairBound.lean), at most one projected value is available to the rows with $F=c$ in the second block. Two such rows would fill the same projection with ten entries, although the first block leaves room for at most five. Thus [there is at most one such row](../../TorusFiveTight.lean) for each $c$ different from $b$.

The allowed frequencies for a graph with no inclined triple give [at least four rows with $F=b$ in each block](../../TorusFiveMajority.lean). The initial block has all five. This accounts for at least $5(5+4\cdot4)=105$ entries. If there are no other values of $F$, the conclusion holds for all 125 entries.

## Counting slopes from the larger class

Suppose a block is constant in $F$ while another block has a different $F$ somewhere. Let $h$ denote the more frequent $A$ value in the constant block, with multiplicity $m$ in each row. Let $S$ contain the nonzero slopes in the $(x,A)$ plane from that block at $h$ to entries of other blocks with $F=b$.

We prove [the inequality](../../TorusFiveReachable.lean)

$$m+|S|\le 5.$$

Each row's $m$ entries at $h$ have the same $B$ by [the cell lemma](../../TorusFiveCell.lean). Two such groups cannot be joined in the $(i,B)$ plane by an exterior slope, since their combined size exceeds five. Three groups on any inclined line would exceed the [three-column bound](../../TorusFiveWeighted.lean) of six. If $S$ is nonempty, [this forces $B$ to be common to all five groups](../../TorusFiveFourth.lean).

If $m+|S|$ were at least six, [the same argument within each group](../../TorusFiveFifth.lean) would force a common $C$ in that group. The resulting [five groups at the last digit](../../TorusFiveLate.lean) violate the [terminal direction bound](../../TorusFiveStackLimit.lean). This proves the inequality.

## Scope

The result restricts the mixed case in Section 4 of [the computational argument](width-125.md). Both that case and Section 5 still require further work in Lean. The only possible least periods for width 125 are $78{,}125$ and $390{,}625$. The separate computation favors the larger value. A simple formula for every width remains open. No priority claim is made.

This work extends [v1.2.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.2.0). The archive includes the [exact period at width 27](../ternary.md), [the theorem for separated primes](../linear-range.md) and [the heavy group obstruction](heavy-groups.md).

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../../LICENSE).
