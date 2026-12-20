# Counting third digits at width 125

> **Research history.** This note records an earlier stage of the width-125 proof. Its progress statements describe that stage. For the final result see the [completed prime-cube classification](../all-prime-cubes.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

[The previous reduction](constant-prefix.md) shows that in any valid table the first two output digits agree everywhere. The third digit varies separately in each of the five blocks. Write the input as $x+5i+25k$, with block $x$, row $i$ and position $k$. The third through sixth output digits are $A,B,C,D$. All digits are residues modulo five.

The new results concern Section 5 of [the computational argument](width-125.md). They use counting and elementary geometry to replace several searches.

## No row is constant in the third digit

Suppose all five entries in a row have $A=h$. There is an internal slope from a different $A$ in this block and an external slope from a different $A$ in another block. These force $B$ and $C$ to be [fixed in the row](../../TorusFiveComplete.lean). The last digit $D$ needs all five terminal directions. This makes the digit $h$ [exclusive to that block](../../TorusFivePrivateRow.lean).

Every one of the 100 entries of the other blocks makes a nonzero direction with the row. Each of the four possible first slope digits has at most [25 distinct lifts](../../TorusFiveFan.lean). Thus all four directions occur. Another occurrence of $h$ in the same block cannot have a different $B$, since the corresponding projection would then include the whole five-entry row and at least one more point. Equal $B$ is impossible because it supplies a terminal direction. This [isolates the row](../../TorusFiveIsolated.lean).

Each of the other four rows now uses a nonzero slope from the isolated row in the $(i,A)$ plane. No two can use the same one, since $5+1+1>6$. The four directions are [used up](../../TorusFiveOneRay.lean), so these rows are all constant too. Their values must be distinct and exclusive to the block, leaving no value for any other block. This proves [row_varies125](../../TorusFiveNoFull.lean).

## At most 17 entries in a block have the same third digit

For a fixed $A=h$ in one block let $S$ be the set of nonzero slopes to other blocks in the $(x,A)$ plane. First assume $|S|\ge2$. For each of the five rows write its count at $h$ as $m_i$. The total is at most ten plus the number of rows with $m_i\ge3$ plus the number with $m_i=4$. A total of at least 18 would therefore require four or more rows with at least three, and at least three rows with four.

As in [the earlier direction argument](four-rows.md), the large groups share a common $B$. Each group of four also has a fixed $C$. Its four final points require [four directions](../../TorusFiveFourLimit.lean), since in odd characteristic a quadrilateral with every pair of opposite sides parallel is impossible. The other two groups of four need [two further directions](../../TorusFiveCenter.lean), exceeding five. This proves the [conditional count bound](../../TorusFiveTotal.lean).

If there is only one nonzero slope $s$ from $(x,h)$, the four other blocks have precisely two values, $h$ and the point on that one inclined line. From $h$ in each of these other blocks at least two nonzero slopes are visible by looking at the inclined line in two further blocks. The conditional bound applies to each of their $h$ counts. The 100 entries outside the original block thus include at most $4\cdot 17=68$ occurrences of $h$, leaving at least 32 points along a slope of capacity 25. This gives [the unconditional bound](../../TorusFiveTwoSlants.lean).

## The 11, 8, 8 obstruction

Consider three distinct blocks with $A$ values on one inclined line. After subtracting a lift of that line, partition each class by the next digit. Each [bucket has capacity five](../../TorusFiveEleven.lean). In each block let $N_j$ be the number of buckets containing at least $j$ entries. The sum of the five $N_j$ is the total size of the class.

Suppose thresholds $i,j,k$ sum to seven. If the three counts $N_i,N_j,N_k$ from the three respective blocks are all positive, they sum to at most six. Otherwise the [three-set bound](../../TorusFiveTranslate.lean) gives an aligned triple of buckets, and the projected line would contain seven or more entries in three occupied columns of total capacity six.

Only [six choices of thresholds](../../TorusFiveMassLevels.lean) are needed to contradict class sizes at least eleven, eight and eight. The [small finite check](../../TorusFivePackets.lean) covers the possible lower bounds for the threshold counts by ten, nine and five lists respectively. Each of the 450 combinations violates one of the six constraints. All of these checks are evaluated in the Lean kernel.

Consequently, if every block has two different values with at least eleven and eight occurrences respectively, [the same pair of values occurs throughout](../../TorusFiveLargePair.lean). The hypothesis in this last implication remains to be proved in general.

## Scope

These are necessary conditions for the smaller candidate $L(125)=78{,}125$. The separate computation supports $390{,}625$. A proof of that value in Lean and a simple formula for all widths remain open. No priority claim is made.

This work extends [v1.2.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.2.0). The archive includes the [exact period at width 27](../ternary.md), [the theorem for separated primes](../linear-range.md) and [the heavy group obstruction](heavy-groups.md).

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../../LICENSE).
