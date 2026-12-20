# All 125 entries must agree modulo 25

> **Research history.** This note records an earlier stage of the width-125 proof. Its progress statements describe that stage. For the final result see the [completed prime-cube classification](../all-prime-cubes.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

The new [theorem in Lean](../../TorusFiveFlat25.lean) finishes Section 4 of [the computational argument](width-125.md). Any valid table would have constant first and second digits. The third digit would have to vary in each of the five blocks. This leaves Section 5 to settle.

Use $x+5i+25k$ for the input, with block $x$, row $i$ and position $k$. The output digits, from least significant to most significant, are $a,F,A,B,C,D$. All individual digits live in the five-element field.

By [the previous result](four-rows.md) there is a value $b$ of $F$ occurring in all five rows of one block and in at least four rows of every block. Call a block constant if it has $F=b$ in all five rows. Suppose at least one block varies.

In each constant block, the values of $A$ split every row into the same two classes, of sizes three and two or four and one. If $h$ denotes the value of the larger class of size $m$, the nonzero slopes in the $(x,A)$ plane from that block at $h$ to other blocks at $F=b$ number at most $5-m$.

## Two or more variable blocks

For each variable block, $A$ is fixed within every row. In its four rows with $F=b$, another variable block supplies a different $F$ and forces $B$ to be fixed in each of the four rows.

Take a constant block with two $A$ values. One of them necessarily differs from the $A$ in a given variable row, and therefore fixes $C$ in that row. The terminal digit then needs every direction. If either of the two values agreed with the variable row's $A$, it would supply an exterior terminal slope and make that impossible. This is the [single-point argument](../../TorusFiveForbids.lean).

If all four rows had the same $A$, their $B$ values would have to be distinct. But they avoid two nonzero directions, one from each $A$ value of the constant block. The [four-row restriction](../../TorusFiveTwoSeen.lean) then forces the $B$ values to be equal. Thus [there are at least two different values of $A$](../../TorusFiveSplit.lean) in the four rows.

Choose two values in each block. In a constant block take the more frequent value first. We now have disjoint pairs between constant and variable blocks, and at most two nonzero directions from the first value of each constant block. This is precisely the [two-direction obstruction](../../TorusFiveMixture.lean). It gives [a contradiction](../../TorusFiveNoMany.lean).

## One variable block

Four constant blocks remain. In at most one of them can the split be four and one. Indeed that split leaves only one nonzero slope from its more frequent value $h$. Each of the other pairs must contain $h$ and the point on that one inclined line. If two blocks had such a constraint, the two remaining pairs would have to lie on both prescribed patterns. Their common horizontal value and two points on the inclined line determine the starting block [uniquely](../../TorusFiveAlong.lean).

Choose the exceptional constant block if it exists, and otherwise choose any of the four. From its larger value $h$, look at each of the other three constant blocks. Each has a three and two split. In each, choose a value different from $h$. If two of the three chosen directions coincide, an inclined line meets three groups with multiplicities at least three, two and two in their respective rows. The [three-block bound](../../TorusFiveReady.lean) rules that out. The only stability required at the initial group follows from the presence of its second value in every row, even when it occurs just once.

Thus there must be [three nonzero directions](../../TorusFiveOffers.lean) from the starting point. At most two are available. This rules out [the remaining variable block](../../TorusFiveNoFour.lean).

## Remaining question

For a fixed prefix modulo 25, call a value of $A$ heavy in a block when it occurs at least twice in every row. Call it marked if it is heavy and it occurs at least three times in some row. The [last reduction](../../TorusFiveFlat25.lean) shows that it suffices to force a marked value and a second heavy value in every block, because [the earlier obstruction](heavy-groups.md) excludes this configuration. The reduction is conditional. The separate computation supports $L(125)=390{,}625$, while Lean still allows $78{,}125$ as well. A simple formula for all widths remains open. No priority claim is made.

This work extends [v1.2.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.2.0). The archive includes the [exact period at width 27](../ternary.md), [the theorem for separated primes](../linear-range.md) and [the heavy group obstruction](heavy-groups.md).

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../../LICENSE).
