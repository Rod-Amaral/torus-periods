# Averaging over the three field columns at width $6p$

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Local research after v1.5.0.

## Result

Use the notation of the [binary interval argument](mosaic.md). A board of $t\ge2$ labels with $U=2^a$ binary heights and $V=3^b$ ternary prefixes satisfies both

$$4t\le U+2V,\qquad 30t\le9U+13V.$$

The second inequality helps when the supply of binary heights is particularly small. Both are necessary conditions. Neither gives the converse of the sufficient test $U+V\ge3t$.

For a prime $p\ge41$ put $t=p+1$, $A=2^{\lceil\log_2t\rceil}$, $B=3^{\lceil\log_3t\rceil}$, and $D=3AB$. If **either** $A+2B<4t$ **or** $9A+13B<30t$, all the [period conclusions](mosaic.md) hold. In particular for $3t\le2A$ the least period is $6Dp^2$. The [Lean statements](../../proofs/Depth/TorusFiveArborLockPeriod.lean) include these examples, each of which misses the first test.

| Width | Prime | Conclusion for $L$ |
| ---: | ---: | --- |
| 2,874 | 479 | 1,541,491,098,624 or twice this |
| 31,818 | 5,303 | 27,206,692,038,918,144 |
| 31,854 | 5,309 | 27,268,292,076,650,496 |
| 31,938 | 5,323 | 27,412,296,386,494,464 |

## The averaging argument

Use the same [assignment of binary intervals](../../proofs/Depth/TorusFiveArborMosaicPlots.lean) as before. Rotate the three field columns so that each serves once as the reference column. In each rotation, subtract a group's number of assigned rows from its count of binary values, both computed for this rotation. Sum the resulting nonnegative differences over the three rotations and both sides to obtain $G$. Then $\sum G\le6U-6t$ by [disjointness and summation](../../proofs/Depth/TorusFiveArborLockGain.lean). Write $s$ for the number of rows in the group at the original reference column.

For a group where every assigned row stays in the group, the new bound is $7s\le26+G$. It is automatic for $s\le3$. For $s=5,6$ use the previous costs 8 and 12 in all three rotations. For $s=4$ we need two units of excess across the three rotations.

* With three rows opposite one, a constant single row matches one of the three. Such a match costs four heights plus the reference heights of the two remaining rows, by [exclusivity](../../proofs/Depth/TorusFiveArborLockSolid.lean). A varying single row is present on the other side too. Since that opposite row is constant it forces the varying row to use two different heights. Together with three on the other side this gives at least five in every rotation. See the [one-row argument](../../proofs/Depth/TorusFiveArborLockOne.lean).
* With two rows on each side, if the same two labels occur on both sides, the earlier common-trit estimate gives six. If all rows are constant, some trit is shared and the matched-row argument gives six.
* Otherwise call a label **outgoing** on a side if it occurs in this group there and lies outside on the other side. There is an outgoing label on each side. Choose an outgoing $i$ on a side where the trit varies. Both trits of that side occur in this row. One also occurs on the opposite side, and does so at every column if one allows the row to depend on the column. This gives a column where the two sides meet in the same trit.

### If both meeting labels are outgoing

Suppose $i$ on $x$ meets $j$ on $y$. Work in any set of at least three labels with a common binary prefix. Each label's next bit at a given field column agrees across its two sides, by the earlier binary argument. The next bits of $i$ and $j$ must agree at the meeting column. If they differ anywhere else, a tilted binary line selects both of their rows there. The two-row rule forces these two outgoing labels to select the same sides throughout, contradicting their agreement at the meeting column. Thus agreement in one column gives [agreement at every column](../../proofs/Depth/TorusFiveArborLockContact.lean).

A binary height used by $i$ on $x$ cannot occur outside this group on that side. At the first separating ternary digit, the two rows sharing the height must both leave the preceding prefix on the opposite side. Otherwise one of the opposite rows would meet their ternary line. Tilt successively at each binary bit. Agreement of $i,j$ means one of those two rows is selected with the outside row. This fixes the outside row's bit throughout. The shared height then fixes the bit of $i$, and hence of $j$, throughout. Induction would leave the three labels in agreement even at the last bit, which violates injectivity. See the [bit induction](../../proofs/Depth/TorusFiveArborLockSeparate.lean) and [line argument](../../proofs/Depth/TorusFiveArborLockFence.lean).

The varying row uses at least two heights since the meeting position cannot share a height with another trit of that row. The second row on that side contributes another value. If outgoing, its reference value is separate by the same bit induction. If present on both sides, at least one of its values must be separate, since otherwise the three labels would again agree one bit at a time. Thus the group costs at least five in each rotation. See [the extra value](../../proofs/Depth/TorusFiveArborLockFree.lean) and [the count](../../proofs/Depth/TorusFiveArborLockThree.lean).

### If the opposite meeting label occurs on both sides

Let $k$ be this shared label and $j$ the other outgoing label. Consider the first binary bit where all positions of $i,j,k$ cease to agree. Each outgoing label has constant bit across the columns, since it is always selected with some copy of $k$ when it lies in the group. If their two bits differed, a tilted line would select both outgoing rows in the group as well as a copy of $k$. Three rows force a constant trit, contradicting variation. See the [three-row lemma](../../proofs/Depth/TorusFiveArborLockThird.lean) and [bit equality](../../proofs/Depth/TorusFiveArborLockHinge.lean).

At the meeting column $k$ has this same bit, so it must have a different bit at another column. Use the meeting column as the reference. On each side the two reference heights are distinct, and the height of $k$ at that other column gives a third. The entire group costs at least six for this one rotation. That suffices because the other two excesses are nonnegative. See the [six-height argument](../../proofs/Depth/TorusFiveArborLockSix.lean), [change of reference](../../proofs/Depth/TorusFiveArborLockRoll.lean), and [two-row count](../../proofs/Depth/TorusFiveArborLockPairs.lean).

### Summing

If a row leaves a group, take that group and the two others sharing its preceding prefix together. At most two rows on that side and nine on the other can occur there by the [earlier parent bound](balanced-six.md). Consequently $7\sum s\le77<3\cdot26$, even before adding the excess. This treats all changes of group. Summation gives $14t\le26V/3+6U-6t$, or $30t\le9U+13V$. See [the local inequality](../../proofs/Depth/TorusFiveArborLockLeaf.lean), [global proof](../../proofs/Depth/TorusFiveArborLockGlobal.lean), and [axiom report](../../checks/targeted/lock-axioms.txt). These modules passed targeted Lean checks using existing dependencies.
