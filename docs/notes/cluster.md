# When a constant group forces a longer agreement

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Write $a=m+2$ with $m\ge0$. At any prime $p$, consider a compatible graph $(x,pz(x))$ without three collinear points, with one point per column of the width $p^a$ torus. Suppose the $z$ values agree modulo $p^{a-1}$. Color a point by digit $a-1$ of $z$, with the units digit numbered 0.

A group fixes the low $a-1$ input digits and contains $p$ points. A block fixes the low $a-2$ input digits and contains $p$ groups. Write

* $S$ for the number of groups with one color,
* $B$ for the number of blocks with one color,
* $D$ for the number of groups whose $p$ outputs $z$ are all equal modulo $p^{2a-1}$.

Then [the comparison](../../proofs/Depth/TorusFiveArborClusterCompare.lean) gives
$$(p-1)S\le(p-1)D+p^2B.$$
In particular if $B=0$ then **every single-color group** agrees to the longer precision, including when $S=p^{a-1}$. The width is the only size restriction on this implication.

At height $p^{2a+c}$ for odd $p$, if $S-p^2B/(p-1)\ge p^{a-1}/d$ for a positive integer $d$, the [height consequence](../../proofs/Depth/TorusFiveArborClusterSpread.lean) is
$$p+a(p-1)<4d\,p^{c+3}.$$

## Five

Combining this estimate with [the missing-slope count](tangent.md) removes the restriction on the number of constant groups at five. Let $L$ count groups in which **at least two** outputs agree modulo $5^{2a-1}$. Then
$$4\cdot5^{a-1}\le3000L+15625B.$$
The [two bounds](../../proofs/Depth/TorusFiveArborClusterHeight.lean) are

| Hypothesis | Result |
|---|---|
| $B=0$ | $5+4a<24\cdot5^{c+6}$ |
| $3125B\le2\cdot5^{a-2}$ | $5+4a<48\cdot5^{c+6}$ |

The common prefix of $a-1$ digits remains a hypothesis throughout. In the first row the members of each group can have one color provided the block of 25 contains two or more colors.

## Argument

Suppose a whole group agrees up to the next digit. If that digit varies, the graph of its values on the $p$ last inputs determines every nonzero slope. Indeed no nonzero slope can occur twice through the same input since each such pair uses that entire direction. Apply [the finite-field slope theorem](../../TorusPencilSlopes.lean). Thus even a single unavailable nonzero slope makes the **whole** group agree one digit further. See [advance](../../proofs/Depth/TorusFiveArborClusterDirection.lean).

A point of different color in a neighboring row makes one slope unavailable. The same direction would be charged twice at the endpoint in the group. In a block with two or more colors this lifts every single-color group by one digit. [The same reasoning](../../proofs/Depth/TorusFiveArborClusterPress.lean) gives the next digit at a larger node if another child there contains at least two colors.

Proceed up the tree. If two or more children use at least two colors each, every child has a suitable neighbor. Add their estimates. Otherwise at least $p-1$ children are constant. All blocks in them are constant, so the term $p^2B$ already pays for all groups of the node. Apply the [rectangle bound](../../proofs/Lifts/TorusFiveArborLastLimit.lean) to one pair per counted group. The result at five uses the earlier estimate $5^{a-1}\le125L+625S$ and $D\le L$.

The [21 targeted theorem checks](../../checks/targeted/TorusFiveArborClusterCheck.lean.txt) and [axiom log](../../checks/targeted/cluster-axioms.txt) cover this local addition.
