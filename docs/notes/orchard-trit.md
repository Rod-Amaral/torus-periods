# At most six of nine when every nine is mixed

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Result

Assume a feasible graph on 729 inputs at height exponent 14. Suppose its first five output trits are constant. Call the sixth trit $f$. If each residue class of inputs modulo 81 uses at least two values of $f$, **every such class contains at most six occurrences of any one value**. This is [Orchard.six729](../../proofs/Depth/TorusFiveArborOrchardConclusion.lean).

A class of nine may still contain solid trios. The result also leaves open the case of one or more solid nines. The [earlier result](confluence.md) excludes a solid 81 without either of these hypotheses.

## The first count

In a block of 27 inputs, strip the first three input and output trits. Now $f$ occurs at position 2, starting from 0. Write $M_{iu}$ for the count of $u$ in row $i$ of nine. For each occupied cell define
$$
 R_r(i,u)=M_{i+1,u+r}+M_{i-1,u-r}.
$$
Both $R_1$ and $R_2$ are at most 9. The inherited [direction budget](branch-ray-flow.md) is 45 from level 3 on.

Suppose the cell has size $k\ge7$, so a full trio in this cell exists. A point of a different color occurs outside the trio in the nine and outside each containing block up to the root. Hence at every level through 5, at least one sign on the trio is strictly below capacity. A nonconstant trit on the trio would have to use both signs. The restricted outputs [agree through six trits](../../proofs/Depth/TorusFiveArborOrchardTrio.lean).

If both $R_1,R_2$ are positive for the cell, all $k$ points agree through three output trits after restriction to the nine. Otherwise an exceptional point would see the full trio in a sign of capacity strictly less than three. The trio needs a charge of three on its own scale, and its other $k-3$ partners in the nine also cost one each. Lifting the resulting charge $k+6$ to the 27 gives
$$
 3(k+6)+\sum_{j\ne i} M_{ju}\le45.
$$
A [finite count](../../proofs/Depth/TorusFiveArborOrchardArray.lean) over the three rows, allowing zero exterior counts in a sign, leaves only $k=7$. The other two rows have three points of $u$ each and six points of a common second color. In particular both signs are positive for the seven. The price above is exactly 45.

## Propagating the equality

The seven contain a full trio and at least one point in each of the other two trios. Their budget is at most 13, since six points outside the nine already pay for color $u$. Apply the [two-scale counting argument](confluence.md) in the nine with $(k,j,c)=(3,1,3)$, then in the 27 with $(7,0,13)$. In the latter application a single sign could use at most six places after reserving the charge for the seven. [Repeat](../../proofs/Depth/TorusFiveArborOrchardGather.lean) up through six common output trits on each scale.

If the full trio remains constant at its next trit the same proof applies again. If it varies, it fills each nonzero direction at level 6 somewhere. These full loads lift through the nine and the 27. Any point of the selected color differing at this trit would overload one of them. Thus [all thirteen agree through seven trits on the scale of the 27 and all seven through seven trits on the scale of the nine](../../proofs/Depth/TorusFiveArborOrchardBlock.lean).

## The last digit

Inside the nine, form a new matrix $N$ counting the next trit of the seven by trio. The full trio has a repeat, since three distinct values would be affine on three points. Let $P_r$ be the largest $R_r(i,u)$ computed from $N$ over occupied entries. At the final level all three directions $r=0,1,2$ count. The six other points of the same original color in the 27 contribute common counts $E_r$ to the seven, with $\sum_r E_r=6$. The [capacity bound](../../proofs/Depth/TorusFiveArborOrchardWall.lean) gives $E_r+3P_r\le9$, hence $P_r\le3$ and $\sum_r P_r\le7$.

A [repeated entry](../../proofs/Depth/TorusFiveArborOrchardPair.lean) in any trio uses all the space in some direction $r$ on that pair. Therefore $E_r=R_r(i,u)=0$, and $P_{r+1}+P_{r-1}\le4$. The [last table](../../proofs/Depth/TorusFiveArborOrchardFinalTable.lean) checks that no distribution of seven points, with three and a repeat in one row, satisfies all these inequalities. This contradiction proves the result.

Both count tables use `decide +kernel`. The [local audit](../../checks/targeted/orchard-trit-axioms.txt) checks 52 named theorems with existing compiled dependencies. It reports only standard Lean axioms. The post-release proof has not been rebuilt from scratch.
