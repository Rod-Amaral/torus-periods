# Counting binary heights across groups at widths $6p$

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $p\ge41$ be prime. Set $t=p+1$, let $A$ be the smallest power of two at least $t$, and let $B$ be the smallest power of three at least $t$. Write $L(m)$ for the least period in height of the maximum number of points with no three on one torus line at width $m$.

## Result

The [new theorem](../../proofs/Geometry/TorusFiveArborWeftPeriod.lean) gives
$$
\boxed{2A+5B<9t,\quad 3t\le2A
\quad\Longrightarrow\quad L(6p)=18ABp^2.}
$$
Under just the first inequality, the two candidates are $18ABp^2$ and $36ABp^2$. Also, for every $n\ge1$ coprime to $p$, the first inequality gives
$$
\tau(6p,np)=6t \quad\Longleftrightarrow\quad 6AB\mid n \text{ or }9AB\mid n .
$$
The proof uses the [earlier reduction for six columns](six-prime.md) based on Henriksson's construction and finite test and the prime-plane maximum of Misiak et al. The criterion for this particular height pattern is still open in part of the range where $2A+5B\ge9t$ and $A+B<3t$.

| Width | Prime | Least period |
| --- | --- | --- |
| 438 | 73 | 994,519,296 |
| 3,846 | 641 | 5,520,978,413,568 |
| 3,858 | 643 | 5,555,484,444,672 |
| 12,786 | 2,131 | 732,231,040,720,896 |

All four cases lie outside the [previous sufficient condition](coupled.md) $A+4B<6t$. An [intermediate theorem](../../proofs/Geometry/TorusFiveArborWeftExact.lean) replaces it by $A+3B<5t$ and proves the last two examples. The first two need the improved result. Both extensions follow by using $B\ge t$. For instance at $p=73$, $A=128$ and $B=81$. The previous and intermediate tests fail because $452\ge444$ and $371\ge370$. The improved test succeeds because $661<666$.

## A local restriction on binary heights

Use the [board](relay.md) with $t$ labels. Each label occurs at all six pairs of columns $(x,u)$ on the two components of widths 2 and 3. If three distinct entries are collinear on both components, they must have three different labels. The binary heights have $2^a$ possible values. The ternary heights have $b+1$ low digits and a final trit. The case with just one digit before the final trit is included by taking $b=0$.

On each side $x$ group the labels by the first $b$ ternary digits at $u=0$. Each group has at most three labels on a side. When there are at least two, every row in the group has this prefix in every column. The next digit of any two such rows comes as the same unordered pair at every column. With three rows these digits are constant in every row. See the [earlier row lemmas](../../proofs/Growth/TorusFiveSlabInside.lean).

Here is the key additional restriction, valid with an arbitrary odd prime in place of three. Consider a label $i$ present throughout the group on one side and absent from the group on the opposite side. A second label $j$ is present on both. Assume the next digits of $i,j$ are constant on the first side, and on the opposite side the digit of $j$ varies and never takes its value from the first side.

In any set of at least three labels containing $i,j$, if all their binary heights share the first $d$ bits and a bit remains, **the next bit is the same at every position of $i$ and $j$**. To see it, tilt the binary coordinate after removing the common bits. Select the line through an entry of $i$ on the first side. It chooses one side per column per label. The selected rows of $i,j$ agree in the group prefix at one column, hence throughout. This fixes the side of $i$. The constant digit of $i$ forces the selected digit of $j$ to be constant too. It must take the first side somewhere, hence everywhere by the disjoint sets of digits. See [the bit argument](../../proofs/Geometry/TorusFiveArborWeftPin.lean).

If a binary height used by $i$ on the first side occurred outside the group on that side, the [first differing digit argument](../../proofs/Geometry/TorusFiveArborWeftExit.lean) and the restriction above would force all bits of three labels to agree. Different labels at the same pair of columns need different binary heights. Thus [these heights stay in the group](../../proofs/Geometry/TorusFiveArborWeftRoom.lean).

## Counting across groups

Count the binary values on each side that occur only in a specified group. Also count the values at column zero of the labels in the group, taking the union to avoid duplication. Write $C$ for the sum of the two counts. No value on one side can be counted in two groups. Let $s$ be the number of rows on both sides together. In particular $C\ge s$.

For a group where every assigned row stays in the group across its three positions, the proof uses the following observations.

* With six rows, the [earlier matching count](../../proofs/Growth/TorusFiveSlabSolid.lean) gives $C\ge12$.
* With five rows, there are three constant rows opposite two rows. If the two are constant, or both their digits occur on the opposite copies of these two labels, $C\ge8$. If the two vary, [both labels are present on the other side](../../proofs/Growth/TorusFiveSlabCross.lean). A common digit costs at least four values across the two sides. The other digit on the smaller side costs one. On the full side the [extra two values](../../proofs/Geometry/TorusFiveArborWeftBonus.lean) use the local restriction above, giving [at least seven](../../proofs/Geometry/TorusFiveArborWeftSeven.lean).
* In the case costing seven, mark the extra label on the full side. It has a partner satisfying the bit restriction. A label marked on one side cannot be marked on the other. The two partners would be different, forcing agreement of three labels one bit at a time. See [the contradiction](../../proofs/Geometry/TorusFiveArborWeftKnot.lean).

Each mark counts once as leaving its group and once as arriving in the group of the opposite occurrence of the same label. Write $O,I$ for the respective counts. The bit restriction prevents an arriving label from [matching a constant row throughout](../../proofs/Geometry/TorusFiveArborWeftExclude.lean) on the opposite side. Moreover when two entries match in one column, either a label is shared by the two sides or neither of those two labels can be arriving. These [bounds on arrivals](../../proofs/Geometry/TorusFiveArborWeftLimit.lean) give $I\le2$ with four rows. With five or six rows, [the corresponding bound](../../proofs/Geometry/TorusFiveArborWeftStable.lean) gives $I\le1$ or $I=0$, respectively. The [exceptional five-row configuration](../../proofs/Geometry/TorusFiveArborWeftMoveFlow.lean) has $I=0$ and $O\ge1$. The formal definition counts every label with the specified bit property and a partner in the same group on both sides.

The [local inequality](../../proofs/Geometry/TorusFiveArborWeftNet.lean) is therefore
$$9s+I\le30+2C+O.$$
If an assigned row leaves its group, consider the three groups with a common prefix one digit shorter. At most two labels on its side can occur across these groups, since three would make the next digit constant. The other side has at most nine. Thus the sum of $s$ is at most eleven. Using $I\le s$ and $C\ge s$ proves the [same bound summed over the three groups](../../proofs/Geometry/TorusFiveArborWeftNetFamily.lean).

Sum over all $3^b$ groups. The marks cancel, the row counts sum to $2t$, and the binary counts sum to at most $2\cdot2^a$. Hence
$$
9t\le 2\cdot2^a+5\cdot3^{b+1}.
$$
The [Lean count](../../proofs/Geometry/TorusFiveArborWeftBalance.lean) also covers a ternary height with just the final digit when $t\ge2$, by exclusion. At the smallest candidate put $2^a=A$ and $3^{b+1}=B$ to obtain the obstruction.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
