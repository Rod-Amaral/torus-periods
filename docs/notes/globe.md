# A direction bound on 27 inputs and the third ternary digit at width 729

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Consequence for the least period

Suppose a compatible graph $(x,3z(x))$ at width $729$ and height $3^{14}$ has no collinear triple. Suppose $2\le t\le5$, all values of $z$ agree modulo $3^t$, and the next ternary digit takes at most two values. The [combined theorem](../../proofs/Depth/TorusFiveArborGlobeThird.lean) gives some $x<729$ such that
$$
y<729,\quad y\equiv x\pmod{3^t}\quad\Longrightarrow\quad z(y)\equiv z(x)\pmod{3^{t+1}}.
$$

| Position of the next digit, counting from one | Number of inputs that must share the digit in one residue class |
|---:|---:|
| 3 | 81 |
| 4 | 27 |
| 5 | 9 |
| 6 | 3 |

The [refinement at digit six](../../proofs/Branch/TorusFiveArborBranchRayGroupClass.lean) strengthens the last entry to nine inputs. The last three cases in the table are [earlier work](branch-ray-scaled.md). The new calculation proves the first row. A graph may still have such a constant class, a different first change, or a digit using all three values. The remaining candidates for $L(729)$ are $3^{14}$ and $3^{15}$.

## A separate theorem on 27 inputs

Use the [direction budgets](arbor.md) throughout. Let $V$ be a feasible graph on 27 inputs at height $3^{b+4}$. At any input suppose the available capacities $C$ across all allowed directions sum to at most 72. Each is at most 9, covers the actual load, and at level $d$ depends only on the output modulo $3^d$. These conditions are precisely the Lean predicate $Account(3,3,b,2,V,C)$.

The [two conclusions](../../proofs/Depth/TorusFiveArborGlobeComplete.lean) are the following.

* This is impossible for $b=3$. The conclusion requires the stated budget. There are feasible graphs at height $3^7$.
* For every $b\ge3$, if some pair spends capacity at level zero in a nonzero direction, then all outputs agree modulo 9. Both capacities $C(0,1,1)$ and $C(0,1,2)$ are at least 6 and their sum is at most 14.

The [initial reduction](../../proofs/Branch/TorusFiveArborBranchRayEarlyLow.lean) gives agreement modulo three and full capacities at level zero. To reuse the calculations on 81 inputs, [embed](../../proofs/Depth/TorusFiveArborGlobePad.lean) three copies of $V$ by setting
$$
Z(h+3x)=h^2+27V(x)\qquad(0\le h<3).
$$
The first two levels cost 81 in total. Later levels multiply each capacity by three. Thus the new budget is $81+3\cdot72=297$. It is essential to [allow one more digit of dependence](../../proofs/Depth/TorusFiveArborGlobeWindow.lean) for the new capacities. The original account condition at width 81 would have required agreement at an earlier digit than the embedding guarantees. The [new local bounds](../../proofs/Depth/TorusFiveArborGlobeRow.lean) accommodate that change. The embedding uses direction counts alone and makes no claim that $Z$ is a feasible graph.

The [first finite calculation](../../proofs/Branch/TorusFiveArborBranchRayGridFirst.lean) forces agreement modulo nine. In each of the nine final input trios the next digit must now split. For each of three rows of nine inputs, a [classification](../../proofs/Depth/TorusFiveArborGlobeClassify.lean) leaves at most 24 arrangements. If either capacity at level one is below 9, only the first 12 arrangements are possible. If both equal 9, [the cost bound](../../proofs/Depth/TorusFiveArborGlobeTight.lean) eliminates the first 18. Two [kernel computations](../../proofs/Depth/TorusFiveArborGlobeTest.lean) on $12^3$ and $6^3$ triples of arrangements exclude a sum above 14, and also exclude reaching the last level too early.

## Application to 729

For the third digit, suppose instead that every group of 81 inputs splits. There are 27 blocks of 27 inputs. At least 14 blocks share a color $A$. Consider a block of this color in a row with at least five such blocks, inside a group of 81 containing at least two. The [external cost](../../proofs/Depth/TorusFiveArborReserveTipAmount.lean) from the three preceding input levels is at least
$$
14\cdot27+2\cdot5\cdot27+6\cdot2\cdot27-9\cdot27=729.
$$
After the [common digits are removed](../../proofs/Depth/TorusFiveArborReserveTipNormalize.lean), the graph on the block has 27 inputs and height $3^8$. Its [available budget](../../proofs/Depth/TorusFiveArborReserveTipGrant.lean) is at most $(11\cdot243-729)/27=72$. Removing another common level would violate the result for $b=3$.

Write $E_r$ for the external contribution at level four in direction $r$ at a chosen point. The upper bound on the two capacities gives
$$
\left\lfloor(243-E_1)/27\right\rfloor+
\left\lfloor(243-E_2)/27\right\rfloor\le14 .
$$
Each $E_r$ is [divisible by 27](../../proofs/Branch/TorusFiveArborBranchRayTipDiv.lean), so $E_1+E_2\ge108$. Without divisibility, the displayed inequality alone only yields 56. This supplies the missing input for the [contradiction across the 27 blocks](../../proofs/Branch/TorusFiveArborBranchRayTipRound.lean).

## Verification

The 18 modules for the direction bound and the eight for the external contributions passed focused Lean checks with warnings treated as errors. The two axiom records cover [98](../../checks/targeted/globe-axioms.txt) and [15](../../checks/targeted/reservetip-axioms.txt) named theorems respectively, with only standard axioms. The linked local reductions have separate checks.
