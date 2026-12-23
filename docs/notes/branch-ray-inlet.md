# A gap in the possible counts inside 81

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Result

In every normalized group satisfying `Layer 3 3 6 z f`, each label occurs either **at most 54 times or at least 75 times** (`Inlet.gap`). In fact, a group of 27 inputs with one label throughout implies at least 75 copies of this label in its parent 81 (`Inlet.large`).

In particular, for a proposed `Feasible 3 6 14 z` at width 729 with the first four trits constant, if a group of 243 is constant at the fifth trit, [Horizon](branch-ray-horizon.md) makes the result applicable in all three groups of 81 inside it, for each value of the sixth trit. The actual possibilities there are at most 54 or from 75 to 80 because `Passage.fresh` excludes 81. See `Inlet.gap729`.

## From a projected 27 to two possibilities

Consider a full group of 27 of label $A$ in an 81. The [Guyot argument](branch-ray-guyot.md) gives at least 63 matches in the 81 and at most nine exceptions on either sign. An exception projects onto the full 27, where we write $g$ for the next trit. Write $M_{iu}$ for the number of copies of $u$ in the $i$-th group of nine of this 27. The projection gives a nonzero sign $r$ with
$$M_{iu}+M_{i+1,u+r}+M_{i-1,u-r}=9.$$
The cost from level four onward in the 27 is at most 33, since the total budget in the 81 is 135 and the other groups supply at least 36 matches.

The new step extends the count restrictions on the projected 27 to this budget of 33. A constant group of nine would force the entire 27 constant, but `Peak.full_big` would then cost at least $18+3\cdot6=36$. Suppose a final trio in row $i$ is entirely $u$. Its cost is at least three, and so the number $d$ of copies of $u$ in the other two rows satisfies $27+d\le33$. The projection identity and the opposite sign bound imply $M_{iu}\le d$. They also bound each internal load of the nine by two. A split from the trio would charge at least three on one sign. Thus the whole row's copies of $u$ agree on another digit. Their cost now gives
$$27+d+3(M_{iu}-3)\le33,$$
so $M_{iu}\le3$. The checked table for groups of nine then excludes such trios entirely.

If some other group of 27 has four or more points of some label $B\ne A$, the projected direction has load at most seven. This precludes any $M_{iu}=1$. Together with the projected identity and the two load inequalities the rows are all identical and binary, with counts $(5,4,0)$ or $(6,3,0)$ in a common order. The [divisibility result](branch-ray-gale.md) gives a factor of three for each cell, leaving only $(6,3,0)$. The six-point class agrees on one further digit in each nine. The charge is at least $12+3\cdot7=33$ in the 27. The budget of 135 now forces exactly 63 matches in the 81. If no such $B$ exists, each sign contributes at most three exceptions by the single-label restriction, giving at least 75 matches.

## Eliminating 63

At 63, any nonzero exception label in a neighboring 27 occurs exactly nine times. In the full 27, a minority point sees at least six charges on the corresponding sign. By `Reciprocal.color_bound`, the nine exterior points occupy at most three of the neighboring 27's final trios. They therefore fill those trios. The general lemma `Inlet.coverage_full` proves that when a residue class counting inequality is sharp, each touched residue class is full. It applies for arbitrary prime and depth.

Every final trio in either neighboring 27 is now constant. A small checked table shows that in any such 27 some label occurs at least ten times. This forces 18 copies of $A$ in each neighboring 27. Each of these two groups gives the exterior conditions needed by the other. The [Landing argument](landing.md) would force 21 copies of a label if a nine were constant. Thus every nine is mixed, and because its trios are constant some label occurs six times there. The [Porch argument](porch.md) puts its count in the 27 between 12 and 15. The possible counts here are 18, 9 and 0, which finishes the exclusion.

## Verification and limits

The eleven `TorusFiveArborBranchRayInlet` proof modules passed targeted Lean checks with warnings treated as errors. [All 38 named theorems](../../checks/targeted/branch-ray-inlet-axioms.txt) report only Lean's standard axioms. The result leaves the high-count case with at most six exceptions and the fully mixed case open.
