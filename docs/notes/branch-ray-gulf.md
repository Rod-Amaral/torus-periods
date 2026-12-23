# All solid groups of 27 share a color

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Suppose there is a feasible graph on 729 inputs at exponent 14 whose first four output trits are common. Write A for the fifth trit on any solid group of 27. [Gulf.same729](../../proofs/Branch/TorusFiveArborBranchRayGulfTogether.lean) proves that A is the same on every solid group of 27. The theorem does not require the groups to belong to the same group of 243.

## An incidence calculation

Take a group of 243 with a solid group of 27 whose color is A. Suppose that at most 162 points of the 243 have color A. Pick an 81 containing this solid 27. Its number $N$ of A points is at least 69. Indeed, two solid groups imply this by [Glass](branch-ray-glass.md). With just one solid group, a neighboring count of 18 would give at least 171 A points in the 243 by [Glen](branch-ray-glen.md). The remaining two neighboring counts are at least 21 each.

Arrange the $N$ points in a $3\times3$ matrix by input group of 27 and sixth output trit. Each row has between 15 and 27 points. The exterior charges on the two signs from the 243 into the chosen 81 total at least 69, since the two other groups of 81 contain at most 93 A points between them. Each charge is at most 40 by [Foray](branch-ray-foray.md). Both signs occur, so every diagonal of either slope has at most 27 points by projection. For each nonempty cell, the two diagonal counts through it, excluding the cell itself, add to at most 31. For one fixed slope the corresponding count is at most 15 throughout.

For a nonempty cell of size $x$ in a row of size $r$ and a column of size $s$, the diagonal inequality reads

$$
N-r-s+x\le31.
$$

A nonempty column must occupy at least two rows since $N-27>31$. If it occupies two, adding the two inequalities gives $N-s\le62-15=47$. With three rows the result is $2(N-s)\le93$.

Suppose every column is nonempty. At a zero cell the two diagonal totals add to at most $47-15=32$. Each is at least $N-54\ge15$, since the other two parallel diagonals have at most 27 points each. So each is at most 17. On the slope with bound 15 any diagonal consisting of three positive cells has total at most 22 by adding their three inequalities. All three parallel diagonals therefore have total at most 66, contradicting $N\ge69$. The [matrix argument](../../proofs/Branch/TorusFiveArborBranchRayGulfColumn.lean) proves one column is empty. The others have size at least $N-47$ whenever positive.

## Excluding a second solid color

Suppose a different group of 243 contains a solid group of 27 of a different color. It contains at least 153 points of its own color by Glass and at most 162 by [Gate](branch-ray-gate.md). The same holds for the first group. These 153 exterior points leave at most 30 units of load on A points at one sign in the first 243.

Consider the sixth output trit shifted by that sign times the input residue inside the 243. Its three counts in the chosen 81 still satisfy the preceding conclusions. They cannot consist of just one nonzero count. That would give agreement on all the A points in the 81, allowing another digit to be forced inside the solid 27 and violating the remaining direction capacity. Thus one count exceeds 30 and the other is at least $N-47$.

The two other groups of 81 contain at least 84 A points between them. Each group with more than 54 must contain a solid 27 and therefore satisfies the same two-column condition. A group with exactly 54 would leave at most 39 A points in the last group, forcing each of the three colors to occur there. Projection at both signs then applies to every color in the group of 54. Its mixed nines give [a cost of at least 162](../../proofs/Branch/TorusFiveArborBranchRayGulfPay.lean), exceeding the enclosing budget since $3\cdot162+84>567$.

A presence in any shifted column forces the other two counts there to add to at most 30. The [integer inequalities](../../proofs/Branch/TorusFiveArborBranchRayGulfPressure.lean) now have no solution. In particular a count over 30 excludes both neighbors from its column. The smaller of the two occupied columns leaves at most $30-(N-47)$ for one neighbor whenever both neighbors are present there. These exclusions account for the zero entries too. This proves [Gulf.Basin5.press](../../proofs/Branch/TorusFiveArborBranchRayGulfForce.lean), which rules out the two different solid colors.

## Verification

The 12 Gulf modules passed targeted Lean checks. All 39 declarations in the [axiom report](../../checks/targeted/branch-ray-gulf-axioms.txt) depend only on standard Lean axioms.
