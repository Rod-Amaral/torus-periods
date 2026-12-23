# The sixth trit must take all three values

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Result

Suppose a [feasible graph](two-digit-threshold.md) exists for width $729=3^6$ and height $3^{14}$. If the outputs $z$ agree modulo $3^5$, the sixth trit of $z$ must take **all three values**. See [Screen.tricolor729](../../proofs/Depth/TorusFiveArborScreenTricolor.lean). The hypothesis about the first five trits is important. Other positions for the first variation remain to be studied, and the theorem leaves the three-color case at this position open.

Two previous results enter the argument. Under a two-color restriction, [one of the three rows of 243 is entirely one color](../../proofs/Branch/TorusFiveArborBranchRayZebraClosed.lean). Even with all three colors, [one solid block of 81 forces its entire parent row of 243 to be solid](branch-ray-prism.md).

We prove a further restriction without assuming a two-color palette. If a row is entirely $A$, then in each other row **each specified color $B\ne A$ is absent from some block of 81**. Different colors may be absent from different blocks. Thus with only two colors available, both other rows would contain a solid 81 of color $A$, forcing $A$ everywhere. With six common trits, the graph can be divided down to exponent 13 by the quiet-level reduction, contrary to [the height lower bound for powers of three](../../proofs/Geometry/TorusFiveArborNineTimes.lean).

## Proof of the missing block

Assume instead that $B$ occurs in all three blocks of 81 in one other row. Apply [uniform projections](sheaf.md) with $k=2$. In any 81 of the solid row, consider the seventh trit $g$ and let $M_{iu}$ count points of value $u$ in the three blocks $i$ of 27. The column totals are multiples of three. If the members of a column in one row all agree on the eighth trit, [the column contains at least three times that entry](../../proofs/Depth/TorusFiveArborScreenBlock.lean).

For an entry $n$, let $x,y$ be the sums along the two nonzero diagonals through it, excluding the entry. They constrain the available load inside its block of 27 by $x+3L_+\le27$ and $y+3L_-\le27$. The [bounds on charges](../../proofs/Depth/TorusFiveArborScreenCharge.lean) and the [resulting inequalities](../../proofs/Depth/TorusFiveArborScreenRule.lean) restrict triples of the 75 possible ordered rows. Grouping by residues modulo three keeps the verification small enough to run in pieces. The [kernel-checked conclusion](../../proofs/Depth/TorusFiveArborScreenFlat.lean) is that all rows are equal and have maximum entry 12.

A separate [four-point argument](../../proofs/Depth/TorusFiveArborScreenFour.lean) narrows the possible rows. In a block of nine where a given value occurs four times, the four points have a common next trit within each occupied trio. If one direction is unavailable, variation of that trit would place all four points on the same projected line. When the other direction has an outside contact the line has capacity three. Using [the resulting equality](../../proofs/Depth/TorusFiveArborScreenTen.lean) in the earlier counting argument rules out minimum entry at least four when the maximum is twelve. The only possible common row is therefore a permutation of $(12,12,3)$.

## Seven groups in six places

Fix the two labels with count 12. For either such label, in each 27, [the remaining budget is at most 21](../../proofs/Depth/TorusFiveArborScreenTight.lean). This forces the 12 points to occur [four in each nine](../../proofs/Depth/TorusFiveArborScreenPattern.lean). Within each four they agree on the next two trits, but the next trit cannot agree across all twelve. Choose a point and a group of four in another nine where this trit differs. Work inside the original 81. Relative to the point, the four partners have input difference of order one and a common nonzero leading slope $r$ at level four. Choose the neighboring 27 where the *other* count-12 label also gives slope $r$ from this point. It supplies three more groups of four.

Distinguish the three possible next digits of the slope. For each of these three classes let $a$ be the number of partners from the first group of four assigned to it, and $b$ the number of entire outside groups assigned to it. Each internal partner occupies three exact slopes. Each outside group occupies four, since the four members agree on the relevant digits. There are nine exact slopes per class, giving $3a+4b\le9$. The internal partners assigned to the same class must belong to one trio, and at most two members of a trio have the specified label. Hence $a\le2$. The two inequalities imply $a+b\le2$. Summing gives at most six, while the four internal partners and three outside groups require at least seven. The [slope weights](../../proofs/Depth/TorusFiveArborScreenWeight.lean), [trio bound](../../proofs/Depth/TorusFiveArborScreenSame.lean), [counts](../../proofs/Depth/TorusFiveArborScreenClaims.lean), [capacity](../../proofs/Depth/TorusFiveArborScreenSeats.lean) and [contradiction](../../proofs/Depth/TorusFiveArborScreenSeven.lean) are formalized separately.

## Verification

The [73 named results](../../checks/targeted/screen-axioms.txt) were checked incrementally with cached dependencies and warnings as errors. The cases were checked by Lean's kernel in five batches. The audit lists only standard axioms. See also [the propagation and two-color statements](../../proofs/Depth/TorusFiveArborScreenCompletion.lean).
