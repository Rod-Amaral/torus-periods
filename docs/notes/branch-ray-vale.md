# Two full rows in the three-label case

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Results

Assume a [feasible graph](two-digit-threshold.md) of width $3^6=729$ and height exponent 14. Suppose its first five output trits are constant and the sixth trit $f$ takes all three values. **If one input class of 81 is solid in $f$**, then [two entire classes of 243 have that same value A](../../proofs/Branch/TorusFiveArborBranchRayValeSize.lean). Each other color occurs at most 81 times in the remaining row, so A occurs at least 567 times. Each of the two solid rows has identical counts of the seventh trit $g$ in its three blocks of 81. In fact [every solid 81 has all three seventh-trit values](../../proofs/Branch/TorusFiveArborBranchRayValeMany.lean), without any hypothesis on the number of values taken by $f$.

These statements do not give an initial solid 81 or exclude this case.

## The exceptional row

The [earlier result](branch-ray-prism.md) gives a full 243 of A, say in input row $i$. At any ternary width, if another row contains a point B, that point uses an entire direction for the encounters with the A row. Therefore the third row cannot contain C, since that direction from B would meet both A and C. With all three values present this [concentrates both B and C in one row](../../proofs/Branch/TorusFiveArborBranchRayValeSeparation.lean), say $l$.

Take a solid row $i$, and write $g$ for the next trit on it. The two exterior values in $l$ give both projected directions. For each sign $r$, the points in $i$ of each given $g-rj$, with $j$ the second input digit, have [count at most 81](../../proofs/Branch/TorusFiveArborBranchRayValeFace.lean). The two sets of diagonal sums and the three row sums [force identical counts](../../proofs/Branch/TorusFiveArborBranchRayValeFlat.lean) for the three 81s in $i$. Write $s_u$ for their common count of $g=u$. For any such point in one of these 81s, its internal level-5 load $L_r$ satisfies
$$
  \#\{x:f(x)=A+r(l-i)\}+9L_r \le 3s_u .
$$
Indeed the other two 81s contribute $81-s_u$ points to this sign, at scale three. In particular $3L_r<s_u$. The identical counts and the inequalities hold in the corresponding sizes at every ternary width.

## Why the seventh trit uses all three values

Restrict to a solid 81, stripping two input and output digits. The local trit $g$ is at position four. By [Zebra.minimum](branch-ray-zebra.md), each 27 has every count at most 14. If $g$ used just two values in the 81, each 27 would therefore have counts 14 and 13. Choose a value with total $s\ge41$ and a 27 containing 14 of it.

In either sign, any point in this 14-cell has at least 13 exterior encounters with the other label. That leaves at most four units of load per sign inside the 27. The [cell argument](../../proofs/Branch/TorusFiveArborBranchRayZebraBill.lean) requires at least $14+13=27$ units at levels five and above at some point in the cell. The two level-four peaks in the 81 are each at least 14, by taking a 14-cell in a different input class from the anchor. The [budget](../../proofs/Branch/TorusFiveArborBranchRayValePlate.lean) is therefore at least
$$
  14+14+(41-14)+3\cdot27=136,
$$
above the limit of 135. Hence all $s_u$ are positive. Their minimum is at most 27, giving the bound of 81 on each exterior label.

## Further restriction inside a solid 243

The following argument applies whenever both exterior signs are visible, with no restriction on the other input rows. Take any 81 and a cell of size $n\ge12$ with $g=u$ inside a 27 in this 81. Suppose its local graph fulfills the [cell hypotheses](../../proofs/Branch/TorusFiveArborBranchRayZebraCell.lean). This includes $n\ge13$ when the two exterior contributions in the 81 to that cell are both at least 13. Put $s=s_u$.

When $s\le3n$, the [strict inequality](../../proofs/Branch/TorusFiveArborBranchRayValeRidge.lean) $3L_r<s$ forces agreement on one more trit across this whole column in the 81. It also gives $3L'_r<n$ for the level-five load inside the selected 27. A nine with at least $m\ge n/3$, $m\ge4$, of this label and a pair inside it already have the required initial agreements by the cell argument. [Lifting one more level](../../proofs/Branch/TorusFiveArborBranchRayValeSpine.lean) forces a charge of at least $n+2m+3$ at levels six and above in the 27. Paying this from the [405-unit budget](../../proofs/Branch/TorusFiveArborBranchRayValeBudget.lean) in the 243 gives
$$
  5s+6n+18m\le216+2\min_v s_v.
$$
Thus [the respective upper bounds on $s$](../../proofs/Branch/TorusFiveArborBranchRayValeRaise.lean) for $n=12,13,14$ are $24,16,14$ under $s\le3n$.

## Verification

The ten modules passed incremental Lean checks with warnings treated as errors and cached dependencies. The [axiom log](../../checks/targeted/branch-ray-vale-axioms.txt) covers all 44 named theorems with only the standard Lean axioms.
