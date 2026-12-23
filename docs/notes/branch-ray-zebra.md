# A solid 243 in the two-label case

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Precise result

At width $729=3^6$ and height exponent $14$, let $z$ be a feasible graph constant modulo $243$, and let $f$ be its next output trit. If $f$ uses at most two values, then **one entire input residue modulo 3 has constant output modulo 729**. The Lean results are [Zebra.full729 and Zebra.frozen243](../../proofs/Branch/TorusFiveArborBranchRayZebraClosed.lean).

The [companion result](branch-ray-route.md) had reduced the remaining case to a mixed 243-point row with two solid 81-point blocks of the same label A. The new proof rules out that case. The statement alone does not determine the least period at width 729. In particular it allows a solid 243 and makes no assertion about the case in which $f$ uses three values.

## Local restrictions on 27 points

In an 81-point solid block, after removing two common input and output trits, the graph has height exponent 12. Its first four output trits are constant. Call its next trit $g$, followed by $w$. Every 27-point row satisfies the hypotheses of [Basin](../../proofs/Branch/TorusFiveArborBranchRayPeakBasin.lean), with the upper bound 27 on the sum of peak loads from level 4 onwards. These hypotheses alone give a new bound
$$
12\le\max_u\#\{g=u\}\le14
$$
on the counts within any such row. See [Zebra.minimum](../../proofs/Branch/TorusFiveArborBranchRayZebraTilt.lean).

* For the upper bound, the [earlier table](../../proofs/Branch/TorusFiveArborBranchRayPeakChart.lean) only leaves a possible exception of 18. Each of the three nines would then contain six points of that label, with two per trio. In a suitable nine, each sign has two exterior points in another nine that project to distinct slope residues modulo 9. Indeed that other nine contains either two or three of the selected exterior label, one per occupied trio, and the level-3 bound on their mutual contacts ensures two of them can be chosen with zero mutual weight for the sign. By [reciprocal counting](../../proofs/Depth/TorusFiveArborReciprocalTrade.lean), they occupy two of the three slots and leave internal load at most one. A pair with a common following trit now forces all six to agree on it. The resulting cost of at least $18-6+3\cdot7=33$ contradicts the budget 27. See [ZebraHeavy](../../proofs/Branch/TorusFiveArborBranchRayZebraHeavy.lean).
* If the maximum is below 12, the remaining cells of size at least two have enough contacts from both signs to force agreement at the required levels within each nine and trio. The [Quorum rule](../../proofs/Branch/TorusFiveArborBranchRayZebraChange.lean) then rules out these counts. It also shows that if the maximum is 12 and the minimum is at least 4, some column of size 12 has nonconstant $w$.

## A single exterior direction at 81 points

Write $M_{iu}$ for the $g=u$ count in the $i$-th 27. A B point outside the 81 but in the same 243 gives a nonzero sign $r$. Projection in that direction gives all three diagonals of sum 27 and strict load below 27 at level 4. These are the hypotheses of [Side](../../proofs/Branch/TorusFiveArborBranchRayZebraSide.lean), along with feasibility, the prefix and the 135-unit budget.

For an occupied cell of size $n=M_{iu}$, put
$$
E_s=M_{i+1,u+s}+M_{i-1,u-s}.
$$
Within the chosen 27 the level-4 load $L_r$ satisfies $3L_r<n$, and the opposite load satisfies $3L_{-r}\le27-E_{-r}$. For $n\ge12$ and $E_{-r}\ge13$, the two bounds force $w$ constant on the cell. The delicate equality $n=12$ and $L_{-r}=4$ uses the [three-row argument](../../proofs/Branch/TorusFiveArborBranchRayZebraPanel.lean). If a point differs from a constant four-point block, its opposite-sign contacts with the block saturate that sign. The third block then has to agree with the first, exceeding the strict bound in the other sign.

Lifting to a pair gives, for some point of this cell, a cost from level 5 onward of at least $n+11$ if $n=12$ and $n+13$ otherwise. Paying for the two peak loads and the rest of the same column at the 81-point scale leaves [one pattern up to permutation](../../proofs/Branch/TorusFiveArborBranchRayZebraSpent.lean). Every row has counts $12,12,3$, each column sums to 27 and the three small cells lie on one opposite diagonal. This finite step is [checked in Lean](../../proofs/Branch/TorusFiveArborBranchRayZebraArray.lean).

The two level-4 peaks are each at least 24. Consequently the 27-point cost for a point in a 12-cell is at most $ (135+12-24-24-27)/3=24$. This forces the 12 points to split $4,4,4$ across the nines and gives the next level of agreement there and in each trio. A 3-cell has only one point per nine. If both level-5 signs throughout the 81 had load below 12, a 12-cell would force agreement on $w$ across the whole corresponding column. The [Quorum rule](../../proofs/Branch/TorusFiveArborBranchRayZebraBurst.lean) is incompatible with three equal counts of 27 and this much agreement. Hence some point and some sign have **level-5 load at least 12**.

## Returning to the mixed 243

The level-4 peak of 24 in direction $r$ leaves at most $81-3\cdot24=9$ points of label B in the third block. The two exterior blocks together contain at least 153 points of label A. In either sign, the projection bound at the 243-point scale gives a maximum exterior contribution of $81-27=54$ for each of the three $g$-values of the first block. The three contributions sum to at least 153, so each is at least $153-2\cdot54=45$. The point of level-5 load at least 12 now costs at least $45+3\cdot12=81$, contradicting the strict bound below 81. See [ZebraCross](../../proofs/Branch/TorusFiveArborBranchRayZebraCross.lean) and [ZebraClosed](../../proofs/Branch/TorusFiveArborBranchRayZebraClosed.lean).

## Verification

The 22 new modules passed targeted incremental Lean checks. The [axiom log](../../checks/targeted/branch-ray-zebra-axioms.txt) covers all 79 named theorems with only the standard Lean axioms. The finite tables use the Lean kernel. Dependencies were cached.
