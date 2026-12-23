# Seven profiles inside a solid 81

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Precise conclusion

Use the [81-point theorem](branch-ray-rim.md) at width 729 and height exponent 14. The hypotheses are a feasible graph $z$, with outputs constant modulo 243 and at most two values A and B of the next trit $f$. If a 243-point block is solid, the next target already holds. Otherwise [PeakCases](../../proofs/Branch/TorusFiveArborBranchRayPeakCases.lean) gives a solid A block $P$ of 81 inside a mixed block of 243, after exchanging the two colors if needed. There are three remaining alternatives.

- Another 81 in this block of 243 is also solid A.
- Both siblings of $P$ contain B and **all 81 outputs of $P$ agree modulo 2187**.
- Both siblings contain B, and the next output trit $g$ varies in $P$. Then every final trio in $P$ has a 2-to-1 split in $g$. Each block of 27 in $P$ has exactly the same $g$-counts, in the same order. Up to one common permutation of the columns, these counts are
  $$
   (9,9,9),\quad (10,9,8),\quad (11,8,8),\quad (12,9,6),\quad
   (12,8,7),\quad (18,9,0),\quad (18,6,3).
  $$

These are necessary possibilities. This step gives no construction and does not settle width 729.

## Proof of the third alternative

Within $P$, remove the first two common input and output trits. The local graph on 81 inputs has height exponent 12. Trit $g$ is at position 4. In each of the other two blocks there is a B anchor. Together they project the 81 A points in both signs. The first lifted slope trit in each sign gives three diagonal sums of 27. Subtracting these equations and the three row sums gives equality of the three rows of counts by [PeakFlat](../../proofs/Branch/TorusFiveArborBranchRayPeakFlat.lean). Each sign also has strict margin at level 4.

Take one block of 27 and restrict once more. In this block $g$ is at position 3. It cannot be constant by equality of the row counts. Every input has total charge at most 27 for levels 4 and above, since [the 81-point budget of 135](branch-ray-flow.md) pays for 54 exterior points before scaling the internal charges by three. Call the resulting local hypotheses `Basin`. The main steps are as follows.

1. **Every trio splits.** If a nine is constant in $g$, the next trit $w$ in this nine has one sign with strict margin at level 3. A solid trio in $w$ would need at least nine units in the nine. Otherwise the [small table](../../proofs/Branch/TorusFiveArborBranchRayPeakTight.lean) yields a column of at least five in $w$ and a load of at least two in each sign. These loads limit each exterior charge at level 3 to three, so the $g$-column in the 27 has size at least 21. But at least six units in the nine imply a total of at least $21-9+3\cdot6=30$. The precise argument in [PeakMono](../../proofs/Branch/TorusFiveArborBranchRayPeakMono.lean) and [PeakMissing](../../proofs/Branch/TorusFiveArborBranchRayPeakMissing.lean) also handles the nine being the entire column. Next a solid trio in a mixed nine has an open sign both at level 2 from the nine and at level 3 from the 27. This forces at least three units in the trio and nine in the nine. Thus the whole $g$-column belongs to that nine, and the other 18 points fill both signs at level 3. The next trit $w$ must then agree on the column, so the charge bound forces the column to have size at most three. [PeakTable](../../proofs/Branch/TorusFiveArborBranchRayPeakTable.lean) rules out this possibility and leaves nine-point rows with counts $6,3,0$, $6,2,1$, $5,4,0$, or $4,4,1$.
2. **Controlling large columns.** Write $n$ for the size of one $g$-column in the 27, and $m$ for its size in a chosen nine. Under the two exterior load conditions in [PeakAnchor](../../proofs/Branch/TorusFiveArborBranchRayPeakAnchor.lean), a pair in the nine forces agreement in $w$ throughout its cell. At $m\ge4$, the charge of that cell is at least $m+1$, so $n+2m\le24$ by [PeakCharge](../../proofs/Branch/TorusFiveArborBranchRayPeakCharge.lean). Applying these restrictions and both direction capacities to the possible rows gives [18 initial profiles](../../proofs/Branch/TorusFiveArborBranchRayPeakChart.lean). The finite check uses Lean's kernel.
3. **Paying for both signs in the 81.** If the largest column has size $9\le n<18$, [PeakProfile](../../proofs/Branch/TorusFiveArborBranchRayPeakProfile.lean) finds a cell of size $m\ge4$ and $3m\ge n$ with agreement in $w$. The two exterior anchors imply $3\,\mathrm{load}_{27}<n$ at level 4. Hence all $n$ points agree in $w$, since a point differing from the chosen cell would meet all $m$ of its points. The same argument inside that cell forces additional agreement using the pair. Thus [PeakBill](../../proofs/Branch/TorusFiveArborBranchRayPeakBill.lean) charges at least $n+2m+3$ at levels 5 and above for a suitable point. For **each positive column size** $s$ both signs inside the 81 have a peak of at least $27-s$ at level 4. The other two 27s contribute $2n$ at later levels. Consequently
   $$
     2(27-s)+2n+3(n+2m+3)\le135.
   $$
   [PeakSpend](../../proofs/Branch/TorusFiveArborBranchRayPeakSpend.lean) applies this bound, retaining the integer rounding at $n=14$, and leaves the seven profiles listed above.

## Verification

The 20 new files passed targeted incremental Lean checks. The [axiom log](../../checks/targeted/branch-ray-peak-axioms.txt) covers all 73 named theorems with only standard Lean axioms. The dependencies were cached.
