# Majority counts without assuming relative gain

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## What is proved

Let a feasible ternary graph have 729 inputs, a common prefix of five output trits, and sixth trit $f$. Suppose every input class modulo 243 contains at least two values of $f$. No restriction on the height exponent beyond feasibility is required. Then [Fern.model729 and Fern.large729](../../proofs/Branch/TorusFiveArborBranchRayFernModel.lean) prove the following.

* At least 324 of the 729 points have one value of $f$.
* At most two labels ever win a majority in a final trio. Every label that wins somewhere has more than 243 points.
* If two labels win, the third occurs at most 81 times. If just one label wins, its count is 486.
* The same proportional conclusions hold within the input classes of sizes 243, 81, 27, 9 and 3. In a class of size 243 with at least two winners, two points with the same label in the same final trio agree on the first ten original output trits. This follows from `ready243`, which gives exponent 9 after passing to the normalized child.

The [earlier majority-count method](../../proofs/Depth/TorusFiveArborQuorumScale.lean) used additional alignment hypotheses. The new argument recovers the count laws even if relative gain has yet to be proved. The gap to a period obstruction remains significant. An upper bound of 298 applies to a color with full relative gain 6 at height exponent 14. The alignment above covers only terminal pairs in specific nodes, so this upper bound does not yet follow.

## Projecting pairs

Write $W(A)$ and $S(A)$ for the numbers of trios that A wins or appears in, respectively. The count of A is their sum because each final trio is mixed and feasibility excludes a rainbow trio. A child containing $N$ trios has exactly $3N$ points.

In a parent with three such children, suppose a point of C in the third child sees A in the first child and B in the second along the same leading slope. For aligned terminal pairs, [four projected partners cannot use the same shortened slope](../../proofs/Branch/TorusFiveArborBranchRayFernPairs.lean), which has only three slots. This gives
$$
W_1(A)+W_2(B)\le N.
$$
[Equality](../../proofs/Branch/TorusFiveArborBranchRayFernZero.lean) fills every shortened slot and excludes internal contacts in the C child along this slope. Turning the projection around now gives [the additional inequality](../../proofs/Branch/TorusFiveArborBranchRayFernFirst.lean)
$$
W_2(B)+S_3(C)\le N
$$
when both winning counts are positive. The [counting argument](../../proofs/Branch/TorusFiveArborBranchRayFernSeal.lean) uses the extra inequality only in the equality case. Together with [strict density of every winner](../../proofs/Branch/TorusFiveArborBranchRayFernDense.lean), it then gives all the standard majority-count laws. A child whose trios all have the same winner A has $2N$ points of A. If the opposite B child has a B winner and the third child has C, the first two masses already exceed $3N$. Thus uniform child majorities are harmless in this projection step.

## Recovering the next trit locally

[The induction](../../proofs/Branch/TorusFiveArborBranchRayFernUp.lean) still needs to align the winning pairs of a uniform-majority child when its parent has two winners. In the [binary case](../../proofs/Branch/TorusFiveArborBranchRayFernBinary.lean), both signs have exterior contacts at every level. Otherwise the [other two children](../../proofs/Branch/TorusFiveArborBranchRayFernAcross.lean) must be binary, their B counts are [equal](../../proofs/Branch/TorusFiveArborBranchRayFernExterior.lean), and each exceeds $N$. The A child has a strict load bound of $2N/3$ for each sign. The [minority count](../../proofs/Branch/TorusFiveArborBranchRayFernExtra.lean) in the A child further reduces the available load.

* For a child of nine, one pair agrees on the next trit. The strict bound then [forces agreement across the six A points](../../proofs/Branch/TorusFiveArborBranchRayFernLevel.lean).
* For a child of 27, two of its nines have at least two copies of the same minority label. The [other nine](../../proofs/Branch/TorusFiveArborBranchRayFernEighteen.lean) aligns by a projected-slot argument and the strict bound gives agreement across all eighteen A points. In each exterior binary 27 the [largest B class](../../proofs/Branch/TorusFiveArborBranchRayFernLeader.lean) similarly forces agreement. [Three exterior representatives](../../proofs/Branch/TorusFiveArborBranchRayFernRelay.lean), one from each first input class of the exterior child, then occupy all three slots available to internal contacts in each nine of A. This supplies [the remaining digit](../../proofs/Branch/TorusFiveArborBranchRayFernIsland.lean).
* For a child of 81, the analogous exterior representatives [still exist](../../proofs/Branch/TorusFiveArborBranchRayFernResound.lean). If the three exterior B counts coincide, a [finite linear inequality](../../proofs/Branch/TorusFiveArborBranchRayFernCommon.lean) forces a common next trit somewhere in all three classes. The [projection bound](../../proofs/Branch/TorusFiveArborBranchRayFernScreen.lean) applied at depth two then lets [a single exterior sign](../../proofs/Branch/TorusFiveArborBranchRayFernOneSign.lean) force agreement in a nine whose three pairs are individually aligned. The remaining issue is the first extra trit in the 81.

If that trit varies among the 54 A points, every constituent 27 must have variation. In each 27, at least one of the three nines has variation. Its two siblings must have [opposite extreme minority counts](../../proofs/Branch/TorusFiveArborBranchRayFernExtremes.lean), and both minority labels must occur in the varying nine. Hence each minority occurs at least four times per 27. This forces both exterior signs at every 27, and at least [sixteen A points](../../proofs/Branch/TorusFiveArborBranchRayFernSixteen.lean) in one next-trit class there. But the minority count over the 81 is now at least twelve, reducing the internal load of the 81 to at most fourteen per sign. The sixteen aligned points therefore [force agreement in a neighboring 27](../../proofs/Branch/TorusFiveArborBranchRayFernScattered.lean), a contradiction.

## Verification

The 44 source modules ending in [FernModel](../../proofs/Branch/TorusFiveArborBranchRayFernModel.lean) passed incremental Lean checks with warnings treated as errors. The [axiom inspection](../../checks/targeted/branch-ray-fern-axioms.txt) covers 123 theorems. This is a local research check using the existing dependency cache.
