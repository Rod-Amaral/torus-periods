# A group of 81 containing exactly one solid group of 27

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Assume a feasible graph on 729 inputs at exponent 14 with four common output trits. Call the fifth trit the color. A group of $3^j$ inputs is a residue class modulo $3^{6-j}$. Select an 81 containing exactly one solid 27, of color A. The [first reduction](branch-ray-forge.md) makes the 81 binary and gives at least six A points in each of the nine groups of size nine.

[The new bound](../../proofs/Branch/TorusFiveArborBranchRayGlenLift.lean) gives at least 153 A points in the enclosing 243. If one of the two neighboring groups of 27 contains exactly 18 A points then the bound improves to 171. The argument does not assume that every 81 has this pattern.

## The case of 18

Each of the three nines in this neighbor has six A points and three points of the other color B. In each nine, the A points form two solid trios. The two exterior B directions rule out different next trits on these trios. A projected diagonal from a B point in the third group of 27 allows at most nine points on that diagonal. Consequently the six A points in one nine cannot line up with the six A points of another at the exposed sign. The [alignment lemma](../../proofs/Branch/TorusFiveArborBranchRayGlenSix.lean) gives a common next trit for all 18 A points.

In the solid 27, each count of the next digit is divisible by nine. Indeed both exterior signs are visible, so these counts are equal across the three nines, and the B points in the group of 18 reach all three input residues at the next level. The [projection theorem](sheaf.md) makes each of the three equal counts divisible by three. A single count of 27 is impossible. In that case the full coverage leaves zero internal load at one sign in every nine of the solid 27. This yields agreement beyond the permitted cost. See [Glen.disperse](../../proofs/Branch/TorusFiveArborBranchRayGlenClear.lean).

Choose a nonzero sign and count the next output trit on A after subtracting the sign times the input residue. If all internal loads for this sign in the 81 were at most 17, the column containing the 18 could have no A points from either other group. The two remaining columns in the solid group must then contain 18 and nine A points. This excludes the column containing 18 from the third group as well. Its at least 18 A points would have to share the last column with the nine points, violating the assumed load bound. This is [Glen.eighteen](../../proofs/Branch/TorusFiveArborBranchRayGlenSpots.lean).

Each sign therefore uses at least 18 units of internal load somewhere. At most $81-3\cdot18=27$ exterior points per sign can contribute. Adding the two signs gives at least $63+162-2\cdot27=171$ A points in the 243.

## The remaining counts

The two neighboring counts in the 81 are multiples of three. If both exceed 18, the 81 contains at least $27+21+21=69$ A points. [Foray.far](branch-ray-foray.md) gives at most 40 exterior points per sign. Rounding down to a multiple of three gives 39. The resulting total is at least $69+162-2\cdot39=153$.

## Verification

The four Glen modules passed targeted Lean checks. All 12 declarations in the [axiom report](../../checks/targeted/branch-ray-glen-axioms.txt) depend only on standard Lean axioms.
