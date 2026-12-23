# A single possible arrangement in 81 inputs

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

In a candidate graph of width 729 and height exponent 14 with four constant output trits, call the fifth trit the color. An input group of size $3^j$ is a class modulo $3^{6-j}$. A group is solid if all its colors agree.

The [previous result](branch-ray-fjord.md) gives a solid nine somewhere. Focus on the 81 containing this nine. If each of its three groups of 27 is mixed, [Stage.pattern](../../proofs/Branch/TorusFiveArborBranchRayFerryBoundary.lean) leaves exactly one possible table of color counts, up to renaming rows and colors.

| Group of 27 | A | B | C |
| --- | ---: | ---: | ---: |
| Containing the selected solid nine | 15 | 12 | 0 |
| First neighbor | 9 | 18 | 0 |
| Second neighbor | 9 | 18 | 0 |

At least one solid A nine occurs in the first row. The theorem supplies a necessary condition, without asserting that this pattern occurs.

## How the projection works

The [height-independent argument](../../proofs/Branch/TorusFiveArborBranchRayFloodWide.lean) adapts the earlier one-direction argument from the Landing files. If a solid A nine lies in a mixed row and both exterior directions are present for A, the first two local output trits on the nine agree. [Stage.price](../../proofs/Branch/TorusFiveArborBranchRayFerryPrice.lean) then bounds three times the local A count plus the A counts in the other two rows by 63. Combining this bound with the elementary direction inequalities gives [at most 18](../../proofs/Branch/TorusFiveArborBranchRayFerryLimit.lean) for each row and color, including where a direction is missing. In consequence, every solid nine is [silent through local level 2](../../proofs/Branch/TorusFiveArborBranchRayFerryQuiet.lean).

A projection onto slopes modulo nine gives an extra obstruction. For a solid A nine, take distinct other colors B and C in distinct other rows. A B point and a C point each see the same direction modulo three from an A anchor in that nine. They cannot use the same slope modulo nine. If they did, the B point would see all nine A points plus that C point in a single slope residue, which can contain at most nine. Thus their two sets of slope residues [are disjoint](../../proofs/Branch/TorusFiveArborBranchRayFerryScope.lean) among the three possible lifts.

A set of more than nine points in one row needs two residues. Even six points need two if they are spread across different nines and the exterior contribution is at least 21. Indeed, one residue would force an internal contact with three or more other points, exceeding the remaining allowance of two. This yields [Stage.prohibit](../../proofs/Branch/TorusFiveArborBranchRayFerryProhibit.lean), which excludes separated B and C sets when both are spread out and the counts are high enough.

The remaining steps first [exclude an 18 containing a solid nine](../../proofs/Branch/TorusFiveArborBranchRayFerryEighteen.lean), then [prove that any six in the same color in a row must be spread across different nines](../../proofs/Branch/TorusFiveArborBranchRayFerrySpread.lean). A row containing a solid nine must use two colors, with a solid nine among the 15 points of its larger color. The projection obstruction now forces each neighboring row to favor the same other color. The cost bound of 63 forces exactly nine of the first color in each neighboring row.

## Verification

The local incremental Lean checks covered the eight Flood modules and thirteen Ferry modules. The targeted axiom reports for [Flood](../../checks/targeted/branch-ray-flood-axioms.txt) and [Ferry](../../checks/targeted/branch-ray-ferry-axioms.txt) covered 46 and 51 theorem declarations respectively and listed only standard Lean axioms.
