# A single majority throughout a mixed ternary graph

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

[Ice.whole729](../../proofs/Branch/TorusFiveArborBranchRayIceUniform.lean) treats the candidate with width 729 and height exponent 14. Suppose the first five output trits are constant and every terminal trio of inputs varies in its sixth output trit. Then **one color occurs twice in every one of the 243 trios**. This leaves the distribution of the minority colors open.

## One direction is enough in a dense block

An exterior anchor provides a [bound](../../proofs/Branch/TorusFiveArborBranchRayIceRay.lean) on the points of a projected direction at every deeper level. If a color occupies more than half of each child and all children agree internally to the next output digit, the one available direction precludes a child-to-child difference of that slope. Over the three-element field the only other nonconstant pattern would have all three children on a line of the opposite slope. Their masses would then exceed its capacity. This argument [lifts agreement](../../proofs/Branch/TorusFiveArborBranchRayIceVeil.lean) from each majority pair throughout any block consisting exclusively of such pairs, assuming the requisite agreement for the pairs themselves.

## Ruling out two winners

By [Pillar.tricolor243](../../proofs/Depth/TorusFiveArborPillarConclusion.lean), every block of 243 contains all three colors. If two colors win trios, then the third wins none, and its presence in every block of 243 forces the numbers of wins of the other colors to agree across those blocks. Thus each block has both winners. This gives one extra common digit on every winning pair, on top of the agreement already guaranteed within its 243.

If an 81 has 54 points of one color, every trio there has that winner. The lifting argument then gives six extra digits of relative agreement there, leading to a [pressure of at least 135](../../proofs/Branch/TorusFiveArborBranchRayIceRow.lean). The neighboring blocks and pressure transfer rule exclude this. Consequently each 81 contains both winners, each with more than 27 points.

The [previous result](branch-ray-floe.md) nevertheless forces a uniform majority in one 27. Its 18 matching points achieve six extra digits of agreement and a pressure of at least 33. Exterior contributions leave less than 18 units of load per direction, forcing agreement throughout the enclosing 81. Its count is at least 36 and its pressure at least 117. [Lifting this once more](../../proofs/Branch/TorusFiveArborBranchRayIcePeak.lean) exceeds the available budget.

## Verification

The 8 modules ending in [IceUniform](../../proofs/Branch/TorusFiveArborBranchRayIceUniform.lean) passed incremental Lean checks with warnings treated as errors. The [axiom inspection](../../checks/targeted/branch-ray-ice-axioms.txt) covers 30 theorems. This is a local check using the existing dependency cache.
