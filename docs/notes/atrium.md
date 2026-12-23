# No solid group of 27 under the five-trit assumption

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

**[Atrium.no27](../../proofs/Depth/TorusFiveArborAtriumConclusion.lean)**. Suppose there is a feasible graph on 729 inputs at exponent 14. If all outputs agree modulo 243, color the inputs by the next output trit. Every input residue class modulo 27 has at least two colors.

## Two rows of one color

By [Bower](bower.md), a solid row of 27 in a group of 81 would force another solid row of the same color A. The last row contains witnesses of both colors B and C. Bounds on the later directions are available for A.

We use the earlier argument for a binary group of 81, retaining a specified witness outside the solid row. The key change in the [budget calculation](../../proofs/Depth/TorusFiveArborAtriumBalance.lean) concerns a proposed column containing six points in each of the three nines of the solid row. Each rival color can occupy at most nine positions in another row. Thus the last row contains at least nine A's. Along with 27 in the second row, that gives the 36 required in the two neighboring rows together.

## Why the remaining possibilities fail

Now inspect the next output trit in a solid row. The [classification](../../proofs/Depth/TorusFiveArborAtriumShapes.lean) leaves a repeated 5,4,0 distribution or a pattern of 4,4,1 distributions. In the latter case the [sum of lifted coordinates](../../proofs/Depth/TorusFiveArborAtriumDirection.lean) determines the exterior slope uniquely. The witnesses of B and C lie in the same exterior row and require different slopes. Consequently [each solid row has the repeated 5,4,0 distribution](../../proofs/Depth/TorusFiveArborAtriumUnique.lean).

In each row, fifteen points share one trit and twelve share another. The fifteen-point trits must match across the two rows. Otherwise a tilted projection would contain at least 30 points with room for only 27. In the first row the smaller class contains a point with internal load at least four in the direction toward the fifteen-point class of the second row. Passing up a level multiplies the internal load by three. The fifteen exterior points then give a total load at least 3 × 4 + 15 = 27. The inherited strict bound is 26. See [the final contradiction](../../proofs/Depth/TorusFiveArborAtriumConflict.lean).

## Verification

The 21 local Lean modules passed targeted checks with warnings as errors. The [axiom report](../../checks/targeted/atrium-axioms.txt) covers 93 named theorems, many of which generalize or adapt earlier proofs from the BranchRay files. They are counted as checked declarations, with no claim that they are independent discoveries. This result leaves smaller monochromatic classes and earlier output splits to analyze.
