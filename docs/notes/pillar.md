# Three colors in every group of 243

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

**[Pillar.tricolor243](../../proofs/Depth/TorusFiveArborPillarConclusion.lean)**. In a feasible graph on 729 inputs at height exponent 14 whose first five output trits are common, the next trit takes all three values in **each** residue class of inputs modulo 3. This strengthens the [global three-color requirement](screen.md). It leaves open whether such a graph exists.

## Reduction to two colors in one row

Write a row for a class of 243. No group of 81 is solid by [Confluence](confluence.md). If a row omits a color, a [test of the nine presence bits](../../proofs/Depth/TorusFiveArborPillarSigns.lean) gives a two-color row where both colors see both nonzero directions outside that row. The row found by the test may differ from the original one.

Fix this row. The exterior points give the strict load margins and projection bounds used in the earlier two-color arguments. The [Rim](branch-ray-rim.md) argument now excludes a solid 27 within the row. The [Pure](branch-ray-pure.md) argument excludes a solid nine. The [local six bound](jetty.md) limits either color to six points in each nine. The [Lean reduction](../../proofs/Depth/TorusFiveArborPillarRows.lean) uses no two-color assumption on the other rows.

## The three-level count

Remove the first input and output trit to work at width 243. Count the last three direction levels 5, 6, 7 together. This moves the required depth of agreement from six to five in the key comparison. There is no need to estimate the densities of the two colors in the other 243-point rows.

Let q be the greatest number of occurrences of either color in any group of 27 in this row. Then 14 ≤ q ≤ 18. Choose a group attaining q in color A. Let n be the number of A points in the enclosing 81.

1. In a nine with a maximal A count in the chosen group of 27 there are five or six A points. They agree through depth five. Their required cost at some A point is at least seven. The five-point case with counts (2,2,1) uses [Frost.price_five](../../proofs/Branch/TorusFiveArborBranchRayFrostFive.lean). A solid trio or six points are handled by the earlier bounds. See [Pillar.nine_five](../../proofs/Depth/TorusFiveArborPillarNine.lean).
2. The A points of the chosen 27 agree through depth five. If the three counts in the nines differ, the largest forces agreement by a strict load bound. If equal, all three majorities merge by the projection inequality. The required cost is at least q + 3 × 7 − 6 = q + 15.
3. Suppose first that all A points of the enclosing 81 agree through depth five. Then the cost reaches n + 2q + 45. Each other 81 contains at least 81 − 3q occurrences of A. The budget of 405 gives

       3(n + 2q + 45) + 2(81 − 3q) ≤ 405,

   or n ≤ 36. If any 81 has 3q occurrences, all its groups attain q, and their majorities merge. The same inequality would imply 3q ≤ 36, impossible. With every 81 strictly below 3q, a strict load bound forces the assumed agreement for the 81 containing our chosen group. See [Depth](../../proofs/Depth/TorusFiveArborPillarDepth.lean) and [Drop](../../proofs/Depth/TorusFiveArborPillarDrop.lean).
4. The other color has at least 45 points in this 81. It cannot reach q in either neighboring group of 27, since that would bound its own count by 36. Therefore n ≥ q + 2(28 − q) = 56 − q ≥ 38, a contradiction.

The [axiom report](../../checks/targeted/pillar-axioms.txt) covers 30 named theorems across nine incrementally checked Lean files. Only standard Lean axioms were reported. The new files and their dependencies have not undergone a clean release build.
