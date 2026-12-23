# Counting the cost of exceptions in the agreement argument

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## A general bound

Take a ternary block, with three rows labeled by input residue. Select points of one color A with common output through d trits. Suppose one row has k selected points which share their next output trit B. Each other row has at least j selected points. Suppose any nonzero direction at this trit carries at most q units of load on any selected point.

In the chosen row fix a point with cost at least c after passing to the child and counting levels from d+1. If the parent cost at this point, counting from d through the same terminal level, is at most 3c + R, then

    R < 2k  and  R + q < 2(k + j)

suffice for all selected points in the parent to have trit B. See [Shoal.gather_limited](../../proofs/Depth/TorusFiveArborShoalLift.lean) for the exact hypotheses.

Assume a point x has a different trit. The line from x through the k distinguished points uses a nonzero sign r. The opposite sign cannot also occur from a point with a different trit to those k points, since the two directional maxima together would cost at least 2k. Thus all exceptions are on the same line in the input and output trit plane.

Let L and M count contacts with x in directions r and −r, and let E count selected points with trit B outside the distinguished row. Every selected point in the third row either lies along r or has trit B and lies along −r. Hence L + M ≥ k + j and L + E ≥ k + j. The [cost of matching points](../../proofs/Depth/TorusFiveArborShoalAgree.lean) is in addition to the directional maxima. Consequently L + M + E ≤ R and L ≤ q, contradicting R + q < 2(k + j). The argument allows a positive number of matches outside the distinguished row even when charging a potential exception.

## Width 729

As in [Pillar](pillar.md), suppose the height exponent is 14 and all first five output trits are common. If a group of 81 lacks a color, [Shoal.select81](../../proofs/Depth/TorusFiveArborShoalSelect.lean) gives a two-color group of 81 in the same 243 where both colors see both exterior signs at the parent level. Every trio inside this selected group splits two to one. The choice of group can change.

By Pillar both signs are also available at the root. The [Rim and Pure reductions](../../proofs/Depth/TorusFiveArborShoalStrong.lean) exclude solid groups of 27 and nine in the selected group. Thus both colors occur between three and six times in each nine, and between nine and eighteen times in each 27. Either internal direction at level three has load at most six.

If a trio is solid, the [nine-point table](../../proofs/Depth/TorusFiveArborCaravanNine.lean) supplies a color with a solid trio and k ≥ 5 occurrences in the nine. Their outputs agree through four trits in the nine and one [costs at least 12](../../proofs/Depth/TorusFiveArborShoalCost.lean). Apply the general bound in the 27 with c = 12, R = 9, j = 3 and q = 6. Here 9 + 6 < 2(5 + 3). The agreement forces cost at least 3 × 12 + 6 = 42 at the next scale. Passing to the group of 81 gives at least 3 × 42 + 2 × 9 = 144 against its budget of 135. See [Shoal.gather81](../../proofs/Depth/TorusFiveArborShoalTower.lean).

The [incremental audit](../../checks/targeted/shoal-axioms.txt) checks 21 named declarations and uses only standard Lean axioms. The two-color group without solid trios still needs to be excluded.
