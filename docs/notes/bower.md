# A restriction on three-color groups

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Assume a width-729 graph at height exponent 14 whose first five output trits are fixed. The next output trit gives the three colors. Fix an input residue modulo 3. This group of 243 is partitioned into three groups of 81 by residues modulo 9. Inside each group of 81 are three groups of 27 by residues modulo 27.

## Why some group of 81 uses all three colors

If each group of 81 were missing a color, [Shuttle](shuttle.md) would make every trio split two to one. The earlier counting theorem for such trios allows at most two colors to win any trios in the group of 243. All three colors occur by [Pillar](pillar.md). Each is present at least 28 times in one of the groups of 81, more than the number of trios there. Each must therefore win a trio, a contradiction. See `tri81_somewhere`.

## What a monochromatic group of 27 would require

Let its color be A. Its parent group of 81 must use all three colors, since the two-color case forbids even a monochromatic trio. The line bound prevents a pair of the two remaining colors in opposite positions across the solid A row. With both other colors present, they have to occur in the same row. This forces another row entirely of color A. See `twin`.

In an 81-point group with 54 or more points of color A, both exterior directions for A must be present in the enclosing group of 243. If one were absent, each of the other groups of 81 would miss one color and hence contribute at least 28 points of each of the remaining two. One direction would see at least 54 + 28 = 82 points against capacity 81. See `large_dir`.

Together these give the configuration in [BowerConclusion](../../proofs/Depth/TorusFiveArborBowerConclusion.lean), including bounds on later directions inherited from the enclosing groups. The reduction has no assumption on the colors of the other groups of 81.

## Verification

Six Lean modules passed targeted checks with warnings as errors. [Axiom report](../../checks/targeted/bower-axioms.txt) for the 14 named theorems.
