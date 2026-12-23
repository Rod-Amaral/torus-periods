# Every nine is mixed under the five-trit assumption

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

For a feasible width-729 graph at height exponent 14 with outputs constant modulo 243, color the inputs by the sixth output trit. Each input class modulo 81 is a group of nine. **[Landing.no9](../../proofs/Depth/TorusFiveArborLandingConclusion.lean) proves that none of these groups is monochromatic.** In each group of 27, any given color occurs at most 18 times by [Landing.all18](../../proofs/Depth/TorusFiveArborLandingGlobal.lean).

## What one exterior direction can tell us

Start in a group of 81 and a row of 27. The two other rows are mixed by [Atrium](atrium.md). At least one exterior direction is therefore available from a chosen color A. Suppose a group of nine within the row consists entirely of color A. Adapting the earlier [two-color argument](branch-ray-pure.md) shows that the next output trit splits each of the three trios in the nine into the same two labels with multiplicities two and one. The two majority points of each trio also agree on a further trit.

At this further trit take one majority representative per trio. A visible slope is forbidden between any two representatives. Their paired copies would make four points in a projection admitting at most three. Subtract the forbidden linear function from the three values. The difference is injective, hence a permutation of the field with three elements. The original values must be constant or lie along the opposite slope. In the latter case the first representative sees both majority points in both other trios, again exceeding capacity. This proves [agreement](../../proofs/Depth/TorusFiveArborLandingPairs.lean) using just one exterior direction.

The earlier lifting argument now confines any particular other color within either neighboring nine to a single trio. The line bound forbids the two other colors in opposite positions across the solid nine. At most six of the 27 points can therefore differ from A. This yields the [lower bound of 21](../../proofs/Depth/TorusFiveArborLandingCount.lean).

## Why 21 cannot fit

When both exterior directions are available, the projected-column bound rules out a second solid A nine. If both other colors occurred in the 27, [Bower.twin](../../proofs/Depth/TorusFiveArborBowerTwin.lean) would force that second solid nine. The remaining two-color case is covered by the adapted argument in [LandingReject](../../proofs/Depth/TorusFiveArborLandingReject.lean). More than 18 A's would force a solid A nine because a solid nine of a different color takes nine places, and [Jetty](jetty.md) limits A to six in every nine when all are mixed.

If a direction is missing, two neighboring rows each miss a prescribed color. Since neither is solid, applying the line bound from the other colors shows that both rows contain at least as many A's as the selected row. At least one has both exterior directions available. Its upper bound of 18 transfers back. See [Adjacent](../../proofs/Depth/TorusFiveArborLandingAdjacent.lean) and [Global](../../proofs/Depth/TorusFiveArborLandingGlobal.lean).

## Verification

The 17 modules passed targeted Lean checks with warnings as errors. The [axiom report](../../checks/targeted/landing-axioms.txt) covers 58 named theorems, including adaptations. This leaves the question of solid trios and the cases where the first output change occurs earlier.
