# Propagating a local obstruction at width 729

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Suppose there is a feasible graph for width 729 and height exponent 14. Suppose its first five output trits are common, and color by the next trit. The input positions form nested sets of size 3, 9, 27, 81 and 243 by fixing successively fewer low input trits.

**Spire.restrict729** assumes every nine has more than one color, and every group of 27 contains at least two of each color. Fix a nine with six occurrences of A, three of them in one single-color trio. Assume both nonzero directions from this cell have positive counts in its group of 27. Then at least one of the two neighboring nines contains fewer than three A's.

## Why this follows

The quantity called pressure in the Lean files records two facts. The points of color A agree on output trits through a given depth D, and at least one of them has a lower bound on the direction budget it needs at levels D and D+1. The budget counts both used slots and slots reserved by other points with common output digits. The ingredients for this accounting are in [Reserve](reserve.md), [Confluence](confluence.md) and [Jetty](jetty.md).

Assume instead that the two neighboring nines contain at least three A's apiece. The positive counts in both directions give strict spare capacity at the earlier levels in the nine. The same holds for the larger groups because all three colors occur in every group of 27. Within the nine, the solid trio and this strict inequality force agreement through D = 6 and a lower bound of 12 on the budget. The lift from nine to 27 uses the strict inequality in the equality case of the counting bound.

| Group size | Minimum number of A's | Lower bound on budget | Available budget |
| ---: | ---: | ---: | ---: |
| 9 | 6 | 12 | 15 |
| 27 | 12 | 42 | 45 |
| 81 | 16 | 130 | 135 |
| 243 | 28 | 402 | 405 |
| 729 | 64 | 1242 | 1215 |

For the next two lifts, if the current cost is c and there are at least k points of this color, then three times c plus k exceeds the next available budget. This forces the points to continue agreeing through D in the larger group. Each sibling contributes at least its count of A's to the larger cost, giving 3 × 42 + 4 = 130 and 3 × 130 + 12 = 402. At the root the cost is at least 3 × 402 + 36 = 1242. The contradiction at the last line only needs the cost bound, without any further agreement conclusion.

## Verification and scope

The six files from `TorusFiveArborSpirePressure.lean` through [SpireHeight](../../proofs/Depth/TorusFiveArborSpireHeight.lean) passed incremental Lean checks. See [the axiom report](../../checks/targeted/spire-axioms.txt). This is a conditional exclusion. The hypotheses on the graph are still needed.
