# A majority in a group of 27

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

**[Caravan.peak729](../../proofs/Depth/TorusFiveArborCaravanConclusion.lean)**. Suppose a feasible graph on 729 inputs exists at height exponent 14. If all outputs agree modulo 243, color the inputs by the next output trit. Some input class modulo 27 has at least 14 of its 27 points in a single color. This holds regardless of how many colors are used locally. [Screen](screen.md) already requires all three colors globally. This gives a necessary condition on one branch of the width-729 problem, which remains open.

## Strategy

Assume every color appears at most 13 times in each group of 27. Subdivide such a group by the next input trit into three rows of nine, and each row into trios by the following trit.

* If a row is entirely A, no occupied B in another row can see both those nine A's and any C in the third row along a common direction, for three distinct colors. The nine A's exhaust the direction. Thus either a second row is entirely A or only two colors occur among the 27. Both alternatives give a majority. [This argument works at every scale.](../../proofs/Depth/TorusFiveArborCaravanSingle.lean)
* Therefore every nine is mixed. [Jetty](jetty.md) limits any one color in a nine to six points. A [small check](../../proofs/Depth/TorusFiveArborCaravanNine.lean) on the three trios of each nine leaves the count vectors (4,4,1), (6,2,1), (5,4,0), (6,3,0) and their permutations.
* The [table of three rows](../../proofs/Depth/TorusFiveArborCaravanTest.lean) implies at least two of every color in each group of 27. This enables the [Spire](spire.md) restriction.
* If a trio is solid, the nine containing it has a color A with a solid trio and five or six occurrences. Use the extra slope counts below, the Jetty charge bound and Spire to exclude every such pattern. This gives [no solid trio anywhere](../../proofs/Depth/TorusFiveArborCaravanHigh.lean). The independent [Thicket theorem](../../proofs/Branch/TorusFiveArborBranchRayThicketHigh.lean) now yields a majority, a contradiction.

## Slope counts inside 27

Use coordinates after removing the three fixed low input trits and dividing the output three times. For distinct rows i, l, h and distinct colors A, B, C, the three row-color pairs determine a common nonzero slope r over the field of three elements. A point x in the first cell sees each point y of the other two cells on one of only three refined slopes q modulo 9 with q = r modulo 3. The test is

    z(y) − z(x) = 9 q (y − x) modulo 81.

At most three such points in the other two rows together fit a given q. This is the earlier Chord capacity argument, applied in [Caravan.join_bound](../../proofs/Depth/TorusFiveArborCaravanUnit.lean).

When the A cell includes a solid trio and both exterior directions have positive counts, Jetty implies that all its outputs agree modulo 81. Two of its inputs in a common trio agree modulo 9, so they satisfy the displayed relation for every q. Thus each trio of A points stays together as viewed from another row.

1. If B and C both occur at least four times in the indicated rows, each requires at least two q's as seen from an A point in a solid trio. At a shared q, view the same relation from a B point. The whole solid trio and a C point would fit that q. This violates capacity three.
2. Suppose the A counts across its trios are (3,3,0). From a C point, two slopes are full, leaving a single slope for all the B's. When their count is two or three they must belong to a single trio.
3. Suppose instead the A counts are (3,2,0), with four B's and at least one C. From a C point the two A trios occupy two distinct slopes. Only one B can fit alongside them, so the third slope carries at least three B's. They must constitute a solid B trio.

For the last two claims, a pair of B's at one refined slope in distinct trios consumes a unit of internal direction load per endpoint. If k points with 2 ≤ k ≤ 3 are together at this slope and the exterior count plus 3k exceeds 12, each sees at most k−2 others from distinct trios. Each occupied trio thus contains at least two of these k points. Only one trio is possible. See [the load argument](../../proofs/Depth/TorusFiveArborCaravanThick.lean) and [the projection](../../proofs/Depth/TorusFiveArborCaravanForce.lean).

## Verification

The [count table](../../proofs/Depth/TorusFiveArborCaravanTest.lean) ranges over 21³ ordered triples of row profiles. The [implications from the slopes](../../proofs/Depth/TorusFiveArborCaravanModes.lean) and [exclusion](../../proofs/Depth/TorusFiveArborCaravanExclude.lean) link this finite calculation to feasible graphs. Both finite tests use `decide +kernel`. The [targeted audit](../../checks/targeted/caravan-axioms.txt) covers 49 named theorems across 17 files and reports only standard Lean axioms. The local work used existing compiled dependencies and has not been through a new clean release build.
