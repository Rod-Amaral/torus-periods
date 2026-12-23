# Two different sixth trits outside every full group of 243

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Statement

Assume a hypothetical `H : Feasible 3 6 14 z` at width 729 and `T : Tint 3 6 4 z f`, so that the first four output trits are constant and $f$ records the fifth. Let one group of 243 have $f=A$ everywhere. Then outside that group there must be at least two points with $f=A$ and different sixth trits. This is `Horizon.varies`. By `Passage.site`, the resulting sixth-trit data satisfy `Layer 3 3 6` in every group of 81 inside the original group (`Horizon.site`).

## Proof

Suppose the exterior points with $f=A$ have common sixth trit. The [Haven argument](branch-ray-haven.md) gives at least 711 matches with $A$ overall and at least 234 in each neighboring group of 243. In each neighbor, at least two of the three groups of 81 match $A$ throughout. Each neighbor also has at least one exception to $A$ because another full group of 243 already implies the desired variation.

Take such a full group of 81 within one neighbor, after restricting twice. This graph $Z$ agrees for four output trits. Each exception in the other neighbor gives a projected direction at level four in $Z$ with all nine classes equally represented and load below 27 on its sign. An exception in the same neighbor gives a similar direction at level three for each subsidiary group of 27, with load below nine. These statements follow from `Horizon.sight`.

Write $n$ for the number of matches with $A$ in the chosen neighbor. Two restrictions give a bound for the cost at levels five to seven,
$$9 c_5\le 1701-(711-n)-3(n-81)\le765.$$
Thus $c_5\le85$. The two signs at level four together cost at most $26+27$, giving $c_4\le138$. Each subsidiary group of 27 then has cost at most $(138-54)/3=28$ from level four.

The next output trit on each such group has the following restriction. No label count is congruent to one modulo three. Indeed, the strict load condition and the cost bound exclude a constant group of three, and the remaining possible triples of rows of nine can be checked by the kernel against the projection and load inequalities. This is `Flex.residue`. For an anchor with label count $a$ in its group of 27, the level-four load for the projected direction on the 81 is $27-a+3b$ for an integer $b$. It cannot equal 26. Consequently $c_4\le137$, so the subsidiary cost is at most 27.

At this sharper bound, `Zebra.minimum` and the same projection force each group of 27 to have counts $(4,4,1)$ in every row of nine, after permuting labels. Each of the two larger labels then has 12 points, so the load on its projected sign within the group of 27 must be below four. The opposite sign is visible because all three labels occur in the other groups of 27. By `Horizon.warm`, the two large classes each agree for another output trit, since otherwise the 12 members would project into a class of capacity nine. This contradicts `Prism.fail`.

## Verification and scope

The seven `TorusFiveArborBranchRayHorizon` proof modules passed targeted Lean checks with warnings treated as errors. [All 17 named theorems](../../checks/targeted/branch-ray-horizon-axioms.txt) report only Lean's standard axioms. The conclusion requires a group of 243 constant on the fifth trit. The existence of such a group and the case where the exterior sixth trits do vary are still open.
