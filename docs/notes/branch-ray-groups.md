# A necessary monochrome class of nine at width 729

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Result

Suppose `Feasible 3 6 14 z`, so the 729-point graph has the arithmetic separation conditions needed at height exponent 14. Suppose also that the output is constant modulo 243 and its next trit uses at most two values. Then for some input class modulo 81, **all nine outputs agree modulo 729**.

The Lean statements are `Torus.Pencil.Arbor.Depth.BranchRay.Groups.nine729` and `frozen_nine` in [GroupClass](../../proofs/Branch/TorusFiveArborBranchRayGroupClass.lean). This extends the [trio obstruction](branch-ray-scaled.md) and allows arbitrary solid trios, including long runs of either type. It remains a necessary condition on one branch of the width-729 problem.

## Proof outline

Call an input residue class of size $3^j$ a block of size $3^j$. Write A and B for the two possible colors. Assume every block of nine contains both colors. Let $s$ bound the count of either color in each nine, initially $s=8$.

1. Restricting to a child block inherits the outside slope restrictions from each larger block. Since a point of the opposite color occurs in each sibling, every relevant slope has a strict margin below capacity. Moreover, a single projected slope line for the next trit occupies at most one third of the local points. [GroupNode](../../proofs/Branch/TorusFiveArborBranchRayGroupNode.lean) isolates both consequences. If a trio consists entirely of A points, its lower levels are either inactive or blocked by a point of color B. It therefore agrees through six output trits after restriction, and the margin in its block of nine forces agreement for all A points there. See [GroupTrio](../../proofs/Branch/TorusFiveArborBranchRayGroupTrio.lean).
2. If $s\ge7$, every nine attaining $s$ contains a solid trio. Its contribution to the cost for aligned points is at least $s+6$. A block of 27 attaining $3s$ would have all three children attaining $s$. The projection bound merges their agreements. This violates the available cost. Hence every 27 has count strictly less than $3s$, and the stricter margin now forces agreement throughout the A points of any 27 containing a nine attaining $s$. Its cost is at least $s+36$, including contributions from the other two nines. The outer blocks add at least $54(9-s)$ to the scaled cost, and $27(s+36)+54(9-s)>1215$. This excludes $s=8$ then $s=7$ for both colors. See [GroupLarge](../../proofs/Branch/TorusFiveArborBranchRayGroupLarge.lean).
3. Let $q$ bound either color in a 27, now with $q\le18$. If $q\ge14$ is attained for A, a nine within that 27 has at least five A points. Six A points either include a solid trio or comprise three pairs that merge by projection. If the largest count is five and $q\le15$, the tighter upper bound on the 27-point blocks gives the needed margin to join a trio pair with the rest of the nine. Within the 27, either a largest nine dominates or all three are equal and merge. See [GroupProbe](../../proofs/Branch/TorusFiveArborBranchRayGroupProbe.lean) and [GroupWeight](../../proofs/Branch/TorusFiveArborBranchRayGroupWeight.lean).
4. The next merge forces the containing 81 to have at most 40 A points by the same cost bounds. A 27 attaining $q$ in B therefore cannot occur within that 81. Consequently this 81 has at least $56-q$ A points. The resulting local price and outer contributions violate capacity. This lowers $q$ until $q=13$, contradicting that two colors cover 27. See [GroupSmall](../../proofs/Branch/TorusFiveArborBranchRayGroupSmall.lean) and [GroupReject](../../proofs/Branch/TorusFiveArborBranchRayGroupReject.lean).

## Verification scope

All eleven new modules passed targeted Lean checks with warnings treated as errors. The [axiom log](../../checks/targeted/branch-ray-groups-axioms.txt) covers all 48 named theorems in them. These checks used cached dependencies.
