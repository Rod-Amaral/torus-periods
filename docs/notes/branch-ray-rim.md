# An 81-point block forced at width 729

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Result

At width 729 and height exponent 14, suppose a feasible graph $z$ has all outputs equal modulo 243 and its next trit $f$ uses at most two values. Then **one entire input residue class modulo 9 has all 81 of its outputs equal modulo 729**.

The Lean theorems are `Rim.eightyone729` and `Rim.frozen_eightyone` in [RimClass](../../proofs/Branch/TorusFiveArborBranchRayRimClass.lean). This is a necessary condition on a candidate graph. Whether one exists remains open here.

## Proof

Assume every class of 81 is mixed. The [27-point theorem](branch-ray-pure.md) provides a solid A block $P$ of size 27. Work inside the enclosing 81 with the [local hypotheses and trits](branch-ray-matrix.md) used for that block. By [Mesh](branch-ray-mesh.md), both siblings $Q,R$ are mixed, and the next output trit $g$ in each nine of $P$ has the same two counts, five of $U$ and four of $V$. All 15 points of type $U$ in $P$ agree through the following trit $w$.

1. In each of $Q,R$ there are at least two solid A nines by [Tile](branch-ray-tile.md). Consider any of these nines. The [local table](../../proofs/Branch/TorusFiveArborBranchRayMeshLocal.lean) and [RimFacing](../../proofs/Branch/TorusFiveArborBranchRayRimFacing.lean) force a 6-to-3 split of $g$, with two of the majority value $T$ in every trio. The two in each pair agree in $w$. A B point in the opposite mixed sibling provides a projection bound of three for one sign. In this direction two distinct pairs cannot coincide, as that would require four places. Thus the $w$ values on the three pairs are constant or affine of opposite sign. The affine case would give a load of four in that sign, exceeding capacity. All six points therefore agree through $w$ by [RimFixed](../../proofs/Branch/TorusFiveArborBranchRayRimFixed.lean).
2. Because all 81-point classes are mixed, the two neighboring classes in the enclosing 243 provide B points in both directions. Each direction at any A point has a lifted projection with at most nine matches. If $T\ne U$, use the direction from the six equal points to the $U$ points of $P$. The lifted projection contains all six, plus the five from one nine in $P$. The chosen lift determines that nine uniquely by its nonzero first trit. The resulting 11 matches are impossible. [RimForce](../../proofs/Branch/TorusFiveArborBranchRayRimForce.lean) thus gives at least 12 A points with $g=U$ in each of $Q,R$.
3. In a nine of $P$ the five $U$ points consist of two pairs and one singleton. [RimPay](../../proofs/Branch/TorusFiveArborBranchRayRimPay.lean) gives a charge of at least five at levels 5 and above for a suitable point, from three units within its own pair and two from the other pair. In $P$ this gives $10+3\cdot5=25$. In the enclosing 81 the charge at those levels is at least $12+12+3\cdot25=99$.
4. Each sign at level 4 has peak load at least $3\cdot4+12=24$ by combining [the four-point encounter inside $P$](../../proofs/Branch/TorusFiveArborBranchRayTileTouch.lean) with the twelve points in the corresponding sibling. The total is at least $99+2\cdot24=147$, above the [flow limit](branch-ray-flow.md) of 135. [RimDue](../../proofs/Branch/TorusFiveArborBranchRayRimDue.lean) proves this contradiction.

## Verification

All 11 files passed incremental Lean checks. The [axiom log](../../checks/targeted/branch-ray-rim-axioms.txt) covers all 40 named theorems, with only standard Lean axioms. The dependencies were cached.
