# Two slope digits force seven solid nines

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Result

Assume the local hypotheses of [MatrixClan](../../proofs/Branch/TorusFiveArborBranchRayMatrixClan.lean) for a solid block $P$ of 27 A points in a mixed block of 81. These are precisely the hypotheses explained in [the distribution argument](branch-ray-matrix.md). In particular the 81 has a direction budget of 135, the output trits before $f$ are common, $f$ is binary, and a B point exists outside $P$.

The theorem `Tile.consequence` in [TileResult](../../proofs/Branch/TorusFiveArborBranchRayTileResult.lean) proves that each of the other two blocks of 27 has at least two solid A blocks of nine. Thus at least **seven of the nine blocks of nine are solid A**, and there are at least 63 A points. Except in the uniform $5,4,0$ case, there are at least 78 A points and two entire solid A blocks of 27. The irregular case from the previous table is excluded. These conclusions concern the local block under the stated assumptions. They do not prove that the entire 81 must be solid.

## How the projection works

Keep $x=i+3j+9k+27t$, and write $g,w$ for the next two trits after $f$. Fix a B anchor with first input trit $l$ and set $r=(A-B)/(i-l)$. The input variable after restricting to $P$ is $j+3k+9t$. Write $Z$ for the restricted output. For fixed $j,g$, all the corresponding $Z$ values agree modulo 243 by [MatrixJoin](../../proofs/Branch/TorusFiveArborBranchRayMatrixJoin.lean).

A diagonal $g-rj=\alpha$ contains nine points. A lifted slope $q$ from the B anchor to any of these points, taken modulo 9, is determined by $\alpha$. For any pair of points at this slope the condition at the next digit is
$$
  Z'-Z \equiv 27q\big((j'+3k')-(j+3k)\big)\pmod{243}.
$$
It projects each $k$ to a unique $k'$. At most three points can satisfy this condition simultaneously, since the slope has only three remaining lifts. Two cells on the diagonal therefore cannot each have a pair at two distinct $k$ values. This rules out the irregular $11,8,8$ profile in [TileNarrow](../../proofs/Branch/TorusFiveArborBranchRayTileNarrow.lean).

In the $4,4,1$ cases, for each $j$ the counts over $k$, in a suitable order of $g$, are
$$
   (0,2,2),\quad (2,1,1),\quad (1,0,0).
$$
The three exceptional entries occupy the same position $e_j$. Every diagonal encounters each type once. Their exceptional entries must align, since the first type leaves room for the second type's pair only at its hole, and the third type's singleton needs space too. Thus if $X_j=j+3e_j$ and $Z_{j,g}$ is any representative, the virtual positions obey
$$
   Z_{j,\alpha+rj}-Z_{0,\alpha}\equiv27q_\alpha(X_j-X_0)\pmod{243}.
$$
See [TileHole](../../proofs/Branch/TorusFiveArborBranchRayTileHole.lean) and [TileRep](../../proofs/Branch/TorusFiveArborBranchRayTileRep.lean).

The three $q_\alpha$ are distinct modulo 9, all congruent to $r\bmod3$. Summing gives the identity in [TileCharge](../../proofs/Branch/TorusFiveArborBranchRayTileCharge.lean)
$$
 \sum_g Z_{j,g}-\sum_g Z_{0,g}\equiv81rj\pmod{243}.
$$
The left side is independent of the anchor. A B anchor in the other sibling would give the opposite sign, impossible at $j=1$. This forces a second solid 27.

For $5,4,0$, the two occupied columns have counts $(1,2,2)$ and $(2,1,1)$. The exceptional entries again align. The three virtual links now run in a cycle between the columns. Their sum yields the nonvanishing condition in [TileBias](../../proofs/Branch/TorusFiveArborBranchRayTileBias.lean), which forces contacts of both signs in the smaller column by [TileTouch](../../proofs/Branch/TorusFiveArborBranchRayTileTouch.lean).

In both surviving cases there is a fixed virtual link across two different $j$ values. That link determines $q\bmod9$ for any B anchor in the chosen sibling. Two B anchors differing in their second trit would then see each other in a direction already filled by all 27 points of $P$. Thus every B point of one sibling lies inside a single nine. See [TileSqueeze](../../proofs/Branch/TorusFiveArborBranchRayTileSqueeze.lean) and [TileCluster](../../proofs/Branch/TorusFiveArborBranchRayTileCluster.lean).

## Verification

All 22 new modules passed targeted incremental Lean checks. The [axiom log](../../checks/targeted/branch-ray-tile-axioms.txt) covers all 64 named theorems. Only standard Lean axioms occur. The dependencies were cached.
