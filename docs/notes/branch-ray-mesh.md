# A solid 27 in a mixed 81 is unique

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Result

Assume [the same local hypotheses](branch-ray-matrix.md) for a solid block $P$ of 27 A points in a mixed block of 81. In [MeshUniform](../../proofs/Branch/TorusFiveArborBranchRayMeshUniform.lean), `Mesh.isolated` proves that **neither sibling of $P$ can be solid A**. The second theorem `Mesh.uniform` then leaves only the uniform $5,4,0$ case in $P$. The [two-digit projection](branch-ray-tile.md) still gives at least two solid A nines in each sibling.

## Proof outline

Label the siblings $Q,R$, with $Q$ mixed. Suppose $R$ is solid A. Let $P_u,Q_u,R_u$ count A points of next trit $g=u$. For any three distinct trits $u,v,w$, projection gives $P_u+Q_v+R_w\le27$. Both solid blocks have one of the distributions $(15,12,0),(12,12,3),(9,9,9)$, up to permutation.

1. If $Q$ has at least 24 A points, summing the bounds for its three colors gives enough to force $P_u=R_u$ and $Q_u\le P_u$ for every $u$. If it has fewer than 24, both solid blocks have distribution $(15,12,0)$, and their 15-point columns agree by projection. Either way a 15-point column in $P$ would give a corresponding one in $R$. This contradicts the strict direction bound of 26, since the four-point cell in $P$ has an internal contact of cost 12 in either required direction by [TileTouch](../../proofs/Branch/TorusFiveArborBranchRayTileTouch.lean).
2. Thus $Q$ contains at least 24 A points, and the deficits $\delta_u=P_u-Q_u$ sum to at most three. For an A point of $P$ with $g=u$, each nonzero direction at level 4 satisfies
   $$
     3\,\mathrm{load}_{P}<P_u+\delta_v,
   $$
   where $v$ is the corresponding trit in $Q$. This is [MeshDelta](../../proofs/Branch/TorusFiveArborBranchRayMeshDelta.lean). If $P_u=9$ for all $u$, the internal loads are at most three. In each column two cells have size four, so variation in the next trit $w$ would create a load of four. Constancy in every column contradicts the nonzero slope of the trace in [TileCharge](../../proofs/Branch/TorusFiveArborBranchRayTileCharge.lean).
3. In the remaining uniform $4,4,1$ case each column consists of three cells of equal size $n=P_u/3$. A zero deficit at $v$ forces $w$ constant on every other column. Indeed, one sign has load below $n$, so any variation would be affine in the opposite sign, with load $2n$ exceeding its bound of $n$. The trace identity then forces nonconstant affine variation at $v$ itself, also impossible. Hence each deficit is one. The only possible distribution in $Q$ is $(11,11,2)$.
4. All B points in $Q$ lie in one nine. Each of the two solid A nines has next-trit counts divisible by three by the small projection table of [PureBag](../../proofs/Branch/TorusFiveArborBranchRayPureBag.lean), applied using weaker local hypotheses in [MeshLocal](../../proofs/Branch/TorusFiveArborBranchRayMeshLocal.lean). The mixed nine therefore has six A points with next-trit counts $(2,2,2)$. A solid A trio in it would have constant next trit, leaving only trios of exactly two A points apiece. The two A points in each trio must agree in the next trit. The three resulting distinct pairs give an internal load of four where at most three fit.

## Verification

All 16 source modules passed targeted incremental Lean checks. The [axiom log](../../checks/targeted/branch-ray-mesh-axioms.txt) covers all 62 named theorems. Only standard Lean axioms occur. The dependencies were cached.
