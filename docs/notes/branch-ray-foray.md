# When a solid group constrains directions two levels up

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Here a group of $3^j$ inputs is a residue class modulo $3^{6-j}$. A group is solid if all its points have the same fifth output trit, called its color. The assumptions at width 729 are feasibility at height exponent 14 and four common output trits. The [previous reduction](branch-ray-forest.md) guarantees at least one solid 27 under these assumptions.

[Foray.far](../../proofs/Branch/TorusFiveArborBranchRayForayFar.lean) bounds the two directions from the group containing a solid subgroup, even if the containing group is mixed. In the table $A$ is the solid color. The bound applies separately to either nonzero direction from an $A$ point in the middle group to the two other groups of that size within the largest one.

| Solid group | Middle group | Largest group | Exterior count per direction | Count of A in largest group |
| ---: | ---: | ---: | ---: | ---: |
| 27 | 81 | 243 | at most 40 | more than 135 |
| 81 | 243 | 729 | at most 121 | more than 405 |

Moreover [Foray.same](../../proofs/Branch/TorusFiveArborBranchRayForayFar.lean) shows all solid groups of the first size in the largest group have the same color. The table leaves open whether a feasible graph of this kind exists.

## The proof

Write $P=3^{a+1}$ for the solid group size. The [budget condition](branch-ray-forge.md) is $3M<6(a+1)+\mathrm{penalty}(a)$, which holds here for $M=7$. The key intermediate fact is [Foray.over_half](../../proofs/Branch/TorusFiveArborBranchRayForayCore.lean). Fix either nonzero direction. Some A point in the middle group has internal load greater than half of $P$ at the next level. Multiplying its load by three to include it in the largest group leaves at most half of $3P$ for the exterior. Summing the two exterior bounds and using the first-level result gives the last column of the table.

Suppose instead that every A point has internal load at most $q<P/2$. Let $m,p$ count A in the two neighbors of the solid group within the middle one. The first-level result gives $m+p>P$.

* Count A by its next output trit in the three groups of size $P$. Shift these trits by subtracting the direction times the input residue. Within any column of the resulting array, every positive entry requires the other two entries to sum to at most $q$. Each such point sees the two other entries along the chosen direction.
* In the solid group no entry is $P$. That would give one more common trit, and the small load would force silence through the level at which the budget is already too small.
* When $2(m+p)<3P$, both earlier exterior directions must be visible to the solid group. Their total is $2P-m-p$ and each is at most $P/2$. For each visible direction the [projection count](../../proofs/Branch/TorusFiveArborBranchRayForayDiagonal.lean) makes all three diagonal sums in the next trit equal to $P/3$. With both directions visible, the count $n$ of a next trit in the solid group splits evenly among its three subgroups. The other cells on either diagonal through a positive cell then use $(P-n)/3$ of the local capacity. The exterior contribution in that direction is therefore at most $n$. Adding gives [the lower bound](../../proofs/Branch/TorusFiveArborBranchRayForayCounts.lean) $2n\ge 2P-m-p$ for every positive $n$.

[Two elementary arithmetic lemmas](../../proofs/Branch/TorusFiveArborBranchRayForayNumeric.lean) finish the array argument. If both neighbors have more than $q$ copies of A, the column restrictions contradict the three constraints above. Otherwise one neighbor has at most $q$ copies of A, so the first-level direction inequalities force the other to be solid A. Applying the same constraints to both solid groups contradicts the column restrictions.

## Verification

The seven Foray modules passed targeted Lean checks. All 32 declarations in the [axiom report](../../checks/targeted/branch-ray-foray-axioms.txt) use only the standard Lean axioms.
