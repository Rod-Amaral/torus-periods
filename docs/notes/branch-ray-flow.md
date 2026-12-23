# Direction budgets descend under a common output prefix

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Result

Let $p$ be any prime. On a feasible graph $z$ of size $p^{m+1}$, suppose all outputs agree modulo $p^D$. If $z_i$ is the restricted graph after fixing one input digit $i$, then
$$
p\,N_{m,b+1,D}(z_i,x) \le N_{m+1,b,D+1}(z,i+px).
$$
Here $N$ sums the direction charges from level $D$ through level $D+b$, inclusive. Each charge is the maximum load at its level and sign among points with the same earlier output digits as the chosen point. The signs are the nonzero residues, with zero also included at the last level.

The inequality is `Torus.Pencil.Arbor.Depth.BranchRay.Flow.step` in [FlowStep](../../proofs/Branch/TorusFiveArborBranchRayFlowStep.lean). It holds with no restriction on the number of colors. The companion `step_three` uses the project's existing ternary `Reserve.need`.

## Reason

All points outside the chosen input branch are charged in some direction at level $D$ or later, since the outputs have the common prefix. There are $(p-1)p^m$ such points. Sum the level-$D$ capacity inequalities over nonzero signs. The exterior charges at that level use part of this capacity. The remaining capacity pays the full restricted level-$D$ charges multiplied by $p$, including the maximizations. This works since the exterior term at a given sign is identical across the restricted points with matching earlier output digits. The restricted level-$D$ charges are therefore at most the scaled exterior charges at later levels. All later restricted loads and their gaps descend with the usual factor of $p$.

[FlowUpper](../../proofs/Branch/TorusFiveArborBranchRayFlowUpper.lean) packages the iteration as `Budget.down`. At width 729 with height exponent 14 and all outputs equal modulo 243, every block of 81 has
$$
N_{4,3,4}(z_{i,j},x) \le 135.
$$
The corresponding limits for 243 points and 27 points are 405 and 45. These are simultaneous limits on all indicated directions, with the maxima already included.

The four source files passed incremental Lean checks. The [axiom log](../../checks/targeted/branch-ray-flow-axioms.txt) covers all 14 named theorems. Dependencies were cached.
