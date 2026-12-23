# How a solid input group affects the larger groups

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

The [previous result](branch-ray-forest.md) assumes a feasible graph on 729 inputs at exponent 14 with four common output trits. It forces a group of 27 inputs agreeing on their fifth trit. Here the color again means the fifth trit, and a group of size $3^j$ is a class modulo $3^{6-j}$.

[The new threshold](../../proofs/Branch/TorusFiveArborBranchRayForgeMass.lean) applies separately at three scales, with no maximality assumption.

| Solid group | Size of enclosing group | Count of its color in enclosing group |
| ---: | ---: | ---: |
| 27 | 81 | $>54$ |
| 81 | 243 | $>162$ |
| 243 | 729 | $>486$ |

## Why the threshold holds

[The general inequality](../../proofs/Branch/TorusFiveArborBranchRayForgeScale.lean) works in a ternary graph with an upper bound $M$ on the normalized direction cost. Let $3^{a+1}$ be the size of the solid group. If $3M < 6(a+1)+\mathrm{penalty}(a)$, every exterior sign contributes at most half the size of the solid group. Here the penalty is 3 for $a=0$ and 5 for $a>0$, from the existing lower bound on unavoidable unused space.

Indeed, a larger exterior contribution would leave less than half the local slope capacity at that sign at every point. The gap lemma would make that direction empty. The common output prefix then forces silence on all earlier levels. This would give relative agreement throughout the group, whose lower cost contradicts the inherited budget. For our parameters $M=7$, the inequality applies from groups of 27 upward. Adding the two exterior bounds yields the counts above.

## The case of exactly one solid 27 in an 81

[Pair81.six](../../proofs/Branch/TorusFiveArborBranchRayForgeSide.lean) shows that in this case every group of nine in the 81 contains at least six of the solid color A. The other two groups of 27 must use the same second color B because a B and a third color in different neighboring groups would violate the direction bound against the 27 A points.

If a neighboring 27 contains a solid A nine, that nine must have a nonempty direction at level zero. Otherwise it would [cost too much](../../proofs/Branch/TorusFiveArborBranchRayForgeLeak.lean) after adding the A points from the other two groups of 27. The resulting direction loads force every other nine in that 27 to contain at most three B points.

If no A nine is solid, B occurs in each of the three nines. The [slope projection count](../../proofs/Branch/TorusFiveArborBranchRayForgeProject.lean) then makes each count of the next digit inside each nine of the original solid 27 divisible by three. More than nine exterior B points would force [a single next digit in that 27](../../proofs/Branch/TorusFiveArborBranchRayForgeDensity.lean), contradicting the cost threshold. The nine or fewer B points have to occur at least three times per nine, which gives the same conclusion.

These constraints do not yet exclude a solid 27 or determine the period at width 729. The six local Forge modules passed incremental Lean checks. All 25 declarations in the [axiom report](../../checks/targeted/branch-ray-forge-axioms.txt) list only standard Lean axioms.
