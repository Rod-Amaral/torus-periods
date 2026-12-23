# Counting colors inside groups of 27 and 81

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Suppose a feasible graph on 729 inputs at exponent 14 has its first four output digits constant. Color by the fifth digit. Assume every group of nine has mixed colors. A group of size $3^j$ is an input congruence class modulo $3^{6-j}$.

[The contraction argument](branch-ray-firth.md) replaces each three equal colors in a terminal triple by one representative, and gives at most two colors winning majorities across the groups of nine. Use compressed counts throughout unless explicitly marked as input counts.

* [less729](../../proofs/Branch/TorusFiveArborBranchRayFenBound.lean) gives at most 17 representatives of one color per group of 81. In particular two colors win in every such group. Call them $A,B$ and call the third color $C$.
* [fifteen729](../../proofs/Branch/TorusFiveArborBranchRayFenConclusion.lean) gives at most five representatives of one color per group of 27. The two winning colors have at least four each. Consequently the only possible counts $(A,B,C)$ are $(5,4,0)$, $(4,5,0)$ and $(4,4,1)$.

## Reasoning

The directional costs are charged to the original graph. [Curtain](../../proofs/Branch/TorusFiveArborBranchRayFenCurtain.lean) keeps track of which directions are exposed at successive scales. In a group of 81 with 18 representatives of one color that wins all nine majorities, [the cost](../../proofs/Branch/TorusFiveArborBranchRayFenSquare.lean) from direction 4 onward is at least 180 if the majority pairs align at that level. More than 27 representatives in the surrounding group of 243 forces the aligned cost to exceed the budget there. When that color wins in all 27 groups of nine, one can [choose a subgroup with both exterior directions](../../proofs/Branch/TorusFiveArborBranchRayFenSelect.lean), then choose once more inside it. The [resulting cost comparison](../../proofs/Branch/TorusFiveArborBranchRayFenBound.lean) also exceeds the budget.

Inside a group of 27, a color with six representatives [costs at least 48](../../proofs/Branch/TorusFiveArborBranchRayFenCharge.lean) from direction 5 onward. The two exterior directions force all points of that color in the surrounding group of 81 to align through level 5. Thus the group of 81 pays at least 126 plus its *uncompressed* input count for that color. The global budget and the other groups of 81 provide [a restriction on its count](../../proofs/Branch/TorusFiveArborBranchRayFenNarrow.lean). The majority constraints [force a repeated occurrence](../../proofs/Branch/TorusFiveArborBranchRayFenSmall.lean) of a six for one of the winning colors within the same group of 81.

A [weighted version of the exterior collision argument](../../proofs/Branch/TorusFiveArborBranchRayFenPacket.lean) now applies. Two projected cells with 18 and at least 12 original inputs cannot share a slot that has room for only 27. The two groups giving the repeated six supply two choices of target. The outer group provides two exterior slopes with a common first digit and distinct second digits. Over the field of three elements, the two choices on each side force a collision if the next digits disagree. Thus [at least 12 inputs in a neighboring group](../../proofs/Branch/TorusFiveArborBranchRayFenConclusion.lean) must also match, and the total cost is too high.

## Verification

The 16 Lean modules passed targeted checks using cached dependencies. The [axiom inspection](../../checks/targeted/branch-ray-fen-axioms.txt) covers all 57 named theorems with only the standard axioms. The [next step](branch-ray-fjord.md) excludes the remaining count patterns together.
