# At least 567 matching points from a full group of 243

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Assume a feasible graph on 729 inputs at exponent 14 whose first four output trits are common. Write $f$ for trit five. If $f=A$ throughout one residue modulo three, then

* every other value occurs at most 81 times in each other residue modulo three,
* each of those two residues contains an entire group of 27 inputs with $f=A$,
* at least 567 inputs have $f=A$.

A group of size $3^j$ fixes the input modulo $3^{6-j}$. These results remove the hypothesis on final trios from [Glade](branch-ray-glade.md) and strengthen the total. The case where the first four trits agree remains open.

## A parity obstruction

Write $g$ for trit six in the full group of 243. Suppose an exterior group of 243 contains more than 81 points with $f=B$ for some $B\ne A$. By the [projection bound](../../proofs/Branch/TorusFiveArborBranchRayForayOutside.lean), any positive count of a particular value of $g$ in any of the three internal groups of 81 is at least 28. Each group can therefore use at most two values. The [triangle inequality](../../proofs/Depth/TorusFiveArborPassageCounts.lean) implies that each value that occurs must occur in at least two groups.

If all three values occur, each must occur in exactly two groups. Their two counts must agree by the same triangle inequality. Every value then occurs an even number of times, whereas the total is 243. The [parity argument](../../proofs/Branch/TorusFiveArborBranchRayGrottoParity.lean) works for arbitrary odd totals.

Thus $g$ has at most two values. The exterior points of color B meet at least ten residue classes modulo 81, so [Tide](branch-ray-tide.md) forces every count of $g$ in each group of 81 to be divisible by 27. A positive count is now at least 54. This makes each group of 81 constant, contradicting [Passage](passage.md). This proves the [bound of 81](../../proofs/Branch/TorusFiveArborBranchRayGrottoLimit.lean).

## Combining the exterior groups

The [Glade argument](branch-ray-glade.md) now forces both neighboring groups of 243 to have a full group of 27 of color A, hence at least 153 points of color A each. If one exterior group has color B, the other cannot have the third color C. Indeed a B point would see all 243 points of the original full group and a C point along the same projected direction. Consequently each exterior group either has at least 162 points of color A, or its neighbor has all 243. This gives the [bound of 567](../../proofs/Branch/TorusFiveArborBranchRayGrottoTotal.lean).

## Verification

The three Grotto modules passed targeted Lean checks. All eight declarations in the [axiom report](../../checks/targeted/branch-ray-grotto-axioms.txt) depend only on standard Lean axioms.
