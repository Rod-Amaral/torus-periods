# Counting possibilities for a solid trio inside 27 points

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Assume the setup of [Landing](landing.md). Fix a group of 27 and divide it into three rows of nine. Each row is mixed. Suppose there is a monochromatic trio. The existing [Caravan](caravan.md) count yields a color A with a solid trio and five or six occurrences in its row, possibly by choosing a different trio in the same row.

## Local restrictions

The three points in a solid trio have sufficient output agreement by [Jetty](jetty.md) to exclude two other cells of size at least four on the same line of row and color labels. This argument needs no additional directions at the original cell. The [linked](../../proofs/Depth/TorusFiveArborPorchLinked.lean) theorem uses agreement inside that trio.

There is a second exclusion. Suppose the other two cells both occur. Suppose the second has representatives in each of its three trios, while the first and third cells together have at least seven points. The exterior load of seven leaves at most two places. Two distinct trios of the second cell using one lifted slope from the first would incur an internal cost of at least three. Therefore the second cell uses all three lifted slopes. The third cannot use any of them because looking back from the second cell one would see all three original points and a fourth. See [Beam](../../proofs/Depth/TorusFiveArborPorchBeam.lean) and [Spread](../../proofs/Depth/TorusFiveArborPorchSpread.lean).

A six-three row whose six-point color has no solid trio has the three-point color in all three trios. The [charge inequality](../../proofs/Depth/TorusFiveArborPorchQuota.lean) can guarantee this absence even before a general exclusion of solid trios in the six-point color.

## The finite step

Up to permutation, the rows have sizes 6,3,0 or 6,2,1 or 5,4,0 or 4,4,1. These give 21 distinct labeled possibilities. Lean's kernel [checks the implications](../../proofs/Depth/TorusFiveArborPorchFinite.lean) for all 9,261 triples of row labels. The actual row counts satisfy the hypotheses by [PorchRules](../../proofs/Depth/TorusFiveArborPorchRules.lean).

* In [Porch.six](../../proofs/Depth/TorusFiveArborPorchConclusion.lean) the total number of A's lies between 12 and 15 and another color occurs at least ten times.
* In [Porch.five](../../proofs/Depth/TorusFiveArborPorchConclusion.lean), assuming every six-point color in a row lacks a solid trio and the five-point case satisfies the Caravan alternative, the A count lies between 11 and 14. Another color occurs at least 12 times, rising to at least 13 if A occurs at most 13 times.

Both cases have both nonzero directions occupied and further restrictions for the next projection. See [the precise statements](../../proofs/Depth/TorusFiveArborPorchCase.lean).

Nine local modules passed targeted Lean checks with warnings as errors. The [axiom report](../../checks/targeted/porch-axioms.txt) covers 13 named theorems.
