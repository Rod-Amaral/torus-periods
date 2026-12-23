# A necessary concentration in a mixed ternary pattern

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

[Thicket.high729](../../proofs/Branch/TorusFiveArborBranchRayThicketHigh.lean) treats the candidate at width 729 and height exponent 14. Suppose the first five output trits are constant, and write A, B and C for the possible values of the sixth. Suppose every three inputs congruent modulo 243 use at least two of these values. Then **some set of 27 inputs congruent modulo 27 has at least 14 occurrences of one value**.

This result allows three values. It leaves larger concentrations and patterns with a monochrome trio open.

## Why the number of majority pairs matters

Each trio has a two-to-one split. A majority pair consists of the two inputs of the same color. The previous [aggregation theorem](branch-ray-fern.md) gives agreement of enough output trits for these pairs, subject to conditions on the distribution of majorities.

Choose a point in a different input row as an anchor. Two majority pairs cannot occupy the same shortened slope at that anchor. Each would use two of its three completions. [Field](../../proofs/Branch/TorusFiveArborBranchRayThicketField.lean) applies this at an arbitrary depth. For a block of size $3^{a+1}$, suppose a family of distinct majority trios has one representative each in the same class modulo $3^j$, with their projected outputs matching at that level in the selected direction. When the exterior anchor and agreement hypotheses of `field` hold, at most $3^{a-j-1}$ such trios fit. This bound passes down to each child.

In particular, when two child blocks each have a common next output trit on their A points and those trits differ, [Field.press](../../proofs/Branch/TorusFiveArborBranchRayThicketPress.lean) bounds the sum of their A-majority counts. Two children where A wins more than half of the trios each therefore must agree if both signs are available.

## The contradiction under an upper bound of 13

Suppose every count per 27 is at most 13. Then each block of 27 contains all three colors. At most two colors win any trios in the full pattern. Choose A winning more than half, and C winning none. The exterior bounds from the aggregation theorem force equal numbers of A wins in the three children of every block larger than 27, because C occurs in each child. Thus A wins at least five trios in each block of 27.

The [local count classification](../../proofs/Branch/TorusFiveArborBranchRayThicketRatio.lean) sharpens this to six. Both A and B have at least twelve points in each block. Typically all three nines have two A wins each, at least four A points and exactly four B points. The other possibility has two nines of six A points each and a third with at most one A point. The [separate argument](../../proofs/Branch/TorusFiveArborBranchRayThicketSpecial.lean) also recovers the required output agreement in that case.

The [inductive argument](../../proofs/Branch/TorusFiveArborBranchRayThicketPath.lean) combines the resulting output agreements using the majority-pair projection and the exterior loads from B. It proves six extra trits of relative agreement for A at every input level. The existing `Canopy.bound729` therefore gives at most 298 A points. There are at least $27\cdot12=324$, a contradiction.

## Verification

The 13 modules ending in [ThicketHigh](../../proofs/Branch/TorusFiveArborBranchRayThicketHigh.lean) passed incremental Lean checks with warnings treated as errors. The [axiom inspection](../../checks/targeted/branch-ray-thicket-axioms.txt) covers 33 theorems. These checks use the existing dependency cache.
