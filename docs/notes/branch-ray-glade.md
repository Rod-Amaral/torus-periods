# Consequences of two-label projections at 729

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Assume a feasible graph on 729 inputs at exponent 14 with four common output trits. Let $f$ be the fifth trit, and suppose an entire group of 243 has $f=A$. Write $g$ for trit six there. Assume $g$ varies in every final trio in that group.

Then [each other color occurs at most 81 times in each other 243](../../proofs/Branch/TorusFiveArborBranchRayGladeLimit.lean). [Both other groups contain a solid group of 27 of color A](../../proofs/Branch/TorusFiveArborBranchRayGladeOther.lean). In particular $f=A$ at least 549 times.

## Projection

[Passage](passage.md) gives two values of $g$ each occurring at least 82 times. It also gives either at least 675 A points overall or just two values of $g$. Consider an exterior color B occurring more than 81 times in some other group of 243. This rules out the first alternative, and B meets at least ten residue classes modulo 81 since each has size nine.

The projection from B through the solid group fixes a nonzero sign. On each projected diagonal for that sign only two input residues modulo nine can occur, since the sixth trit has just two values. [Tide](branch-ray-tide.md) now implies that each count of $g$ in each of the three internal groups of 81 is divisible by 27.

For a binary labeling a single such projection also makes the counts equal across the three groups. Indeed, each diagonal contains 81 points and combines the count of one label in one group with the count of the other label in a neighboring group. Thus both labels must occur a multiple of 81 times in the solid 243. Each being at least 82 is impossible. The [one-sign equality](../../proofs/Branch/TorusFiveArborBranchRayGladeEven.lean) and [two-label projection](../../proofs/Branch/TorusFiveArborBranchRayGladeBinary.lean) are formalized separately.

## The other two groups

If all nines in an exterior group of 243 were mixed at trit five, the [earlier count theorem](branch-ray-fen.md) would bound every color by 51 within each of the three groups of 81. After retaining one representative per final trio there are 27 trios of representatives. Each has a majority color. Any color winning at least one such majority occurs on more than 27 representatives and hence on more than 81 original points. Only A can do so. Winning all 27 trios would require 162 A points, exceeding $3\cdot51=153$.

Thus there is a solid nine in that group of 243. By [Forest](branch-ray-forest.md) it contains a solid group of 27, whose color must be A by [Gulf](branch-ray-gulf.md). The count in each other 243 is now at least 153 by [Glass](branch-ray-glass.md).

## Verification

The five Glade modules passed targeted Lean checks. All 13 declarations in the [axiom report](../../checks/targeted/branch-ray-glade-axioms.txt) depend only on standard Lean axioms.
