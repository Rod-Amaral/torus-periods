# Majority counts after contracting equal inputs

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Take a feasible graph on $3^{k+5}$ inputs, with any height exponent. Suppose all outputs agree on their first four ternary digits, and use the fifth digit as a color. Assume every input class modulo 81 has at least two colors.

**[Plane.large](../../proofs/Branch/TorusFiveArborBranchRayFirthModel.lean)** proves that one color occupies at least $108\cdot3^k$ inputs. In particular at width 729, if every group of nine has mixed fifth digit, one color occurs at least 324 times. The theorem allows three colors. It uses no relative gain hypothesis.

## Why the projection works

Inputs congruent modulo 243 have the same fifth digit by compatibility. Keep one point of each such class. Each triple of representatives sharing a residue modulo 81 has a majority pair. We study which colors win those triples.

In the original graph each representative has other colors nearby at every level from 0 to 4. Indeed the variation assumption supplies these colors. The [internal agreement](../../proofs/Branch/TorusFiveArborBranchRayFirthPlane.lean) proved by descending the input tree says that the outputs in each contracted class agree modulo $3^{10}$. By [Fibre.pair](../../proofs/Depth/TorusFiveArborFibreStrict.lean), at any direction level up to 5 the representatives retain uniqueness of nonzero slopes with the reduced precision.

This is enough to repeat the [earlier majority proof](branch-ray-fern.md). The [single-level hypothesis](../../proofs/Branch/TorusFiveArborBranchRayFirthBeam.lean) tracks uniqueness only where the proof uses it. At a node with three children, an exterior point can see no more than three partners per shortened slope. Four partners arising from two aligned majority pairs cannot collide. Equality of the two winning counts with the shortened slope count forces a [further restriction](../../proofs/Branch/TorusFiveArborBranchRayFirthReduce.lean) by interchanging the role of the exterior and interior point.

The induction also needs [a bound on the number of available slopes inside each child](../../proofs/Branch/TorusFiveArborBranchRayFirthTrade.lean). It yields the [nine-point](../../proofs/Branch/TorusFiveArborBranchRayFirthBridge.lean) and [27-point](../../proofs/Branch/TorusFiveArborBranchRayFirthReach.lean) alignment needed to count winning pairs at the parent. [Plane.model](../../proofs/Branch/TorusFiveArborBranchRayFirthModel.lean) gives the full majority-count statements of Quorum and the strict density inequality for winning colors. At most two colors win anywhere, and each winning color occupies more than one third of the inputs.

## Verification

The 12 new Lean modules passed targeted checks using cached dependencies. The [axiom inspection](../../checks/targeted/branch-ray-firth-axioms.txt) covers all 58 named theorems with only the standard axioms. The width-729 least period remains open.
