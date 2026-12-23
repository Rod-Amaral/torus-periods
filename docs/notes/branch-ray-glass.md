# A bound from two exterior classes

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Assume a feasible graph on 729 inputs at exponent 14 with four common output trits. Call its fifth trit the color. Take any group of 81 inputs in one residue class modulo nine and suppose one of its three groups of 27 has a single color A.

The [bound on exterior counts](../../proofs/Branch/TorusFiveArborBranchRayGlassNine.lean) gives at most nine of any other particular color in each neighboring group of 27. It also bounds the total exterior charge at either sign by nine. Thus the group of 81 has at least 63 A points.

## Two exterior input classes

Suppose there were more than nine B points in one neighboring group, with B different from A. These B points occupy at least two of that group's three nines. The [first moment identity](branch-ray-moment.md) then applies to any diagonal of the sixth output trit in the solid group of 27, at the sign determined by the two groups and their colors. The diagonal has nine points. Its counts in the three nines are pairwise congruent modulo three.

The charge at this sign exceeds nine, so each nonempty cell of the diagonal must have at least four points. A split into four and five is incompatible with the congruence, and three nonempty cells are impossible. Thus every diagonal is concentrated in one nine. The [core lemma](../../proofs/Branch/TorusFiveArborBranchRayGlassCore.lean) implements the argument. This would give too much agreement in the solid group for the remaining direction capacity, by the [earlier two-level result](branch-ray-foray.md).

## Consequences

Each neighboring group of 27 has at least 15 A points. Otherwise the three color counts are all positive and at most 14. They are multiples of three. Such a group has no solid nine by a directional count. The remaining possibilities contradict the previously verified table for a mixed pattern on nine representatives. See [Glass.fifteen](../../proofs/Branch/TorusFiveArborBranchRayGlassMixed.lean).

A group of 81 containing two solid groups of 27 thus has at least 69 A points. Together with [Glen](branch-ray-glen.md) for a single solid group, the [conclusion](../../proofs/Branch/TorusFiveArborBranchRayGlassLift.lean) is that any solid group of 27 forces at least 153 points of its color in the enclosing 243. By [Forest](branch-ray-forest.md) at least one such group of 27 exists under the stated assumptions.

## Verification

The six Glass files passed targeted Lean checks. All 16 declarations in the [axiom report](../../checks/targeted/branch-ray-glass-axioms.txt) depend only on standard Lean axioms.
