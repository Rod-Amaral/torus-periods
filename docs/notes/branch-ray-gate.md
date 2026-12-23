# Three levels above a solid group of 27

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

For a feasible graph on 729 inputs at exponent 14 with four common output trits, call the fifth trit the color. Group inputs by successive residues modulo powers of three. Assume a solid group of 27 of color A occurs in a group of 243.

[Gate.far729](../../proofs/Branch/TorusFiveArborBranchRayGateConclusion.lean) bounds the exterior charge on that group of 243 by 162 at either nonzero sign. In particular at most 162 points of any other single color can occur in either of the other groups of 243. By [Glass](branch-ray-glass.md), the group with the solid 27 contains at least 153 points of color A. The other two groups together contain at least $486-2\cdot162=162$ more. [Gate.high729](../../proofs/Branch/TorusFiveArborBranchRayGateConclusion.lean) therefore gives at least 315 points of one color under the initial assumptions, using [Forest](branch-ray-forest.md) to supply the solid group.

## Alignment with one sign

Take a subset of inputs with a common output prefix of length $d$. Arrange them into three input rows and three columns indexed by the next output trit minus $r$ times the input residue for a fixed sign $r$. Suppose the load at level $d$ for this sign is at most $q$. Each nonempty cell forces the other two counts in its column to total at most $q$.

Suppose one row has more than $2q$ points, both others have more than $q$, and the two others together have more than $3q$. The first row must lie in just one column. Indeed, if it meets all three, the other rows together total at most $3q$. If it meets exactly two, one of these contains more than $q$ points and excludes both other rows. Both other rows must meet the third column, so their combined size there is at most $2q$. Adding at most $q$ from the remaining column again gives a contradiction. [Gate.force](../../proofs/Branch/TorusFiveArborBranchRayGateForce.lean) expresses the resulting extra digit of agreement within the row.

## Applying the bound at 243

Suppose one exterior charge exceeds 162. For this sign the load on A points at direction level four in the 243 is then at most 26. The group of 81 containing the solid 27 has at least 63 A points, and the other two groups of 81 have at least 84 between them by the [two-level bound](branch-ray-foray.md).

If both other groups had at least 27, the alignment argument would make the sixth trit on A constant within the first group of 81. Applying alignment there at the next level, with load at most eight, would force further agreement on the solid group of 27. The remaining direction capacity at 27 cannot support this. See [Gate.internal](../../proofs/Branch/TorusFiveArborBranchRayGateLocal.lean).

Thus one group of 81 has at most 26 A points. The other two then each have a solid group of 27 of color A by the previously verified 18-point bound for mixed groups. Hence each of these two has at least 63 points of color A. Each has a column with more than 26 A points. These columns are distinct, and the two remainders share the last column with the small group. Neither remainder is zero by the preceding alignment argument. As the small group contains some A, the two remainders together have at most 26 points. [Gate.Fork.tight](../../proofs/Branch/TorusFiveArborBranchRayGatePick.lean) selects a group with a remainder of at most 13, denoted by $u$.

## Paying for the nearly constant sixth trit

The small group has at most $26-u$ A points. Each of its two other colors has at most 39 points, so each has at least $16+u$. The selected 81 therefore has internal load at level three on A points at most $(65-u)/3$ at either sign. Denote the majority sixth trit there by B.

The [row count argument](../../proofs/Branch/TorusFiveArborBranchRayGateEqual.lean) shows the remainder lies entirely in the solid 27. Two rows with a remainder would cap the number of B points among the A points in all three rows by $(65-u)/3$. This allows at most 65 A points. With a single solid group, the two other rows each contain at least 18 A points and their counts are multiples of three. Both must have exactly 18, and [Glen](branch-ray-glen.md) gives agreement throughout each. Two solid groups already have too many points for this alternative. Since the remainder is nonempty, it must occur in the solid row. Each other row holds 18 A points, as a solid nine in either would contradict [Forge](branch-ray-forge.md).

On the A points of trit B, the three counts now are $27-u,18,18$. Alignment at level four with load at most eight gives another common trit in either row of size 18. The [cost calculation](../../proofs/Branch/TorusFiveArborBranchRayGatePrice.lean) gives at least 48 units of remaining load somewhere in such a row. At the enclosing 81 this contributes at least $3\cdot48+(63-u)-18\ge176$ units. The remainder in the solid group forces at least 18 more at level three. [Gate.Bright.impossible](../../proofs/Branch/TorusFiveArborBranchRayGateToll.lean) uses $176+18>189$ to close the contradiction.

## Verification

The 15 Gate modules passed targeted Lean checks. All 50 declarations in the [axiom report](../../checks/targeted/branch-ray-gate-axioms.txt) depend only on standard Lean axioms.
