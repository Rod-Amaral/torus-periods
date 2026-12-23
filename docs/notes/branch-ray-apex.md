# Excluding an extra common digit in a solid 27

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Result

Inside a mixed block of 81 at the first binary variation after five common trits, take a solid 27. The next output trit **must vary inside that 27** under the following precise local conditions.

- `Groups.Node 3 z f A B` gives ternary feasibility at local width $3^4$, local height exponent 12, the binary coloring at trit 3, and strict load margins and projections for A points at levels 4 and 5.
- All 27 points fixing the first local input digit $i$ have color A, and at least one exterior point in a sibling branch has color B.
- The additional assumption that all outputs in this branch agree through trit 4 is `Prefix 3 3 4 (child z i)`.

[Block](../../proofs/Branch/TorusFiveArborBranchRayApexBlock.lean) records these as `Apex.Block`. [NoShift](../../proofs/Branch/TorusFiveArborBranchRayApexNoShift.lean) proves `Block.impossible`. The two exterior conditions in the node hold, for example, if every 81 is mixed in the 729-point graph. A solid 27 alone does not force those conditions.

## The new obstruction

Divide the child's outputs by one more common trit. Each of its three nines now sees the exterior point at a distance of two input digits before the changing part of the input. The first projection and opposite load bound force a repeated pair of one digit and a singleton of another in each trio. Constancy would leave the nine with too few available directions.

The six repeated points in each nine agree in one further trit. Projection forces the repeated digit to be common to all three nines. A singleton in one nine therefore sees six repeated points in each sign from its siblings. The strict margin leaves no room for any internal contact between singletons. As a result the three singleton outputs also agree in the further trit.

For a fixed nine, all exterior slopes agree modulo nine. Thus a single slope acts on all three singletons in the [virtual point argument](branch-ray-pure.md). It sends the missing point of each trio to the missing point in the next trio by one fixed nonzero translation of the input modulo nine. Summing around this three-cycle would force the repeated and singleton outputs to agree in their distinguishing trit. [Separate](../../proofs/Branch/TorusFiveArborBranchRayApexSeparate.lean) proves that the same slope may be used for all points of the nine.

The seven source files passed incremental Lean checks. The [axiom log](../../checks/targeted/branch-ray-apex-axioms.txt) covers all 28 named theorems. Dependencies were cached.
