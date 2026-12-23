# One group of nine has a single fifth digit

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

[solid729](../../proofs/Branch/TorusFiveArborBranchRayFjordConclusion.lean) proves that a feasible graph on 729 inputs at exponent 14 with its first four output digits constant must have at least one input class modulo 81 on which the fifth output digit is also constant. This is a necessary condition for a candidate at that exponent. The width-729 least period is still open.

## Reasoning

Suppose instead that the fifth digit is mixed in every group of nine. Use the [prior count bounds](branch-ray-fen.md). Each group of 27 contains 12 or 15 inputs of a given winning color $A$, and they agree through relative level 5 within that group. A group of 81 containing at least 42 such inputs has at least two groups of 27 containing 15 each.

[The cost for a group of 15](../../proofs/Branch/TorusFiveArborBranchRayFjordFifteen.lean) is at least 45 from direction 5 onward. If the enclosing group of 81 agrees through level 5 for $A$, it pays at least $3\cdot45+42-15=162$ there. In the enclosing group of 243, at most nine additional exterior inputs can then match the same level-4 digit. The two other groups of 81 each contain at least 36 inputs of $A$, so at least 63 inputs must appear in the two nonzero directions. Each direction has room for at most 45. Thus both occur. Each direction then [sees the entire group of at least 42](../../proofs/Branch/TorusFiveArborBranchRayFjordMirror.lean), giving a cost of at least $3\cdot162+2\cdot42=570$ against a budget of 567.

If all three groups of 27 contain 15, they agree by projection since $15+15>27$. This excludes a total of 45. With that restriction in place, the [combined directional load bound](../../proofs/Branch/TorusFiveArborBranchRayFjordCross.lean) is twice 42 divided by 3. A disagreement between either of the groups of 15 and the remaining group would already force a combined load of 30. This [excludes the total of 42](../../proofs/Branch/TorusFiveArborBranchRayFjordLock.lean) as well.

The two winning colors therefore each occur at most 39 times per group of 81. The third color must be present in every such group. A [comparison of majority counts](../../proofs/Branch/TorusFiveArborBranchRayFjordPoll.lean) forces the globally most frequent winner to win in two of the three groups of nine inside each group of 27. Projecting one representative of each terminal triple [retains the slope bounds](../../proofs/Branch/TorusFiveArborBranchRayFjordCarry.lean) needed to [lift alignment across the full graph](../../proofs/Branch/TorusFiveArborBranchRayFjordJoin.lean). The resulting [relative gain of five digits](../../proofs/Branch/TorusFiveArborBranchRayFjordGrove.lean) permits only 285 inputs of this winning color, while there are at least 324.

## Verification

The nine Lean modules passed targeted checks using cached dependencies. The [axiom inspection](../../checks/targeted/branch-ray-fjord-axioms.txt) covers all 24 named theorems with only the standard axioms.
