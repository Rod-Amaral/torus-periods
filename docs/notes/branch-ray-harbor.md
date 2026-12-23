# A constant group of 243 forces at least 675 matches

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Statement

Let `Feasible 3 6 14 z` hold with `Tint 3 6 4 z f`. The output digits below the fifth trit agree, and the fifth trit is $f$. Write $H_j$ for a group of $3^j$ inputs obtained by fixing the first $6-j$ input trits. If $f=A$ on one $H_5$, then **at least 675 inputs have $f=A$**. This is `Harbor.mass675`. The result does not assume any behavior of the sixth output trit.

## A local projection argument

For a fixed direction, partition a graph by the residue modulo $p^2$ of the translated output after subtracting the slope times the input. If every residue has at most $p^{m-2}$ points among $p^m$ inputs, they all have exactly this size. Consider two slopes that agree modulo $p$ and differ modulo $p^2$. The first projected digit is the same at both slopes. Within a class of this first digit, each second digit therefore has the same count under both projections. The change in the second digit is a nonzero constant times the first input digit, measured relative to an anchor. Summation gives a zero first moment of these input digits over the field. The prime-independent result is `Harbor.first`.

The difference from [the earlier moment argument](branch-ray-moment.md) is that the projection can be taken on a subgroup **two input trits below** the source of the exterior points. After these two input and output trits are removed, the projected output must still have the required common prefix. This allows transport of a bound on the number of partners of any exterior point to the whole subgroup. See `Harbor.local_view` and `Harbor.two`.

## Application

Suppose there were fewer than 675 matches. By [Guyot](branch-ray-guyot.md), all exterior matches must then agree on trit six. Neither of the other $H_5$ groups can be constant $A$. They must share a single second color $B$, and at least one must contain more than 27 occurrences of $B$. Each contains a constant $A$ group of 27 by [Grotto](branch-ray-grotto.md).

Fix the $H_5$ with more than 27 occurrences of $B$. Inside any $H_4$ containing a constant $A$ subgroup of 27, at most nine inputs have color $B$. Indeed, if the two neighboring groups of 27 each contain $B$, any complete group of nine of color $A$ in them would violate `Forge.leak` because its outputs agree on trit six. The counts must therefore be six $A$ in every such nine. This forces 18 per group of 27, contradicting `Glen.disperse`. The single remaining neighbor is bounded by [Glass](branch-ray-glass.md).

In an $H_4$ next to that constant $A$ group of 27, suppose more than 27 inputs have color $B$. They yield two distinct slopes modulo nine. The complementary direction budget in the group of 27 is then at most five. By the local projection, each diagonal in its next-digit table has total nine and zero first moment. Each positive entry costs at least four. A decomposition $4+5$ violates the first moment, so every diagonal has just one nonzero entry. This forces the next output trit to agree throughout the group of 27. The resulting pressure exceeds the budget. This proves `Harbor.bound`.

The only counts of $B$ above nine still possible in an $H_4$ are consequently exactly 27. Such a group has 54 matches of $A$ and contains no constant group of 27, so every nine has six $A$ and three $B$. If both neighboring groups of 81 contain $B$, the two directed projections make `Gulf.pay54` applicable and its charge exceeds the budget. If one neighbor is entirely $A$, the occurrences of $B$ cover every nine. The reciprocal projection bound exhausts the corresponding slope slots in the constant neighbor, which again exceeds its budget. Thus each group of 81 has at most nine occurrences of $B$, contradicting the choice of the group of 243.

## Verification and limits

The twelve proof modules beginning with `TorusFiveArborBranchRayHarbor` passed targeted Lean checks with warnings treated as errors. [All 36 named theorems](../../checks/targeted/branch-ray-harbor-axioms.txt) report only Lean's standard axioms. The statement still allows up to 54 nonmatching inputs when a constant group of 243 is present. It does not settle width 729.
