# Coinciding sixth trits outside a constant group of 243

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

> **Scope.** The later [variation theorem](branch-ray-horizon.md) rules out the constant exterior sixth-trit assumption. For a separate sufficient condition giving 711 matches see [the terminal trio result](branch-ray-isle.md).

## Statement

Let `Feasible 3 6 14 z` hold with `Tint 3 6 4 z f`. The output digits below the fifth trit agree, and the fifth trit is $f$. Write $H_j$ for a group of $3^j$ inputs obtained by fixing the first $6-j$ input trits. Suppose $f=A$ on one $H_5$ and that all matching inputs outside it have the same sixth trit.

Then **at least 711 inputs have $f=A$**. In each other group of 243 at most nine inputs have $f\ne A$, and all these exceptions lie in a single group of 81. See `Haven.mass711`, `Haven.peer` and `Haven.reduced`. Without the assumption about trit six the [bound of 675](branch-ray-harbor.md) applies.

## The projection count

Suppose each row of a ternary array is a scaled copy of a triple with labels $(a,a,b)$, allowing $a=b$. Suppose a nonzero slope gives a uniform projection modulo nine on the corresponding graph. The three first-digit diagonals for that slope have the same sum. For the other slope, the two complementary entries of any occupied cell must fit in the directional capacity. Dividing by the common scale gives the earlier three-by-three count test `Pure.finite`. It forces identical row counts. The new `Haven.align` works at any common multiplicity $3^k$.

## Two applications in succession

Fix one exterior group of 243. By [Harbor](branch-ray-harbor.md), it has only one other color $B$, and each of its groups of 81 has at most nine occurrences of $B$. Suppose two of those groups contain $B$. In the first, choose a group of 27 completely of color $A$, which exists by the 18-per-row bound when no such group exists. Its outputs have three common digits after removing the first three input and output trits. Call the next digit $h$, the seventh original trit.

A point of color $B$ in this 81 projects onto each nine of the chosen 27 at local level two. A point of color $B$ in the other 81 projects onto the whole 27 at local level three. These projections use `Harbor.local_view`. In each nine, the terminal triples in $h$ have the form $(a,a,b)$ by the no-three-in-line condition. The projection count makes the same labels work in each triple of a nine. The count applies again to the three nines, now with common scale three. Thus the same labels work throughout the 27.

The cost from level four on in this 27 is at most 32. The enclosing 243 has cost at most 567, contains at least 216 matches, and the 81 contains at least 72. At two successive restrictions each match outside the smaller block costs one and internal costs are multiplied by three. This gives
$$9\,\mathrm{cost}\le 567-216-2\cdot72+3\cdot27=288.$$

If $a=b$, the common extra digit and a strict bound at level two force three digits of relative agreement throughout. The reserve cost then exceeds the budget of 63 from level three. Otherwise the majority label occurs six times per nine. Each majority pair agrees through two further relative digits, since positive cross-row charges occupy space in both directions. The projected slope at level three makes the pairs agree across the nine by `Screened.uniform`. A majority pair costs one, the other four majority entries in the nine add four after the factor of three, and the two other nines supply twelve. The resulting cost from level four on is at least $3(3+4)+12=33$, exceeding 32. This excludes two groups of 81 containing $B$.

## Verification and limits

The seven `TorusFiveArborBranchRayHaven` proof modules passed targeted Lean checks with warnings treated as errors. [All 18 named theorems](../../checks/targeted/branch-ray-haven-axioms.txt) report only Lean's standard axioms. The case of at most eighteen total exceptions remains open in this argument.
