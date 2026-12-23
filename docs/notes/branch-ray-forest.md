# A group of 27 must share its fifth digit

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

[Forest.solid27](../../proofs/Branch/TorusFiveArborBranchRayForestConclusion.lean) assumes a feasible graph on 729 inputs at height exponent 14 and a coloring by the fifth output trit with the first four trits constant. It proves that some residue class modulo 27 has a single color. The theorem does not determine the least period at width 729. Eliminating candidates where such a class exists is a further problem.

## The local implication

A group of $3^j$ inputs is a class modulo $3^{6-j}$. [Forest.promote](../../proofs/Branch/TorusFiveArborBranchRayForestConclusion.lean) proves that a solid group of nine forces a solid group of 27 somewhere in its enclosing group of 243. These two groups need not be nested. Combining this implication with the [existence of a solid nine](branch-ray-fjord.md) gives the result.

Suppose that every 27 in the selected 243 is mixed. The [classification in 81 inputs](branch-ray-ferry.md) applies to the 81 containing the solid nine. Its color counts must be $33,48,0$ for some colors A, B, C. Each other 81 contains at most 54 of any color because each 27 has at most 18. The two possible nonzero direction signs come from the three residue classes modulo three.

The allowed cost for the 243 from relative level 4 onward is at most 567. The cost includes both actual direction incidences and unavoidable unused space. Passing from a subgroup to its parent multiplies its cost by three and adds the points of the same color in the two other subgroups whenever that color agrees through the required level.

* If the A points in the selected 81 see both exterior direction signs, each internal load for A at level 3 is at most 26. The solid A nine costs at least 17 and its enclosing 27 has 15 A points, giving $3\cdot17+15-9=57$. The limited gathering inequality applies to the three A counts $15,9,9$ because $18<2\cdot15$ and $18+26<2(15+9)$. This forces agreement through level 4 and [cost at least 189](../../proofs/Branch/TorusFiveArborBranchRayForestFirst.lean) in the selected 81. At the next level $3\cdot189=567$, leaving zero room for exterior A points.
* If each B sign receives at least 28 exterior contributions, each internal B load at level 3 is at most 17. In a 27 containing 18 B points each nine has six B points. Each such nine contributes at least 12, by considering the solid trios, and the 27 contributes at least $3\cdot12+18-6=48$. The projected slope bound forces agreement at the intermediate level. The [resulting cost for 81](../../proofs/Branch/TorusFiveArborBranchRayForestPrices.lean) is at least $3\cdot48+48-18=174$. This leaves at most $567-3\cdot174=45$ exterior B points.

The elementary [direction inequalities](../../proofs/Branch/TorusFiveArborBranchRayForestOuter.lean) finish the argument. If an A sign is absent, one neighboring 81 has no C and the other no B. The first must have at least 48 B points and both B signs receive at least 28 contributions. If both A signs occur, the two neighbors have no A at all. Each of them must then have at least 33 of each of B and C. Both alternatives violate the B bound.

## Verification

The eight local Forest files passed incremental Lean checks. All 25 declarations in the [axiom report](../../checks/targeted/branch-ray-forest-axioms.txt) depend only on standard Lean axioms.
