# The third digit at width 729

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

The [third-digit reduction](../../proofs/Branch/TorusFiveArborBranchRayTipRound.lean) treats a feasible graph $(x,3z(x))$ on 729 inputs at height $3^{14}$. Suppose the first two base-three digits of $z$ agree, and the next digit uses only two values. Under the two local hypotheses [Front 4 and NoSeven](../../proofs/Depth/TorusFiveArborReserveTipRound.lean) the third digit is constant on some class of inputs modulo nine. The reduction and the supporting lemmas below are checked in Lean with the local hypotheses explicitly stated. The [earlier result](branch-ray-scaled.md) covers the fourth, fifth and sixth digits without those hypotheses.

## Choosing an input

Assume instead that the third digit varies within every class modulo nine. Let $A$ denote its more frequent value. The first three input digits $i,j,h$ specify a group of 27 inputs, called a tip. Compatibility makes a tip monochromatic. For a fixed $i$ there are nine tips in a row. A fixed $i,j$ specifies a column of three tips, with either one or two of color $A$.

There are at least 14 tips of color $A$. [Choose a row](../../proofs/Branch/TorusFiveArborBranchRayTipSelect.lean) with as many $A$ tips as possible and a column in it with two such tips. The row contains five or six of them. Fix any input $x$ of color $A$ in this column. The neighboring rows and columns have the following constraints.

* At most one other row has as few as three $A$ tips.
* At most one other column in this row has only one $A$ tip.
* If another row has only three, the chosen row has six. All three of its columns then have two each.

## Accounting for contributions from outside the tip

Write $E_r$ for the charge from inputs outside the chosen tip in direction $r$ at level four. Its [three terms](../../proofs/Depth/TorusFiveArborReserveTipLaw.lean) are the contributions from other rows, from other columns in the row, and from other tips in the column. They are weighted by $1,3,9$ respectively.

The [local calculation](../../proofs/Depth/TorusFiveArborReserveTipHeavy.lean) gives $E_r\le81$ for either nonzero direction, no level-three charge from outside, and
$$\left\lfloor(243-E_1)/27\right\rfloor+\left\lfloor(243-E_2)/27\right\rfloor\le14.$$
To remove the floors the [column lemma](../../proofs/Branch/TorusFiveArborBranchRayTipColumns.lean) proves that all tips, even in a row with only three occurrences of the chosen color, have three extra digits of output agreement. Thus a level-four match across a row or column boundary holds on a whole tip at once. Across the final boundary a match holds on at least a whole nine-input class. [Each $E_r$ is divisible by 27](../../proofs/Branch/TorusFiveArborBranchRayTipDiv.lean), so $E_1+E_2\ge108$.

The opposite bound is $E_1+E_2\le81$.

1. In a row with four or more $A$ tips the outputs of that color already agree through three extra digits. A positive external level-four charge excludes any level-three charge by [the width-27 alternative](../../proofs/Depth/TorusFiveArborReserveTipAvoid.lean). This extends the agreement by one digit within that row. A contribution from such a row would bring all its $A$ inputs into the same direction, exceeding 81. A row with just three $A$ tips can contribute at most 81 in total because a given input matches at most one direction. See [the row bound](../../proofs/Branch/TorusFiveArborBranchRayTipRows.lean).
2. In [a neighboring column](../../proofs/Branch/TorusFiveArborBranchRayTipCols.lean), a pair of $A$ tips contributes either nothing or at least $3\cdot54=162$ in a single direction. A lone $A$ tip could contribute up to 81. The choice of row guarantees that this possibility and the three-tip row exception cannot occur together.
3. [The other tip of the same color](../../proofs/Branch/TorusFiveArborBranchRayTipMates.lean) has an extra digit of agreement by the local calculation. A positive charge from it would be $9\cdot27=243$, which also exceeds 81.

## Supporting local results

* [The account bound](../../proofs/Branch/TorusFiveArborBranchRayEarlyLimit.lean) shows that the maximum waste on $p^{a+1}$ inputs is at most $k p^a$ for an account with $k$ spare units and a compatible graph. For every odd prime, two spare units on $p^{a+2}$ inputs force the first $a$ output digits to agree. When $k\le p-1$, a nonquiet graph with its first digit fixed [has no quiet child](../../proofs/Branch/TorusFiveArborBranchRayEarlyExit.lean).
* The first finite calculation normalizes a ternary row to a repeated color and a possible exception. The [local cost](../../proofs/Branch/TorusFiveArborBranchRayGridCash.lean) limits the two slacks at a split majority to $(0,0),(3,0),(0,3)$. A [729-case check](../../proofs/Branch/TorusFiveArborBranchRayGridTest.lean) compares these constraints with the less frequent color in each row. [All three rows must be constant with the same color](../../proofs/Branch/TorusFiveArborBranchRayGridFirst.lean).
* The [next calculation](../../proofs/Branch/TorusFiveArborBranchRayGridSecond.lean) applies the existing [catalog of width-81 configurations](../../proofs/Growth/TorusFiveWingCatalog.lean). With each row varying and noninjective, at most 24 ordered triples of codes remain. Only 12 are possible unless both capacities attain three.
* The [last-row bound](../../proofs/Branch/TorusFiveArborBranchRayLastRows.lean) keeps the capacity of the terminal direction separate. Before division by three, the last three directions together have capacity 81, independently of the unused total budget.

The local axiom checks cover [48 reduction theorems](../../checks/targeted/branch-ray-tip-axioms.txt), [six account theorems](../../checks/targeted/branch-ray-early-axioms.txt), [eighteen grid theorems](../../checks/targeted/branch-ray-grid-axioms.txt) and [four terminal theorems](../../checks/targeted/branch-ray-last-axioms.txt). They used existing compiled dependencies. The general width-729 question remains open.
