# Uniform projections within a full row

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Statement

Take a [feasible graph](two-digit-threshold.md) of width $p^m$ for a prime $p$. Suppose all outputs $z$ agree modulo $p^d$ and let $f$ be their next digit. Fix a row $V$ of inputs with first digit $i$ and suppose $f=A$ there. In a different row $l$, let $U$ be the points with $f=B\ne A$. Write $r=(B-A)/(l-i)$ in $\mathbb F_p$. Assume $U$ meets each of the $p^{k-1}$ classes modulo $p^k$ in that row, with $1\le k<m$.

For $x\in V$ and $1\le j\le k+1$, let
$$
C_j(x)=\{y\in V:y\equiv x\bmod p^j,\ z(y)\equiv z(x)\bmod p^{d+j}\}.
$$
For each integer $q\ge0$ with $q\bmod p=r$ and each $0\le t\le k+1-j$, [the exact count](../../proofs/Depth/TorusFiveArborSheafPower.lean) is
$$
|C_j(x)|=p^t\#\{y\in C_j(x):z(y)-z(x)\equiv p^dq(y-x)\bmod p^{d+j+t}\}.
$$

Within the cell, the residues of $(z(y)-p^d q y-z(x)+p^d q x)/p^{d+j}$ are uniform modulo $p^t$. Each occupied residue has the stated multiplicity by recentering at any of its points. In particular $p^{k+1-j}$ divides $|C_j(x)|$. The argument uses the no-three-in-line condition and the leading slope from the full row to the outside points. The ambient height does not enter the count.

## Proof

Write $M_h(q;x,y)$ for the slope congruence modulo $p^{h+d}$.

1. For a fixed $w\in U$, [the slopes from the full row to $w$](../../proofs/Depth/TorusFiveArborSheafMap.lean) give a bijection from $V$ to all $q\bmod p^m$ reducing to $r$. Each input difference is a unit. The no-three-in-line condition gives injectivity and the two sets have the same size. If $M_h(q;x,w)$ holds then [exactly $p^{m-h}$ inputs](../../proofs/Depth/TorusFiveArborSheafView.lean) $y\in V$ satisfy $M_h(q;x,y)$.
2. By the [outside count](reciprocal.md), for each $q$ we can find $w$ with $M_k(q;x,w)$. The preceding count holds up to $h=k$. It [also holds at $h=k+1$](../../proofs/Depth/TorusFiveArborSheafCover.lean) because replacing $q$ by the exact slope from $x$ to $w$ changes $q$ by a multiple of $p^k$, while every $y-x$ in the row is a multiple of $p$.
3. For $t>0$, sum the count at $h=j+t$ over the $p^j$ slopes $q+p^t a$ with $0\le a<p^j$. The [total](../../proofs/Depth/TorusFiveArborSheafSweep.lean) is $p^{m-t}$. Now reduce $j$ by one, holding $t$ fixed. The same total results. For a given $y$, this is a count of solutions to a linear congruence in $a$. If $p^j\nmid y-x$, the two counts [are equal](../../proofs/Depth/TorusFiveArborSheafBands.lean) because the two greatest common divisors of $y-x$ with $p^j$ and $p^{j-1}$ agree. For $p^j\mid y-x$ all slopes in the sum give the same answer. Cancelling leaves a [factor of $p$](../../proofs/Depth/TorusFiveArborSheafScale.lean) between the two successive counts. Iterating proves the formula. The special case $t=1$ also has a [direct proof](../../proofs/Depth/TorusFiveArborSheafEquity.lean).

A useful consequence concerns a group sharing a given output digit in a block with $j$ fixed input digits. Suppose the members in a single child block agree on their first $d+j+1$ output digits, with $j\le k$. Then [at least $p$ times as many](../../proofs/Depth/TorusFiveArborSheafForce.lean) members share $d+j$ output digits in the parent block. Equality of the total group size with this lower bound forces all its members to agree through $d+j$ digits. Here the input group is selected by an output digit among the first $d+j$ with the preceding digits fixed in the block.

## Application at width 729

Consider a putative feasible graph of width $3^6$ and height $3^{14}$ with five common output trits. Write $f$ for the sixth trit. Suppose one row of 243 is entirely $A$. In either other row, each specified color $B\ne A$ [must be missing from a whole block of 27 inputs](../../proofs/Depth/TorusFiveArborSurveyTable.lean) sharing a residue modulo 27. This holds even with three colors.

Here are the main steps. Assume instead that $B$ meets all nine such classes in its row. Apply the projection theorem with $k=3$. Inside an 81 of the solid row, let $M_{iu}$ count seventh-trit values $u$ in its three blocks $i$ of 27. [Column totals are multiples of nine and entries multiples of three](../../proofs/Depth/TorusFiveArborSurveyRows.lean). By [the bounds on a 27](../../proofs/Branch/TorusFiveArborBranchRayZebraTilt.lean) the maximum entry per row is between 12 and 14. Consequently the rows are permutations of $(12,12,3)$ or $(12,9,6)$.

For an entry 12, inspect the two sums along the two nonzero slopes through this entry, excluding the entry itself. If both sums are at least 15, they leave at most four units of load per direction in the 27 at level four. [The argument in a 27](../../proofs/Depth/TorusFiveArborSurveySeats.lean) finds at least four points in one of its nines agreeing on enough digits. Applying the factor of three twice gives agreement across all 12 and at least 36 points of that color in the 81. [Counting the remaining directions](../../proofs/Depth/TorusFiveArborSurveyBills.lean) bounds the sum of the two maximum loads from these diagonals in that row by 42. For a row with minimum at least four, [the variation lemma](../../proofs/Branch/TorusFiveArborBranchRayZebraChange.lean) requires at least one entry of 12 to fail this test. Lean checks the [nine possible ordered rows](../../proofs/Depth/TorusFiveArborSurveyMenu.lean) and [all triples of them](../../proofs/Depth/TorusFiveArborSurveyTable.lean) against these conditions. None works.

In the two-color case [a solid row of 243 exists](../../proofs/Branch/TorusFiveArborBranchRayZebraClosed.lean). Its color must therefore occur on a whole 27 in each of the other rows, giving [at least 297 points](../../proofs/Depth/TorusFiveArborSurveyFloor.lean) including the solid row. These implications are conditional on the five common trits. They leave the existence of the width-729 graph open.

## Verification

The local incremental Lean checks treated warnings as errors. The logs for [32 general results](../../checks/targeted/sheaf-axioms.txt) and [25 application results](../../checks/targeted/survey-axioms.txt) list only standard Lean axioms. The finite table is checked in the kernel. A complete new build has not been run.
