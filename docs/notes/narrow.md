# A color confined to one group

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $p$ be any odd prime, $a\ge2$ and $z$ a compatible graph at width $p^a$ and height $p^{2a+1}$. Its points are $(x,pz(x))$. Suppose $z$ is constant modulo $p^{a-1}$, and color each point by digit $a-1$ of $z$. A group consists of the $p$ inputs with the same residue modulo $p^{a-1}$. A block consists of $p$ groups with the same residue modulo $p^{a-2}$.

* [No block](../../proofs/Depth/TorusFiveArborNarrowLift.lean) has a single color.
* In a [single-color group](../../proofs/Depth/TorusFiveArborNarrowTop.lean) all outputs $z$ agree modulo $p^{2a-1}$. The final digit gives an arc that realizes every field slope, including zero.
* [The group's color occurs nowhere else](../../proofs/Depth/TorusFiveArborNarrowIsolate.lean). There are at most $p$ single-color groups in the whole graph.

The hypothesis on the first $a-1$ digits is important. Existence at this candidate height is a separate question.

## Excluding a single-color block

A partner of an input with difference of order $j$ contributes weight $p^j$ to the direction given by the first nonzero digit of the normalized slope. At the final level zero is also admitted. Each direction has capacity $p^{a-1}$. Retain all nonzero directions at levels 0 and 1 and direction 1 at level 2. At every input their [combined load](../../proofs/Depth/TorusFiveArborNarrowWindow.lean) is at least $(p-1)p^{a-1}$, for $a\ge3$. At width $p^2$ a constant block would allow division of the graph by $p$ and violate the known odd-prime lower bound.

Restrict to one input residue and remove one digit from both coordinates. As long as at least three initial output digits agree, all the retained loads are internal to that residue. So the same [inequality persists](../../proofs/Depth/TorusFiveArborNarrowDown.lean) with the smaller width. Stop at width $p^3$.

Suppose one child were a single-color block of size $p^2$. After restriction its output is constant modulo $p^2$. Divide by $p$ once more. On the resulting graph $w$ the first digit is constant. At the preceding width, level 0 was empty on this block, and level 1 had no exterior charge. The **exterior** contribution $C$ in direction 1 of level 2 is constant across the block. The [scaled inequality](../../proofs/Depth/TorusFiveArborNarrowCut.lean) on the smaller graph says
$$
(p-1)p\ \le\ U_0(x)+L_x(1,1)+\lfloor C/p\rfloor,\qquad
L_x(1,1)+\lfloor C/p\rfloor\le p.
$$
Here $U_0$ sums the nonzero directions at level zero. The [earlier direction-counting theorem](../../TorusTreeParent.lean) with this allowance forces the first digit to vary. This is the [contradiction](../../proofs/Depth/TorusFiveArborNarrowFirst.lean).

## Excluding the same color outside the group

Apply the [block comparison](cluster.md). Every single-color group agrees through $2a-1$ output digits. At the final level $a$ the permitted directions include all field slopes. Three collinear points in the final-digit graph would exhaust a direction twice at their shared anchor. The field graph thus gives a pair in every slope.

For any other group whose input differs at digit $j<a-1$, no output can agree with the first group through $j+a$ digits. Otherwise the slope to this outside point at the final level, including zero, is independent of the anchor inside the first group. It is [already used](../../proofs/Depth/TorusFiveArborNarrowGuard.lean) by an internal pair at one of its endpoints.

In particular no other first input residue contains the group's color. So the outside residues fill all nonzero directions at level $a-1$ in total, at each anchor of the group. In its own child no pair at the anchor can have that gain either. This [restores the same exclusion](../../proofs/Depth/TorusFiveArborNarrowDescend.lean) one level down after restriction. Iteration leaves only the original group.

[Targeted Lean checks](../../checks/targeted/TorusFiveArborNarrowCheck.lean.txt) and [axiom log](../../checks/targeted/narrow-axioms.txt).
