# The two maxima at the second direction level

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Take a [compatible graph](two-digit-threshold.md) without collinear triples on $3^m$ inputs, write $H=3^{m-1}$, and use the [loads and gaps](partial-directions.md) $L_x(d,r),W(x)$. Assume that all outputs $z$ agree modulo three and that the graph is nonquiet. The latter means some pair of inputs has the same number of matching initial digits as its two outputs. Digits and levels start at zero.

## Results

* The maxima of $L_x(1,1)$ and $L_x(1,2)$ over $x$ are **equal**. They are either $H$ or $2H/3$. In the second case, for any input, either both loads vanish or both lie between $H/3$ and $2H/3$. See [full_or_two](../../proofs/Depth/TorusFiveArborStreamPeaks.lean). By [divisibility](../../proofs/Geometry/TorusFiveArborLevelDivisor.lean), only the endpoints of this interval can occur.
* If $W(x)<11H/3$ everywhere, in the second case [both loads are positive at every input](../../proofs/Depth/TorusFiveArborStreamModest.lean).
* If $m\ge5$ and $W(x)<28H/9$ everywhere, the second output digit agrees outside at most one class of inputs modulo nine, for **either** value of the two maxima. In the case $2H/3$, all outputs agree through at least $m-3$ digits. See [Cheap.residues and Cheap.prefix](../../proofs/Depth/TorusFiveArborStreamClasses.lean).

The last two results use $n=m+b+1$, where $n$ is the exponent of the height. In particular an [account](wave.md) with three units of excess allowance suffices. The starting ceiling of five units for the width-729 candidate at $n=14$ is too large to apply the last two statements directly. Smaller subgraphs can inherit a tighter allowance.

## Argument

Fix the first two input digits. Each of the nine resulting cells contains $H/3$ inputs with the same second output digit. In every row of three cells two of these digits agree. Record the repeated digit and the third one in each row, allowing equality. These six trits give $3^6$ profiles. The external load at sign $r$ in units of $H/3$ at a cell of color $u$ in row $i$ is
$$
B(i,u,r)=M(i+1,u+r)+M(i-1,u-r),
$$
where $M(i,u)$ is the number of cells of that color in the row.

Suppose one sign never reaches $H$. A [finite check](../../proofs/Depth/TorusFiveArborStreamTable.lean) leaves two possibilities. All nine cells have the same color, in which case the same question passes to each row. Otherwise, each row splits between two colors. Each occupied cell has one or two external units in both signs, with both maxima equal to two. [Internal contributions vanish](../../proofs/Depth/TorusFiveArborStreamPacket.lean) by the earlier exclusion argument for an active child with a positive external charge. Induction gives the two maxima and the alternatives for each input. A quiet row within a nonquiet node already costs $2H$ at level zero. Its own normalized gap is at least $5/3$ when it has nine or more inputs, which explains the second result. The three-input case is settled by the finite profiles.

For the last result, the [bound at 27 inputs](wave.md) gives a normalized gap of at least $16/9$ inside a cell. In an active row, a repeated cell incurs a further unit at level zero. Any sign with positive external charge there must already attain the largest external charge among occupied cells. Otherwise an additional $1/3$ raises the cost to at least $28/9$. The [gap proof](../../proofs/Depth/TorusFiveArborStreamLocal.lean) accounts for these costs at disjoint directions. In a constant row, both internal maxima are at least $2/3$ by the first result and nonquietness, so each external count is at most one. A [second finite check](../../proofs/Depth/TorusFiveArborStreamPanel.lean) now leaves at most one exceptional cell. If one sign never reaches $H$, the split profile always has a repeated cell with a smaller positive external charge. This forces the constant profile and the argument continues in every row.

## Verification

Thirteen modules passed targeted Lean checks with warnings treated as errors. The [axiom log](../../checks/targeted/stream-axioms.txt) covers all 45 named theorems with only the standard axioms. The checks used cached dependencies.
