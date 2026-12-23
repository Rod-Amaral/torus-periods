# Four matching trits on eight of nine groups in a row at width 729

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Statement

Let $(x,3z(x))$ be a feasible graph on 729 inputs at exponent 14. Suppose the first base-three digit of $z$ varies. Then two input rows, each comprising the 243 inputs with one fixed first trit, have the same first output trit. For **any** two such rows, in at least one of them $z$ is constant modulo 81 outside a single input class modulo 27. Thus at least **216 entries** in that row agree on four trits. The other 27 entries may also agree.

The Lean statement is [AnchorPair.twoHundredSixteen](../../proofs/Depth/TorusFiveArborAnchorPairEight.lean). This is a necessary condition in one branch. It leaves the two possible periods at 729 undecided.

## Why a row has at most one varying group of 81

Call the rows $I,J$. They agree throughout modulo 27 by the [prefix theorem](concord.md). Inside either row every output difference gains at least one trit over the corresponding input difference. Hence all 27 inputs with their first three trits fixed have the same fourth output trit. Call this trit the label of the group of 27. Inside each row, a fixed second input trit specifies an 81, comprising three groups of 27. It varies when the three labels are not all the same. Every 81 has a repeated label. Three distinct labels would fill the same direction twice, by [repeatAt](../../proofs/Depth/TorusFiveArborAnchorPairRepeat.lean).

Suppose both rows have at least two varying 81s. For a direction at level $d$, a partner with input difference of order $j$ and matching leading slope contributes $3^j$ up to a total of 243 at each anchor. An external contribution uniform throughout a group of 27 prevents that group alone filling that direction at any anchor.

1. In a varying 81, **every** group of 27 gains four trits internally. Level zero is silent from the initial variation. A different label in the same 81 gives a charge at level one. A different label in another varying 81 gives one at level two. A different label in the other row gives one at level three. These charges leave at least one direction short of capacity at each level inside the 27. The [spare direction argument](../../proofs/Depth/TorusFiveArborAnchorPairField.lean) successively removes the four levels. The resulting graph at width 27 has exponent 7, its minimum. Thus each nonzero direction at level four is full somewhere inside the 27. An external difference of gain exactly four is impossible by [saturation](../../proofs/Depth/TorusFiveArborAnchorPairCross.lean). In particular all fifth and sixth trits are well defined within each of these groups of 27.
2. Consider two groups in a varying 81 of $I$ that have the repeated label $A$. They must differ by the sixth trit by the [two-group obstruction](keel.md). If $A$ occurs in $J$, the saturation rule makes their fifth trits agree with the fifth trit at every such match in $J$. If $A$ also occurred in a different varying 81 of $I$, the rule applied within $I$ would make the two sixth trits agree as well. This is [impossible](../../proofs/Depth/TorusFiveArborAnchorPairSingle.lean). If $J$ uses all three labels, both signs at level three receive a positive charge from $J$. A difference at the sixth trit between the two groups would fill one of those signs. This also is [impossible](../../proofs/Depth/TorusFiveArborAnchorPairBoth.lean).
3. Thus each row uses exactly two labels. Both occur in every varying 81. Its repeated label must be absent in the other row. Write the two sets as $X,Y$ and $Z,Y$. Every varying 81 of $I$ has labels $X,X,Y$. As $J$ contains both $Y,Z$, the two groups of $X$ must differ at the fifth trit. Their contact fills a level-two sign. If every 81 in $I$ contained $Y$, the two neighboring 81s would already charge both signs. Hence the last 81 in $I$ has only $X$. The same proof in $J$ gives [at least 189 copies](../../proofs/Depth/TorusFiveArborAnchorPairRow.lean) of $Z$.
4. Fix the nonzero sign $r$ at level three from $X$ in $I$ toward $Z$ in $J$. In the two varying 81s of $I$ the two groups with label $X$ have two different fifth trits each. Over a field of size three, two sets of size two intersect after any translation. Thus we can [align](../../proofs/Depth/TorusFiveArborAnchorPairAlign.lean) one group from each 81 in direction $r$. An anchor in the first receives at least $27\cdot3=81$ in that direction from the second. It also receives 189 from $J$. The [sum of 270 exceeds capacity 243](../../proofs/Depth/TorusFiveArborAnchorPairFinal.lean).

## From one varying 81 to 216 matches

Restrict to the row with at most one varying 81, remove the first input trit and divide out two output trits. The resulting graph has width 243 and exponent 12. Its first trit is constant, and at most one group of 81 varies on its next trit. The earlier [isolated-row lemma](../../proofs/Geometry/TorusFiveArborFourCells.lean) applies since the minimum exponent at width 81 is ten. It forces eight of the nine groups of 27 to agree modulo nine in this smaller graph. Returning to the original graph gives agreement modulo 81.

## Verification

The 20 modules from Intro to Eight passed targeted Lean checks. The [check file](../../checks/targeted/TorusFiveArborAnchorPairCheck.lean.txt) lists 69 named theorems. The [axiom report](../../checks/targeted/anchorpair-axioms.txt) uses only standard Lean axioms. These targeted checks used compiled dependencies.
