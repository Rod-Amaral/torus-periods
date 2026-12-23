# Agreement beyond the second digit

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $m\ge5$ and consider any feasible ternary graph on $3^m$ inputs with height exponent $n=m+b+1$. Suppose the graph is nonquiet and the first varying digit of $z$ is the second digit, counting the units place as the first. Assume $W(x)\le3H$ everywhere, where $H=3^{m-1}$ and $W$ is the [sum of direction gaps](partial-directions.md).

Then **all outputs outside one class of inputs modulo nine agree modulo $3^{m-3}$**. The outlying class is the same at every digit covered. See [extended](../../proofs/Depth/TorusFiveArborSpillMain.lean). This extends the [uniform bound on the second digit](stream.md) to a growing number of digits. In particular the conclusion holds for any graph satisfying the starting hypotheses and [an account with three units of excess allowance](wave.md). For $m=6,n=14$, the general ceiling is $5H$, so that candidate needs additional work.

## Argument

Fix the first two input digits to get a cell. The first input digit alone specifies a row of three cells. The [preceding theorem](../../proofs/Depth/TorusFiveArborStreamClasses.lean) leaves one exceptional cell, and all eight others have a single common second output digit. Denote the row with the exception by $i$.

* In either other row, each input has a positive external charge in one fixed sign at level one, from the exception. Thus this sign is never full in the row itself. The row is nonquiet and its own lowest digit is constant. By [the result for a sign that never fills](stream.md), the reduced outputs of the row share at least $m-4$ digits.
* In either ordinary cell of row $i$, the two equal digits force a gap of one full unit at level zero within the row. This leaves an allowance of two units in the cell. The [bound at that allowance](../../proofs/Depth/TorusFiveArborWavePrefix.lean) gives $m-3$ common digits of its reduced outputs. Both conclusions on individual blocks are in [Within](../../proofs/Depth/TorusFiveArborSpillWithin.lean).
* The ordinary cell in row $i$ is quiet. [After one division it must be nonquiet](../../proofs/Depth/TorusFiveArborSpillOnly.lean). Indeed, otherwise its internal loads in the first two levels vanish. Nothing in those levels can come from the other two rows. The two other cells in row $i$ together supply at most $2H$ units. The maxima at the first two levels total at least $10H/3$, giving at least $4H/3$ units of gap. The [inherited gap](../../proofs/Depth/TorusFiveArborSpillJoin.lean) of $16H/9$ from within the cell would bring the total to $28H/9>3H$.
* To [match a cell to a row](../../proofs/Depth/TorusFiveArborSpillAlign.lean), consider their first difference at level $d>0$ within the asserted range. The row then consumes a whole direction in the cell at that level. But after one division the cell is nonquiet. Its shared digits force a positive [internal contribution](../../proofs/Depth/TorusFiveArborSpillRaise.lean) in the same direction somewhere. This is impossible. Comparing the two ordinary cells to the two other rows gives a single residue across all eight cells.

## Verification

Ten modules passed targeted Lean checks with warnings treated as errors. The [axiom log](../../checks/targeted/spill-axioms.txt) covers all 27 named theorems and contains only standard axioms. The checks used cached dependencies.
