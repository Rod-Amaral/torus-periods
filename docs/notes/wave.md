# A bound from the first four input digits

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $z$ be a [feasible graph](two-digit-threshold.md) of width $3^m$ and height exponent $n=m+b+1$. Let $W(x)$ be its [sum of direction gaps](partial-directions.md). A gap measures how far a direction load at $x$ falls short of its maximum among inputs with the same initial output digits.

## Results

* For $m\ge3$, some input has $W(x)\ge16\cdot3^{m-3}$. See [short_all](../../proofs/Depth/TorusFiveArborWaveSharp.lean).
* For $m\ge4$, some input has $W(x)\ge49\cdot3^{m-4}$. At $m=3,n=7$ some input has $W(x)\ge19$. See [width_all and minimal_27](../../proofs/Depth/TorusFiveArborWaveBound.lean).
* For any prime $p$, the existence of a system of direction capacities with excess allowance $k$ is [equivalent](../../proofs/Depth/TorusFiveArborWaveBudget.lean) to $W(x)\le k p^{m-1}$ at every input.

The second bound gives 441 at width 729. The ceiling at height exponent 14 is 1215, leaving that case open. The bounds hold at arbitrarily large heights. There is a [limit to the strength of such arguments](weft.md).

## Proof outline

A capacity at level $d$ may depend on the first $d$ digits of $z(x)$, and must cover the load for every point with that prefix. The least capacity is their maximum. Every partner of $x$ contributes its weight [exactly once](../../proofs/Depth/TorusFiveArborWaveAtoms.lean), so the total load equals $m(p-1)p^{m-1}$. The excess of the least total capacity over this fixed quantity equals $W(x)$.

If all pairs gain a digit of agreement, divide it out and repeat. This reduces height without increasing any of the gaps in the sum. In the other case, assume $m=3$ and $W\le16$ everywhere. The total capacity is then at most $54+16=70$. The [earlier bound](globe.md) at level one gives at least six for either nonzero direction and at most fourteen for their sum, even when total capacity is allowed to reach 72. If either value were seven or more, we could raise it to nine for all inputs at a cost of at most two and contradict the bound of fourteen. This argument also shows that $W\le15$ is impossible. The two capacities must therefore both be six. Restricting to a child multiplies the resulting lower bound by three when passing back to the parent.

### What equality at 27 forces

The first two output digits agree. Each row of nine inputs admits [twelve possible arrangements](../../proofs/Depth/TorusFiveArborWaveMicro.lean) of its third digit, once the capacities of six are imposed. A [finite test](../../proofs/Depth/TorusFiveArborWaveRule.lean) over the three rows forces the two nonzero capacities at level two to be at least five each and at most seven each as detailed in [summary27](../../proofs/Depth/TorusFiveArborWaveAccept.lean). Increasing one at a time by two within the allowance of 72 forces both to equal five. A [second test](../../proofs/Depth/TorusFiveArborWaveEqual.lean) leaves two colors throughout the 27 inputs, with counts four and five in each row of nine. Every trio splits.

For a color occurring five times in some row, let $s$ be its total count over the 27 inputs. Tracking the capacities on inputs of just that color forces [some such input to need at least $56+s$](../../proofs/Depth/TorusFiveArborWaveMeasure.lean). Thus $s\le14$ and the two counts are 13 and 14. Some input of the majority color incurs the full gap of 16.

### Why 48 fails at 81

If $W\le48$ everywhere, all three 27-input rows obey $W\le16$ internally. In the case where a digit cannot be divided out, [all three rows have the structure above](../../proofs/Depth/TorusFiveArborWaveStrict.lean). Let $M(i,u)$ count color $u$ in row $i$ at the fourth output digit. For sign $r$ the external load is
$$
M(i+1,u+r)+M(i-1,u-r).
$$
A [check of the six possible permutations per row](../../proofs/Depth/TorusFiveArborWaveConflict.lean) finds a majority color in a row where this quantity is strictly smaller than in another occupied position. The chosen row also has a different color occurring in both other rows. This permits the [agreement argument](../../proofs/Depth/TorusFiveArborWaveLoom.lean) within that majority, so the internal load and gap at the selected direction are both zero. At an input attaining 16 in that majority, the [extra gap](../../proofs/Depth/TorusFiveArborWaveGap.lean) therefore costs at least one in addition to the 48 inherited from the row.

## Verification

All 20 modules passed targeted Lean checks with warnings treated as errors. The [axiom log](../../checks/targeted/wave-axioms.txt) covers all 63 named theorems. Only standard Lean axioms occur. These checks used cached dependencies.
