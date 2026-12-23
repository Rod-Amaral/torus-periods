# A height bound from unused capacity at every ternary width

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $m\ge3$, $N=3^{m-1}$, and $n=m+b+1$. For a feasible graph on $3^m$ inputs, write $W(x)$ for the sum of the [direction gaps](wave.md) at input $x$ through level $b$. Each direction has capacity $N$. The following implication is [proved in Lean](../../proofs/Depth/TorusFiveArborBraidHeight.lean).

$$
  (\forall x,\ W(x)\le 2N)\quad\Longrightarrow\quad n\ge\lfloor 5m/2\rfloor.
$$

There is no assumption on the colors or on which output digit changes first. At width 729 and exponent 14 this forces at least 487 units of unused capacity at some input. The previous [general lower bound](wave.md) was 441. The ceiling remains 1215, leaving that case open.

## Why two colors persist

[Minimum capacities](../../proofs/Depth/TorusFiveArborWaveBudget.lean) translate the bound on $W$ into an account with two units of excess. If every pair of outputs shares more initial digits than its two inputs do, remove a common digit and reduce the height. This preserves the bound by the gap shift inequality. In the remaining case [the prefix result](../../proofs/Depth/TorusFiveArborWavePrefix.lean) forces agreement on $m-1$ initial output digits. Call the next digit the color.

At width 27, [each occupied color has 12 to 15 inputs](../../proofs/Depth/TorusFiveArborBraidBase.lean), so exactly two occur. Each final trio of inputs splits between them. The account descends to each of the three rows defined by the first input digit, and each row again contains a pair with equally many initial digits in common in the input and output. [Induction](../../proofs/Depth/TorusFiveArborBraidInduction.lean) thus gives two colors in each row. Each of the two colors occupies strictly more than a third of that row.

For the induction to work, the three rows must omit the same color. Arrange their color counts in a three by three matrix. Each row has sum $N$. In any transversal of three occupied entries, every pair sums to at most $N$ by the load bound at the third entry. If the rows all omit different colors, the occupied entries form two disjoint transversals, each totaling at most $\lfloor 3N/2\rfloor$. This [contradicts oddness](../../proofs/Depth/TorusFiveArborBraidFork.lean).

Suppose two rows have colors $u,w$ and the remaining row has $u,v$. The same [transversal constraints](../../proofs/Depth/TorusFiveArborBraidCorner.lean) force equal counts $a$ of $w$ in the first two rows. The last row contains at least $\max(a,N-a)>N/2$ inputs of color $u$. Its points of color $v$ see both nonzero directions at level $m-1$ completely filled. Those of color $u$ see $a$ in each direction from the other rows.

The remaining capacity in the last row gives [a descending sequence of majorities](../../proofs/Depth/TorusFiveArborBraidRoute.lean) by the [binary split argument](trail.md). It leads to [a point of color $u$](../../proofs/Depth/TorusFiveArborBraidReach.lean) receiving no extra load at level $m-1$ within its row. At that point the gaps at levels zero and one together are at least $4N/3$, inherited from the bottom group of nine. Both signs at level $m-1$ have gap at least $N-a>N/3$. These [four gaps](../../proofs/Depth/TorusFiveArborBraidFuse.lean) exceed the budget. This [rules out](../../proofs/Depth/TorusFiveArborBraidExclude.lean) the only remaining way a third color could appear.

The resulting global binary split gives the claimed height via the [last-digit bound](../../proofs/Depth/TorusFiveArborTrailRule.lean).

## Verification

All 15 modules passed targeted Lean checks with warnings treated as errors and cached dependencies. The [axiom log](../../checks/targeted/braid-axioms.txt) covers all 40 named theorems with only the standard axioms.
