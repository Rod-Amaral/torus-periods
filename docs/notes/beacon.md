# When one input row determines the common digit

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $m=t+1+k$, $k\ge1$. Consider a feasible graph on $3^m$ inputs at height $3^n$, with all $z(x)$ agreeing modulo $3^t$. These are the [same graphs and digits](barrier.md) as in the count of split classes. The three rows are obtained by fixing the input modulo three. Suppose one row has a single value $C$ of output digit $t$ (zero-based). Write $L(3^v)=3^{h_v}$.

If $n\le h_{k+1}+2t$, every input whose digit differs from $C$ belongs to a class modulo $3^{t+1}$ that gains $t+1$ additional digits on every internal pair. This is [outside_high](../../proofs/Depth/TorusFiveArborBeaconRow.lean). Earlier work bounded how often the digit changes *within* a class. A single fixed row now gives a count of **all disagreements** with it.

Suppose $n=2m+c$ and $h_v\ge2v+c$ for $v=k,k+1$. The [fraction of all inputs](../../proofs/Depth/TorusFiveArborBeaconCost.lean) with digit different from $C$ is at most
$$\frac{2(5+2c)}{2t+5}.$$
At the lower bound $n=2m+2$ with $k\ge4$ this becomes $18/(2t+5)$. For instance fewer than one percent disagree for $t\ge898$. The statement does not require the other rows to be almost constant. It does require the one fixed row.

## Why one fixed row suffices

Choose a point with color $B\ne C$ in another row. The [previous argument](barrier.md) handles the case where no other row contains $B$. Suppose a third row contains $B$. Then the chosen row uses only $B,C$. Otherwise take a point of the third color in the chosen row. The three different colors in three different rows are on one nonhorizontal line over the three-element field. The whole fixed row fills a direction at that point and the additional point of color $B$ would overload it. This proves [row_excludes](../../proofs/Depth/TorusFiveArborBeaconThree.lean).

A whole row of color $C$ fills one nonzero direction at every point of color $B$ in the chosen row. Inside the row that direction must therefore be absent on $B$. Follow the chosen input into successively smaller classes.

* If every child has color $B$ somewhere, [the projection argument](https://github.com/Rod-Amaral/torus-periods/blob/v1.5.0/proofs/Geometry/TorusFiveArborLevelBlank.lean) preserves the missing direction and agreement by one extra digit.
* Otherwise some sibling uses just $C$, since only two colors occur. Its full contribution supplies another absent direction on $B$.

If every sibling were constant $B$, the same argument would force a full additional gain on a sibling too early, violating the bound in terms of $h_{k+1}$. These steps are [Sealed.out and Sealed.step](../../proofs/Depth/TorusFiveArborBeaconBinary.lean). They lead to [Forced.high](../../proofs/Depth/TorusFiveArborBeaconForced.lean), which assigns the gain to the chosen input's own class.

Finally, group the exceptional classes by the two possible colors other than $C$. Within either color, representatives agree through $t+1$ digits. Apply the [energy inequality](energy.md) separately to each. Every input class modulo $3^{t+1}$ has $3^k$ members and is constant in color by compatibility, so the resulting fraction of classes is exactly the fraction of inputs.

The [15 named results](../../checks/targeted/TorusFiveArborBeaconCheck.lean.txt) passed incremental Lean checks. Their [axiom lists](../../checks/targeted/beacon-axioms.txt) report only Lean's standard axioms.
