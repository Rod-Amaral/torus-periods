# A common fourth digit for 351 points at width 729

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Assume $z$ is feasible at width 729 and height exponent 14, with a varying first output digit. As in [Cypress](cypress.md), count the digits of $z$ before the factor of three. [Linden.many729](../../proofs/Depth/TorusFiveArborLindenConclusion.lean) gives an integer $v$ for which
$$
\#\{0\le x<729:z(x)\equiv v\pmod{81}\}\ge351.
$$
This is conditional. The least period at this width is still either $3^{14}$ or $3^{15}$.

## Transferring a common digit at any prime

A direction at level $d$ with residue $r$ counts a partner $y$ with weight $p^j$ when $j=v_p(y-x)$ and $z(y)-z(x)\equiv p^d r(y-x)\pmod{p^{j+d+1}}$. Write $L_x(d,r)$ for this sum.

Take an arbitrary subset of inputs at width $p^{a+1}$ with one common output prefix of $d$ digits. Suppose the subset has at least $k$ points in each row modulo $p$. If $2L_x(d,r)<k$ for every selected point, for one fixed $r$, the selected outputs in each row agree through **one more digit**. The common value may depend on the row. This is [Linden.transfer](../../proofs/Depth/TorusFiveArborLindenTransfer.lean), valid at every prime for any congruence-preserving graph. In particular at $k=1$ it suffices to have a single unused direction.

To see why, record the next output digit minus $r$ times the row index. When two different rows share such a value, their points with that value contribute to each other's loads. First choose exactly $k$ points in each row. Each value used by at least $k$ points can occur in only one row, since the two counts outside two distinct rows would sum to at least $k$. Hence every value has at most $k$ points. All $p$ values have exactly $k$, and no value is shared. [Selecting the points so as to retain any putative collision](../../proofs/Depth/TorusFiveArborLindenTrim.lean) proves the same separation for unequal row sizes. Every row is nonempty, so each uses a single value.

## Applying the bound

Work with the two rows of 243 inputs agreeing through three digits given by [twin729](../../proofs/Geometry/TorusFiveArborTwin729.lean). Call the fourth digit the color. A group has 81 inputs and a cell has 27.

* If a group is solid in color $A$, both other groups in that row have at least 54 occurrences of $A$. Each has some repeated color on two whole cells. A different repeated color would use at least 54 units in one direction from the solid group, while the [half-capacity bound](../../proofs/Factors/TorusFivePeakGap.lean) on the restricted graph leaves at most 39. See [Wing.major](../../proofs/Depth/TorusFiveArborLindenMajor.lean).
* For a row with such a solid group, in each nonzero direction at level three some $A$ point needs at least 27 units in row coordinates. Otherwise [transfer with $k=54$](../../proofs/Depth/TorusFiveArborLindenDemand.lean) forces an extra digit in the solid group. That admits the half-capacity bound at level three in the group, requiring at least $3\cdot14=42$ units in the row. Each other color in the opposite row therefore has at most $243-3\cdot27=162$ points. [Solid groups on the two sides must agree](../../proofs/Depth/TorusFiveArborLindenMirror.lean), giving at least $189+189=378$ matching outputs.
* If all groups on one side split, [Cypress](cypress.md) makes the opposite side solid. In the split row take the group with repeated color $A$ whose neighbors both contain $A$ and the same additional color. If the solid side differs from $A$, it consumes an entire direction for each $A$ anchor. [Transfer with $k=1$](../../proofs/Depth/TorusFiveArborLindenClose.lean) applies. If the other direction fills inside the selected group, no direction remains for outside charges. All occurrences of $A$ in this row must then agree through the next digit. This contradicts the [27-point estimate](../../proofs/Depth/TorusFiveArborLindenPoint.lean). Otherwise both directions have slack in the selected group and its two repeated cells violate [the separation bound](../../proofs/Depth/TorusFiveArborLindenMeet.lean). Thus the [solid side has color $A$](../../proofs/Depth/TorusFiveArborLindenFacing.lean), contributing $243+54+27+27=351$ matching points.

The [combined theorem](../../proofs/Depth/TorusFiveArborLindenTogether.lean) is stated for any such pair of rows. [The final conversion](../../proofs/Depth/TorusFiveArborLindenMass.lean) counts inputs of the original graph.

## Verification

The 19 local modules passed targeted Lean checks with warnings treated as errors, using existing dependencies. [The checks](../../checks/targeted/TorusFiveArborLindenCheck.lean.txt) for all 39 named theorems report [only standard axioms](../../checks/targeted/linden-axioms.txt). Several lemmas adapt earlier proofs for weaker hypotheses.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
