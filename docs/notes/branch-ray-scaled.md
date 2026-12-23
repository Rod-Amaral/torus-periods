# A constant input class is necessary at width 729

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Suppose there is a feasible graph $(x,3z(x))$ at width $729$ and height $3^{14}$. Let $3\le t\le5$. Suppose all values of $z$ agree modulo $3^t$ and the next ternary digit takes at most two values. Then for some $x<729$ we have

$$\forall y<729,\quad 3^t\mid y-x\ \Longrightarrow\ 3^{t+1}\mid z(y)-z(x).$$

This is [frozen729](../../proofs/Branch/TorusFiveArborBranchRayScaledFrozen.lean). In ordinary terms, for the fourth digit some class of 27 inputs must have a constant digit, for the fifth digit some class of nine must, and for the sixth digit some trio must. Each conclusion has its own preceding agreement and two-value assumptions. The result allows considerable variation elsewhere. It leaves the least period at this width open.

## Why the argument changes one digit earlier

The [sixth-digit case](branch-ray.md) allows an arbitrary choice of the majority in each input trio. To apply the same idea one or two digits earlier, write $k=5-t$. Each final group of inputs with the same residue modulo $3^{t+1}$ now contains $3^k$ inputs of one color. If the conclusion failed, every three final groups under one parent would be split into one of one color and two of the other. The [equivalence needed in the proof](../../proofs/Branch/TorusFiveArborBranchRayScaledClass.lean) uses compatibility of the graph.

Select 27 final groups sharing an input prefix. At least 14 have one color $A$. If all three groups of nine contain at least four $A$ entries, the earlier [two-digit slope argument](../../proofs/Branch/TorusFiveArborBranchRayResult.lean) gives agreement through $t+1$ local output digits for these $A$ points. Otherwise a group of nine has six $A$ entries. If every set of 27 final groups and all larger nodes have $A$ density below $2/3$, the [direction limit](../../proofs/Branch/TorusFiveArborBranchRayScaledTight.lean) forces agreement in this case as well. A set of 27 with density exactly $2/3$ already falls in the first case. Excluding that case first therefore supplies the strict density bound when needed. See [share](../../proofs/Branch/TorusFiveArborBranchRayScaledShare.lean).

A group of nine with at least five $A$ entries gives a [lower bound](../../proofs/Branch/TorusFiveArborBranchRayScaledPrice.lean) on the charge at late direction levels. The charge includes [the necessary unused capacity inside the final groups](../../proofs/Depth/TorusFiveArborReserveBill.lean). For the selected 27 final groups the charge is at least 702 if $k=2$ and at least 162 if $k=1$.

* At the [fourth digit](../../proofs/Branch/TorusFiveArborBranchRayScaledFourth.lean) there are three such sets of 27. The charge scales by three inside the chosen set. Each of the other two supplies at least 81 points with the same color. The total reaches $3\cdot702+162=2268$ against a capacity of 2187.
* At the [fifth digit](../../proofs/Branch/TorusFiveArborBranchRayScaledFifth.lean) there are nine such sets. The internal charge scales by nine and leaves only $1701-9\cdot162=243$ for all other points. The exterior count from the sixth-digit argument applies. The selected set has at least 42 points of the chosen color, so using one mismatched direction requires at least 126 points of this color in the corresponding outside row. The second outside row has at least 81. Two mismatched directions would already exceed the 243 allowance. With just one, at most $81-42=39$ of the 54 or more same-color partners in the two neighboring sets can escape the remaining charge. Thus the outside cost reaches $126+81+3(54-39)=252$. With no mismatches it reaches at least $162+3\cdot54=324$.

## Verification

The 10 additional modules passed targeted Lean 4.37.0 checks with warnings treated as errors. The [declaration list](../../checks/targeted/TorusFiveArborBranchRayScaledCheck.lean.txt) and [axiom output](../../checks/targeted/branch-ray-scaled-axioms.txt) cover 38 named results using only the standard axioms. The prior [sixth-digit work](branch-ray.md) has a separate check covering 121 named results.
