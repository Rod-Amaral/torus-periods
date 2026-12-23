# Accurate early predictions must coincide

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $p$ be any odd prime, $m\ge1$ and $0\le b\le t<m$. Let $L(p^v)=p^{h_v}$. Consider a [compatible graph](https://github.com/Rod-Amaral/torus-periods/blob/v1.5.0/docs/notes/two-digit-threshold.md) on $p^m$ inputs at height $p^n$. All outputs $z$ agree through the first $t$ digits. Call the next digit the color.

Look at the $p^b$ input classes modulo $p^b$. Make a prediction of the color in each class. Suppose **each** prediction is correct for at least $1-1/(2p)$ of the inputs in its own class.

If $n\le h_{m-t}+2t$, **all predictions must be the same**. Thus any two different predictions satisfying that accuracy guarantee give
$$n\ge h_{m-t}+2t+1.$$
This is [unique_prediction and prediction_cost](../../proofs/Depth/TorusFiveArborOrchardPredict.lean). A common shift of all colors makes no difference to the statement. In particular at $p=3$, $m-t\ge4$ and $n=2m+2$, the predictions must coincide if at least five sixths of each class is correct. The result requires no constant row. It does not assert that sufficiently accurate predictions exist.

## Proof

Use the [previous argument for two different colors](barrier.md). At each step down their shared input digits, at least one of the two colors still has an open direction at every earlier level. A whole branch that gained $t+1$ additional digits on every pair at depth at most $t$ would supply a feasible graph on $p^{m-t}$ inputs at exponent $n-2t-1$. The hypothesis excludes this.

Consider two different predictions at sibling nodes, each satisfying the accuracy guarantee. Choose the color that still has open directions and call it $A$. The sibling prediction spends at least $1-1/(2p)$ of a direction at every point of color $A$ in the chosen child. Inside it, at most $1/(2p)$ is left in that direction.

In a node where $A$ meets the accuracy threshold every child has a strict majority of $A$ and at least one meets the same threshold. The strictness uses oddness. Follow such children until a solid node is reached. See [near_canopy](../../proofs/Depth/TorusFiveArborOrchardNear.lean).

The [projection lemma](https://github.com/Rod-Amaral/torus-periods/blob/v1.5.0/proofs/Growth/TorusFiveShadeStep.lean) preserves the requisite agreement among points of color $A$ along this path. In each child some projected residue occurs on more than $1/(2p)$ of the child. Those residues cannot appear in any other child on color $A$ because of the load bound. All $p$ residues are accounted for. Thus every child has just one projected residue for $A$. The same load bound survives restriction. If an open direction would be lost on the way, every other child is already solid in $A$ and we may use one of them.

In a solid node, the [half-capacity dichotomy](https://github.com/Rod-Amaral/torus-periods/blob/v1.5.0/proofs/Factors/TorusFivePeakGap.lean) forces the small direction to be absent. Together with the open levels this yields the forbidden extra gain. This is [ThinAt.reject](../../proofs/Depth/TorusFiveArborOrchardThin.lean). Hence the [two predictions agree](../../proofs/Depth/TorusFiveArborOrchardMatch.lean). Merge them and their siblings, preserving the accuracy guarantee. [Induction](../../proofs/Depth/TorusFiveArborOrchardMerge.lean) brings the common prediction to the root.

The [20 theorem checks](../../checks/targeted/TorusFiveArborOrchardCheck.lean.txt) were incremental. The [axiom lists](../../checks/targeted/orchard-axioms.txt) report only Lean's standard axioms.
