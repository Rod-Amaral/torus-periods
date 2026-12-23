# A height bound for arbitrary binary splits

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $m=k+t+1$ and $k,t,c\ge0$. Take a [feasible graph](two-digit-threshold.md) of width $3^m$ and height exponent $n=2m+c$. Suppose all $z(x)$ agree modulo $3^t$ and their next digit takes two values. In each class of inputs modulo $3^t$, suppose **both values occur**. No constraints are imposed on which value is more common in each class. Then
$$
\boxed{t+\min(k,2)\le2c.}
$$

See [height](../../proofs/Depth/TorusFiveArborTrailSplit.lean) and [the equivalent exclusion](../../proofs/Depth/TorusFiveArborTrailRule.lean). When $k=0$ the condition says that each final input trio splits. In this case $n\ge\lfloor5m/2\rfloor$. This matches the general upper bound in this class. It does not show that an optimal graph belongs to the class. Three-valued changes and monochrome input groups remain possible. At width 729 and exponent 14 the result recovers all three exclusions at $t=3,4,5$ in [one argument](../../proofs/Depth/TorusFiveArborTrailRule.lean). The [separate bound](globe.md) at $t=2$ remains stronger there.

## Why one choice at each stage suffices

Earlier approaches required [balance across many groups](halves.md) or an [agreement property in every descendant](lens.md). The cost argument only needs that agreement along one descending sequence. At each node select a child containing a largest number of points of the chosen color. A strict majority in the node stays a strict majority in this child. See [Path and MaxRow](../../proofs/Depth/TorusFiveArborTrailBest.lean).

Fix the target agreement $D=t+1$ at the root. In a node with the current digit at position $s$ and $M$ inputs of that color, require that all individual nonzero direction loads of that color at levels $s<d<D$ are at most $\lfloor M/3\rfloor$. The condition starts empty. If the largest child count is $q$, then $M\le3q$. The [earlier restriction lemma](../../proofs/Branch/TorusFiveArborBranchRayScaledTight.lean) gives the condition for any child attaining $q$. It accounts both for inherited levels and for the newly tested level.

The central [merge](../../proofs/Depth/TorusFiveArborTrailFit.lean) has two cases.

1. If $3q>M$, agreement in a largest child forces agreement in the whole color at this node. A first difference would bring at least $q$ partners into a direction with room for at most $\lfloor M/3\rfloor$.
2. If $3q=M$, every child is a largest child and has a strict majority. Apply induction to all three. The [projection bound](sector.md) joins their agreements.

The base with nine groups uses the [two-digit slope argument](branch-ray.md). The [induction](../../proofs/Depth/TorusFiveArborTrailWalk.lean) carries these statements up the tree. It works for all heights and all sizes of the monochrome groups modulo $3^{t+1}$.

## Charging the selected sequence

The [counting calculation](../../proofs/Depth/TorusFiveArborTrailCost.lean) follows just one of these children. It yields the [same two bounds](../../proofs/Depth/TorusFiveArborTrailBound.lean) as the previous counting argument. When $k>0$ the terminal block contributes [unavoidable unused capacity](reserve.md) as well. Inserting a strict majority into the integer recurrence gives $t\le2c$ when $k=0$, $3t+3\le6c$ when $k=1$ and $3t+5\le6c$ for $k\ge2$. The [majority proof](../../proofs/Depth/TorusFiveArborTrailMajor.lean) and integrality give the stated inequality.

## Verification

Eight modules passed targeted Lean checks with warnings treated as errors. The [axiom log](../../checks/targeted/trail-axioms.txt) covers all 25 named theorems with only the standard axioms. The checks used cached dependencies.
