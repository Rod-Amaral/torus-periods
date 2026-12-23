# Can the first varying digit vary everywhere?

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Use [compatible graphs](two-digit-threshold.md) $(x,pz(x))$ on the $p^M$ by $p^{2M+1}$ torus for odd primes $p$. This is the lowest height exponent that might attain the maximum $2p^M$ at $M\ge2$. The units digit of $z$ is digit zero. A prefix of length $t$ fixes the residue modulo $p^t$.

**Theorem.** Suppose all outputs of $z$ have the same first $t$ digits and $M\ge t+3$. If digit $t$ varies inside **every** input prefix of length $t$, then
$$
\boxed{t<p.}
$$

Consequently if $t\ge p$ there must be a prefix where digit $t$ is fixed. If $p\le t\le5$ and digit $t$ varies somewhere globally, then there must also be a prefix where it varies internally, by the [earlier delay bound](digit-delay.md). For example take $p=3,M=6,t=3$. At height $3^{13}$, if the fourth digit of $z$ is the first varying one, some of the 27 input groups modulo 27 must have it fixed, while others must have it variable.

See the [formal statements](../../proofs/Factors/TorusFiveForestFinal.lean). This is a restriction on a proposed construction at the lower bound. It leaves open whether that lower bound is attainable.

## 1. Separating full directions across branches

Set $s=t+1$ and $B=M-s\ge2$. Call digit $t$ of the output the color. It is determined by the first $s$ input digits. At any fixed prefix of length $s$ we can remove $s$ input and $2s$ output digits. To see this, first restrict the inputs one digit at a time, removing the same number of output digits. At each step there is some other branch with a different color from the target. For the last step this is the hypothesis on variation. Before the last step each sibling branch contains at least two colors.

An outside input differing first at digit $j<s$ and of another color takes up part of a nonzero direction at level $t-j$ at every anchor of the target color inside the selected child. This direction cannot reach capacity internally there. That restriction persists on passing to the final prefix. The levels $0,\ldots,s-1$ all have such a direction, so the [compression lemma](adaptive.md) removes a further $s$ digits. See [the tree induction](../../proofs/Factors/TorusFiveForestTree.lean).

The remaining graph has width exponent $B$ and height exponent $2B+1$. Every unit direction must reach capacity somewhere. Before the $s$ extra divisions, this means every nonzero direction at level $s$ is full somewhere in the restricted graph and the first $s$ output digits there are constant. On restoring the upper branches, every point still has a witness for each direction at level $s$ with the same first $s$ output digits. The full load persists by scaling. This works at every intermediate node.

In particular, at any node, consider two inputs in different children whose outputs agree modulo $p^s$. They must agree modulo $p^{s+1}$. Otherwise the second input would contribute a nonzero direction at level $s$ to the first, and also to the witness inside the first child, which is already full. See the [direction argument](../../proofs/Factors/TorusFiveForestWall.lean).

## 2. Following one frequent color

At a node with $pH$ inputs let $m$ count the occurrences of a color $C$. Suppose $m\ge H$ and those outputs agree modulo $p^s$. This is possible at the root by pigeonhole and the common first $t$ digits. Choose a child where $C$ occurs $m'\ge m/p$ times.

If at least two input choices remain, the chosen child contains other colors too, so another child has color $C$. Comparing every occurrence of $C$ in our child to that other child shows that the outputs in our child agree modulo $p^{s+1}$ on color $C$. Thus after removing the first input and output digits they again agree modulo $p^s$. This proves the [inductive selection step](../../proofs/Factors/TorusFiveForestSelect.lean).

Let $R$ be the sum of the loads of the classes at levels $s$ through $s+B$, with the zero direction included at $s+B$ only. At a selected anchor of color $C$, the corresponding sum $R'$ in its child satisfies
$$
R\ge pR'+m-m'.
$$
The $m-m'$ other inputs of this color in the sibling branches each have weight one and belong to this range of classes by the shared output prefix. See the [weight calculation](../../proofs/Factors/TorusFiveForestCost.lean).

## 3. A strict inequality

With $u+1$ remaining input choices before reaching the terminal prefix, define
$$
Q_u=B(p-1)H+u(p-1)H/p.
$$
For any color satisfying the conditions of Section 2, we can select an anchor of that color with $R\ge Q_u+m-H$ and with one of the classes counted in $R$ certified empty as in [the previous note](missing-directions.md).

For $u=0$ the last child is entirely of the chosen color, with $m'=H$. After the extra divisions every partner in that child contributes to the indicated levels, with weight totaling $B(p-1)H/p$ in the child. One class is certified empty by the descent theorem there. Restoring the divisions and the child keeps this certificate. For the induction, use the displayed inequality for $R$ and $m'\ge H/p$ to get the next bound. See the [base case](../../proofs/Factors/TorusFiveForestBase.lean) and [recurrence](../../proofs/Factors/TorusFiveForestScore.lean).

At the root **some** color gives $R>Q_t$. Any color with $m>H$ suffices. If every color has count $H$, then every color is eligible. We can choose a child first and apply the strict version recursively there, using its chosen color at the parent. Indeed the surplus $R'-Q_{u-1}$ is positive and at least $m'-H/p$. After scaling by $p$ and subtracting $m'-H/p$ a positive amount remains. At $u=0$ the equal-count case is impossible because the varying digit has a repeated value by the odd-prime [digit theorem](row-graph.md). See the [initial repetition](../../proofs/Factors/TorusFiveForestStart.lean) and [strict bound](../../proofs/Factors/TorusFiveForestProfit.lean).

At the root $H=p^{M-1}$. The $(B+1)(p-1)+1$ classes have capacity $H$ each and one stays empty. Comparing the strict bound with that upper bound gives
$$
B(p-1)H+t(p-1)H/p < R\le(B+1)(p-1)H.
$$
This [forces $t<p$](../../proofs/Factors/TorusFiveForestBound.lean).

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
