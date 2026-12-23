# An evenly split digit needs extra height

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $m=k+t+1$ and let $(x,3z(x))$ be a feasible graph on $3^m$ inputs at height $3^{2m+c}$ with $k+c>0$. Assume the first $t$ digits of $z$ agree. Suppose the next digit uses only two values $A,B$. This digit is determined by the input modulo $3^{t+1}$ because $z$ preserves congruences. Call the $3^{t+1}$ input classes at this depth the final groups. Each has $3^k$ inputs.

Assume that **in each input residue modulo $3^j$, for every $0\le j\le t+1$**, the counts of final groups of the two colors differ by exactly one. This includes the whole graph. Then
$$t\le 2c.$$
See [height](../../proofs/Depth/TorusFiveArborHalvesHeight.lean). There are no assumptions on the least periods at smaller widths. At width 729 and height $3^{14}$, the first five digits cannot agree with the sixth digit exhibiting this split. The proof leaves the other patterns open.

Alternating the colors on even and odd inputs satisfies the balance hypothesis when $k=0$. Consequently the [binary encoding](weft.md), despite its small sum of direction gaps at large height, cannot be shortened to $3^{2m+c}$ while preserving its first $m$ output digits if $m-1>2c$ and $c>0$. The [alternation lemma](../../proofs/Depth/TorusFiveArborHalvesAlternating.lean) and [comparison with the encoding](../../proofs/Depth/TorusFiveArborHalvesBridge.lean) allow arbitrary changes to every later digit.

## Proof

Fix either color $A$ and set $D=t+1$ at the root. On descent the local color position $t$ decreases, and $D$ stays fixed. At a node of size $3^{k+t+1}$ write $H=3^{k+t}$. A child is heavy for $A$ when it contains $(H+3^k)/2$ inputs with that color. There is [at least one such child](../../proofs/Depth/TorusFiveArborHalvesNode.lean) even if $A$ is the minority at the parent.

* For any direction with nonzero leading digit at a level $t<d<D$, the local load at an $A$ input satisfies $6L\le 3H+3^k$. This is vacuous at the root. For the new level on descent, each direction receives at least $(H-3^k)/2$ from the other color in a particular sibling, and the internal contribution is three times the child load. Earlier bounds pass directly to the child. See [the load induction](../../proofs/Depth/TorusFiveArborHalvesBound.lean).
* The $A$ inputs at every node agree on $D$ local output digits. At local position zero, the variation of the digit and the spare directions force the required gain inside the final groups by [the earlier direction argument](barrier.md). At higher positions, first apply induction to the children. Inside each child the $A$ outputs now agree through $D+1$ parent digits. If an $A$ input disagreed with the heavy child before digit $D$, the whole heavy part of that child would contribute to a single direction. Its size exceeds $(3H+3^k)/6$, contradicting the previous step. See [the comparison](../../proofs/Depth/TorusFiveArborHalvesMatch.lean) and [the induction](../../proofs/Depth/TorusFiveArborHalvesLeaf.lean).
* Start with the majority color at the root and follow heavy children. At each step the number of inputs of this color outside the chosen child is exactly $H$. All these partners use levels at least $D$ at the chosen input. The final group uses two more units of load per remaining input digit, with a unit equal to the local capacity. The [resulting lower bound](../../proofs/Depth/TorusFiveArborHalvesLift.lean) is $2k+t+1$ units. The directions available at these levels supply only $2(k+c)+1$ units. This proves the inequality.

## Verification

The 10 new modules passed targeted Lean 4.37.0 checks with warnings treated as errors. The [declaration list](../../checks/targeted/TorusFiveArborHalvesCheck.lean.txt) and [axiom output](../../checks/targeted/halves-axioms.txt) cover 29 named theorems with only the standard axioms.
