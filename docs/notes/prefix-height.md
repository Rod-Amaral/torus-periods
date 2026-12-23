# A height bound with no color restrictions

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $A=m+1$ and let $c\ge0$. Suppose there is one point $(x,3z(x))$ in each column of the $3^A$ by $3^{2A+c}$ torus, with no three on one line and with $z$ respecting congruences. If $z$ is constant modulo $3^t$, then
$$t\le m+c,\qquad 3+2A<4\cdot 3^{3(m+c-t)+4}.$$

[Lean proves the bound](../../proofs/Lifts/TorusFiveArborSeedHeight.lean) for every $t$, including $t>m$. For $t=m$ this reads
$$3+2A<4\cdot 3^{3c+4}.$$

Thus for every fixed $k$, when $t\ge m-k$ the extra height $c$ grows at least logarithmically in $A$. The [earlier count](block-variation.md) gives better constants under variation hypotheses. Here the number of constant groups or blocks is unrestricted. A graph may have a much shorter common prefix, so this still leaves open whether the same growth is forced for the least period.

## Counting long agreements

The group at $u<3^m$ consists of $u,u+3^m,u+2\cdot3^m$. Write $C$ for the number of groups with a pair whose outputs agree modulo $3^{m+t+1}$. Put $b=m+c-t$. The new [count](../../proofs/Lifts/TorusFiveArborSeedCount.lean) is
$$3^m\le 3^{2b+1} C.$$
If digit $t$ of the outputs omits a color, the factor drops to $3^{2b}$. The first inequality and the [rectangle estimate](last-groups.md) applied at height $3^{m+1+(b+t)+1}$ prove the theorem.

The proof tracks one condition on all individual inputs. Each needs a positive load in some nonzero direction at a level at most $c$. Indeed the first $c+1$ levels contain $2(c+1)$ nonzero directions. Removing them from the $2(m+c+1)+1$ slots leaves $2m+1$, fewer than the $2(m+1)$ slots of capacity required. This gives the [initial condition](../../proofs/Lifts/TorusFiveArborSeedEarly.lean).

To descend to a child, fix the lowest input digit and remove it along with one output digit. While $t>c$, all contributions in the first $c+1$ levels are internal to that child. Hence the condition [passes to every child](../../proofs/Lifts/TorusFiveArborSeedDigit.lean), even when that child alone would have more spare height. Iterating this argument through all digits proves $t\le m+c$.

## Why constant children now help

Track the actual $m$ and the chosen prefix length $t$ in each subproblem. Retain the original $c$. When $t\le c$ we have $b\ge m$, and [one group](../../proofs/Lifts/TorusFiveArborLastUniversal.lean) suffices for both inequalities. Otherwise a child normally changes $(m,t)$ to $(m-1,t-1)$. The [marking argument](last-groups.md) works with the color at the chosen digit $t$. An unmarked child [retains all counted pairs](../../proofs/Lifts/TorusFiveArborSeedHits.lean). A failure would give a direction already full at the anchor and hence a [missing-color pattern](../../proofs/Lifts/TorusFiveArborSeedStep.lean) in the other children.

* If a child is constant in color, use that child alone. It has a prefix of length **$t$** after restriction. Thus $b$ decreases by one. Every pair counted there lifts directly, even if the child is marked. The factor of nine saved pays both for selecting one of three children and for losing the improvement available at a missing color.
* Otherwise all three children use at least two colors. If none are marked, add their three bounds. Any color omitted by the parent is omitted in all three children.
* If all three vary and one is marked, the [three-color lemma](../../proofs/Lifts/TorusFiveArborPalette.lean) gives an unmarked child that omits a color. Its stronger count pays for all three children. The parent cannot itself omit a color in this case.

The [22 targeted axiom checks](../../proofs/Lifts/TorusFiveArborSeedReview.lean) reported only Lean's standard axioms.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
