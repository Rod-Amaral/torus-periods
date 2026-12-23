# How large can a set with extra digit agreement be?

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Consider the compatible graph $(x,3z(x))$ on $3^m$ inputs, without collinear triples at height $3^{2m+c}$. A set $S$ has **gain $D$** when every two of its inputs agreeing through $j$ digits have outputs agreeing through $j+D$ digits, for $0\le j<m$. Equivalently, on each input class the outputs on $S$ have $D$ common digits after removing as many digits as were fixed on the input. [Gain](../../proofs/Depth/TorusFiveArborCanopyTree.lean) implements this recursion with a set represented by one color of a function.

## Any set

Write $Q_i$ for the [existing integer recurrence](binary-counting.md) at $p=3$. For nonempty $S$ and $0\le D<m+c$ the [direction bound](../../proofs/Depth/TorusFiveArborCanopyBound.lean) gives
$$Q_m(|S|-1)\le[2(m+c-D)+1]3^{m-1}.$$
To see this, descend to the child with the largest part of $S$. An input there counts all members of $S$ outside the child as partners at levels at least $D$. Internal contributions are multiplied by three. Iteration gives the [cost recurrence](../../proofs/Depth/TorusFiveArborCanopyPrice.lean). This applies even when the remaining inputs have no extra agreement at all.

## A class of one digit

Assume now that $m=k+t+1$, $k+c>0$, all outputs agree through $t$ digits, and $S$ is one class of the next digit. Assume $S$ has gain $D=t+1$. Then $|S|=3^k a$ because each group of inputs modulo $3^{t+1}$ is entirely in or entirely out. The last $k$ steps now cost exactly two units per step inside $S$. The [shorter test](../../proofs/Depth/TorusFiveArborCanopyDigits.lean) gives
$$Q_{t+1}(a-1)\le(2c+1)3^t.$$

There is also a [strict density bound](../../proofs/Depth/TorusFiveArborCanopyStrict.lean)
$$(2t+3)|S|<(2c+2)3^m.$$
Start at a point of the color with a [strict deficit](transversal.md). At each step select its own child if that child contains at least one third of the current members. Otherwise select a child containing more than one third. This [selection rule](../../proofs/Depth/TorusFiveArborCanopyPriority.lean) proves the linear inequality with equality possible only at the initially chosen point. The deficit rules out equality there. In particular a majority color with this gain forces $t\le2c$.

## At width 729 and height $3^{14}$

| Extra digits $D$ | Upper bound on any set | Upper bound on a class of digit $D-1$ with the assumptions above |
|---|---:|---:|
| 3 | 648 | 567 |
| 4 | 514 | 477 |
| 5 | 432 | 366 |
| 6 | 298 | 298 |

These are upper bounds. Their attainability is open here. The missing step in using them universally is to force enough extra agreement.

## Verification

The 9 new modules passed targeted Lean 4.37.0 checks with warnings treated as errors. The [declaration list](../../checks/targeted/TorusFiveArborCanopyCheck.lean.txt) and [axiom output](../../checks/targeted/canopy-axioms.txt) cover 31 named theorems using only standard axioms.
