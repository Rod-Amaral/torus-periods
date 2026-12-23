# Counting the unavoidable unused capacity

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Continue with the [size bound for a single color](canopy.md) at height $3^{2m+c}$. Write $m=k+t+1$ and suppose $k\ge1$. The first $t$ digits of $z$ are constant. Let $S$ be a nonempty class of the next digit with gain $t+1$, so $|S|=3^k a$. Put $\gamma=3$ if $k=1$ and $\gamma=5$ if $k\ge2$.

The [refined inequality](../../proofs/Depth/TorusFiveArborReserveBound.lean) for the recurrence $Q_i$ in [binary counting](binary-counting.md) is
$$
3 Q_{t+1}(a-1)+\gamma\,3^t\le 3(2c+1)3^t .
$$

## Why the extra term appears

Two points whose outputs agree up to a direction level have access to the same budget at that level. In addition to counting the directions occupied at one input, count the difference between its load and the maximum load at an input with that output prefix. The [combined charge](../../proofs/Depth/TorusFiveArborReserveNeed.lean) is still bounded by the total capacity. It passes from a child to the parent with the same factor of three as the ordinary charge.

At the bottom a full group of $3^k$ inputs has no earlier load. The [deficit estimate](../../proofs/Depth/TorusFiveArborReserveSpare.lean) therefore survives in the levels being counted. Following a [largest child](../../proofs/Depth/TorusFiveArborReserveBill.lean) at each step preserves this extra term through the recursion. At half the inputs, the recurrence has the exact value $Q_{t+1}(\lfloor3^{t+1}/2\rfloor)=(t+1)3^t$. Thus a [majority](../../proofs/Depth/TorusFiveArborReserveMajor.lean) must satisfy $3t+\gamma\le 6c$.

## Width 729 at height $3^{14}$

| Number of common output digits $t$ | Group size $3^k$ | Upper bound on the size of $S$ |
|---:|---:|---:|
| 1 | 81 | 567 |
| 2 | 27 | 405 |
| 3 | 9 | 297 |
| 4 | 3 | 285 |
| 5 | 1 | 298 |

The last row comes from the earlier size bound since $k=0$. Each bound assumes gain $t+1$ on the indicated class. In conjunction with [the projection argument](lens.md), the [applications](../../proofs/Depth/TorusFiveArborReserveCases.lean) exclude its two-color configurations at $t=3,4$.

## Verification

The six modules passed incremental Lean checks with warnings treated as errors. The [declaration list](../../checks/targeted/TorusFiveArborReserveCheck.lean.txt) and [axiom output](../../checks/targeted/reserve-axioms.txt) cover 21 named theorems with only standard axioms.
