# Different pairs of colors in different rows

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $m=k+t+1$ with $k\ge0$, $t\ge2$ and let $n=2m+c$. Suppose a feasible graph on $3^m$ inputs has all outputs $z(x)$ agreeing modulo $3^t$. Color each input by the next output digit. Partition the inputs into three rows by their residue modulo three.

If **each row uses at most two colors**, and **no input class modulo $3^t$ is monochrome**, then
$$
\boxed{t+\min(k,2)\le2c.}
$$

The missing color can differ between rows. This [theorem](../../proofs/Depth/TorusFiveArborFlareRow.lean) extends [the binary result](trail.md) to some three-color arrangements. It imposes no bound on direction gaps. At $t=m-1$ it gives $n\ge\lfloor5m/2\rfloor$. At width 729 and exponent 14, for $t=3,4,5$ it [forces a monochrome class](../../proofs/Depth/TorusFiveArborFlareRule.lean) of size 27, 9 or 3 respectively when each row omits a color. For $t=2$ the [earlier result](globe.md) still requires a single pair across the entire graph.

## Proof

Write $s=t-1$ and $N=3^{k+s+1}$ for the size of one row. The [matrix argument](braid.md) only needs a positive count for each color used by a row. The [split condition](../../proofs/Depth/TorusFiveArborFlarePair.lean) ensures at least $N/3$ occurrences of each of the two colors in that row. The case where all three rows omit different colors is impossible by the same parity argument. If all omit the same color, the binary theorem applies.

In the remaining case two rows have colors $u,w$ and the remaining row has $u,v$. In this last row the color $u$ occurs strictly more than $N/2$ times. The direction capacity left after counting points in the other two rows allows [the majority argument](../../proofs/Depth/TorusFiveArborFlareInside.lean) to follow [a descending sequence](../../proofs/Depth/TorusFiveArborFlareTake.lean) for $u$ while keeping output agreement through $t+1$ digits within the selected groups.

For $k=0$, a point in the selected row must already see a load at levels $t+1$ and higher of at least $(s+1)N/3$ in the row's coordinates. In the full graph this becomes at least $(s+1)N$. Even **one** exterior point of the same color makes this strictly greater. Since the limit is $(2c+1)N$, we have $s+1\le 2c$. See [the strict inequality](../../proofs/Depth/TorusFiveArborFlareDue.lean).

For $k\ge1$ include the [additional cost in the final block](reserve.md). With $e=3$ for $k=1$ and $e=5$ for $k\ge2$, the [cost within the row](../../proofs/Depth/TorusFiveArborFlareCost.lean) is at least $(s+1+2k+e/3)N/3$. After scaling to the full graph, the other two rows contribute at least $2N/3$ more. Thus
$$
s+1+2k+e/3+2/3 \le 2(k+c)+1.
$$
[Integrality](../../proofs/Depth/TorusFiveArborFlareAmount.lean) gives $s+1+\min(k,2)\le2c$.

## Verification

Eight modules passed targeted Lean checks with warnings treated as errors and cached dependencies. The [axiom log](../../checks/targeted/flare-axioms.txt) covers all 17 named theorems with only the standard axioms.
