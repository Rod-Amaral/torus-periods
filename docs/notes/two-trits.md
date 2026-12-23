# Two fixed trits at powers of three starting at 729

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

**Theorem.** For $A\ge6$, in any compatible graph $(x,3z(x))$ with no collinear triple at width $3^A$ and height $3^{2A+1}$, the values of $z$ agree modulo 9. See [nine_all](../../proofs/Growth/TorusFiveSpineAll.lean). This is a necessary condition for the least period to equal the lower bound. For $A=4,5$ the proof below still allows the single exception in the [preceding theorem](constant-trit.md).

## One exceptional class

Suppose the second trit varies. There is one exceptional class of inputs modulo 9. Call the first-digit branch containing it the exceptional branch. The other two branches are ordinary. Within the exceptional branch take the two ordinary second-digit classes, called the pair.

The outputs in the pair agree with each other modulo $3^{A-1}$ in the original coordinates. Here is why. After two input restrictions, and division by an extra output digit, each member is live. Otherwise it loses one full direction at level zero and at least one more in total at level one. Indeed the only external contribution at level one comes from the opposite member of the pair and uses at most one unit. The [gap bound](ternary-gaps.md) applied inside the member adds at least $5/3$ units at later levels somewhere. This exceeds three. See [the two-direction sum](../../proofs/Growth/TorusFiveNextTwin.lean) and [twin_live](../../proofs/Growth/TorusFiveNextLive.lean).

A difference at the next trit between the two members would occupy an entire direction, contradicting this liveness by [busy_next](../../proofs/Growth/TorusFiveNextPacked.lean). The previously proved prefix bound and critical matching at subsequent levels then give [the long agreement](../../proofs/Growth/TorusFiveNextPair.lean).

## What the ordinary branches can use

A point in an ordinary branch sees the exception in one fixed nonzero direction at level one. It costs a third of that direction. After restriction the remaining capacity in that direction is at most two thirds. In the first two input digits of this restricted graph, display its second output trit as a three-by-three table. Its first output trit is constant.

In each row either all values agree or one value repeats twice. The charges between rows are determined by these counts. On a constant row, liveness also forces the internal use of each nonzero direction to reach at least half the capacity somewhere. The [finite check](../../proofs/Growth/TorusFiveNextGrid.lean) and [its application](../../proofs/Growth/TorusFiveNextStrip.lean) give just two alternatives. Either the table is constant, or all rows vary, using just two values altogether. In the latter case there is a repeated entry receiving charges in both nonzero directions, with the two charges together using at most one unit of capacity.

The second alternative is impossible as long as the remaining width exponent is at least four. Write $W_{\ge2}$ for the sum of gaps from level two onward. With $H$ the capacity and $E$ the total load at levels zero and one, the ordinary branch must satisfy
$$
\tfrac23 H+W_{\ge2}\le E.
$$
This follows by allowing for the external charge of $H/3$ in the [original budget](../../proofs/Growth/TorusFiveSpineGap.lean). At the repeated entry, the first two levels use at most $2H$. The later gaps cost at least $5H/3$ at some input in that entry. Both positive external charges prevent any internal use at level one there, so [the later-gap estimate](../../proofs/Growth/TorusFiveSpineSide.lean) counts disjoint contributions. This contradicts the displayed inequality.

A constant table allows us to repeat the same test inside every row, since both early loads now come entirely from the respective row. Consequently each ordinary branch of the original graph has constant output modulo $3^{A-2}$ in original coordinates. See [the induction](../../proofs/Growth/TorusFiveSpineLong.lean). These constants agree with the pair in the exceptional branch. [Majority matching](../../proofs/Growth/TorusFiveNextVote.lean) forces agreement one digit at a time because a difference would use two thirds of a direction where at most half is available. For example, when $A=5$ this already gives agreement modulo 27 outside a single ninth of the inputs.

## Returning to the width-27 obstruction

Take either member of the pair. Restrict twice and divide out one further output digit. This leaves width exponent $m=A-2$ with at least $m-2$ shared output digits. One direction is already lost at level zero in the original graph. The matching results mean that the first three levels of the smaller graph can be counted without interference. Indeed they correspond to original levels 1, 2 and 3. Other first-digit branches agree modulo at least $3^4$ when $A\ge6$. Within the exceptional branch the other member of the pair agrees for long enough as well. See [Second.cash](../../proofs/Growth/TorusFiveSpinePair.lean).

Thus both inequalities from [the width-27 obstruction](constant-trit.md) apply. The induction requires no upper limit on the remaining output length. It gives [a contradiction](../../proofs/Growth/TorusFiveSpineTwo.lean). At $A=5$ we have agreement only modulo $3^3$ across the first-digit branches, so interference at level 3 is still possible.

Lean code is licensed under MIT. Notes are licensed under CC BY 4.0.
