# Only the last four positions can contain the first change

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $N=3^A$. Consider a compatible graph $(x,3z(x))$ on the $N$ by $3N^2$ torus, with no three points on one wraparound line. Read digits from the units digit, beginning at index zero.

**Theorem.** All values of $z$ agree modulo $3^{\max(A-4,0)}$. The first varying digit, which occurs before digit $A$ by the [first change theorem](first-change.md), therefore has index in the last four positions of the $A$-digit input. It can occur only at $A-4,A-3,A-2,A-1$ for $A\ge4$. See [last_four](../../proofs/Growth/TorusFiveTailFour.lean).

For instance, at width $3^{100}$ the first 96 output digits must be fixed. The previous [two-trit theorem](two-trits.md) gave only two. At widths $81,243,729$ retain the earlier stronger small cases. This theorem concerns a necessary condition at the lower-bound height. It does not settle whether that height is attainable.

## Preventing variation on the third digit

First take width exponent $A\ge7$. Digit 2 can vary on at most one class modulo 27 by [the sparse digit theorem](sparse-digit.md). Suppose such a class exists, in first-digit branch $i$. Each other branch has the common color and suffers an external charge of $1/9$ of the capacity, in one fixed direction of level 2. Indeed the exceptional class has size $3^{A-3}$ and the capacity is $3^{A-1}$.

Inside such a branch, call its three children rows. Its first two output digits after restriction are constant. If its next digit varies, the eight-ninths theorem confines exceptions in each row to one class out of nine. Pick a row with an exception and a repeated entry beside it as in [the earlier proof](sparse-digit.md). The external charge above and the two other rows contribute at most $1/9+2/9$ at level 2. Passing to the smaller graph at the repeated entry, the [accounting](../../proofs/Growth/TorusFiveThirdPrice.lean) gives
$$
E \ \ge\ (2-3/9)H+G(2,r)+G(d,s),\qquad d\ge3.
$$
Here $E$ is the total at levels 0 and 1, and $G$ is any allowed gap, as in [Two gaps in the same budget](dual-gap.md). The two simultaneous gap terms are essential in the equality case.

If another row has no exception, the bound improves to $2-2/9>5/3$. The original fixed charge keeps a level-1 direction in the smaller graph below capacity everywhere. This contradicts the strict inequality result. Therefore all three rows have exceptions. The new equality case now forces every charge from another row's exception to use that same fixed direction. Otherwise both directions stay below capacity, contrary to [Demand.unpin](../../proofs/Growth/TorusFiveDuplexEnd.lean).

Fix one exceptional value in one row. Viewed from the other two rows with the same common color, its color difference is the same nonzero value, while its input differences are opposite. The slopes therefore differ. This contradicts the requirement of one fixed direction. See [Limited.solid](../../proofs/Growth/TorusFiveThirdEqual.lean).

It follows that each branch outside $i$ has three constant digits after restriction, giving four digits in original coordinates. Those values agree with the repeated entries in branch $i$ by [majority matching](../../proofs/Growth/TorusFiveThirdLink.lean). The initial loads at the repeated entries are now free of outside charges through level 3. As in the [two-trit proof](two-trits.md), the width-27 obstruction applies. This proves [three_all](../../proofs/Growth/TorusFiveThirdAll.lean).

## Controlling all earlier positions at once

Suppose digits $0$ through $D-1$ agree, with $D\ge3$ and $A\ge D+5$. We show digit $D$ also agrees.

Fix $D-3$ initial input digits and strip the same number of output digits. During these restrictions the first four levels retain their original normalized loads, because all discarded branches agree on those digits. At this node the first three digits agree. Each of its three children has at most one exceptional class out of 27 and the common color is the same for all children. We can apply the preceding argument within any child. The first three levels and the simultaneous gap inequalities are available as before. There is one extra term at level 3, from the two neighboring children at the node.

At a repeated entry of the common color only exceptions can contribute this term. It costs at most $2/27$ in total, so the required later inequality for the smaller graph becomes
$$
 E+L(2,1)+L(2,2)\ \ge\ \left(4-\frac{2}{27}\right)H.
$$
This inequality descends to width 27, since [the first inequality](../../proofs/Growth/TorusFiveDepthCore.lean) forces a sufficiently long constant prefix. There $H=9$, and the right hand side is $35+1/3$. The left hand side is integral. It is at least 36, exactly the full bound needed for the [three incompatible counts](constant-trit.md). See [the rounding step](../../proofs/Growth/TorusFiveTailRound.lean) and [the charge bound](../../proofs/Growth/TorusFiveTailJoin.lean).

Thus no child can contain an exception. Joining the strips back gives [advance](../../proofs/Growth/TorusFiveTailFour.lean), which repeats up to $D=A-5$ inclusive. No bound on $A$ is required.

Lean code is licensed under MIT. Notes are licensed under CC BY 4.0.
