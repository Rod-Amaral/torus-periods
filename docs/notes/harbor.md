# Three necessary digit values at prime squares

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $p\ge5$ be prime. A feasible graph of width $p^2$ at height $p^5$ has points $(x,pz(x))$ for $0\le x<p^2$, with $z$ preserving every power-of-$p$ congruence. Suppose all $z(x)$ agree modulo $p$. Then the next digit of $z$ takes at least three values. This is a structural restriction at the optimal height. The period itself was already known.

## Rows and slopes

Write $x=i+p\alpha$. For any two different values $A,B$ of the second digit occurring in every row $i$, let $S_i$ be the set of $\alpha$ carrying $A$. Call a row heavy when $2|S_i|>p$. We prove that **fewer than half the rows are heavy**.

In a fixed row all entries of $S_i$ agree through the first three output digits. A difference at the third digit would use a whole direction at level one. For each nonzero direction, a point carrying $B$ in the appropriate other row already uses that direction. Write $v_i$ for the common third digit and $w_i(\alpha)$ for the last digit.

Consider the $p$ points $(i,v_i)$ of the field plane. No line through two heavy rows contains any other point of this graph. Otherwise the direction from the third row to both heavy rows would have more than $p$ partners, exceeding capacity. At row $i$ at least $|S_i|-1$ of the $p$ slopes are absent from this graph. Indeed fix an anchor in $S_i$. Its internal slopes to the other entries of $S_i$, measured from the last digits $w_i$, are distinct and each takes an entire final direction. The same slope to another row is therefore impossible.

Put $p=2k+1$. If at least $k+1$ rows are heavy, choose $k+1$ of them. At each chosen row the other $k$ give distinct slopes, all unavailable to points outside the chosen set. At least $k$ slopes are absent as well. This leaves just one possible slope towards outside points. There are at least two such points since $p\ge5$. Their line would contain every chosen point, a contradiction.

If there were at most two digit values, a constant row would have its value nowhere else by [the isolation result](narrow.md). All other rows would then be constant in the other value, again violating isolation. Hence both colors occur in every row. Each row has a strict majority of one color, contradicting the preceding bound for the two colors together.

## Lean verification

[The conclusion](../../proofs/Depth/TorusFiveArborHarborMin.lean) is named `Harbor.digits`. [The abstract slope argument](../../proofs/Depth/TorusFiveArborHarborMinor.lean) and [the row bound](../../proofs/Depth/TorusFiveArborHarborSizes.lean) are separate results. All ten modules compiled incrementally. The [23 checks](../../checks/targeted/TorusFiveArborHarborCheck.lean.txt) report [only standard axioms](../../checks/targeted/harbor-axioms.txt).
