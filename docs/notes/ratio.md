# A prime plane tests amplification with a bounded loss

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Assume the [general common arc hypotheses](ahead.md) and put $t=p+1$. The following three conditions are equivalent.

1. $\tau(mp,np)\ge mt-d$.
2. On the $m$ by $n$ torus there is a list of at least $mt-d$ positions marked with $t$ available colors. Any collinear triple of distinct indices must have three different colors.
3. For **every** $r,s>0$ with $\gcd(mn,rs)=1$ and $u=\tau(r,s)\le t$,

$$
\tau(mr,ns)\ \ge\ mu-\max(0,d-(t-u)).
$$

In particular, when the other grid supports at most $t-d$ points, multiplying the dimensions by $m,n$ gives the full factor $m$ in the maximum. As $u$ increases from $t-d$ to $t$, the guaranteed deficit increases by at most one per step. At $d=0$ this recovers the implication in the [earlier universal test](https://github.com/Rod-Amaral/torus-periods/blob/v1.5.0/proofs/Factors/TorusFiveUniversalTest.lean), which itself uses weaker hypotheses for that special case.

## Proof

From condition 1, use the common arc containing the projected plane points. Use a distinct color for each of its at most $t$ points. A repeated color on a line in the small component gives a forbidden triple in the product. This yields [condition 2](../../proofs/Depth/TorusFiveArborRatioColor.lean).

To deduce condition 3, give each color a weight equal to its number of occurrences, including zeros. If at least $u$ colors have weight at least $m$, choose $u$ of them. Otherwise at least $t-u$ colors have weight at most $m-1$. Drop $t-u$ such colors. The retained weight is at least

$$
mt-d-(t-u)(m-1)=mu-d+(t-u).
$$

Together these cases give the claimed bound. See [the weight argument](../../proofs/Depth/TorusFiveArborRatioSelect.lean) and [restriction to the chosen colors](../../proofs/Depth/TorusFiveArborRatioShrink.lean). Match the $u$ retained colors bijectively to a maximum cap on the other grid. Lift by the Chinese remainder theorem. A collinear triple would need three distinct colors, whose corresponding points in the other grid cannot be collinear.

Finally, use $r=s=p$ in condition 3 and $\tau(p,p)=p+1$. See [both equivalences](../../proofs/Depth/TorusFiveArborRatioBound.lean). This proof relies on the large-prime geometry only for the first implication. The other two steps apply to any suitable colored list and complementary grid.

The [axiom report](../../checks/targeted/ratio-axioms.txt) covers eight named results in four incrementally checked Lean 4.37.0 modules.
