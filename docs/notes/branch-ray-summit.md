# A restriction on flat output classes at every ternary width

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## General result

Let $z$ be a feasible graph on $3^a$ inputs with height exponent $2a+t$, and let $j+3\le a$. If its outputs all agree modulo $3^{t+1+j}$, then **in every input class modulo $3^j$, the outputs take at least two distinct values modulo $3^{a+t-1}$**. No bound on the number of colors is needed. The Lean theorem is `Summit.vary` in [SummitGeneral](../../proofs/Branch/TorusFiveArborBranchRaySummitGeneral.lean).

To prove the result put $b=a-j-3$ and $D=t+2$. The root direction budget from level $D+j$ on is $(2b+3)3^{a-1}$. The [flow inequality](branch-ray-flow.md) descends it $j$ times. Thus each block on $3^{b+3}$ inputs has budget at most $(2b+3)3^{b+2}$ from level $D$ on.

Suppose all outputs in this block agree through $D+b$ trits after restriction. Removing $b+1$ successive input trits gives a nine whose outputs agree through $D-1$ trits. This nine needs at least five units of charge from level $D$ on by [SummitNine](../../proofs/Branch/TorusFiveArborBranchRaySummitNine.lean).

- If the next trit is constant, each point pays at least six for the other two trios.
- If a trio is solid in that trit, an exterior point with a different value opens a direction. The three outputs agree through $D$ trits after restriction to the trio. The trio's charge of at least three scales to at least nine.
- Otherwise there is a column of size at least four containing a pair with both directions already occupied by exterior contacts. This follows from the [small table](../../proofs/Branch/TorusFiveArborBranchRayMatrixRows.lean). The pair must agree through $D$ trits after restriction to its trio. It costs three units plus at least two for the rest of the column.

Each upward step from $3^r$ to $3^{r+1}$ multiplies the charge by three and adds at least $2\cdot3^r$, since the entire larger graph agrees through $D$ trits. Thus the original block of $3^{b+3}$ requires at least
$$
  (5+6(b+1))3^{b+1}=(2b+3)3^{b+2}+2\cdot3^{b+1},
$$
a contradiction. See [SummitLadder](../../proofs/Branch/TorusFiveArborBranchRaySummitLadder.lean) and [SummitObstruction](../../proofs/Branch/TorusFiveArborBranchRaySummitObstruction.lean).

## Stronger local consequences at 729

Suppose $a=6,t=2$, with outputs constant modulo 243 and next trit $f$. The general theorem with $j=2$ implies variation modulo 2187 within each block of 81. The local argument in [SummitMixed](../../proofs/Branch/TorusFiveArborBranchRaySummitMixed.lean) goes further.

- If $f$ takes one value A at least 64 times inside an 81, **no entire 27 of A points in it can agree modulo 2187**. Indeed, the 27 would require at least 33 units by the nine-point argument, and the 81 would have to pay $3\cdot33+(64-27)=136$, above its limit of 135.
- Inside any solid 81, every 27 therefore has variation in the next trit $g$. The local [profile restrictions](branch-ray-peak.md) apply even when a sibling 81 or the whole enclosing 243 is also solid. In particular every final trio in the 81 splits 2 to 1 in $g$.
- For a solid A block of 81 with both siblings containing B under the hypotheses of `Peak.Solo`, the second alternative in [PeakCases](../../proofs/Branch/TorusFiveArborBranchRayPeakCases.lean) has been eliminated. Only the seven profiles listed in [the previous step](branch-ray-peak.md) remain for this configuration.

## Verification

The five new files passed incremental Lean checks. The [axiom log](../../checks/targeted/branch-ray-summit-axioms.txt) covers all 16 named theorems with only standard Lean axioms. The preceding 20 Peak modules were also rechecked after removing an unused direction assumption from `Peak.Basin`. The other dependencies were cached.
