# Three places where output agreement must break

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $m\ge6$ and suppose a [feasible graph](two-digit-threshold.md) exists at width $3^m$ and height exponent $2m+2$. Choose $s\in\{m-3,m-2,m-1\}$. Assume all its outputs $z$ agree modulo $3^s$. Then [in each input residue class modulo $3^{m-6}$](../../proofs/Depth/TorusFiveArborFacetRange.lean) there are two inputs $x,y$ and an integer $\max(1,m-6)\le j<m$ with

$$
3^j\mid y-x,\qquad
3^{s+1}\mid z(y)-z(x),\qquad
3^{s+1+j}\nmid z(y)-z(x).
$$

At width 729 this works with **three, four or five** initial digits fixed. The next output digit can use any number of values. The first different digit of the inputs need not occur exactly at $j$.

In particular, if all color classes of that next output digit have [gain $s+1$](canopy.md), the height exponent must be at least $2m+3$. The theorem for **each** block gives more information than this global lower bound. We have no proof yet that a feasible graph at width 729 and exponent 14 is impossible.

## Counting after grouping inputs

The [earlier proof](rift.md) handled $s=m-1$. First take $m=6$, $s=3$ or $4$, and suppose for contradiction that all colors have gain $s+1$. Identify inputs congruent modulo $3^{s+1}$. Each resulting point represents $R=3^{5-s}$ inputs of one color. Three such points form a trio when their inputs agree modulo $3^s$. As before, a row fixes the input modulo three.

The [projection rule](chord.md) still works for the smaller grid. A match between two shortened slope sets would put four distinct representatives in one shortened slope class as seen from the same point. Every lift of a representative retains this shortened slope, since changing the input by a multiple of $3^{s+1}$ preserves its color and the gain hypothesis supplies the required divisibility of the output. Thus these four representatives give $4R$ distinct partners, while [the number of full slopes available](../../proofs/Depth/TorusFiveArborRefractVolume.lean) is exactly $3R$. [This proves the rule](../../proofs/Depth/TorusFiveArborRefractLift.lean). It does not require the smaller grid to be a feasible graph on its own.

Write $T$ for the number of compressed points of one color in the entire grid, $b$ for its population in one row, and $K$ for the number of monochrome trios of that color in the row. The [counting rules](../../proofs/Depth/TorusFiveArborRefractStart.lean) from the earlier proof apply with the row size and number of trios divided by $R$.

There must be a monochrome trio. Otherwise the projection rule gives [some color with at least four ninths of the points](../../proofs/Depth/TorusFiveArborRefractPlain.lean). That would require at least 324 original inputs, exceeding the [bounds of 297 and 285](reserve.md). More generally, at width $3^{k+1+s+1}$ with $s\ge1$, height exponent twice the width exponent plus $c$, and gain $s+1$ on every color, the [necessary inequality for every trio to split](../../proofs/Depth/TorusFiveArborRefractCost.lean) is
$$
8s+3\gamma\le18c+2,\qquad
\gamma=3\ \text{if }k=0,\quad\gamma=5\ \text{if }k>0.
$$

## Why monochrome trios are expensive

A charge includes occupied directions and the [unavoidable unused capacity](reserve.md). A bound $p$ for the charge of a color of compressed population $a$ induces a [bound $q$ in a child](../../proofs/Depth/TorusFiveArborRefractCharge.lean) of positive compressed population $b$ satisfying $Ra+3q\le Rb+p$.

* For $s=4$, $R=3$ and the total budget is 1701. A monochrome trio represents a full group of nine, costing at least 17. Following a child with a monochrome trio up the tree yields [the inequality](../../proofs/Depth/TorusFiveArborRefractRow.lean) $q\ge3b+432+6K$ for a row when $K>0$. Hence $T+2b+6K\le135$ in this case. Using $53\le T\le95$, $3K\le b$, and the ordinary population cost when $K=0$, Lean proves [the uniform bounds](../../proofs/Depth/TorusFiveArborRefractFour.lean) $b\le38$ and $T+5b+16K\le270$.
* For $s=3$, $R=9$ and the total budget is 2187. A monochrome trio now represents 27 inputs, with [charge at least 73](../../proofs/Depth/TorusFiveArborFacetLoss.lean). Removing the common gain leaves a feasible graph of width 27 and height exponent seven. Its total occupied load is 54 and [at least 19 more](wave.md) must be reserved somewhere. Following the charge back up the tree gives $q\ge9b+630$ when $K>0$. Thus $T+2b\le33$ for $K>0$. Together with the ordinary population bounds this gives [the uniform estimates](../../proofs/Depth/TorusFiveArborFacetCost.lean) $b\le15$ and $T+6K\le33$.

## Returning to the three rows

Count trios won and trios seen as in [the original proof](rift.md). For $s=4$, the row inequalities yield at most 19 wins and seven monochrome trios per cell, at most ten monochrome trios per row, and column weight $T+2\sum K\le101$. [Multiplying by three](../../proofs/Depth/TorusFiveArborRefractGrid.lean) gives all the hypotheses of the previous contradiction.

For $s=3$, there are at most three monochrome trios in a row, and $T+2\sum K\le33$. The [projection rules force](../../proofs/Depth/TorusFiveArborFacetActive.lean) every color to win in every row. If it wins seven times in a row, it is seen at least seven times there, forcing it to win at least five times in each other row. This requires at least 34 points. Three monochrome trios of that color in a row would similarly force at least 12 sightings in the other two rows, giving at least 21 points against $T\le15$. Thus a color wins at most six trios in a row and owns at most two monochrome trios there. [Multiplying by nine](../../proofs/Depth/TorusFiveArborFacetInflate.lean) gives the same contradiction.

For larger $m$, fix the first $m-6$ input digits and remove that many output digits. The width-729 arguments allow the gain parameter and height to increase by that same amount. See [the reduction for arbitrary blocks](../../proofs/Depth/TorusFiveArborRefractEvery.lean) and [the fourth-digit case](../../proofs/Depth/TorusFiveArborFacetMain.lean).

## Verification

Targeted Lean checks passed with warnings treated as errors and cached dependencies. The [first 45](../../checks/targeted/refract-axioms.txt) and [next 26](../../checks/targeted/facet-axioms.txt) named theorems use only standard Lean axioms. The exploratory numerical optimization is unnecessary for verification.
