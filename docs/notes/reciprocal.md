# Counting outside inputs at the resolution of an inside block

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Direction bound for every prime

Consider a [feasible graph](two-digit-threshold.md) of width $p^m$ and any height exponent. Suppose its first $d$ output digits are constant and write $f$ for the next digit. Fix two different input residues $i,l$ modulo $p$. Suppose all points in row $i$ have color $A$. Take any other color $B$ and put $r=(B-A)/(l-i)$ in $\mathbb F_p$.

Fix $j$ initial input digits, starting with $i$, where $1\le j<m$. This selects an inside block of $p^h$ points, $h=m-j$. Remove those $j$ digits from the input and the corresponding $j$ common output digits. Let $L_x(d,r)$ be the [direction load](partial-directions.md) inside this smaller graph. In the outside row $l$, let $b$ count how many different input residues modulo $p^h$ occur with color $B$. The [inequality in Lean](../../proofs/Depth/TorusFiveArborReciprocalColour.lean) is

$$
L_x(d,r)+b\le p^{h-1}.
$$

There are $p^{h-1}$ classes of this size in row $l$. Thus each unit of internal load requires at least one [outside class missing $B$](../../proofs/Depth/TorusFiveArborReciprocalEmpty.lean). Each missing class has $p^j$ inputs. The bound holds at every point of the inside block. It uses no restrictions on which colors appear in other rows.

## Proof

A slope coefficient is taken after removing the factor $p^d$. For any fixed outside point of color $B$, the points of row $i$ all have unit input difference from it and leading slope coefficient $r$. They use $p^{m-1}$ slots, the [entire capacity](../../proofs/Depth/TorusFiveArborReciprocalFull.lean). Hence no two outside points of color $B$ in row $l$ can see one another at the same leading coefficient and level.

Fix an inside point. View the outside points from it and record only the first $h$ digits of each slope coefficient. Points in different input classes modulo $p^h$ must give [different records](../../proofs/Depth/TorusFiveArborReciprocalTrace.lean). Indeed, subtracting two matching slope congruences would give a direction just excluded between the outside points.

An inside partner sharing $k$ further input digits contributes $p^k$ possible records. No such record can coincide with an outside one. Multiplying both differences by $p^j$ restores the original inputs and outputs. The internal slope congruence now holds to full precision, and [changing the slope past digit $h$](../../proofs/Depth/TorusFiveArborReciprocalSeparate.lean) preserves it because the input difference is divisible by $p^j$. A common record would therefore give one full slope shared by two partners, which is forbidden. [Adding the counts](../../proofs/Depth/TorusFiveArborReciprocalTrade.lean) proves the bound. This proof also works for an arbitrary set of outside points with the stated exclusion of directions between them.

## A second block of 81 without an assumption about the number of colors

At width 729 and height exponent 14 assume the first five output digits are constant. If the sixth digit has value $A$ throughout an input class modulo nine, then in its parent row of 243 points at least two of the three 81-point classes have color $A$ throughout. [All exceptions in this row have one common color](../../proofs/Depth/TorusFiveArborCleftTwins.lean). This applies even when the entire graph uses three colors, and even when some other row is monochrome.

For the proof, work inside the row. If both nonzero leading slope coefficients occur from the solid 81 to outside points of different colors, each gives a strict direction bound inside the 81. Viewing that block from an outside point for each coefficient gives two uniform projections. Their first lifted digits force equality of the three rows of counts in the block at the next output digit. These are precisely the hypotheses [excluded in the analysis of 81 inputs](../../proofs/Branch/TorusFiveArborBranchRayRouteConclusion.lean), using the automatic variation from [the 27-point obstruction](branch-ray-summit.md). The [reduction](../../proofs/Depth/TorusFiveArborCleftSigns.lean) does not assume the graph is binary.

Hence every exception has the same leading coefficient from the solid 81. Two exceptions in different neighboring blocks would give this very coefficient between themselves. The solid block already uses the whole capacity as seen from either exception, giving a contradiction. Within one neighboring block the single coefficient fixes the exceptional color. The [last argument](../../proofs/Depth/TorusFiveArborCleftCross.lean) works in all ternary widths under the one-coefficient assumption.

## Combining the two results

Suppose now that row $i$ of 243 is entirely $A$ and row $l$ uses only $A,B$. A pair in row $i$ with input difference of order four and slope coefficient $r$ at level five [forces an entire 81](../../proofs/Depth/TorusFiveArborReciprocalReverse.lean) of color $A$ in row $l$. By the second result, [at least 162 inputs](../../proofs/Depth/TorusFiveArborCleftContact.lean) in row $l$ must be $A$ in two whole blocks. An input difference of order three instead forces a whole 27.

None of these implications decides the least period at 729. Targeted Lean checks used cached dependencies with warnings treated as errors. The [27 general and application results](../../checks/targeted/reciprocal-axioms.txt) and [12 results on uniform blocks](../../checks/targeted/cleft-axioms.txt) use only standard axioms.
