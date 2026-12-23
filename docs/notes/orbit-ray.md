# Exact packing when the small width is three

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

See [the complete formula](orbit-ray-all.md) for all numbers of colors and for the version without distinct columns.

Let $R=3^b$. Consider a list on the three by $3R$ torus with $t$ colors. Entries carrying one color must have distinct horizontal coordinates. Every line through two entries of one color must miss all other entries. This is the [board convention](../../proofs/Depth/TorusFiveArborTritBoard.lean) used in the earlier [five-point deficit](trit.md).

For $3t\le10R$, the exact maximum list length is
$$
\boxed{M(b,t)=\min\left(3t,\left\lfloor\frac{11t+10R}{7}\right\rfloor\right).}
$$

The [equivalence in Lean](../../proofs/Orbit/TorusFiveArborOrbitRayExact.lean) includes all shorter list lengths. By the existing labeled product construction the maximum on **every** $r$ by $s$ torus of size $t=\tau(r,s)$ with $3\nmid rs$ has the transfer bound
$$
\tau(3r,3Rs)\ge M(b,t)
$$
in this range. Here the convention for the one-point torus is the two-element list. In particular with $p>3$ prime and $R\le p+1\le 3R$,
$$
\tau(3p,3Rp)\ge 3(p+1)-\left\lceil10(p+1-R)/7\right\rceil.
$$
Equality follows whenever a maximum projects into one arc on the $p$ plane. This is now proved [for arbitrary fixed deficits and sufficiently large primes](orbit-ray-mixed.md), with explicit size conditions.

## Counting the repeated colors

Write $F$ for the number of colors appearing three times and $H$ for the number appearing at least twice, including those $F$. Our [packing inequality](../../proofs/Orbit/TorusFiveArborOrbitRayBound.lean) is
$$7F+3H\le 10R.$$
It improves the earlier treatment for $F<R-1$. The number of entries is at most $t+H+F$, and $H\le t$.

For $R=1$ the earlier plane lemma gives $2F+H\le3$, which suffices. For larger $R$, if every color has constant bottom height digit, split the list by this digit, remove it and sum the three inductive bounds. Suppose a color varies at that digit.

* Positions belonging to repeated colors are all distinct. Record the two residues $x-y,x-2y$ modulo three and the remaining $b$ digits of $y$. This identifies each such position by [the coordinate argument](../../proofs/Orbit/TorusFiveArborOrbitRayAxis.lean).
* A differing pair repeats one of these two residues. It excludes every other color from that tilted class. Omitting its color leaves at most $2\cdot3R$ positions. Allowing three more for the omitted color gives $H\le3R+1$. This suffices if $F=0$.
* Any triple color must repeat a class in **each** tilt, by the earlier three-value calculation. Omitting it leaves only $2\cdot2R$ positions, so $H\le2R+1$. This suffices if $F=1$. See [the two counts](../../proofs/Orbit/TorusFiveArborOrbitRayTrim.lean).
* If $F\ge2$ then $H\le2$ by the earlier digit-agreement theorem, which suffices.

## A ten-pair tile

The extra capacity comes from a [small packing](../../proofs/Orbit/TorusFiveArborOrbitRayTile.lean) on the three by nine torus. One color uses $(0,0),(1,1)$. For $a,j\in\{0,1,2\}$ assign each of nine other colors the two entries
$$
(a+1,\ a+3j),\qquad (a+2,\ a+3(1-j)).
$$
The coordinates are taken modulo three and nine respectively. The first pair forces $x=y$ modulo three and no other entry lies there. In any other pair the heights agree modulo three. A collinear third entry must have that residue as well. After removing the residue, its height in column $a$ would have to be $2$ modulo three. No such entry occurs. Restricting the colors gives any smaller number of pairs.

More generally $u$ triple colors and $v$ pair colors can be packed if $u\le R$ and $3v\le10(R-u)$. At $R=1$ and at $R=3$ with $u>0$ the earlier [ordinary packing](../../proofs/Depth/TorusFiveArborPlusPair.lean) works. At $R=3$ with $u=0$ use the tile. At larger $R$, distribute the triple colors among the three children of capacity $R/3$, filling one at a time. Since $3\mid R/3$, the allowable pair counts round down in at most one child. Distribute the pairs accordingly. [Insert the child digit](../../proofs/Orbit/TorusFiveArborOrbitRayCombine.lean) as the new low digit. A repeated pair has distinct columns so a third entry collinear with it must have the same low digit, reducing to the old condition. See [the arithmetic and recursion](../../proofs/Orbit/TorusFiveArborOrbitRayCreate.lean).

Take $u=t,v=0$ when $t\le R$. Otherwise take $u=\lfloor(10R-3t)/7\rfloor$ and $v=t-u$. The count $3u+2v$ gives precisely the displayed maximum.

All eight modules passed targeted checks using existing Lean dependencies. The [axiom report](../../checks/targeted/orbit-ray-axioms.txt) covers 27 named results.
