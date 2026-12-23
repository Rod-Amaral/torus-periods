# Assigning nearly all matched columns

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## The arithmetic bound

Fix an integer $r\ge1$. Take primes $q,p$ with
$$
 q\ge6(43200000r)^{1200000},\qquad p\ge12q+4.
$$
Write $t=p+1,\ B=q^{\lceil\log_q t\rceil},\ g=B-t,\ 2K=2^{\lceil\log_2(qt)\rceil}$ and $R=2q-\lfloor q/r\rfloor$. Then
$$
 (q-1)\bigl(K+(q+1)g\bigr)<(q-1)qt+Rg
 \quad\Longrightarrow\quad
 L(2qp)=2Kp^2q^2B .
$$
This determines the least period for all positive heights and proves that it divides every period. The size restriction on q comes from a coarse incidence estimate. A more flexible version holds under the finite assumptions in [Flare](orbit-ray-flare.md) with $q\ge100000$ and $R+8+4D_0\le 2q$.

In the notation of [Seam](orbit-ray-seam.md), $X=qt-K$, the strict test is
$$
 X>(q-1)g+\frac{\lfloor q/r\rfloor-2}{q-1}g.
$$
The remaining distance above $(q-1)g$ is at most $g/r$, since $q-2r\le q-1$. This tends to zero as a fraction of g by taking arbitrarily large fixed r and then sufficiently large q. For each q one can take the largest r permitted by the display. The extra coefficient is therefore $O(q^{-1/1200000})$, with a large implied constant. The [Duet](orbit-ray-duet.md) sufficient bound determines the opposite period when $X\le(q-1)g+2(h-1)\lfloor g/(q-1)\rfloor$ and an h-point construction exists. The unresolved interval has width $o(g)$ as q grows. The lower-order correction still matters, so this is not an exact solution in the entire transition region.

## Exchanges

Keep the notation and binary stopping argument of [Average](orbit-ray-average.md). The following direct estimate substantially strengthens the averaged assignment. At any baseline column, at most **four** of the q−2 outsider labels on y have a binary height shared with one of i,j on y in any column.

Indeed, fix one exchange column w. If the binary height of label l at the baseline equals that of i at any column v, let C be the terminal binary cell of l. Every y point of l is in C, and so is the y point of i at v. Choose the unique column u in the slot of l on the field line through the y point of i at v and the x point of i at w. This is possible since the latter slot is the slot of j, different from i. If the x point of i at w lay outside C, the y points of i and l inside C would be on a common binary line with it by prefix separation. This is a forbidden repeated i. Thus C contains the binary height of i on x at w. At most two labels have this terminal cell. The same argument applies to j. In particular at least $q-6$ extra heights are always available on y, giving total price $5q-6$. The commutator and averaging steps are unnecessary for this stronger argument.

## Singletons

Let i be the lone moving label on x, and j the y occupant of its other slot. Use the matched column sets T and M and the first split from [Average](orbit-ray-average.md), in the case $|M|\ge2$. Denote the common binary cell before the split by C and choose a column w where the matching pair of i on x and j on y is separated from the other two points. The existing argument proves that at w no other x label can occur in C.

In fact **all** the binary heights of j on x lie in C. If one did not, the y points of i and j at w, which both lie in C, and that x point would give a repeated j. In the field projection the two y points have the same column and belong to P, and the x point is outside P.

This also gives a disjointness rule. Suppose two moving singletons on the same pair of sides seek the same binary height of their y occupants at matched columns. The two binary cells contain that height. By nesting, one lies in the other. The x copy of the label from the smaller cell is in the larger cell at its active column, hence must be one of its two labels. Both labels are present on y in the larger singleton's prefix. Consequently two disjoint y label sets cannot make competing claims.

### Baseline conflicts

We assign the matched y heights of j to its prefix P except those shared with a baseline label outside P. We lose at most one height this way.

Suppose a label k outside P on y has its height at column zero equal to that of j on y at column u in M. Let e be the first field digit where the y height of k at zero differs from the y height of j at u. Thus they agree through the preceding e digits, with $e<b$. We claim the x height of k at w lies outside that common field prefix of e digits. Indeed, if it lies in the prefix, its first e+1 digits are fixed on x across all columns. The x row of i stays in P with these digits fixed, and the two-row splitting theorem gives the same constancy for k through the first different digit. The field line through the original two y points then has an intercept in that fixed slot of k on x. Equality of the binary heights on y gives binary collinearity with the x point at the intercept. This is a forbidden repeated k.

If a second label l made such a claim, use the smaller of the two e values, say that of k. Both y points at column zero are in this same field prefix. The x point of k at w lies outside. In the binary projection, both y points lie in C and the x point of k at w lies outside it. Thus prefix separation on both projections gives a forbidden repeated k. There is at most one such label. The matched y heights of j at distinct columns in M are distinct, proving the loss of at most one.

### Summation

The enlarged assignment keeps the old binary cells and baseline heights. Its additional claims occur at actual heights of the corresponding y labels. This guarantees compatibility with the old exclusive cells, and the baseline check and nesting rule ensure sibling disjointness. Claims pass to larger label sets since the whole prefix is required to be in the set. We can return to a single baseline column.

At least $q-3$ other y labels in P have a baseline height outside C, by the active-column argument of [Average](orbit-ray-average.md). These are disjoint from all the matched y heights of j in M and from the matched y heights of i in T. The latter are protected by the earlier stationary argument. The resulting y price is at least $q-4+|T|+|M|$. The same inequality for $|M|\le1$ follows directly from the earlier $q-1+|T|$ bound. The x price is at least $|T|+|M|$. Thus the total price is at least $3q-4-4D_0$ when the x price alone is below $3q$, by [Flare](orbit-ray-flare.md). This proves the claimed finite version after the usual weighted summation. The incidence argument of [Elementary](orbit-ray-elementary.md) with $d=(2s+16)\,2r$ and $s=\lceil\log_2(3q)\rceil$ gives $8+4D_0\le\lfloor q/r\rfloor$ under the stated size bound.

## Nonvacuity and verification

For every fixed pair q,r in the stated range and every natural number N, there are N distinct primes p>N on the same pair of powers K,B satisfying the hypotheses of `SeamData` and
$$
 (q-1)(K+N+(q+1)g)<(q-1)qt+Rg,\qquad
 (q-1)(qt+N)+(R-2)g<(q-1)(K+(q+1)g).
$$
Thus the gain survives rounding with arbitrarily large additive margins.

The [targeted axiom audit](../../checks/targeted/orbit-ray-cairn-axioms.txt) covers 48 named statements in 20 modules with prefixes `TorusFiveArborOrbitRayApex` and `TorusFiveArborOrbitRayCairn`. Key results include `Apex.exchange`, `Cairn.loss`, `Cairn.nest`, `Cairn.single`, `Cairn.necessary`, `Cairn.least` and `Cairn.clusters`. Only standard Lean axioms appear. These are incremental checks.
