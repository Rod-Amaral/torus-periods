# Averaging over baseline columns

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

**Status.** The exchange estimate, moving singleton estimate and averaged assignment inequality all have local Lean proofs. The incidence result used for the singleton case is proved in [Elementary](orbit-ray-elementary.md).

## Arithmetic theorem

Take primes $q,p$ with
$$
 q\ge 6(86400000)^{1200000},\qquad p\ge12q+4.
$$
Write $t=p+1,\ B=q^{\lceil\log_q t\rceil},\ g=B-t,\ 2K=2^{\lceil\log_2(qt)\rceil}$ and $R=q-1+\lfloor q/4000\rfloor$. Then
$$
 (q-1)\bigl(K+(q+1)g\bigr)<(q-1)qt+Rg
 \quad\Longrightarrow\quad
 L(2qp)=2Kp^2q^2B .
$$
This determines the least period for all heights and proves that it divides every period. The size restriction on q comes from a coarse incidence estimate. The arithmetic statement follows from `Gale.least` at r=4. It actually holds for all q≥100000 satisfying the finite assumptions in [Flare](orbit-ray-flare.md) with $8D_0\le q$.

The endpoint is equivalent to $qt-K>(q-\lfloor q/4000\rfloor/(q-1))g$. Its test can succeed strictly below $qg$, a range left open by [Elementary](orbit-ray-elementary.md). The sufficient constructions still reach roughly $(q-1)g$. The interval between the two tests remains open.

The argument takes $R>q$ in the weighted period test of [Flare](orbit-ray-flare.md). Two obstructions remain when increasing that coefficient. A moving singleton opposite q fixed rows must pay $q+1+R$ in total. Two exchanging rows opposite q fixed rows must pay at least $3q+1+R$. All other cases continue to hold for $R+8\le2q$. These thresholds follow by substituting $W=q+1$ and $W=q+2$ in the node inequality. The latter threshold here is sufficient for $R\ge q-1$.

## The changing baseline

For each column u, define the binary assignments as in Mixing, using the baseline heights at u in place of column zero. Sum the assignment counts over all q choices. Use the resulting average as the node cost. Disjointness for siblings, passage to parents, and the total cost bound continue to hold by adding q inequalities. All still-row and short-branch arguments use a fixed baseline only to separate the heights of labels at that column. The q-adic tree itself stays indexed by the original column zero. In Lean this is implemented by rotating the field coordinates and evaluating the existing assignment at column zero. The definition `Drift.paid` records an integer price p with qp bounded by the sum of costs over the q rotations. This permits combining child prices by addition without fractions or rounding losses.

## Two exchanging rows

Let i and j be the only moving-side labels at prefix P on side x. The opposite side y has q labels at P, each fixed in its own slot. On x the labels i,j occupy those two slots, either stationary or exchanged at every column. Let $M\subseteq\mathbb F_q$ be the exchange columns, $T=\mathbb F_q\setminus M$, and $m=|M|$. The q−2 other y labels in P have every x point outside P.

Each slot gives a paired board by selecting one point per side at each column from i and j. A triple in such a board necessarily repeats a label. The previously proved two-row theorem applies. It gives distinct binary heights within each slot and side, and equality of the final field digit between the two sides at the same column. The two slots have disjoint binary heights on each side. All $2q$ of these heights are assigned to P on each side. Write $Y_l(u)$ for the binary height of label l at y.

Consider a baseline collision $Y_l(u)=Y_i(v)$ for a label l other than i,j. Necessarily $v\in M$, as a stationary i at v on x would have the same q projection as i on y at v. Its line with that y point and the y point of l at u would be forbidden. Write $d_i,d_j,d_l$ for the three distinct slot digits and $c_l=(d_l-d_i)/(d_j-d_i)$. Then
$$
 u\in v+c_l(T-v).
$$
Indeed put $w=v+(u-v)/c_l$. If w were exchanged, the x point of i at w would be in slot $d_j$. The three points with the common q prefix would be collinear by the digit ray equation. Equality of the two y binary heights would give binary collinearity as well. A collision with $Y_j(v)$ similarly requires $u\in v+(1-c_l)(T-v)$.

### Grouping the other labels

Start with the q−2 other labels. Partition them by low binary bits, stopping at groups of size one or two. The invariant is that all x and y heights in all columns of the current group agree through the current depth. For a group of at least three, the matching theorem forces the next x and y bits to agree for each label and column. If two labels have the same bit at one column, selecting their y points by side-minus-bit forces both of their bits to be constant over all columns. Otherwise an x point of one of the two labels would be selected in the same binary tag and would lie outside P, creating a repeated-label triple. Any varying label must therefore have the opposite bit to every other label at every column. At least two other labels exist and always agree with each other, so their bits are constant, a contradiction. This proves the invariant, and the groups must split before exhausting the bits since the baseline heights at one column are distinct. Their terminal binary cells are disjoint.

Call the $2m$ y points of i,j at exchange columns the targets. For each other label l, let $n_l$ count the targets in its terminal cell. Then $\sum_l n_l\le4m$, and each l suffers at most $n_l(q-m)$ collisions across all baseline choices.

**If a terminal cell contains exactly two targets they have the same column.** Suppose instead it retains a target at each of two columns v and w. Up to the terminal depth, all four i,j endpoints at each of those two columns stay in the cell with its labels. To prove this by induction, at the next bit the x and y bits of each label at a fixed column match, by applying the matching theorem to i,j and a third label of the group on the two columns. If the bits of i and j differ at v, the tag selecting i on x at v selects j on y there too. Their q projections coincide because v is exchanged. Any selected endpoint of i at w completes a repeated-label triple, impossible. The same holds at w. Hence all four endpoints at each column take the bit of the retained target there. This would give at least four targets in the terminal cell.

### A counting gap from affine transformations

For $q\ge100000$ the total number of noncolliding baseline choices, over all q−2 labels and all columns, is at least $q^2/4000$.

Suppose fewer. Then the collisions total more than $q(q-2)-q^2/4000$, but at most $4m(q-m)$, so $0.49q\le m\le 0.51q$. Fewer than $q/40$ labels miss more than $0.01q$ columns. Each remaining label needs at least two targets. Since $\sum n_l\le4m\le2.04q$, at least $3(0.975q-2)-2.04q\ge0.8q$ labels have exactly two targets and at least $0.99q$ collisions. For each such l the two targets are at a single column v. Thus the two sets $v+c_l(T-v)$ and $v+(1-c_l)(T-v)$ cover at least $0.99q$ points. Both have size $|T|\le 0.51q$, so their intersection has size at most $0.03q$. Conjugating by the inverse of the first affine map shows that
$$
 g_l(z)=v+\rho_l(z-v),\qquad \rho_l=(1-c_l)/c_l
$$
reverses the indicator of T with at most $0.04q$ errors. The slopes are distinct and none equals one. At most two labels have the same center v since they retain the same target in their terminal cell.

Pick two such maps f and g with distinct centers v and w. Then $g(f(z))-f(g(z))=\delta=(1-\rho_f)(1-\rho_g)(w-v)\ne0$. For any of the maps h, both $h(g(f(z)))$ and $h(f(g(z)))$ reverse the indicator with at most $0.12q$ errors each. Their difference is the constant $\rho_h\delta$. Thus at least $0.8q$ translations by distinct values $\rho_h\delta$ preserve the indicator with at most $0.24q$ errors each. The total error over all translations is therefore at most $0.392q^2$, but direct counting gives $2m(q-m)\ge 2(0.49q)^2$, a contradiction.

Each noncollision gives one extra binary height assigned at that column, distinct from all other baseline heights there. Thus the average total cost for the exchange case is at least $4q+q/4000$. This allows $R=q-1+\lfloor q/4000\rfloor$.

The purely combinatorial theorem is `Current.gain`. Its application to the board is `Crest.Pair.award`, with rounded lower bound `Crest.Pair.bonus`. A [targeted axiom audit](../../checks/targeted/orbit-ray-current-axioms.txt) covers 56 statements in 21 Lean modules with prefixes `TorusFiveArborOrbitRayCurrent` and `TorusFiveArborOrbitRayCrest`. Only standard Lean axioms appear.

## The moving singleton

Write i for the singleton label on x and j for the opposite occupant of its moved slot. Assume the x cost is below $3q$, or the desired bound is immediate. The proof of Flare only uses this bound and the dyadic block assignment. Let $D_0=2h+(s+2)n$ as in Flare. Write T and M for the good coincident columns at the stationary and moved slots respectively. The two sets have total size at least $q-2D_0$. The x cost is at least $|T|+|M|$. The y heights $Y_i(T)$ are distinct and cannot agree with any other y label. Likewise $Y_j(M)$ are distinct within j. When $|M|\le1$, the bound $q-1+|T|$ on the y cost suffices.

Otherwise consider the first binary bit where the four points i,j on both sides at columns in M cease to have a common binary prefix. At each column the two i and two j points must divide two to each tag, since three in one tag would give a repeated-label vertical triple. The bits of i on x and j on y must agree at the current column. Otherwise those q-coincident endpoints share a tag, and any endpoint of i or j selected by that tag at another M column would be forbidden. It follows that the bits of i on y and j on x agree too. The y bits of i are constant over M. Indeed if i and j on y are in the same tag at a column, the j point on x at any column cannot be selected with them since it lies outside P. If instead the i points of both sides have the same tag at a column, then the x point of j at every other column would be forbidden in that tag by the repeated i label and q-prefix separation. This again fixes the j bit on x.

Thus one child B of the common root contains all the i points on y and j points on x, and the other child A contains a nonempty number k of the matching pairs i on x and j on y. The remaining $|M|-k$ matching pairs stay in B. At an A column both tags contain a repeated label. Thus no other label at that column in either side can be anywhere in the common binary root, by the vertical q-line. The presence of the i points on x and y in opposite children forces the whole B child of binary heights on y to be assigned to P, by q-prefix separation. It contains at least k heights since the A child of equal size contains k distinct heights. It also contains at least $|M|-k$ distinct heights of j on y, disjoint from $Y_i(T)$.

At any chosen baseline column at most one of the q−2 other labels on y can lie in the whole common root. Otherwise their two y points have the same column and q prefix. The x copy of one of those labels at the A column lies outside both the binary root and the q prefix, giving a forbidden triple. This yields at least $q-3$ additional distinct baseline heights, also disjoint from $Y_i(T)$. The total y cost is at least
$$
 q-3+\max(k,|T|+|M|-k)\ge q-3+(|T|+|M|)/2.
$$
Thus the total singleton cost is at least $5q/2-3-3D_0$. The estimates of Elementary give $D_0=o(q)$, with $8D_0\le q$ already sufficient here. The exchange bound thus determines the coefficient in the arithmetic theorem.

## Nonvacuity and verification

For every fixed prime q satisfying the displayed size bound and every natural number N, there are N distinct primes p>N on the same pair of powers K,B satisfying the hypotheses of `SeamData` and
$$
 (q-1)(K+N+(q+1)g)<(q-1)qt+Rg,\qquad
 (q-1)(qt+N)+(R-2)g<(q-1)(K+(q+1)g).
$$
Thus the gain survives rounding with arbitrarily large additive margins. The proof uses the short intervals and pairs of powers from [Seam](orbit-ray-seam.md), with an adjusted center. The defining integer denominator is $(2q+1)(q-1)-(R-1)$. The Lean statement `Gale.clusters` also supplies the exact period of each width. It gives existence at very large q. No practical numerical instance of this strengthened estimate is asserted.

The other [targeted axiom audit](../../checks/targeted/orbit-ray-gale-axioms.txt) covers 69 statements in 27 modules with prefixes `TorusFiveArborOrbitRayDrift` and `TorusFiveArborOrbitRayGale`. Key results include `Drift.credit`, `Drift.total`, `Drift.least_clog`, `Gale.Visit.floor`, `Gale.single`, `Gale.least` and `Gale.clusters`. Both audits together cover 125 named statements in 48 modules. Only standard Lean axioms appear. These are incremental checks.
