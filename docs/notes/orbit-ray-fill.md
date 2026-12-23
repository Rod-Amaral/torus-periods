# Reusing binary heights by matching parabola points

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

The general placement of labels, the +8 family and the logarithmic gain for all sufficiently large prime q have targeted Lean proofs.

## Statement

Use `SeamData` from [Seam](orbit-ray-seam.md), with primes p,q and
$$
  t=p+1,\quad B=q^b,\quad K=2^{a+1},\quad g=B-t,\quad X=qt-K.
$$
Assume $q\ge17,\ g\ge0,\ X>0,\ 10B\le11t,\ p\ge129(X+8q)+257$.

For every prime $q\ge 2^{100}$ put
$$
 n=\lfloor(\log_2 q)/20\rfloor,\quad h=5n-1,\quad k=4n,\quad\gamma=2(n-1).
$$
Then
$$
 X\le(q-1)g+\gamma\lfloor g/(q-1)\rfloor
 \quad\Longrightarrow\quad
 L(2qp)=p^2 K q^{b+2}.
$$
In particular no fixed constant in place of $\gamma$ gives a necessary upper cutoff in the transition. Indeed, for any fixed q in the range and any N there are N primes p>N on common powers K,B in the displayed interval exceeding
$(q-1)g+(\gamma-2)\lfloor g/(q-1)\rfloor+N$.
This follows verbatim from the prime-window argument of `Trio.many`, which uses only the integer correction $2(k'+1)=\gamma$ in the arithmetic leading to its final construction. The result is a sufficient test. The opposite estimate from [Cairn](orbit-ray-cairn.md) remains much larger.

We first describe the construction, then build its inputs. It also gives a concrete test with $\gamma=8$ at every prime $q\equiv-1\bmod60$.

## The finite geometry needed

Take h points $P_u=(u,f(u))$ off $C=\{(v,v^2)\}$, indexed by a set H of distinct columns. Assume no three are collinear and their joining lines miss C. Let G be the simple graph on the q parabola vertices, with edge vw if their secant passes through a selected point. Each vertex has at most h neighbors, since the involution of the projective line
$$
 R_u(v)=\frac{uv-f(u)}{v-u}
$$
interchanges the ends of the edge through $P_u$.

Use $L=2^k$ binary indices from 0 to L−1. Write $D=L/2$ and
$$
  E=\{0,1,2,4,\ldots,D\},\qquad |E|=k+1.
$$
Call 0 the innermost index, then D, then $D/2,D/4,\ldots,1$, in order of decreasing 2-adic valuation. Use an extra set M of $m=L-k-1$ columns away from H. Choose values $Y_v$ as follows.

* Give M the distinct indices outside E, one for each column. Every neighbor of M and every vertex of H receives index D. For the deterministic example, a neighbor of M outside H may instead receive index 0.
* M is independent, its neighborhood misses H or is compatible with its color, and $H\cup N(M)$ is independent.
* Off M use only E, with adjacent vertices receiving distinct indices.

Thus adjacent vertices always have **distinct valuations** of their indices, using infinity for the valuation of zero. Every neighbor of a matched column has higher valuation than its index. We assume $h+m\le q$.

## Placement

Use the mirrored group from [Duet](orbit-ray-duet.md) with the following changes. For each of its two orientations there is a prefix P with q available q-slots. Label i is the sole label on side x in P. Call y the opposite side. All other q−1 labels on y in P are shared with the reverse orientation. Label j is dedicated to this orientation. Assign a disjoint cell of L even binary heights $A+rK/L$, one per index r. Use distinct even base residues A modulo $K/L$ across all cells and orientations.

| Label and side | Slot digit in P | Last field digit | Binary height |
| --- | --- | --- | --- |
| i, x, at $u\in H$ | 1 | $f(u)$ | index 0 |
| i, x, at $u\in M$ | 1 | $u^2$ | index $Y_u$ |
| i, y, at $u\in H\cup M$ | 0 | $u^2$ | index 0 |
| i, either side, outside $H\cup M$ | 0 | $u^2$ | private odd height per column, identical on both sides |
| j, y, every column v | 1 | $v^2$ | index $Y_v$ |

Label j on x uses index D in slot −1 of the opposite prefix. In P the digit −1 is used by the opposite orientation's j. The other q−3 labels each use one of the remaining slot digits and one private even binary height, constant across both sides. All last field digits not specified separately are the column squared. No other heights belong to either cell.

One group uses q+1 labels, 2q q-slots and
$$
  2(q-h-m)+2L+(q-3)=3q-1-2(h-k)
$$
binary heights. Use $c=\lfloor g/(q-1)\rfloor,\ s=g-(q-1)c,\ r=t-g-2c$. As in Duet, add r ordinary labels with one q-slot and q private binary heights each and s ordinary labels with two q-slots and one private binary height each. They use any unreserved heights regardless of parity. Then $r\ge0$, there are t labels, the total number of q-slots is B and the number of binary heights is $qt-(q-1)g-2(h-k)c$. Reserving the parity classes is possible when $L\le q$. Indeed $K\ge(q-1)t$ by the size hypothesis and $c\le t/(10(q-1))$, so there are at least $2c$ even residues modulo $K/L$, at least $2cq$ odd heights, and at least $(q-3)c$ even heights outside the $2c$ cells.

## Checking all repeated-label triples

A binary triple with two points on one side and one on the other is collinear exactly when the two distances in valuation from the lone point to the other two agree, with height equality counted at full depth. In particular two points on opposite sides in a cell force a third point on their binary line to lie in that cell. If their heights agree, all three heights must agree. In the field projection two distinct columns in the same prefix force a third point on their line into that prefix. The same applies to a slot. Within one slot use the ordinary field-plane determinant in the column and last digit. These are the elementary projection rules used in Duet.

* A repeated ordinary or constant-height label is handled as in Duet. Two points of such a label on one side in its own slot force the third point there. Within a slot carrying only that label the parabola forces a repeated column, where an identical binary height across sides forces the entire triple to that height. Private heights exclude any such third point. If an ordinary label has one slot and column-dependent private heights, the same argument applies because equal columns have equal heights across sides.
* In slot 0 the parabola argument works directly. A repeated column can only be an inactive column of i. Its private odd height permits no third point.
* Three points within slot 1 cannot give a bad triple. A column in M repeated across sides gives equal binary heights used nowhere else. A column in H repeated across sides gives a vertical pair in the final-digit field plane since the center is off C. There is no third point in that column of the slot. Remove both cases. Two selected points above H give neither a third selected point nor a point of C on their line. Three parabola points require a repeated column. It remains to check one point above H and two parabola points at distinct columns v,w. If both parabola points lie on y, their binary valuations differ by the edge rule. If one lies on x, say v, then $v\in M$, $Y_w\in\{0,D\}$, and the distances of the y point from indices 0 and $Y_v$ differ. Both parabola points cannot be on x since M is independent.
* For a repeated i with the two points in different slots, one is on x in slot 1. If the second is at an inactive column, they have different columns and force the third point into P. On the same binary side their parities differ, excluding any third point on y. On opposite sides an even height and an odd height require a third on y to be odd. All other labels on y in P are even. A third point of i creates a pair in the same slot already excluded, or two slot-1 points on x at different columns. Those force the third into slot 1. If the second point is active, it is on y at index 0. Both heights in the cell force the third into that cell. Only j could be a different label. Its x point at D has valuation from 0 strictly greater than the index of a matched x point, and distinct from the infinite valuation in case the x point has index 0. Its y point in slot 1 would have to share the slot-1 x column, since the second point has slot 0. At an H column the indices are 0 and D, incompatible with another y index 0. At an M column there is a locked equal pair.
* For a repeated j, two y points have already been treated. Two x points occupy the same private slot −1 in the opposite prefix and its parabola excludes a third. An opposite-side pair forces the third into the same cell. A third point of i must have the same column as the y point of j, since otherwise two points in P would force the x point of j back into P. At an inactive column the height is outside the cell. At an H column j has equal heights D, excluding i. At an M column, the possible i point on x gives a locked equal pair with j on y, while the possible i point on y has index 0 and hence differs in valuation from $Y_v$ relative to D.

This proves the required labeled board condition. The general period conclusion follows by `SeamData.selection`.

## A deterministic instance

Use [Gold](orbit-ray-gold.md) with $h=6,\ k=2$. Its coloring of the projective line has values 0,1,2. Relabel these by indices 0,2,1. Choose any one vertex previously colored 2, which exists on the orbit of infinity by the table. Give it index 3 to form M. Its neighbors have indices 0 or 2, both strictly closer to 0 in valuation than 3. In this application the requirement $Y_w=D$ for neighbors w of M can be replaced by $Y_w\in\{0,D\}$, since both work in the mixed slot-1 case. This gives
$$
  \gamma=2(6-2)=8.
$$

## Choosing the centers for the general result

Take $h=5n-1\le(\log_2 q)/4$ and work with q sufficiently large throughout. Choose the centers successively. On the projective line $\Omega=\mathbb F_q\cup\{\infty\}$, impose the following extra restrictions.

1. H is independent in G.
2. Every ordered product of three distinct chosen involutions is nonidentity.
3. G contains no clique on five vertices.

Observe that $R_{u,f}(z)=z'$ at specified projective points eliminates at most q candidates $(u,f)$. At finite inputs and outputs the equation fixes f once u is chosen. At an infinite input or output it fixes u or is impossible. A prescribed involution therefore eliminates at most one candidate.

At an insertion of the next center, exclude previous columns and joining lines. For condition 1 a new violation uses either the new involution on two old columns, or an old involution on the new column and an old column. The new involution sends its own column to infinity. For condition 2 the new involution is uniquely determined by the two others.

To impose condition 3, assume the new matching creates a clique on five vertices, say with newly added edge ab. Among the remaining three vertices some pair c,d has an old edge, since a matching adds at most one edge on these vertices. Both ac and ad are old, so a lies on an old triangle. Also b can be reached from a by a two-edge old path through c. Each triangle has three distinct labels because each involution gives a matching. Thus a is a fixed point of a product of three different old involutions. By condition 2 the number of such vertices is at most $2h^3$, since a nonidentity projectivity has at most two fixed points. There are at most $h^2$ endpoints b per vertex a, and the requirement $R_{u,f}(a)=b$ removes at most q candidates for each pair. The extra exclusions therefore cost $O(h^5 q)$ candidates per step, with absolute implied constant.

It remains to impose the joining-line condition without losing most candidates in a step. For any off-parabola point at least $(q-3)/2$ of the q nonvertical lines through it miss C. Indeed the vertical line accounts for one rational point of C, there are at most two tangent slopes, and all other meeting lines take two points each. In fact there are exactly $q(q-1)/2$ nonvertical missing lines by counting nonsquare discriminants at each slope. If W is the current pool of N possible centers, the number of ordered pairs of distinct members joined by such lines is at least
$$
 \sum_\ell |W\cap\ell|(|W\cap\ell|-1)
 \ \ge\ \frac{N^2(q-3)^2}{2q(q-1)}-Nq
 \ \ge\ \frac{N^2}{2}-O(Nq).
$$
Choose a member with at least the average number of such neighbors. Keep its neighbors and impose the extra exclusions for the next step. Starting with $q^2-q$ points, after j steps there are at least $(q^2-q)/2^j-O(h^5 q)$ possibilities. Hence all h centers exist.

## Many spare vertices

At most $2h^3$ vertices belong to triangles by condition 2. Choose $m=2^k-k-1\le q^{1/4}$ vertices outside triangles at pairwise distance at least four and at distance at least three from H. The forbidden counts are at most $2h^3+O(h^3)+O(mh^3)=o(q)$. These vertices form M. Their neighborhoods are independent, disjoint and have no edges between them or to H. Give M its specified indices and $N(M)\cup H$ index D. Color the remaining induced graph by the following lemma using the k indices in $E\setminus\{D\}$. No remaining vertex is adjacent to M.

## Deterministic coloring

A graph of maximum degree at most $5n-1$ containing no clique on five vertices admits a proper coloring with $4n$ colors. Here is a self-contained argument using the degree partition method and the degree-four case of Brooks' theorem.

Partition the vertices into n classes, allowing empty classes, to minimize the total number of edges inside classes. A vertex with at least five neighbors of its own class would have a class in which it has at most four neighbors. Moving it there would reduce the total. Thus each induced graph has maximum degree at most four. It suffices to color each with its own four colors.

Suppose a smallest induced subgraph U failed to admit four colors. Every vertex of U has degree four in U, since otherwise it could be added to a coloring of the remaining vertices. Fix a vertex v and two nonadjacent neighbors a,b, which exist by the absence of a five-clique. There is an inclusion-minimal subset W of $U\setminus\{a,b\}$ such that $W\cup\{a,b\}$ has no four-coloring giving a,b the same color. It is nonempty since a,b are nonadjacent. Every vertex of W has all four neighbors in $W\cup\{a,b\}$, by the same removal argument, and no vertex of W is adjacent to both a,b. Indeed, the repeated color would again leave a free color after its removal. Thus $v\notin W$.

By minimality of U the set $U\setminus W$ is four-colorable. If a and b can be made distinct there, glue to a coloring of $W\cup\{a,b\}$, which exists since v is missing and necessarily gives them distinct colors. Permute colors to agree on a,b. There are no edges from W to the remaining vertices, so this is a contradiction. Consequently a,b must agree in every coloring of $U\setminus W$. Each has at least three neighbors there, or one could be recolored. Each therefore has at most one neighbor in W. Color W alone and give a and b a common color avoiding those at most two neighbors. This contradicts the choice of W, completing the proof.

## Explicit threshold for the general result

For every prime $q\ge 2^{100}$ the logarithmic gain at the beginning of this note holds. Take $n=\lfloor(\log_2 q)/20\rfloor$, so $5\le n$ and $2^{20n}\le q$. The proof checked in Lean uses a weaker elementary incidence estimate than the one above and keeps all constants explicit.

With $j=|S|$ centers chosen, let $W$ be the current pool, of size $N$. Besides joining each previous center on an external nonvertical line, points in $W$ avoid at most
$$
  \operatorname{cost}(j)q=(3+2j^3)j^2q
$$
forbidden candidates. For each ordered pair of old centers $r,s$, forbid points on the line joining them. Forbid images under the new involution of the following forms.

* The column of $r$ maps to the column of $s$.
* Infinity maps to the image of the column of $s$ under $R_r$.
* A vertex $a$ of an old triangle maps to $R_rR_s(a)$.

The second rule also prevents a product $R_pR_rR_s=1$ containing the new involution $R_p$. Otherwise $R_rR_s(\infty)$ would be the column of $p$, since that column is the unique preimage of infinity under $R_p$. Rotate the product to cover the other positions of $p$. The rule for old triangles costs at most $2j^3 q$ candidates for each ordered pair. These bounds count formal exclusions, so overlapping exclusions cause no problem.

At least $2q/5$ nonvertical lines through each point of $W$ miss C, by counting parabola intersections in pairs except for at most two tangent slopes. For each nonvertical line let $c_\ell$ count the points of $W$ on it if it misses C, and set it to zero otherwise. By Cauchy–Schwarz over all $q^2$ lines,
$$
  \sum_\ell c_\ell^2\ge(\sum_\ell c_\ell)^2/q^2\ge 4N^2/25\ge N^2/8 .
$$
Thus some $p\in W$ has at least $N/8-q$ other points of $W$ joined to it by a line missing C, provided $N>0$. Retain these points and remove the forbidden candidates of the enlarged center set. With $A=(\operatorname{cost}(h)+1)q$, the next pool size $N'$ satisfies $N\le8(N'+A)$. Starting with $q^2-q$ points gives
$$
 q^2\le8^j(N+2A).
$$
Consequently one can take any $h$ with $8^h\,2(\operatorname{cost}(h)+1)<q$. In particular this holds at $h=5n-1$, using $12(5n)^5<8\cdot 2^{5n}$ by induction from $n=5$. Finally the number of forbidden vertices when adding matched columns is bounded by
$$
 2h^3+m+(h+mh)(h+1)^2\le4\cdot 2^{7n}<q
$$
since $h+1=5n\le2^n$ and $m+1\le 2^{4n}$.

## Scope of verification

The 34 local modules with prefixes `TorusFiveArborOrbitRayFill` and `TorusFiveArborOrbitRayPack` passed targeted Lean checks with warnings as errors. `Fill.Plan.scheme` converts a plan over a palette of arbitrary binary depth to the local label rules. `Pack.least` and `Pack.many` prove the least period and prime-cluster statements with coefficient twice the number of active columns plus two minus twice the palette capacity. `Gold.seven`, `Gold.least_eight` and `Gold.many_eight` apply the construction with six centers and one matched column for every prime q≡−1 modulo 60. The [targeted axiom audit](../../checks/targeted/orbit-ray-fill-axioms.txt) of 149 named statements uses only standard Lean axioms.

The 14 `Dusk` and 22 `Ember` modules also passed targeted checks. In the namespace `Torus.Duplex.Dusk`, `Frame.scheme` turns a sparse arrangement of centers into a plan by the graph coloring and matching arguments. `frames` supplies the arrangement using finite geometry. `least` and `many` establish the stated period and prime-cluster results with the logarithmic coefficient. `unbounded` proves directly that for any C,N there is a prime q>N with N primes p>N on common powers attaining this least period despite exceeding the C-corrected cutoff by more than N. The audits of [65 graph statements](../../checks/targeted/orbit-ray-dusk-axioms.txt) and [82 geometric and arithmetic statements](../../checks/targeted/orbit-ray-ember-axioms.txt) report only standard Lean axioms.
