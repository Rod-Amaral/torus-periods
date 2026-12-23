# Several center heights give a superlogarithmic gain

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

> **Scope.** This note mixes formal reductions with a handwritten argument using a graph coloring theorem. The overall superlogarithmic period bound remains unverified in Lean.

This argument extends the verified [logarithmic construction](orbit-ray-fill.md). It uses the published graph coloring theorem of Alon, Krivelevich and Sudakov. The choice of centers and the coloring estimates are handwritten. The multigroup placement and transfer to periods have targeted Lean proofs under finite hypotheses. A separate [elementary coloring proof](orbit-ray-forest.md) removes the published coloring input at the cost of more restrictions during selection.

## Arithmetic consequence

Use the hypotheses and notation of [Seam](orbit-ray-seam.md), with
$$
 t=p+1,\quad K=2^{a+1},\quad B=q^b,\quad g=B-t,\quad X=qt-K.
$$
Thus p and q are prime, $q\ge17,\ X>0,\ g\ge0,\ 10B\le11t$ and $129(X+8q)+257\le p$. For all sufficiently large q there is an even integer
$$
 \gamma(q)\gg (\log q)(\log\log q)
$$
depending only on q, for which
$$
 X\le(q-1)g+\gamma(q)\lfloor g/(q-1)\rfloor
 \quad\Longrightarrow\quad
 L(2qp)=p^2 K q^{b+2}.
$$
Thus no fixed multiple of $\log q$ can be used as a necessary correction in this expression. The prime-window argument of `Pack.many` supplies, for each such q and each positive N, N primes $p>N$ on common powers K,B satisfying the assumptions, the displayed bound, and
$$
 X>(q-1)g+(\gamma(q)-2)\lfloor g/(q-1)\rfloor+N.
$$
That argument uses only the integer $\gamma(q)-2$ in its arithmetic before the final appeal to the board construction.

## Finite geometry

Write $\ell=\lfloor\log_2 q\rfloor$, $k=\lfloor\ell/4\rfloor$, $h_0=\lfloor\ell/8\rfloor$. Use $r=\lfloor c\log\ell\rfloor$ groups of $h_0$ centers each, with $c>0$ a sufficiently small absolute constant. Put $h=r h_0$. Natural logarithms are used unless a base is displayed.

Let $C$ be the parabola $(v,v^2)$ over the field of q elements. As in [Fill](orbit-ray-fill.md), we use h centers off C with distinct columns H, forming an arc. Join distinct $v,w$ in G if the secant of their parabola points passes through any center. Each center contributes a matching since two different lines through the same off-parabola point cannot share a parabola point. In particular $\Delta(G)\le h$.

Joining lines between two centers in the **same** group have to miss C. For a joining line between two centers in **different** groups, mark each vertex at which it meets C, and remember the unordered pair of centers. Tangencies mark one vertex. Write J for the set of marks. We choose the centers with these additional properties.

1. H is independent in G. The marks are outside H, and no vertex is marked for two center pairs.
2. An edge within J can occur only between the two vertices marked by the same pair and only through those two centers.
3. No product of three distinct center involutions in any order is the identity.
4. Adding the matchings in the construction order, a newly formed triangle never shares a vertex with a triangle that already existed.

A triangle contains edges from three distinct matchings. By property 3 every triangle vertex is fixed by a nonidentity projective transformation, the ordered product along a triangle. Thus at most $2h^3$ vertices lie in triangles. By property 4 every triangle at a given vertex was first formed during a single insertion. At that step a vertex is incident to at most one new edge. If it is, at most h triangles contain that edge. At most $h/2$ further triangles arise from the matching among its old neighbors. Consequently **each neighborhood spans at most $2h$ edges**.

## Choosing the centers

We justify the simultaneous restrictions. Work inside one group at a time. At each step select a point p in the current pool W of size N. The pool excludes all violations of the stated conditions with the old centers, including repeated columns and old joining lines. It also excludes points of C, and its members are joined externally to the selected points in the current group.

By the incidence count of [Fill](orbit-ray-fill.md) some p in W has at least $N/8-q$ other points of W joined to it by nonvertical lines missing C. Retain these points and remove the forbidden choices for the enlarged configuration. On starting a new group reset W to the full plane with the forbidden choices removed. In either situation the cost of the new restrictions, apart from the same-group external joining requirement, is $O((1+h)^6 q)$ per step as follows.

* Repeated columns, old joining lines and C cost $O((1+h)^2 q)$. For a prescribed input and output on the projective line, at most q new centers send one to the other. The input or output at infinity fixes the column when possible. Finite input and output fix the ordinate once the column is specified. As in Fill this bounds the cost of independence of H and property 3 by $O((1+h)^2 q)$.
* For property 4 let T be the set of old triangle vertices. A new triangle has exactly one new edge, with both its endpoints in $T\cup N(T)$ if it meets T. From each such endpoint at most $h^2$ possible opposite endpoints occur, by an old two-edge path. Since $|T|\le 2h^3$, the rule costs at most $2h^3(1+h)h^2q$.
* Prevent the new column from belonging to the old J. Prevent a new mark on any old column or old mark, by excluding the joining line through that parabola point and the old center giving the prospective mark. Also exclude new marks adjacent to old marks via **old** centers in the same way. These exclusions cost $O((1+h)^4 q)$, since $|J|\le h^2$. No new mark can equal the new column, since the joining line has distinct center columns and p is off C. Two new pairs cannot share a mark, since otherwise p and two previous centers would be collinear.
* Prevent p itself from joining two old marks, at cost $O((1+h)^4q)$. A new mark cannot be joined to an old mark via p. The line through the new mark and p is the very line producing that mark, so its possible other intersection with C is a new mark as well.
* Suppose two new marks v,w belonging to different old centers $s,t$ are joined by an old matching $R_u$. For each $s,t,u$ and v there is at most one w, and then p lies on both the line through s and the parabola point at v and the line through t and the parabola point at w. These lines cannot coincide because a collinear triple of centers is already excluded. Thus this condition costs at most $h^3q$ points. A new edge via p cannot connect marks of different new pairs for the same noncollinearity reason. An edge between two marks of one pair is automatically restricted to the two centers giving that pair.

This proves the cost assertion. After j steps inside a group the pool has size at least $q^2/8^j-O((1+h)^6 q)$, by summing a geometric series. This is positive for $j\le h_0$. In particular all groups can be completed.

## Palette and matching

Set
$$
 L=2^k,\qquad d=\lceil\log_2(2r)\rceil,\qquad P=2^d,\qquad D=2^{k-d}.
$$
In each binary cell of size L use indices $0,\ldots,L-1$. The multiples of D form a small subcell of size P. Assign distinct even multiples of D as the center indices for the r groups, one per group. Write $A_u$ for the center index above $u\in H$. In particular zero is allowed as a center index.

Reserve the $k-d$ powers $1,2,\ldots,2^{k-d-1}$ outside the small subcell. All other indices outside the subcell are used as matched indices. Their number is
$$
 m=L-P-(k-d).
$$
Choose m vertices M outside H and J, with pairwise distance at least four, distance at least three from H, and lying on no triangle. Such a choice is possible greedily. At each step the forbidden count is $O(h^3+|J|+m(1+h)^3)=o(q)$. We may also require distance at least two from J, adding $O(h^3)$ exclusions. Hence $H\cup N(M)$ is independent and disjoint from J.

Define the indices $Y_v$ on the parabola as follows.

* Assign the m matched indices bijectively to M.
* Assign D on $H\cup N(M)$.
* For a joining line between distinct groups that meets C in two points, give one mark the index of the first center and the other mark the index of the second. For a tangent use either center index.
* Use a proper coloring of G on the remaining vertices, using the $k-d$ reserved powers.

For the last step use [Alon, Krivelevich and Sudakov, Coloring graphs with sparse neighborhoods, Theorem 1.1](https://www.tau.ac.il/~nogaa/PDFS/logf4.pdf#page=1). Apply the theorem to G with degree bound h and parameter $f=h/2$, using the neighborhood estimate above. The number of colors required is at most $C_0h/\log(h/2)$ for an absolute $C_0$. For all sufficiently large q this is at most $k-d$, since $h\sim (c/8)\ell\log\ell$ and $d=O(\log\log\ell)$. For instance any fixed $0<c<1/(2C_0)$ suffices.

## Verifying the placement

Use the table of [Fill](orbit-ray-fill.md), changing only the binary index on x above H from 0 to $A_u$, and using D and $Y_v$ as just defined. In particular on y the main label i retains index 0 at all active columns $H\cup M$, and j uses $Y_v$. In the opposite prefix j uses index D on x. All cells and private heights have the same separation rules as in Fill.

Write $\nu$ for 2-adic valuation, with zero assigned infinity. On a triple of indices in one cell with two points on one binary side and one on the opposite side, collinearity means the two differences from the lone index have equal valuation. We verify the conditions affected by the new indices.

1. For a center u and a secant through it joining distinct parabola vertices v,w,
$$
 \nu(Y_v-A_u)\ne\nu(Y_w-A_u).
$$
Indeed an endpoint in M has valuation below $k-d$, and its neighbor has index D, hence valuation $k-d$. Two endpoints with reserved powers have distinct valuations below $k-d$ by proper coloring. These valuations differ from those coming from the small subcell. Within the subcell, endpoints both at D are impossible by independence. One mark and one endpoint at D give valuations respectively above and equal to $k-d$. Two marks must be the two intersections of the same joining line, with u one of its two centers. One mark therefore has index $A_u$, the other has a different center index, proving the inequality.
2. In the case $v\in M$ the extra condition
$$
 \nu(Y_v-Y_w)\ne\nu(A_u-Y_w)
$$
holds since $Y_w=D$ and $\nu(Y_v)<k-d=\nu(D-A_u)$. Two M vertices cannot be adjacent.
3. A line through two centers can hit C only at a mark. Marks are outside M, preventing a collinear triple of two centers and a matched point on x. The parabola point on y at that mark has an index equal to precisely one of the two center indices, so it cannot make a binary line with them.
4. The mixed-slot tests with one active x point of i at index Z and the active y point of i at 0 require $\nu(Z)\ne\nu(D)$ for the third point of j on x. If that point is instead on y in slot 1, its column must be that of the active x point. At a center this needs $\nu(Z)\ne\nu(Z-D)$, which holds because $Z=A_u$ is an even multiple of D. At a matched column the equal pair at its private index excludes the third point. The tests with repeated j reduce to the same locked pair, to $\nu(Y_v-D)\ne\nu(D)$ at a matched vertex v, or to the fact that neither 0 nor $A_u$ is D at a center.
5. The remaining cases in Fill use only the slot geometry, that all changed indices stay in their original even cell, that matched indices are private, and that a center and its same-column parabola point form a vertical pair with no third point in that column of the slot. These properties still hold.

Consequently the construction retains all label rules. As in Fill the binary use per mirrored group is $2(q-h-m)+2L+(q-3)$. Thus
$$
 \gamma(q)=2(h+m+1-L)=2(h+1-P-(k-d))\sim(c/4)\ell\log\ell.
$$
The remaining parity reserves and the number of q-slots are as before since $L\le q$, $h+m\le q$. This proves the claimed sufficient test. The opposite estimate from [Cairn](orbit-ray-cairn.md) remains much larger.

## Scope of verification

The 11 local modules with prefix `TorusFiveArborOrbitRaySky` have passed targeted Lean checks with warnings as errors. In namespace `Torus.Duplex.Sky`, a `Tile` supplies the center and group data, its marks and matching rule, a graph covering all secants and a coloring with k−d colors in the notation of this note. `Ready` gives the degree, triangle, independent-column, mark count and reserve hypotheses. It uses the cardinality estimate of Fill with the extra $h^2(h+1)$ vertices excluded around J. `Ready.team` finds the matched columns and `Team.plan` verifies the placement. `Ready.least` and `Ready.many` give the period and cluster statements under these hypotheses. The [targeted axiom audit](../../checks/targeted/orbit-ray-sky-axioms.txt) covers 53 named statements, all using only standard Lean axioms. The existence of such arrangements at the superlogarithmic scale remains a handwritten argument.
