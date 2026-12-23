# Graph coloring inside a single height lift

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

**Any finite simple graph can be represented exactly by a one-digit lift of points on a torus with just two prime factors in the width.** This includes the number of successful digit assignments and the minimum number of points one must discard. There is no bound, even for one fixed prime, on the number of points needed to witness failure of a prescribed lift.

These results concern prescribed lists. The least-period question asks whether *some* list of a specified size works. The construction does not exclude a simple formula for the least period.

## The representation

Take a graph on $n$ vertices with edge set $E$, a prime $p$, and any other prime
$$
q>24(n+1)^3.
$$
The width is $pq$, the old height is $q$ and the new height is $pq$. Each lift preserves every column and every height modulo $q$. The new residue of each height modulo $p$ is free.

There are $n+|E|$ points, one per vertex and one per edge, all with distinct columns even modulo $q$. Label the vertices $0,\ldots,n-1$. Put
$$
B=2(n+1)^2,\quad W=B(n+1),\qquad t_i=W+Bi+i^2,\qquad t_{ij}=-(t_i+t_j).
$$
For each label $t$ use the point
$$
\big(pt+q\epsilon,\ pt^3\big)
$$
where $\epsilon=0$ at vertices and $1$ at edges.

The [vertex labels](../../proofs/Lifts/TorusFiveArborChordTag.lean) lie in $[W,2W)$ and have distinct unordered pair sums. To recover the pair from its sum, first recover the sum of indices and the sum of their squares, using $i^2+j^2<B$. These determine the unordered pair. Thus vertex and edge labels are distinct and in $(-4W,2W)$. The bound on $q$ ensures that a sum of three labels [vanishes modulo $q$ exactly when it vanishes over the integers](../../proofs/Lifts/TorusFiveArborChordCode.lean).

Modulo $q$, after undoing the common scale $p$, the points lie on the cubic $y=x^3$. For three distinct parameters $a,b,c$, the determinant factors as
$$
(b-a)(c-a)(c-b)(a+b+c).
$$
Consequently the only collinear triples are [the two endpoints of an edge together with its own edge point](../../proofs/Lifts/TorusFiveArborChordPlane.lean). Two edge labels and one vertex label have strictly negative sum, and three labels of one kind have the same sign.

Modulo $p$ the two endpoint columns are zero and the edge point has column $q\ne0$. So this triple is on a line exactly when the two endpoint height digits agree, independently of the edge digit. The two prime factors must both give a line for a violation on the torus. This proves the [lift equivalence](../../proofs/Lifts/TorusFiveArborChordGraph.lean). The vertex digits must form a proper $p$-coloring, and the edge digits are free.

## Counting and deletion

* The [exact number of lifts](../../proofs/Lifts/TorusFiveArborChordCount.lean) is $p^{|E|}$ times the number of proper $p$-colorings of the graph. Every digit assignment specifies one lifted height for each point by the Chinese remainder theorem.
* For any sublist, the constraints are exactly the edges whose edge point and both endpoint points remain.
* [The minimum number of points to delete](../../proofs/Lifts/TorusFiveArborChordOpt.lean) to permit a lift equals the minimum number of graph vertices to delete to permit a $p$-coloring. One direction is immediate by removing the deleted vertices' points. For the other, replace each deletion of an edge point by deleting one of its endpoints, and retain the coloring on the remaining vertices.
* Equivalently, the maximum liftable size is $|E|$ plus the maximum size of a $p$-colorable induced subgraph.

## No fixed local test

For every prime $p$ and every integer $d\ge0$, [there exists a prescribed list](../../proofs/Lifts/TorusFiveArborChordLocal.lean) for which every sublist of size at most $d$ lifts but the full list does not. This holds even with all columns distinct. It places a limit on any attempt to extend the [small obstruction test](extra-equations.md) without a structural hypothesis.

Take $d+2$ consecutive groups of $p$ vertices, each a clique. Distinguish vertex zero in each group. Join every other vertex in group $j$ to vertex zero in the next group. Finally join vertex zero of the first and last groups. Each clique uses every color, so the distinguished vertices must all have the same color. The last edge makes that impossible.

A sublist of at most $d$ points omits a distinguished vertex from one of the last $d+1$ groups. Color each earlier group by its vertex numbers and shift all colors by one modulo $p$ starting at this break. The only possible transition failure needs the omitted vertex. The last edge is now satisfied. This [coloring argument](../../proofs/Lifts/TorusFiveArborChordChain.lean) applies even at $p=2$.

All [47 named results](../../proofs/Lifts/TorusFiveArborChordReview.lean) passed targeted Lean checks and reported only standard axioms.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
