# A triangle of labels rules out the smaller height

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $F(m)$ for the first height at which the maximum number of points with no three on a torus line is $2m$. Let $43\le q<p$ be primes and $q\ge T(6)$ with the very large threshold in [the parabola argument](parabola-reflections.md). Put $m=3qp$ and $R=3^{\lceil\log_3 p\rceil}$. Then
$$
7R<9p\quad\text{and}\quad 16p+\max(0,p-2q)^3<48q
\quad\Longrightarrow\quad F(m)=qm^2.
$$
This is [triangle_first](../../proofs/Growth/TorusFiveCrossFinal.lean). The earlier [two candidates](odd-triples.md) leave a choice only when $2q\le p\le R<3q$. The result above decides part of that range. There is no assumption here about how often pairs of primes satisfy these inequalities. Determining the least period also requires control of heights below the maximum.

## A label that belongs to just one column

Suppose the smaller height $3R(qp)^2$ gives the maximum. Use the notation of [Projections at three different primes](axis-labels.md). The three columns in this argument refer to $x_3=0,1,2$. Every column has $2q$ groups parametrized by distinct $p$-labels. Each group consists of $p$ points with $x_p$ ranging over $\mathbb F_p$. The $q$-label determines the column and the first trit $y_3$.

There must be more than one first trit. Otherwise we could remove it and divide the height by three, contradicting the earlier necessary bound since $R<3p$. In each column there are just two $q$-labels. Projection at $q$ carries each first trit to every column. So the column and first trit together determine the $q$-label. See [Stage.varies](../../proofs/Growth/TorusFiveCrossCut.lean) and [Stage.row_color](../../proofs/Growth/TorusFiveCrossTint.lean).

Take groups $A,B$ in two columns with the same $p$-label. Since their $q$-labels differ, we can choose a slope $t$ so $x_q-t y_q$ is the same on both. The repeated $p$-label gives identical projections modulo $(p,p^2)$ at equal parameters by [Stage.pair_top](../../proofs/Growth/TorusFiveCrossHigh.lean). Thus $A(s),A(s'),B(s)$ for $s\ne s'$ already lie on lines in both larger components. The same holds for $A(s),B(s)$ together with any point selected by this slope. In the ternary component a vertical pair in $A$ forces the matching point in $B$ to agree up to at least the same number of low trits of the height. In particular their first trits agree by [Stage.bridge_color](../../proofs/Growth/TorusFiveCrossEdge.lean).

In this projection choose a group $D$ in the third column with the same first trit. Its $p$-label must be exclusive to that column. To see why, assume it is also repeated. Then $A$ and $D$ each have $p$ distinct heights modulo $3R$. Group those heights by their residues modulo $R$. There are $R/3$ possible residues since the first trit is fixed. For one residue write $a,d$ for the occupancies in $A,D$. Each is at most three.

If $a\ge2$, take two parameters $s,s'$ in that residue. The matching point $B(s)$ has the same residue. In the plane of the final trit the line through $A(s)$ and $B(s)$ excludes one of the three heights for $D$, giving $d\le2$. Thus $a+2d\le7$ in either case. Summing gives $3p\le7R/3$, a contradiction. See [the count](../../proofs/Growth/TorusFiveCrossHoles.lean), [the projection](../../proofs/Growth/TorusFiveCrossCouple.lean) and [Stage.outside](../../proofs/Growth/TorusFiveCrossRoute.lean).

## Decoding a triangle

Let $S$ be the set of $p$-labels occurring in all three columns. Write $E_i$ for the labels exclusive to column $i$. Counting inside a universe of size $p$ gives
$$
|S|\ge 6q-2p,\qquad |E_i|+|E_j|\le p-2q\quad(i\ne j).
$$
For the latter bound, exclude the $2q$ labels of the remaining column. See [the sets and counts](../../proofs/Growth/TorusFiveCrossSets.lean).

From one label in $S$, take its three points in the $(y_q,x_q)$ plane, one for each column. Write them as $(A,X),(B,Y),(C,Z)$. The three first coordinates are distinct. On each side of the triangle apply the preceding argument to get a label exclusive to the opposite column, with the same first trit. Each exclusive label identifies a unique point in this plane. The three resulting points have coordinates $(A,U),(B,V),(C,W)$ in column order. In particular,
$$
W(B-A)=X(B-C)+Y(C-A)
$$
and similarly on the other two sides. Combining the equations gives
$$
2X(B-C)=W(B-A)+V(A-C)-U(C-B).
$$
Thus the three exclusive labels recover $X$ and hence the original label, because column, $q$-label and $x_q$ determine the $p$-label. This works even if the triangle were to degenerate. See [the construction](../../proofs/Growth/TorusFiveCrossPaint.lean) and [the inverse](../../proofs/Growth/TorusFiveCrossInvert.lean).

It follows that $|S|\le |E_0||E_1||E_2|$. Multiplying the three bounds on pairwise sums and applying $(a+b)(b+c)(c+a)\ge8abc$ gives
$$
8(6q-2p)\le(p-2q)^3.
$$
This contradicts the hypothesis. See [Stage.triangle](../../proofs/Growth/TorusFiveCrossCube.lean). Only the larger height remains.

[Text license](../../paper/LICENSE.md) · [Code license](../../LICENSE)
