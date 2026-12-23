# An elementary coloring argument for the superlogarithmic gain

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

> **Scope.** The finite coloring result has a Lean proof. Applying it to get the full superlogarithmic period bound remains a handwritten argument.

This gives a self-contained alternative to the graph coloring input of [Sky](orbit-ray-sky.md), with the same order of gain. It takes advantage of the freedom to choose the centers. The argument is handwritten. The logarithmic theorem in [Fill](orbit-ray-fill.md) already has targeted Lean checks.

Use $\ell=\lfloor\log_2 q\rfloor$, $k=\lfloor\ell/4\rfloor$, $h_0=\lfloor\ell/8\rfloor$, for all sufficiently large prime q. Define
$$
 A=\left\lfloor \frac{\log_2\ell}{16}\right\rfloor,\quad
 r=\lfloor A/1024\rfloor,\quad h=r h_0,\quad
 R=(A+1)2^{4(A+1)},\quad m=8(R+1)+4.
$$
We have $R=O(\ell^{1/4}\log\ell)$. We choose h centers in r groups as in Sky. We will impose one additional family of restrictions that costs $q^{1+o(1)}$ candidates per step. Then we will color the unassigned vertices with at most $k-\lceil\log_2(2r)\rceil$ colors without appealing to a published coloring bound.

## Controlling short words

Regard the projective involutions of the centers as represented by
$$
 U_i=\begin{pmatrix}x_i&-y_i\\1&-x_i\end{pmatrix}
$$
with a distinct pair of variables for each center. A word is reduced when no consecutive letters are the same. A cyclically reduced word of length at least two must also have different first and last letters. For every cyclically reduced word $w=i_1\cdots i_s$ with $2\le s\le m$, require
$$
 P_w=\operatorname{tr}(U_{i_1}\cdots U_{i_s})^2-4\det(U_{i_1}\cdots U_{i_s})\ne0 .
$$
This polynomial of degree at most $2s$ is nonzero over the field of q elements. Indeed formally set $y_i=x_i^2$ for each i. Then $U_i$ is the rank-one product $(x_i,1)^\mathsf T(1,-x_i)$ and the trace becomes
$$
 \prod_{j=1}^s (x_{i_{j+1}}-x_{i_j}),\qquad i_{s+1}=i_1.
$$
No factor is the zero polynomial. This specialization is used only to prove nonvanishing as a polynomial. The centers actually chosen remain off the parabola.

Choose the centers successively. Preserve the condition that every $P_w$ is a nonzero polynomial in the remaining unknown coordinates. To do so at a given step expand each polynomial in the coordinates **after** the current pair, and choose one coefficient nonzero as a polynomial in the current pair. At most $2m q$ choices of the pair kill that coefficient. Indeed a nonzero bivariate polynomial of total degree t has at most tq zeros, by counting roots in the second variable and using the first variable to bound the zeros of its leading coefficient. There are at most $m h^m$ words, so the total excluded size per step is at most $2m^2h^m q=q^{1+o(1)}$, since $m\log h=o(\ell)$. The pool bound in Sky becomes $q^2/8^j-q^{1+o(1)}$ after j steps of a group. This remains positive for $j\le h_0$.

Once the matrices are chosen, **any nonempty reduced word of length at most m** has nonzero discriminant. To see this, cyclically reduce by cancelling matching first and last letters, which conjugates in the projective group since each generator is an involution. This preserves nonvanishing of the discriminant, including under scalar multiplication. A nonempty reduced word cannot disappear in this process, since a two-letter word with matching letters is unreduced. A one-letter word has discriminant $-4\det U_i\ne0$.

## Graph balls

Consider the simple graph G of parabola secants used in Sky. Assign to each edge any one of the centers giving that edge. At any vertex the incident edge labels are distinct, since a center gives a matching.

Every ball of radius $R+1$ in G has at most one edge in addition to a spanning tree. Otherwise take a breadth-first tree and two distinct non-tree edges. Each non-tree edge gives a closed walk based at the root by following the tree to one endpoint, crossing that edge and returning by the tree. Each walk has length at most $2(R+1)+1$. Their projectivities fix the same point. Conjugating this point to infinity makes both representatives upper triangular. Hence their commutator has repeated eigenvalues. Its word is read by taking the two walks, then their reverses in the same order, with the convention for composing matrices chosen accordingly.

The total length is at most m. Every cancellation of two adjacent equal labels removes an immediate reversal of a graph edge, since edge labels are distinct at a vertex. The walk cannot cancel to the empty word. Indeed, forgetting all tree edges leaves the sequence of non-tree edges $e,f,e^{-1},f^{-1}$, which has no adjacent cancellation. This contradicts nonvanishing of the discriminant. The ball property persists for induced subgraphs since each of their balls is a subgraph of a ball of G. In particular deleting further vertices between color rounds causes no loss of the property.

## A finite random procedure on a tree

Fix a current degree bound $\Delta\ge \ell/16$. For all sufficiently large q we have $\Delta\ge R$ and $\Delta\ge4(A+1)$. Pad each vertex of the current graph with disjoint hanging trees until its degree is exactly $\Delta$ and each added vertex at distance at most R from the original graph has $\Delta-1$ children. The new leaves can stop at distance $R+1$. This creates no cycles. The original graph has at most q vertices. We will estimate probabilities only at original vertices.

In one trial each vertex independently chooses a birth round uniformly from $1,\ldots,\Delta$. Process rounds $1,\ldots,R$. Select a vertex born in the current round if no neighbor has already been selected and no neighbor has the same birth round. The selected set is independent. A vertex's status through round j depends only on birth times within distance j.

Consider a tree branch with $\Delta-1$ children at each interior vertex and with the parent of its root removed. With depth at least j the root's probability $p_j$ of being selected by round j satisfies
$$
 p_0=0,\qquad
 p_j=p_{j-1}+\frac1\Delta(1-p_{j-1}-1/\Delta)^{\Delta-1}.
$$
Indeed conditional on birth in round j the children were unaffected by this root in previous rounds. For each child its earlier selection and birth in round j are disjoint events. The descendant branches are independent. If the external parent instead remains present, is forced never to be selected and has a prescribed birth round, the root probability drops by at most $1/\Delta$, since only the event of that same birth round can change.

While $p_{j-1}<A/\Delta$ the increment is at least $2^{-4(A+1)}/\Delta$. Indeed
$$
 (1-(A+1)/\Delta)^{\Delta-1}\ge 2^{-4(A+1)}
$$
by splitting the exponent into at most $4(A+1)$ blocks of length at most $\lfloor\Delta/(2(A+1))\rfloor$. Each block contributes at least $1/2$ by Bernoulli's inequality. Thus $p_R\ge A/\Delta$. With the fixed, never-selected parent present, the probability of selection is at least $(A-1)/\Delta\ge A/(2\Delta)$.

## Halving the degree

Run $T=\lceil128\Delta/A\rceil$ independent trials and use one new color per trial. Give every original vertex selected in at least one trial the color of its earliest successful trial. This creates a proper partial coloring.

Fix an original vertex v. Of its neighbors all but at most two lie in mutually disjoint tree branches through depth R when v is deleted from its ball of radius $R+1$. Indeed a breadth-first tree of that ball has at most one additional edge, so discard the branches incident to this edge. Condition on the birth rounds of v in all trials. In a modified process force v never to be selected, still allowing its birth round to block ties. If v remains uncolored in the actual process, that process agrees with the modified one throughout, by induction over rounds. Thus we may bound the joint probability that v is uncolored and has many uncolored neighbors by the probability of the latter event alone in the modified process.

Conditional on these birth rounds the good branches are independent for the events at their first neighbors. Each such neighbor fails all the trials with probability at most
$$
 (1-A/(2\Delta))^T\le e^{-64}\le 2^{-64}.
$$
This estimate concerns the full graph restricted only by the forced behavior at v. Birth rounds outside the ball cannot affect the neighbors in R rounds. The probability that v remains uncolored with more than $\lfloor\Delta/2\rfloor$ uncolored original neighbors is therefore at most $2^\Delta(2^{-64})^{\Delta/2-2}$, by the union bound over subsets of neighbors and allowing for the two discarded branches. This holds after removing the conditioning. Its product with q is less than one for sufficiently large q because $q<2^{\ell+1}$ and $\Delta\ge\ell/16$. A choice exists leaving maximum degree at most $\lfloor\Delta/2\rfloor$.

Start at $\Delta=h$ and repeat on the uncolored induced graph, halving the bound until it falls below $\ell/16$. Then color greedily. The number of colors used is at most
$$
 256h/A+O(\log h)+\ell/16+1
 \ \le\ \ell/32+O(\log h)+\ell/16+1
 \ <\ k-\lceil\log_2(2r)\rceil
$$
for sufficiently large q. Here $h=r h_0\le A\ell/8192$.

Applying this to the induced graph of remaining vertices in Sky proves the required coloring. The rest of the placement works unchanged. The resulting even correction
$$
 \gamma(q)=2\bigl(h+1-2^{\lceil\log_2(2r)\rceil}-k+\lceil\log_2(2r)\rceil\bigr)
$$
is $\Omega((\log q)(\log\log q))$. This argument removes the outside coloring input. A complete Lean formalization of this strengthening is still pending.
