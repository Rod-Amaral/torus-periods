# Detecting common labels from tangent lines

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

> **Scope.** The construction assumes the packing conditions stated below.

This local work follows v1.5.0.

Let $2<q<p$ be primes, $d+3\le p+1$, and take a cap of at least $q(p+1)-d$ points on the $qp$ by $q^k p$ torus. Regard the projection of each point to the $p$-plane as a label. For a fixed column $x$ and fixed first height digit $r$ in the $q$-component, let $A_{x,r}$ be the set of its labels. For any two different columns $x,y$ put $n=|A_{x,r}\triangle A_{y,r}|$. The [projection bound](../../proofs/Orbit/TorusFiveArborOrbitRayTomography.lean) is
$$
n(p+2-n)\le q(p+1)(d+2).
$$
It applies without a conic or a hypothesis of small fixed deficit.

## What this buys

Put $C=\lfloor d/2\rfloor+(q-1)q^2(d+2)$. At least one of the following must hold.

* At least $p+1-C$ labels occur in every column.
* Some height digit $r$ has at least $(p+2-2d-2q(d+2))/2$ points in **each** column.

This is conditional progress on the uncolored transfer. The [first case](../../proofs/Orbit/TorusFiveArborOrbitRayShare.lean) gives a genuine full labeled packing on the $q$ by $q^k$ component. For example, when $q=3$, $C=\lfloor d/2\rfloor+18(d+2)$, so the loss is linear in $d$. In the range of the project's linear mixed-prime theorem, suppose also that $q^{\lceil\log_q(p+1)\rceil-1}+C<p+1$. Then either the cap maximum reaches the full $q(p+1)$ or every cap within $d$ of it has a concentrated digit. See the [height application](../../proofs/Orbit/TorusFiveArborOrbitRayShade.lean). The second case remains to be resolved.

The same counting argument applies to a subset of the indices with a common height prefix. Use the same lower size bound for this subset, and take $r$ to be the next digit. See the [panel hypotheses](../../proofs/Orbit/TorusFiveArborOrbitRayPanel.lean).

## Proof

A section $x'-cr'=x-cr$ projects to an arc in the $p$-plane of size at most $p+1$. Fix a line $L$ of that plane. Let $N_{c,x}(L)$ count the indices on this section with projection on $L$, and let $n_x(L)$ count those from the cell $(x,r)$. Every point off row $r$ lies on one section through $(x,r)$ as $c$ varies, and those in the cell itself lie on all $q$. Therefore
$$
\sum_c (N_{c,x}(L)-N_{c,y}(L))=q(n_x(L)-n_y(L)).
$$
The [identity](../../proofs/Orbit/TorusFiveArborOrbitRayBeams.lean) without restriction to $L$ also shows the two cell sizes differ by at most $d$. If $L$ meets the symmetric difference in exactly one point, its right-hand side is odd. At least one of the $2q$ section arcs therefore has exactly one point on $L$. This is the [parity step](../../proofs/Orbit/TorusFiveArborOrbitRayParity.lean).

A set of $n$ plane points has at least $n(p+2-n)$ lines meeting it once. Each point has $p+1$ directions, at most $n-1$ of which can be occupied by another point. For an arc this [count](../../proofs/Orbit/TorusFiveArborOrbitRaySingles.lean) is exact. For each slope $c$ the two disjoint sections have sum of deficits at most $d$, so they supply at most $(p+1)(d+2)$ singletons in total. This proves the bound.

Either $n\le2q(d+2)$ or $n\ge p+2-2q(d+2)$. In the latter case the two cell sizes sum to at least $n$, and every other column's cell differs by at most $d$ from either. This forces the stated concentration. Otherwise, summing over the $q$ digits gives pairwise column differences of at most $2q^2(d+2)$ in symmetric difference. For one reference column $B$ and another column $B'$ use
$$
2|B\setminus B'|+|B'|=|B|+|B\triangle B'|.
$$
Sum over all other columns and use the total size bound and $|B|\le p+1$ to obtain the claimed common labels.

The [targeted axiom audit](../../checks/targeted/orbit-ray-parity-axioms.txt) covers 39 named results across ten incrementally checked Lean modules. The simple least-period formula is still open.
