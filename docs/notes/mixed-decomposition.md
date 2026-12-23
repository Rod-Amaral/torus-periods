# Decomposition with other prime factors present

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $p$ be any prime, $r,s>0$ with $p\nmid rs$, and $a,k>0$. Work on a grid of width $rp^{a+k}$ and height $sp^n$. A cap here is an indexed family with no collinear triple of distinct indices. The convention gives two entries on the one-point grid. Coordinates are integers, with congruences taken at the stated dimensions.

## The local condition

For two points $A,B$ write $G_d(A,B)$ if some $0\le j<a$ satisfies
$$
p^j\mid X_B-X_A,\qquad p^{j+d+1}\nmid Y_B-Y_A.
$$
Here $Y$ is the actual height coordinate. In the [prime-power graph](conflict-pairs.md) it is $pz$. For different local columns the test says that the gain of $z$ is below $d$. It also makes sense if the two local columns coincide. A **separated** list satisfies $G_D$ for every distinct pair. Its heights are distinct modulo $p^{a+D}$.

Suppose a cap is partitioned into groups. Each group $i$ has a threshold $0\le c_i\le D$ and satisfies the following conditions.

* The column is fixed modulo $p^a$, and every lift of that column modulo $p^{a+k}$ occurs.
* Within the group, agreement of columns modulo $p^j$ implies agreement of heights modulo $p^{j+c_i+1}$ whenever $a\le j<a+k$.
* For three different groups, collinearity of their images on the $r$ by $s$ grid is invariant under the choice of members. It suffices that each group has a fixed image there.

The first two conditions are in [Group](../../proofs/Geometry/TorusFiveArborGroupGap.lean), the last in [Invariant](../../proofs/Geometry/TorusFiveArborGroupAnchor.lean). Two different groups may have the same local column.

## Two sufficient tests

**Independent choices.** For each group $i$, find a member $A$ such that for each other group $j$ with $c_j\ge c_i$ there is some member $B$ of $j$ with $G_{c_j}(A,B)$. Any such $B$ can be replaced by any other member of $j$. Thus all choices can be made independently. For a projected collinear triple, keep a point from a group with smallest threshold fixed. [Lift the line one digit at a time](../../proofs/Geometry/TorusFiveArborGroupLift.lean) into each of the other groups to contradict the original cap. This proves [compression](../../proofs/Geometry/TorusFiveArborGroupProject.lean).

**Conflicting pairs.** Choose one member of each group. Require separation at $D$. Mark a pair $i,j$ if both $G_{c_i}$ and $G_{c_j}$ fail on that pair. The [network theorem](../../proofs/Geometry/TorusFiveArborPivotNetwork.lean) permits these edges if there is no triangle and each edge $A,B$ satisfies one of the following tests for each third representative $C$.

* The first differing height digit of $A,B$ occurs no later than that of $A,C$.
* The columns of $A,B$ first differ at a digit $j<a$, numbered from zero, and $A,C$ agree in the first $j$ column digits.

The second condition is automatic for an edge across two different first column digits. The [proof with two fixed points](conflict-pairs.md) applies because a collinear triple in the full grid is exactly a collinear triple in both coprime components by the [Chinese remainder theorem](../../TorusCRT.lean). The more general [one-move theorem](../../proofs/Geometry/TorusFiveArborPivotProject.lean) only tests potential triples that are collinear in both projected components.

Under either test the selected representatives give a separated cap on $rp^a$ by $sp^{a+D}$. There is no lower bound on $n$ needed for this implication.

## The converse construction

Let $h_k=v_p(L(p^k))$. A separated cap of size $t$ on $rp^a$ by $sp^{a+D}$ can always be expanded to a cap of size $tp^k$ at width $rp^{a+k}$ and height $sp^{a+D+h_k}$ of the required form. With a [feasible graph](../../TorusFiveHeights.lean) $z$ for the tail, replace each point $(X,Y)$ by
$$
(X+rp^a u,\ Y+sp^{a+D}p z(u)),\qquad 0\le u<p^k .
$$
Each group keeps its image on $r$ by $s$. Three points in one group reduce to the tail. Three in different groups reduce to the original cap. For [exactly two groups](../../proofs/Geometry/TorusFiveArborGroupApart.lean), the within-group height difference gains more digits than an external difference can gain. See [the full construction](../../proofs/Geometry/TorusFiveArborGroupExpand.lean) and [the equivalence](../../proofs/Geometry/TorusFiveArborPivotPeriod.lean).

## Consequence for the least period

Write $f_a(r)=v_p(L(rp^a))$. The [amplification test](../../TorusAmplify.lean) uses the construction and finite test of [Henriksson](https://zenodo.org/records/24969680/files/Torus-Periods.pdf). For each divisor $s$ of the known period $P(r)$, seek a separated cap on $rp^a$ by $sp^{a+D}$ of size $p^a\tau(r,s)$.

Equivalently, for each such $s$ one can produce a cap in the grouped form above with $p^a\tau(r,s)$ groups of size $p^k$, for **some** $k>0,n$ that may depend on $s$. In either case
$$
2r\le p^D,\qquad f_a(r)\le a+D,\qquad
f_{a+k}(r)\le a+D+h_k\quad(k\ge1).
$$
The first bound uses the distinct heights at $s=P(r)$. The others follow from amplification and expansion. See [the independent version](../../proofs/Geometry/TorusFiveArborGroupPeriod.lean) and [the version with conflicts](../../proofs/Geometry/TorusFiveArborPivotPeriod.lean). The [labeling theorem](pack-labels.md) gives an arithmetic way to achieve separation starting from an existing cap.

The assumption on the grouped caps matters. We do not know that every optimal exponent can be reached with this structure.

The [majority theorem](majority-lines.md) also counts possible lifts through one fixed point. This allows some triangles of conflicts to be resolved.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
