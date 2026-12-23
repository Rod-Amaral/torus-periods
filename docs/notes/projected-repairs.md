# Independent repairs using projections of the final digits

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> For the later criterion without a decomposition assumption, see [Choosing the last digit](ternary-extension.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

We can test a class of simultaneous repairs by solving separate problems on at most $p$ points each. The number of groups being changed is unrestricted. A projection argument determines which directions must be preserved. In a group of three, a cube root of unity can prevent a swap.

## The exact decomposition

Use the [last digit notation](switch-directions.md) for a feasible graph on $p^{a+1}$ by $p^{a+d+2}$, $d>0$. Subtract $p^d qx$ from the output $z(x)$ so that the requested missing direction $q$ becomes zero. Keep all digits below the last one fixed. Inputs with the same $x\bmod p^a$ and $z(x)\bmod p^{a+d}$ form a bundle. Inside it, let $X$ and $Y$ be the final input and output digits, in $\mathbb F_p$.

An integer $S$ gives a lower line if
$$
z(i)-p^d S i\pmod{p^{a+d}}
$$
is constant along it. At a bundle the external directions $E$ are the residues of slopes $S$ with such a line through the bundle and another input class modulo $p^a$. Mark a direction **active** when a single such line meets at least three input classes including this one. Denote the active directions by $D\subseteq E$.

For a proposed new final digit $W$, a projection at slope $s$ records the set of values of $W-sX$ in that bundle. Consider repairs that preserve the projections at active directions. The [exact criterion](../../proofs/Lifts/TorusFiveArborViewBoard.lean) for a feasible repair missing zero within this class is that zero occurs nowhere externally, and every bundle admits its own function $W$ with the following properties.

* The values $W$ are distinct. No three of the points $(X,W)$ lie on one ordinary affine line over the field.
* For every $s\in E$ the values $W-sX$ are distinct.
* For every $s\in D$ the set of values of $W-sX$ equals the original set of values of $Y-sX$.

The [formal condition](../../proofs/Lifts/TorusFiveArborViewAxis.lean) for the last item uses inclusion in the old set. Both projections are injective, so their sizes agree. Each direction may use a different permutation of the points. The active projections are a sufficient way to handle interactions between bundles. Arbitrary successful repairs might change them.

**Why the pieces fit together.** The [affine reduction](../../proofs/Lifts/TorusFiveArborSwapAffine.lean) restricts any new line to an equation with some slope $S$ as above through one more digit. [Separate the cases](../../proofs/Lifts/TorusFiveArborViewSplit.lean) by how many input classes the line meets. Within one class, its points must be in the same bundle, where the line is forbidden. When it meets two classes, a pair on it in one bundle would have an external direction, also forbidden. If three classes occur, the direction is active in each. Preserving its projection supplies an original point on the very same line from each class. [That contradicts feasibility](../../proofs/Lifts/TorusFiveArborViewEcho.lean). The [assembly proof](../../proofs/Lifts/TorusFiveArborViewPatch.lean) chooses one solution consistently on each bundle.

A [rigidity bound](../../proofs/Lifts/TorusFiveArborViewRigid.lean) limits the changes. If a digit moves, **at least $|D|+1$ digits in its bundle must move**. For each active slope, another old point must supply the changed intercept. It too must move or the intercept would repeat. Two slopes cannot use the same old point, since a pair determines only one slope.

## Sufficient arithmetic rules

At each bundle of size $b$ one can independently use any of the following [checked options](../../proofs/Lifts/TorusFiveArborViewTreat.lean).

1. If all $Y$ are already distinct, leave this bundle alone.
2. If $D$ is empty and $|E\cup\{0\}|\binom b2<p$, take $W=X(X+c)$. Every pair forbids at most one $c$ per unwanted slope since its slope is $X_i+X_j+c$. A [parabola](../../proofs/Lifts/TorusFiveArborViewConic.lean) rules out internal triples.
3. If $p>5$, $p\equiv2\bmod3$, $b\le3$ and $|E|\le1$, a repair always exists in this bundle, provided zero is absent externally. When $E$ is empty use the previous rule. For one direction $s$, a swap of two values of $Y-sX$ suffices whenever $Y$ has a repetition.

Together with the external test, these rules give [a missing direction](../../proofs/Lifts/TorusFiveArborViewTreat.lean), hence a [repeatable graph](repeat-directions.md). The bound on the number of exceptions has been replaced by local conditions on their shape.

## Why three points can fail

Suppose two outputs agree and a single nonzero projection slope $s$ is protected. Translate and scale so that the successive inputs are $0,1,r$ and the outputs are $0,0,r+u$, with slope $s$ normalized to $1$. Thus the protected intercepts are $0,-1,u$. The original conditions give $r\ne0,1$, $u\ne0,-1$ and $r+u\ne0$. The three swaps yield the following output triples.

$$
(-1,1,r+u),\qquad (u,0,r),\qquad (0,1+u,r-1).
$$

For $p\ge5$ a [complete calculation](../../proofs/Lifts/TorusFiveArborViewCube.lean) shows that a permutation producing distinct, noncollinear outputs exists exactly when some swap does. Failure occurs precisely in the following cases.

* $u=r-1$ and $r^2-r+1=0$.
* $p=5$ and either $u=r,\ r^2+1=0$ or $u=r-2,\ (r-1)^2+1=0$.

In the first case $-r$ is a nontrivial cube root of unity. This is impossible for $p\equiv2\bmod3$. The checked examples $(p,r,u)=(7,3,2)$ and $(5,2,2)$ show both kinds of failure for the local permutation problem. They do not prove a global obstruction to a different repair.

The proof [checks the individual swaps](../../proofs/Lifts/TorusFiveArborViewFlip.lean), [combines the failed equations](../../proofs/Lifts/TorusFiveArborViewHex.lean), and [returns to the original coordinates](../../proofs/Lifts/TorusFiveArborViewChoose.lean). All [86 named results](../../proofs/Lifts/TorusFiveArborViewReview.lean) passed targeted Lean checks and reported only standard axioms.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
