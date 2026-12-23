# Projections at three different primes

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

For odd primes $c<q<p$, consider the smaller candidate from [Three odd primes](odd-triples.md). More generally assume $q\ge43$, $q\ge T(2c)$ with $T$ from [the parabola argument](parabola-reflections.md), and a configuration with $2cqp$ points and no collinear triple at width $cqp$ and height $c^e(qp)^2$. Write $x_s,y_s$ for the two coordinates modulo $s$. Call $y_s$ an $s$-label.

If
$$
p+2\left\lfloor c^e/p\right\rfloor<4q,
$$
the $q$-label of each point determines **both** $x_c$ and $y_c$. These are [Stage.disjoint](../../proofs/Growth/TorusFiveCrossRows.lean) and [Stage.still](../../proofs/Growth/TorusFiveCrossStill.lean). The strict inequality follows whenever $4c^2\le q$, $p\le3q$ and $c^e<c^2q$. In particular this covers the smaller candidate at $c=3$ under the extra lower bound on $q$.

## How to project a full configuration

For a product of two torus components of relatively prime orders, fix a slope $t$ in one component. Select every point satisfying $x_s-t y_s=w$, where $s$ is that component's width. The projection to the remaining component still has no collinear triple because the selected points already lie on a line in the component being discarded. At fixed $t$ there are $s$ choices for $w$. Equality in the original size bound forces equality on every part. See [full](../../proofs/Growth/TorusFiveCrossSelect.lean).

A consequence in the same setting with widths $c,r$, where $c$ is odd prime and its height is $c^{k+1}$, is the [divisibility obstruction](../../proofs/Growth/TorusFiveCrossBlock.lean). Two different points with identical $x_c$ and $y_{c^k}$ must satisfy
$$
\gcd(r,\Delta y)\nmid\Delta x.
$$
Otherwise a slope in the component of width $r$ puts both in a single projection, contradicting the vertical restriction at $c$.

## Counting labels

At a fixed $x_c$ the full configuration on the two remaining components has two $q$-labels. Each gives $q$ groups parametrized by $x_q$. Within each such group the $p$-label is fixed and $x_p$ runs through the whole field. The $2q$ groups have distinct $p$-labels. This uses the rigidity of the two-prime configuration. See [Stage](../../proofs/Growth/TorusFiveCrossStage.lean) and [how to choose points](../../proofs/Growth/TorusFiveCrossMotion.lean).

Suppose a $q$-label occurs at two different values of $x_c$. At the first one, among the $q$ groups with this $q$-label, different groups have disjoint sets of heights modulo $c^e$. Indeed their $p$-labels differ, so any two chosen points fit into a single projection along a slope at $p$. One can also choose a point at the second $x_c$ with the same $q$-label in that projection. The earlier repeated-label restriction now applies with $q$ in place of $p$. See [Stage.wide](../../proofs/Growth/TorusFiveCrossWide.lean).

Each group whose $p$-label occurs at another $x_c$ uses $p$ different heights modulo $c^e$ by the same restriction at $p$. This leaves at least $q-\lfloor c^e/p\rfloor$ labels exclusive to the first $x_c$, and just as many exclusive to the second. A third $x_c$ requires another $2q$ labels. There are only $p$ labels available. This proves the claimed constraint on $x_c$ by [counting exclusive labels](../../proofs/Growth/TorusFiveCrossCost.lean).

Finally, if $y_c$ varied within a group, projection at $q$ would force its repeated $p$-label into every $x_c$. Taking slopes zero and one there forces the same $q$-label in two columns, already excluded. If $y_c$ varies between groups at a common $q$-label, hold $x_p$ fixed and project at $p$ to get the same contradiction. See [the first step](../../proofs/Growth/TorusFiveCrossLock.lean) and [the final projection](../../proofs/Growth/TorusFiveCrossStill.lean).

[Text license](../../paper/LICENSE.md) · [Code license](../../LICENSE)
