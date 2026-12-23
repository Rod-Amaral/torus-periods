# Reading a line from its first varying digit

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

A cap is a set of points with no three on the reduction of one integer line. For an odd prime $p$, the largest cap on $p$ by $p^b$ has $p+1$ points when $b=1$ and $2p$ when $b\ge2$ by [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2). Here we describe the structure of every cap larger than the first bound.

## The line test

For each of three points, read its $b$ base-$p$ height digits, units first. If all height strings agree, the three points lie on one horizontal line. Otherwise take the first position $d$ where the three digits are not all the same. Put $c_i$ for the column and $u_i$ for digit $d$. The three points are collinear exactly when
$$
(c_2-c_1)(u_3-u_1)-(c_3-c_1)(u_2-u_1)=0\pmod p .
$$
This test works at two as well. See [the Lean proof](../../proofs/Factors/TorusFiveDigitTest.lean).

To prove the test, remove the common prefix and divide the remaining heights by $p^d$. [Division preserves collinearity in both directions](../../proofs/Factors/TorusFiveDigitCut.lean). A cyclic subgroup intersected with the coordinate subgroup where the second coordinate is divisible by $p^d$ is still cyclic, and the division identifies that subgroup of coordinates with the smaller grid. Lifting a line amounts to multiplying its vertical step by $p^d$.

One direction now follows by projecting the smaller grid to the field plane. For the other, since some two $u_i$ differ, zero determinant means that all three columns equal $c+t u_i$ for fixed $c,t$ in the field. The line with step $(t,1)$ reaches all three points at their actual reduced heights. Higher digits therefore impose no more conditions. See [the slope argument](../../proofs/Factors/TorusFiveDigitTilt.lean). For dimensions $mp$ and $np^b$ with $p$ coprime to $mn$, this test needs to be applied only to triples collinear after projection to $m$ by $n$, by the Chinese remainder theorem.

## The classification

Consider $k>p+1$ indexed points on $p$ by $p^b$, with $p$ odd. They form a cap if and only if there are an integer $0\le d\le b-2$ and two different digits $u,v$ with all these properties.

1. Their first $d$ height digits agree.
2. Digit $d$ is always $u$ or $v$. Each of these two groups uses each column at most once.
3. Within each group, removing the first $d+1$ height digits gives a cap on $p$ by $p^{b-d-1}$.

[Lean proves the equivalence](../../proofs/Factors/TorusFiveDigitClass.lean). At $k=2p$ each group uses **every** column exactly once. For example, on $5$ by $125$, any cap of seven or more points separates into two groups at the first or the second digit. A ten-point cap must have five points in each group.

For necessity take the first varying digit, which exists since a horizontal line holds at most two points of a cap. It cannot be the last one because removal of the preceding digits would give more than $p+1$ points in the field plane. A repeated pair $(c_i,u_i)$ would give a collinear triple with any point of a different digit. Thus the projected points are distinct, and the line test rules out every nonhorizontal triple. The [horizontal-lines theorem](horizontal.md) puts more than $p+1$ such points on at most two rows. This proves the first two conditions by [the two-row argument](../../proofs/Factors/TorusFiveDigitRows.lean) and [the depth bound](../../proofs/Factors/TorusFiveDigitFork.lean). The third follows by division.

Conversely, any triple meeting both groups has a pair with equal digit but different columns. Its determinant is nonzero. Any triple lying inside one group is excluded by condition 3. See [the reconstruction](../../proofs/Factors/TorusFiveDigitSplit.lean).

The classification applies inside a composite grid whenever the other projection lies on one line. It gives local information. Different lines may split at different positions.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
