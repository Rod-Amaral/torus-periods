# Counting all maximum configurations at the first full binary height

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $A\ge2$ and $N=2^A$. Use the torus of width $N$ and height $N^2/2$, the first height at which the maximum reaches $2N$ points. A line is the image of an integer lattice line. The [Lean counting theorem](../../proofs/Factors/TorusFiveShapeSets.lean) gives exactly
$$
\boxed{2^{7N/2-6}}
$$
sets of $2N$ grid points with no three on a line. Each set is counted once. Coordinates are fixed, so translates are counted separately when they give different subsets.

| Width | Height | Points per set | Number of sets |
| ---: | ---: | ---: | ---: |
| 4 | 8 | 8 | 256 |
| 8 | 32 | 16 | 4,194,304 |
| 16 | 128 | 32 | 1,125,899,906,842,624 |
| 32 | 512 | 64 | $2^{106}$ |

## A recipe without any rejection tests

Choose two independent arrays $Z_0,Z_1$ of length $N$ by the rule below. In column $x$ put points at heights $2Z_0(x)$ and $1+2Z_1(x)$.

* **Four entries.** Choose any $u,v$ in $\{0,1,2,3\}$. For $x=0,1,2,3$ set
  $$Z(x)=u+(v-u)x+2\lfloor x/2\rfloor\pmod4.$$
  Use the representative between zero and three.
* **Eight or more entries.** Choose $s_0,s_1$ in $\{0,1,2,3\}$ with opposite parities. Independently generate two arrays $U,V$ of half the length by the same rule. Set
  $$Z(2x)=s_0+4U(x),\qquad Z(2x+1)=s_1+4V(x).$$

Every assignment succeeds. Different choices give different sets and the recipe generates every maximum set. Choosing uniformly at each step therefore samples a uniform maximum set.

## Recovering the two arrays

The [parity theorem](../../proofs/Factors/TorusFiveBinaryParity.lean) gives both height parities in every column. As there are $2N$ points, there is exactly one of each. The [shear argument](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusShear.lean) says that a change of column preserving its first $j$ binary digits can be matched while retaining $j+1$ height digits. Hence each $Z$ preserves congruences modulo powers of two. Each graph $(x,2Z(x))$ contains no collinear triple.

Conversely, any two such graphs give a maximum set. For a triple involving both height parities, the pair of the same parity has horizontal difference of exact order $j<A$ at two and vertical difference divisible by $2^{j+1}$. A difference to the third point has odd vertical component. For integer lifts of these differences the two products in the determinant have different orders at two, so the determinant cannot vanish. See [the construction](../../proofs/Factors/TorusFiveShapeCells.lean), [uniqueness](../../proofs/Factors/TorusFiveShapeSlots.lean), [extraction](../../proofs/Factors/TorusFiveShapeExtract.lean) and [the bijection](../../proofs/Factors/TorusFiveShapeSets.lean). The subtype of finite sets uses exactly the set conditions in [HasSet](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusSets.lean).

## Recovering the recursion

For $A\ge4$, [binary rigidity](three-binary.md) forces the two parities of $x$ to have opposite $Z$ parities. For $A=3$ we [reduce to the eight-column obstruction](../../proofs/Factors/TorusFiveShapeEight.lean) previously used at width 24. If $Z$ were constant modulo two, remove the common bit and divide its differences by two. This gives a graph on the $8$ by $8$ torus. Subtract the affine function passing through the first two values. The normalized graph and its reflection satisfy the hypotheses ruled out by [the finite argument](../../proofs/Factors/TorusFiveTwentyFourFlat.lean).

In either case $Z$ has opposite parities on the two halves. From a fixed anchor, all $N/2$ points in the opposite half already use up the $N/2$ possible odd slopes. No same-parity pair can therefore have the same order at two for its horizontal and $Z$ differences. Since $Z$ preserves congruences, each difference gains at least one power of two within a parity. This makes $Z$ constant modulo four on each half. After dividing the horizontal differences by two and the vertical differences by four, each half gives a graph of the same kind at half the width. This is the [descent](../../proofs/Factors/TorusFiveShapeDrop.lean).

In terms of distances, whenever $v_2(y-x)=j\le A-3$, we get
$$
v_2(Z(y)-Z(x))=2j.
$$
This [rule](../../proofs/Factors/TorusFiveShapeMetric.lean) determines the first varying bit up to the final four-column groups.

The reverse construction uses the same divisibility for a pair in one half. Its vertical difference in $2Z$ has at least two more factors of two than its horizontal difference, whereas a difference to a point of the other half has vertical order exactly one. This excludes every mixed triple. Within one half we divide the two coordinate differences by two and four respectively. This gives [the converse](../../proofs/Factors/TorusFiveShapeJoin.lean) and [the exact equivalence](../../proofs/Factors/TorusFiveShapeEquiv.lean).

For $N=4$ the line through columns zero and one would forbid the value $u+(v-u)x$ modulo four in either remaining column. The parity there is forced, leaving precisely the value two away from the forbidden one. A [four-column determinant check](../../proofs/Factors/TorusFiveShapeFour.lean) proves sufficiency.

## Counting

For one parity let $C_A$ count the arrays. The [recursion](../../proofs/Factors/TorusFiveShapeCount.lean) is
$$
C_2=16,\qquad C_{A+1}=8C_A^2,\qquad C_A=2^{7\cdot 2^{A-2}-3}.
$$
The two independent parities give $C_A^2$ sets. The width-two case, outside the count above, has a single full set on the $2$ by $2$ grid.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
