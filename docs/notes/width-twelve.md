# Why the least period at width 12 is 432

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $\tau(m,n)$ be the largest size of a set of distinct points with no three on one wraparound line of the $m$ by $n$ torus. Write $L(m)$ for its least positive period in $n$, starting at height one.

**Theorem.** For every positive integer $M$, the equality $\tau(12,n+M)=\tau(12,n)$ holds for every $n\ge1$ exactly when $432\mid M$. See [the final Lean statement](../../proofs/Factors/TorusFiveTwelveExact.lean).

A column holds at most two points. The key distinction is that all 24 points fit at height 144, while 24 points cannot fit at height 72. This one obstruction forces both prime exponents of the period.

## Getting from the two heights to a period

The [amplification criterion](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusAmplify.lean) tests each prime separately. The explicit periods at widths 3 and 4 are 9 and 8.

* For the exponent of 2 test whether $\tau(12,2^b s)=4\tau(3,s)$ for all $s=1,3,9$. At $b=4$ the first two targets are 8 and 16. The product construction reaches both, using the full eight-point set on the 4 by 8 torus and at most four labels. At $s=9$ the target is 24. Take the twelve points below and another twelve obtained by adding one to each vertical coordinate.

$$
\begin{gathered}
(0,108),(4,90),(8,120),(9,30),(1,42),(5,12),\\
(6,60),(10,66),(2,24),(3,30),(7,114),(11,60).
\end{gathered}
$$

* For the exponent of 3 test whether $\tau(12,3^b s)=3\tau(4,s)$ for all $s=1,2,4,8$. At $b=3$ the product construction has nine labels, enough for every target since $\tau(4,s)\le8$.

Stepping down by one in the first test at $s=9$, or in the second at $s=8$, would force $\tau(12,72)=24$. The impossibility proved below gives $L(12)=2^4 3^3=432$. The [upper bounds and least-period calculation](../../proofs/Factors/TorusFiveTwelveCaps.lean) also verify the 24-point witness.

## A hypothetical 24-point set at height 72

By the Chinese remainder theorem a triple lies on a line exactly when it does so on **both** the 4 by 8 and 3 by 9 components. For a point $(x,y)$ use the coordinates

$$
X=x\bmod4,\quad s=y\bmod2,\quad Y=\lfloor y/2\rfloor\bmod4,
\qquad r=x\bmod3,\quad z=y\bmod3,\quad h=\lfloor y/3\rfloor\bmod3.
$$

Fix $r$. In the 3 by 9 component the points are on a vertical line, so in the 4 by 8 component there are at most eight points. Equality must hold for each $r$. Similarly each class $x-cy\bmod4$ has six points and projects to a six-point set in the 3 by 9 component with no collinear triple. By the [width-six lemma](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusFiveSixLift.lean), these six images have distinct pairs $(r,z)$.

Consequently two points with the same $r$ and opposite parities $s$ have different $z$. Their vertical difference is invertible modulo four, so some $c$ puts them in the same class $x-cy\bmod4$. See [the two partitions](../../proofs/Factors/TorusFiveTwelveSlices.lean).

### Six graphs on four positions

For each $r$ both parities occur. Otherwise stripping the common parity gives eight points on a 4 by 4 torus, contradicting the lower bound for full sets. The [row-matching lemma](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusTreeSelect.lean) supplies a point of each parity for every $X$. Within a parity the $Y$ values at $X$ and $X+2$ agree modulo two.

For fixed $r,s$ the four points have the form

$$
Y=tX+b+Q(X)\pmod4,\qquad
(Q(0),Q(1),Q(2),Q(3))=(0,0,2,2).
$$

Indeed $Y(0),Y(1)$ fix the affine function $tX+b$. The two remaining values have the required parity and must avoid this function, since three hits give a line in the 4 by 8 component. See [the shape argument](../../proofs/Factors/TorusFiveTwelveGraphs.lean) and [the extraction](../../proofs/Factors/TorusFiveTwelveExtract.lean).

At $r=0$ the two parities use disjoint nonempty sets of $z$ values. There are only three possible values, so at least one of the two graphs has constant $z$. Fix this parity for the rest of the proof.

### A finite geometry over the four residues

Call $Y=aX+d$ a test line. It lifts to a line in the 4 by 8 component at the chosen parity. The following facts use only the sixteen possible graphs above and the sixteen possible test lines.

1. A test line meeting a graph meets it at least twice.
2. Through any specified point of the four-by-four grid there is a test line meeting a specified graph.
3. Given three graphs, either one test line meets all three, or one graph has the following property. For every pair of its positions there is a test line through both positions meeting at least one other graph.

Subtracting the affine part of the first graph preserves incidences. This leaves $16^2=256$ ordered cases for the third fact. [Lean checks these small statements directly](../../proofs/Factors/TorusFiveTwelveProfiles.lean).

Each point of the other two graphs now shares a test line with a pair from the first graph, by facts 1 and 2. That pair has equal $(r,z)$. If the third point had a different $z$, its vertical difference from the pair would be a unit modulo nine, giving a line in the 3 by 9 component as well. Thus **all three graphs have the same $z$**. With $z$ fixed, a line on the small plane with coordinates $(r,h)$ lifts to a line on the 3 by 9 component.

* In the first case of fact 3, at least six points lie on one test line. Their $(r,h)$ images would have to form a set with no collinear triple in the 3 by 3 plane, where the maximum is four.
* In the other case, among the four positions of the specified graph two have the same $h$. A test line through that pair meets another graph. Two coincident $(r,h)$ images and any third image lie on a line in the small plane, again giving a forbidden triple.

This proves the impossibility. See [the constant-residue argument](../../proofs/Factors/TorusFiveTwelveMono.lean) and [the final count](../../proofs/Factors/TorusFiveTwelveImpossible.lean).

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean proofs are under the [MIT license](../../LICENSE).
