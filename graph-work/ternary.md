# The exact least period at width 27

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

At width 27, the maximum size of a set of grid points with no three on a wraparound line repeats every **2,187** heights, starting at height one. No smaller positive shift works. This supplement to [v1.2.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.2.0) includes the [mixed-width bounds](mixed-widths.md) and a separate ternary construction. No priority claim is made.

## A small example

Index a table $f$ from zero through eight.

| $u$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $f(u)$ | 0 | 36 | 18 | 75 | 9 | 57 | 21 | 24 | 3 |

Write $x=u+9k$ with $0\le x<27$ and $0\le u<9$. For each $x$ put two points on the grid, one for each $t\in\{0,1\}$, at

$$
(x,\ t+3f(u)+729(k^2\bmod 3)).
$$

The [point list](../output/width27.csv) has 54 entries. Run `node graph-work/check-27.mjs` to check the table, the point list and all 108 maximal line directions. A full grid configuration at height $3^7$ suffices for periodicity by [the prime-power equivalence](../TorusTransfer.lean). The [lower bound for repeated odd primes](../TorusOddPowers.lean) forces every period at width $3^3$ to be divisible by $3^7$. The Lean proof also gives a way to reuse the table at larger widths.

## Why the same table works at every power of three

Given $a\ge1$, let $N(a)=\lfloor5a/2\rfloor-1$. Split the $a$ ternary input digits into pairs starting at the least significant digit. Replace each pair $u$ by $f(u)$ and advance **five** output digits. For a final unpaired digit $k$ use $k^2$ modulo three. Only $N(a)$ digits matter, since the table values fit in four digits. Denote the resulting output by $F_a$. At width $3^a$ use the points $(x,t+3F_a(x))$ at height $3^{N(a)+1}$.

The [certificate](../TorusSmallBlock.lean) has two finite tests. For distinct inputs $i,j$, put $q=\gcd(9,j-i)$. Then $q$ divides $f(j)-f(i)$ and $27q$ does not. Thus the output difference has between zero and two more factors of three than the input difference. For $i<j<k$, put $v=f(j)-f(i)$, $w=f(k)-f(i)$ and $d=\gcd(81,v,w)$. The test checks

$$
9d\mid81(j-i),\qquad 9d\mid81(k-i),\qquad
9d\nmid (j-i)w-(k-i)v.
$$

Changing the horizontal differences by multiples of nine and the vertical differences by multiples of 81 leaves this determinant unchanged modulo $9d$. Consequently no lifts of three different pairs can lie on one line. The Lean kernel checks all 36 pairs and 84 triples directly.

For three points with the same label, cancel the common vertical factor three. Three different low input pairs are excluded by the determinant test. When exactly two pairs agree, the difference within the repeated pair has at least three extra factors of three vertically. The other difference has at most two. The two products in a zero determinant would therefore have different orders. When all three agree, divide out nine horizontally and $3^5$ vertically and repeat. For one remaining digit the parabola over the field of three elements has no three collinear points.

For two equal labels and a third distinct one, the pair with the common label has at least one more factor of three in its vertical difference than in its horizontal difference. The other vertical difference is a unit. The same determinant argument applies. The [lifting lemmas](../TorusSmallLift.lean) and [graph proof](../TorusSmallGraph.lean) handle integer lifts and all input lengths. They allow extra labels when the width has another factor coprime to three.

[The resulting period theorem](../TorusShortCubes.lean) says $3^{\lfloor5a/2\rfloor}$ is a period at width $3^a$. At $a=3$ this attains the lower bound. For $a>3$ this argument leaves minimality open. See [the classification for every prime cube](all-prime-cubes.md) for the exceptional case at width 125.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../LICENSE).
