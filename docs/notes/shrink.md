# A fixed height-to-width ratio for the ternary period test

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $L(N)$ for the least positive period of the no-three-in-line maximum as the height runs from one onward. Write $N=3^A$ with $A\ge4$.

## An equivalent problem on a rectangle of height $81N$

**Theorem.** $L(N)=3N^2$ if and only if one can place one point $(x,w(x))$ in every column of the $N$ by $81N$ torus, with no collinear triple and with the following three conditions.

| When the input columns agree modulo | Their heights must agree modulo |
| --- | --- |
| $N/27$ | 3 |
| $N/9$ | 9 |
| $N/3$ | 27 |

See [fixed_ratio](../../proofs/Growth/TorusFiveShrinkAll.lean) and [the local rule](../../proofs/Growth/TorusFiveShrinkLips.lean). Heights may be represented by arbitrary integers. All three tests are invariant under adding a multiple of $81N$. The rule is internal to each set of 81 columns of the form $r+(N/81)j$ for $0\le j<81$. The check for collinear triples still involves the entire graph.

At $N=3^{10}=59\,049$ the original candidate height is $10\,460\,353\,203$. The equivalent problem uses height $4\,782\,969$. This is a geometric reduction of the search space. It does not give a feasible exhaustive algorithm for large widths.

## Proof

The [compatible graph criterion](two-digit-threshold.md) and [lower bound](digit-delay.md) translate equality into the existence of a compatible $z$ with no collinear triple on the graph $(x,3z(x))$ at height $3N^2$. By [the last four positions](last-four.md),
$$
z(x)=z(0)+3^{A-4}w(x).
$$
Translate the graph vertically and divide the common factor $3^{A-3}$ out of the heights and the height modulus. The new height is $3^{A+4}=81N$.

Collinearity is equivalent on the two grids for these points. One direction follows by multiplying the vertical component of a line direction. For the other, lift the two differences from a common point to integer multiples of one direction. The two vertical differences are divisible by the scaling factor. Divide both, preserving the zero integer determinant, then express the two resulting integer vectors as multiples of a common vector. This uses exact integer lifts. See [scale_columns](../../proofs/Growth/TorusFiveShrinkLines.lean).

Compatibility implies all three tests by cancellation of $3^{A-4}$. Conversely, extend $w$ periodically with period $N$ and multiply by $3^{A-4}$ to form $z$. Input congruences at exponents at most $A-4$ hold automatically on outputs. Exponents $A-3,A-2,A-1$ are exactly the three tests. At higher exponents the two inputs agree modulo $N$, so their outputs coincide. This proves the equivalence.

## A necessary test at height $27N$

For $A\ge6$, equality also requires a set of at least $26N/27$ points on the $N$ by $27N$ torus with no collinear triple, in distinct columns. Indeed, the [sparse digit theorem](sparse-digit.md) with $D=A-4$ gives agreement modulo $3^{A-3}$ for $z$ on at least this many inputs. Discard the exceptions and divide out the extra factor of three. See [twenty_six](../../proofs/Growth/TorusFiveShrinkPart.lean).

In particular, if this rectangle has no set of $26N/27$ points with no collinear triple, then **every period is a multiple of $9N^2$**. See [must_grow](../../proofs/Growth/TorusFiveShrinkMissing.lean). This last implication is conditional.

Lean code is licensed under MIT. Notes are licensed under CC BY 4.0.
