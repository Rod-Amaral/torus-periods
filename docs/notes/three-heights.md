# All full heights at three times a power of two

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $N=2^A$, $A\ge1$. The torus has width $3N$ and positive integer height $n$. We ask when one can place $6N$ distinct points with no three on an integer line reduced to this torus. This is the maximum possible size because each column holds at most two points.

## Two starting heights

The [complete height theorem](../../proofs/Factors/TorusFiveTritHeights.lean) gives
$$
\boxed{\quad \tau(3N,n)=6N \quad\Longleftrightarrow\quad
9N^2\mid n\quad\text{or}\quad 27N^2/2\mid n.\quad}
$$
In the Lean statement the left side is phrased directly as existence of a set. The [first successful height](../../proofs/Factors/TorusFiveTritPeak.lean) is $9N^2$. The indicator of success has least period $27N^2$, and every period of the indicator is a multiple of that number.

| Width | First height | Second starting height | Least period of the indicator |
| --- | ---: | ---: | ---: |
| 6 | 36 | 54 | 108 |
| 12 | 144 | 216 | 432 |
| 24 | 576 | 864 | 1,728 |
| 48 | 2,304 | 3,456 | 6,912 |
| 96 | 9,216 | 13,824 | 27,648 |
| 3,072 | 9,437,184 | 14,155,776 | 28,311,552 |

For the full sequence of maxima the [power of two is exact](three-binary.md). Smaller maxima might require additional factors of three. At [width 48](width-forty-eight.md) the two initial possibilities were 6,912 and 20,736. The [later exclusion and construction](chain-grid.md) prove that 6,912 is the least period.

## Why these are the only possibilities

Write $H=N^2/2$ and $B=9H$. Slicing a full set according to the column modulo three forces a full set at width $N$ and the same height. This requires $H\mid n$. Slicing instead by the column modulo $N$ forces a full set at width three, requiring $9\mid n$. Thus $n=Bk$. If $k$ is coprime to six, removing it leaves the maximum unchanged by the coprime reduction. But [the binary obstruction](../../proofs/Factors/TorusFiveAxlePeriod.lean) precludes full size at $B$. Therefore $2\mid k$ or $3\mid k$.

A [binary lifting construction](../../proofs/Factors/TorusFiveBinaryFamily.lean) reaches full size at $2B$. The construction below reaches it at $3B$. Both suffice at all their multiples by monotonicity under divisibility. For the indicator, any positive shift preserving the pattern is a multiple of $B$ by considering height $2B$. In units of $B$ the successful classes are $0,2,3,4$ modulo six. Their least positive shift is six.

## Fitting the construction into three ternary digits

The earlier [interleaving construction](interleaving.md) used four ternary digits. The underlying projection method comes from [Henriksson, Lemma 3 and Theorem 4](https://zenodo.org/records/24969680/files/Torus-Periods.pdf). We use the two rectangles $N$ by $H$ and $3$ by $27$. Take a point for each $e\in\{0,1\}$, $0\le x<N$, $0\le r<3$. Write $x_i$ for bit $i$ starting at zero, $E(x)=\sum_i x_i4^i$, and
$$
b(r,x)=\begin{cases}
x_1,&r=0,2,\\
2,&r=1.
\end{cases}
$$
The two points to combine by the Chinese remainder theorem are
$$
(x,\ e+6E(x)+12E(r)),\qquad (r,\ e+3x_0+9b(r,x)).
$$
The last ternary digit distinguishes the middle column from the outer columns and also stores the second binary bit when the column is outer. See [the verified construction](../../proofs/Factors/TorusFiveTritFull.lean).

To check it, assume three different indices give a triple collinear on both rectangles.

1. For two indices with the same $r$, the [binary rule](../../proofs/Factors/TorusFiveInterleaveLock.lean) says that any agreement through the first one or two bits in the list $e,x_0,x_1$ forces the third point to agree there too. No two such indices can agree through all three bits. Now read the first two ternary digits. At a first disagreement the matching pair of bits would have to belong to the same $r$, by reducing the line determinant modulo three after dividing out the common prefix. Thus $e,x_0$ are common to all. See [the decoding lemma](../../proofs/Factors/TorusFiveTritDecode.lean).
2. Suppose two indices have $r$ of the same parity and the third has the other parity. **The pair must have equal $x_1$.** For $A=1$ the bit is always zero. For $A\ge2$ the vertical difference within the pair is a multiple of eight, and the difference to the third point is a multiple of four with odd quotient. The horizontal difference to the third point is even. Take integer lifts along the line. The determinant identity forces the horizontal difference within the pair to be a multiple of four. See [the binary step](../../proofs/Factors/TorusFiveTritStep.lean).
3. In this mixed case the pair has matching last ternary digits and the third has a different digit. Reduction to the field plane forces the matching columns to coincide. This contradicts the first rule. In the case of common column parity, an equal-column pair exists. Three copies of the middle column are impossible since two of them would have equal $x_1$. On the outer columns there must be a repeated $x_1$ among the three points. If all three bits agree, two indices agree through all three bits at a common column. Otherwise the matching bits again force equal columns. Both cases contradict the first rule.

The [finite check](../../proofs/Factors/TorusFiveTritColor.lean) covers all $3^3 2^3=216$ assignments of the three column labels and three bits. The [proof for arbitrary $A$](../../proofs/Factors/TorusFiveTritTriple.lean) derives its hypotheses from the two line equations.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
