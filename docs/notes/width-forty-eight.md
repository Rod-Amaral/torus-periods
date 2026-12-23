# Width 48 and the widths three times a power of two

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the maximum number of points with no three on the image of an integer lattice line on the $m$-by-$n$ torus. Write $L(m)$ for the least positive period in $n$. We use the finite period method of [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf) and the [amplification criterion](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusAmplify.lean).

**[The least period is 6,912](chain-grid.md).** The initial reduction gave two possibilities. Every period is a multiple of 6,912 and 20,736 works. The [Lean proof](../../proofs/Factors/TorusFiveBinaryChoices.lean) fixes the power of two at $2^8$. The initial candidates for the power of three were $3^3$ and $3^4$. The new proof fixes it at $3^3$.

## The three original comparisons

The [reduction in Lean](../../proofs/Factors/TorusFiveBinaryRemaining.lean) says that **6,912 is the answer if and only if all three equalities below hold**.

| Smaller grid | Required equality |
| --- | --- |
| $16\times16$ | $\tau(48,432)=3\tau(16,16)$ |
| $16\times32$ | $\tau(48,864)=3\tau(16,32)$ |
| $16\times64$ | $\tau(48,1728)=3\tau(16,64)$ |

We already have the upper inequality $\le$ in each row. One strict inequality would settle the answer at 20,736. The first equality now holds by the [independent Lean proof for the square](sixteen.md). The [two-section proof](twin-grid.md) settles the second equality. [The 22-point upper bound and 66-point construction](chain-grid.md) settle the last row.

## A construction for an infinite family

Let $N=2^a$, with $a\ge1$. For the power of two we prove a construction that works for every $a$.

$$
\tau(3N,9N^2)=6N,\qquad 2a-1\le v_2(L(3N))\le 2a.
$$

Start on $6\times36$. The following representatives were chosen to carry two extra binary digits. Take each of the six displayed points and also the point obtained by adding one to its second coordinate.

$$
(0,0),\quad (4,120),\quad (2,102),\quad (3,114),\quad (1,60),\quad (5,36).
$$

[Lean checks the twelve points](../../proofs/Factors/TorusFiveBinaryFamily.lean). Their heights are different modulo 16. Points with the same height modulo 8 also have the same column parity.

Here is the [more general construction](../../proofs/Factors/TorusFiveBinaryTiles.lean). Take a cap at width $2r$ and height $2^b s$, where $r,s$ are odd. For each point $P_i$ choose a distinct number $0\le d_i<2^{b+2}$ congruent to its height modulo $2^b$. Require equal labels modulo $2^{b+1}$ to imply equal column parity. At width $r2^{j+1}$ and height $s2^{b+2j}$ keep the odd components of $P_i$. Replace its binary components by

$$
\big((x_i\bmod 2)+2u,\ d_i+2^{b+2}D(u)\big),
\qquad 0\le u<2^j,
\qquad D(u)=3\sum_{\ell=0}^{j-1}u_\ell4^\ell,
$$

where $u_\ell$ are the binary digits of $u$. This uses the binary specialization of Henriksson's digit map, scaled by the unit three. For $j=0$ just keep the original points.

Three points from distinct original points would project to a forbidden triple on the original grid. Within a single column parity, dividing horizontal differences by two gives the labeled digit construction. If two points come from the same original point and the third has different column parity, the first two have a steeper divisibility requirement. When their horizontal difference has order $k\ge1$ at two, their vertical difference is divisible by $2^{b+2k}$, whereas the third height differs by a number indivisible by $2^{b+1}$. These cannot be on a common line. The [local proof](../../proofs/Factors/TorusFiveBinaryLift.lean) uses integer lifts of differences.

Take $j=a-1$, $b=2$, $r=3$ and $s=9$. For the other two complementary heights $1,3$ the ordinary product construction works with at most four labels. This proves the upper bound on the exponent of two. The lower bound comes from the full binary component.

## Why height 1,152 fails

A full set at width $3N$ and height $9N^2/2$ would have $6N$ points. For $a\ge2$ we show that it would give a graph of $N$ points on

$$
N\times (N^2/8),\qquad (x,W(x))\quad (x\bmod N),
$$

with no three collinear and $2W$ preserving all binary congruences up to modulus $N$. The [general reduction](../../proofs/Factors/TorusFiveBinaryCompress.lean) uses $n=a-1$ as its parameter.

The components of the original grid are $N\times(N^2/2)$ and $3\times9$. Write $X=x\bmod N$, $s=y\bmod2$, $Y=\lfloor y/2\rfloor\bmod N$, $r=x\bmod3$, $z=y\bmod3$ and $h=\lfloor y/3\rfloor\bmod3$.

1. For each $r$ the binary projection is full. It has [one point for each $(X,s)$](../../proofs/Factors/TorusFiveBinaryGrid.lean). The parity of $Y$ depends only on the parity of $X$ within each of the six graphs indexed by $(r,s)$. The direction count for full binary sets is an equality at this height. In particular any target differing from a point by an odd horizontal and even vertical difference is on a line through that point and a second point of the same height parity. See [the equality argument](../../proofs/Factors/TorusFiveBinaryTight.lean) and [the secant lemma](../../proofs/Factors/TorusFiveBinaryMeet.lean).
2. At fixed $r$, opposite values of $s$ use disjoint sets of $z$ values. Indeed any such pair lies on some binary line $X-ty=\mathrm{constant}$ modulo $N$. For fixed $t$ each of these $N$ lines must have six points. Their ternary components form a cap where the pairs $(r,z)$ are distinct. Hence for at least one $s$ in the section, $z$ is constant. By the [secant lemma through an arbitrary target](../../proofs/Factors/TorusFiveBinaryParity.lean), this forces the same $z$ in the other two sections at that $s$. A different $z$ would give a forbidden ternary line with the two points of the first section. See [the propagation proof](../../proofs/Factors/TorusFiveBinarySpread.lean).
3. Suppose all three graphs at that $s$ have nonconstant parity of $Y$. Each satisfies $Y=X+e\bmod2$ for a bit $e$. For odd $t$ all $N/2$ lines $X-tY=c$ of parity $c=e$ contain two points from this graph. All three bits cannot agree, as this would give six points on such a line with common $z$, and the plane of the remaining ternary digits $(r,h)$ permits at most four. Pick two graphs with equal bits. In the first graph, any two points of opposite column parity lie on such a line with a point of the second graph. Thus their $h$ values differ. With just three values, $h$ is constant on one column parity. Now take a point there and a target in the third graph of opposite column parity. Their heights agree modulo four. The secant lemma gives a second point of the first graph whose height agrees modulo four as well. This second point is in the constant-$h$ part. Two identical ternary components and a third point on the binary line contradict the cap property. See [the line counts](../../proofs/Factors/TorusFiveBinaryRays.lean), [the parity step](../../proofs/Factors/TorusFiveBinaryColors.lean) and [the conclusion](../../proofs/Factors/TorusFiveBinaryFlat.lean).
4. One graph therefore has constant height modulo four. Divide its vertical differences by four to obtain $W$. The congruence property follows by prescribing a column in the full binary section while preserving one more vertical digit.

For $N=16$ the graph is on $16\times32$. [Translation and shear](../../proofs/Factors/TorusFiveBinaryNorm16.lean) allow $W(0)=0$ and $W(1)\in\{0,1\}$. Points with equal columns modulo four must have heights equal modulo two. Equal columns modulo eight require equal heights modulo four. The last part of the proof uses a finite search.

For a point $(x,y)$, mark one bit for each of the lines $x+ty\bmod16$ and $y+2tx\bmod32$ for $0\le t<16$. Each slope has its own block of bits. Maintain two masks indicating lines used at least once and at least twice. A third use is impossible. Lean checks the [line implication](../../proofs/Factors/TorusFiveBinaryHits.lean), the [update rules](../../proofs/Factors/TorusFiveBinaryState.lean) and every entry of the [lookup table](../../proofs/Factors/TorusFiveBinaryPacked.lean). Only thirteen columns are needed. The 61 cases split by $W(1)$ and $W(8)$, with three cases split further by $W(4)$. The [combined proof](../../proofs/Factors/TorusFiveBinary48.lean) excludes every normalized graph.

The [period consequence](../../proofs/Factors/TorusFiveBinaryLower.lean) is general. If the graph is impossible, every period at width $3N$ is divisible by $27N^2$. In fact, reducing either prime exponent by one would imply a full set at the excluded height by amplification. At $N=16$ this gives 6,912.

## Testing the power of three

The complementary heights are $1,2,4,8,16,32,64,128$. With a factor of $81$ the ordinary product construction handles up to 27 labels. The [binary counting bound](binary-counting.md) proves $\tau(16,64)\le24$, so this covers every height up to 64 by divisibility. At 128 a [96-point witness](../../proofs/Factors/TorusFiveBinary3456.lean) works already with a factor of 27. It also works with 81 since the smaller height divides the larger one.

With a factor of 27, nine labels always suffice for heights 1, 2 and 4. At 8, transpose just the binary component of the width-24, height-432 configuration. The resulting [33-point witness](../../proofs/Factors/TorusFiveBinary216.lean) meets the target because $\tau(16,8)=11$. This reduces the problem to the three comparisons at the start of this note.

## Progress on the three comparisons

A [42-point configuration](../../proofs/Factors/TorusFiveBinaryThreeCases.lean) fits on $48\times432$. By amplification this gives $\tau(16,16)\ge14$. [Kurz, Table 3, p. 10](https://arxiv.org/pdf/1401.4333#page=10) reports $\tau(16,16)=14$. The [binary digit argument](sixteen.md) now proves the upper bound in Lean and discharges the assumption in `square_if`. Thus $\tau(48,432)=42$.

The same [file](../../proofs/Factors/TorusFiveBinaryThreeCases.lean) exhibits 18 points on $16\times32$ and 20 on $16\times64$. There are also [60 points on $48\times1728$](../../proofs/Factors/TorusFiveBinary1728.lean). This last witness came from splitting the labels according to the parity of the height and finding the two colorings separately. The proof checks the resulting coordinates directly. The [new construction and upper bound](chain-grid.md) improve the last two lower bounds to exact values $\tau(16,64)=22$ and $\tau(48,1728)=66$. The second row now follows from the [18-point upper bound and 54-point construction](twin-grid.md).

The [general construction for odd primes at least five](binary-prime.md) extends the lifting idea to the widths $2^ap$. The prime three is exceptional because the new construction needs four distinct labels.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
