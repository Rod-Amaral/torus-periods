# Why the least period at width 24 is 1,728

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Consider a grid with wraparound edges. Write $\tau(m,n)$ for the maximum size of a set of points with no three on the image of one integer lattice line. At width 24, **the sequence of maxima repeats every 1,728 heights, starting at height one**. Every positive shift preserving the whole sequence is a multiple of 1,728. The [Lean theorem](../../proofs/Factors/TorusFiveTwentyFourExact.lean) is `Torus.TwentyFour.width24_iff`.

## Why these particular grids matter

We use the finite period method of [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf) and the [amplification criterion](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusAmplify.lean). The least period is a product of powers of two and three. The criterion determines their exponents separately.

| Factor to test | Equalities needed at that exponent | Result |
| --- | --- | --- |
| $2^b$ | $\tau(24,2^b s)=8\tau(3,s)$ for $s=1,3,9$ | First holds at $b=6$ |
| $3^c$ | $\tau(24,3^c s)=3\tau(8,s)$ for $s=1,2,4,8,16,32$ | First holds at $c=3$ |

In both rows, reducing the proposed exponent by one would require 48 points at height $288=32\cdot9$. We prove this is impossible below. The criterion is monotone in the exponent, so this also rules out all smaller exponents.

For the first row, the standard product construction works at $s=1,3$. At $s=9$ an [explicit set of 48 points at height 576](../../proofs/Factors/TorusFiveTwentyFourCaps.lean) attains the upper bound. For the second row, the product construction has room for nine labels. It suffices at $s=1,2,4,8$ once we prove $\tau(8,8)\le9$. At $s=16$ the inequality $\tau(8,16)\le11$ makes the target at most 33. At $s=32$ the target is 48. We give [33 points at height 432](../../proofs/Factors/TorusFiveTwentyFour432.lean) and [48 at height 864](../../proofs/Factors/TorusFiveTwentyFour864.lean). The amplification upper bound proves equality in both cases. In particular, the first witness also implies $\tau(8,16)=11$.

The [certificate checker](../../proofs/Factors/TorusFiveGridCert.lean) verifies each list. The [exponent calculation](../../proofs/Factors/TorusFiveTwentyFourBounds.lean) and [upper bounds applied to the two tests](../../proofs/Factors/TorusFiveTwentyFourConditional.lean) give $2^6\cdot3^3=1728$.

## Why 48 points cannot fit at height 288

By the Chinese remainder theorem the components of this grid are $8\times32$ and $3\times9$. A triple is forbidden if it lies on a line in each component. Use the coordinates

$$
X=x\bmod8,\quad s=y\bmod2,\quad Y=\lfloor y/2\rfloor\bmod8,\quad W=\lfloor y/4\rfloor\bmod8,
$$
$$
r=x\bmod3,\quad z=y\bmod3,\quad h=\lfloor y/3\rfloor\bmod3.
$$

Suppose there were 48 points. At each fixed $r$ the binary component has at most 16 points, so all three sections have exactly 16. The [full-section argument](../../proofs/Factors/TorusFiveTwentyFourGraphs.lean) gives one point at each $(X,s)$ in each section. At fixed $(r,s)$ call the resulting eight points a graph.

**One of the two graphs in each section has constant $z$.** Indeed, at fixed $r$, points of opposite $s$ have different $z$. Any such pair shares a line $X-ty=\text{constant}$ modulo eight. The eight lines of this slope have six points each, since their ternary projections have size at most six. In a six-point set on $3\times9$ the pairs $(r,z)$ are distinct. Hence the two graphs use disjoint nonempty sets of $z$ values, with only three residues available. See [the section proof](../../proofs/Factors/TorusFiveTwentyFourSlices.lean).

**Each graph has one bit $\epsilon$ satisfying $Y\equiv X+\epsilon\bmod2$.** The parity of $Y$ depends only on the parity of $X$ by the matching property of a full section. If it were constant, compression by four would give a graph of $W$ against $X$ on the eight-by-eight square, with $W(X+4)\equiv W(X)\bmod2$. Subtract the affine function through positions zero and one. For the resulting function $g$, checking the values at 2, 4 and 6 against the possible extensions at 1, 3 and 5 gives $4g(3)=0$ modulo eight. If $4g(2)=0$ it also gives $2g(4)\ne0$ and $2g(5)=0$. Applying the same check to $g(1-X)$ contradicts these conclusions. See [the finite check](../../proofs/Factors/TorusFiveTwentyFourFlat.lean) and [the compression](../../proofs/Factors/TorusFiveTwentyFourActive.lean).

**At fixed $s$, a graph $A$ with constant $z$ must have a different bit from both other graphs.** Suppose some other graph $D$ has the same bit.

1. For odd $t$ each line $X-tY=b$ with $b$ of the matching parity meets each of $A,D$ twice. Indeed, the four positions of opposite horizontal parity to any fixed point give four different odd slopes. There are only four possible intercepts of this parity for a fixed slope, with at most two points per intercept. See [the slope count](../../proofs/Factors/TorusFiveTwentyFourRays.lean).
2. If a pair in $A$ and a point of another graph share a binary line, the pair must have different high digits $h$. Otherwise they coincide in the ternary component. In particular, opposite horizontal parities in $A$ use disjoint sets of $h$ values by step 1. One parity therefore has constant $h$.
3. Suppose the third graph $E$ has a different bit. Each point of $A$ at $X$ has the same low digit of $Y$ as the point of $E$ at $X+1$. These two points determine a line $W-tX=\text{constant}$ modulo eight. It also contains a second point of $A$ of the same horizontal parity as the first. To check this, examine the three differences of $W$ at offsets 2, 4 and 6. They cannot reuse an odd slope from step 1, the middle difference is even, and two offsets cannot give the same line through $X$. [The resulting eight-residue calculation](../../proofs/Factors/TorusFiveTwentyFourCover.lean) covers every $t$. Taking $X$ in the parity with constant $h$ contradicts step 2.
4. Thus all three graphs have the same bit. A line in step 1 now contains six points, two from each graph. The two from $A$ have equal $(r,z)$, which is impossible for a full ternary section.

See [the high-digit argument](../../proofs/Factors/TorusFiveTwentyFourSplit.lean) and [the final contradiction](../../proofs/Factors/TorusFiveTwentyFourImpossible.lean). Each of the three sections chooses a parity $s$ with constant $z$, so two sections make the same choice. Both graphs at this parity would each need a bit different from both other graphs. Two bits cannot do this.

## The two small upper bounds

The following are proof outlines. All finite checks are performed in Lean using kernel reduction.

**Eight by eight.** There are twelve primitive directions in three groups of four, classified by parity. From one point the sets of directions reaching different partners are disjoint. A partner in the same parity cell uses at least two directions, and a partner congruent modulo four uses at least four. A ten-point set would have a parity cell of size at least three. In that cell reductions modulo four must be distinct by the direction count. From its three points the three nonzero parity directions all arise after dividing pair differences by two. This bounds each of the other cells by two points. The resulting [distribution is $4,2,2,2$](../../proofs/Factors/TorusFiveEightShape.lean). Choose a pair in the large cell. Its direction after division by two determines a two-point cell. Avoiding the directions already used by the pair forces the difference of those two points to have the same direction after division by two. Viewed from that cell, the original cell could then have at most two points. See [the projection check](../../proofs/Factors/TorusFiveEightDirs.lean) and [the proof](../../proofs/Factors/TorusFiveEightSquare.lean).

**Eight by sixteen.** Suppose twelve points fit. From any point there are eight directions $x=ty\bmod8$ and eight directions $y=2tx\bmod16$, where the coordinates denote differences. Call these long and short respectively. Partners in the opposite row parity each use a long direction. The square bound excludes all points having one row parity, by division by two.

A row parity with six or seven points contains three points of the same column parity. Their heights must agree modulo four. Otherwise one of the three would use at least two long directions to each of the other two, in addition to the five or more already used. Two of these three points have the same column modulo four. At one of these two points the other requires at least four short directions, the third requires two, and each remaining point in this row parity requires at least one. That exceeds eight. See [the direction counts](../../proofs/Factors/TorusFiveEightRectDirs.lean) and [the parity argument](../../proofs/Factors/TorusFiveEightRectRows.lean).

Only an eight-four split remains. Each point in the smaller part uses all eight long directions to the larger part. Thus the four columns in the smaller part are distinct. Choose two differing modulo four. A translation, multiplication of the horizontal coordinate by an odd unit and subtraction of an even multiple of it from the vertical coordinate [put this pair at](../../proofs/Factors/TorusFiveEightRectNormal.lean) $(0,0),(m,0)$ where $m=1$ or $2$.

Index the other eight points by their long directions $t$ from $(0,0)$. Their coordinates are $(t(2w_t+1),2w_t+1)$ for $w_t$ modulo eight. From $(m,0)$ the directions $t-m(2w_t+1)$ must also be distinct, since odd residues are self-inverse modulo eight. Compression gives a graph of eight points $(t(2w_t+1),w_t)$ on the square with no forbidden triple. These conditions also hold after shifting the indices by one, by a shear. See [the indexing proof](../../proofs/Factors/TorusFiveEightRectIndex.lean) and [the shear](../../proofs/Factors/TorusFiveEightRectFan.lean).

The [last table](../../proofs/Factors/TorusFiveEightRectTable.lean) considers $8^4$ assignments to the even indices for each $m$. It tests the distinct directions, triples among these four points and possible single extensions at odd indices.

* For $m=1$, the values at 0 and 4 have different parity, as do the values at 2 and 6. Yet one of the pairs $(1,5),(3,7)$ has matching parity. Shifting by one contradicts this.
* For $m=2$, the odd positions all have one parity. Applying the same result after a shift gives the same property for the even positions. With the even positions of one parity, the table forces $w_0\ne w_4\bmod4$ and $w_1=w_5\bmod4$. Shifting again gives a contradiction.

This [excludes both cases](../../proofs/Factors/TorusFiveEightRectExclude.lean) and proves $\tau(8,16)\le11$. This argument uses the particular sizes of the two small grids. The pattern $L(3\cdot2^a)=27\cdot4^a$ holds at $a=1,2,3$ in this project. The present proof does not establish it for general $a$.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean proofs are under the [MIT license](../../LICENSE).
