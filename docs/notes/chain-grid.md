# The least period at width 48 is 6,912

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Consider the $m$ by $n$ grid with opposite edges identified. A line is the image of an integer lattice line. Let $\tau(m,n)$ be the largest size of a set of distinct points with no three on such a line. Holding the width $m$ fixed, write $L(m)$ for the least positive shift of the height that preserves this number at every height $n\ge1$.

The [final Lean theorems](../../proofs/Growth/TorusFiveChainGridWin.lean) prove
$$
\boxed{L(48)=6\,912=2^8 3^3.}
$$
In particular $\tau(48,n+6912)=\tau(48,n)$ for every positive $n$. Every period is a positive multiple of 6,912.

The [period reduction](width-forty-eight.md) uses [Henriksson's construction and finite period test](https://zenodo.org/records/24969680/files/Torus-Periods.pdf) and the [amplification criterion](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusAmplify.lean). It gives two candidates, 6,912 and 20,736. To get the smaller answer we needed the following three equalities. The last line is established here.

| Binary torus | Maximum | With a ternary component | Maximum | Proof |
| --- | ---: | --- | ---: | --- |
| $16\times16$ | 14 | $48\times432$ | 42 | [Square](sixteen.md) |
| $16\times32$ | 18 | $48\times864$ | 54 | [Two parity sections](twin-grid.md) |
| $16\times64$ | 22 | $48\times1728$ | 66 | [Construction](../../proofs/Growth/TorusFiveChainGridLift.lean) and [upper bound](../../proofs/Growth/TorusFiveChainGridLimit.lean) |

## 1. Two constructions

The earlier 20-point example on the binary grid left room for improvement. Here are [22 points](../../proofs/Growth/TorusFiveChainGridBase.lean), grouped in order for the next construction.

$$
\begin{array}{rrrr}
 (0,0)&(4,8)&(8,32)&(12,40)\\
 (0,2)&(4,2)&(8,34)&(12,34)\\
 (1,0)&(3,8)&(11,16)&(13,16)\\
 (9,40)&(7,56)&&
\end{array}
$$

The last eight points are $(1+2r,1+4r^2)$ for $0\le r<8$, reduced modulo $(16,64)$. The quadratic graph supplies all eight odd columns in the odd rows. The even points were found by keeping track of the odd positions still available as pairs were added in the even rows.

To get 66 points, take three copies indexed by $s=0,1,2$. On the binary components, transform $(x,y)$ as follows, always reducing the coordinates modulo 16 and 64.

| $s$ | Horizontal coordinate | Vertical coordinate |
| --- | --- | --- |
| 0 | $x$ | $y$ |
| 1 | $15x+14y+8$ | $40x+59y+40$ |
| 2 | $x+6y+4$ | $16x+51y+8$ |

The horizontal coordinate modulo 3 is $s$. In the order given above the vertical coordinates modulo 27 are

| $s$ | First 8 | Next 6 | Last 8 |
| --- | --- | --- | --- |
| 0 | 21, 3, 6, 12, 19, 19, 19, 19 | 4, 4, 7, 0, 19, 4 | 20, 11, 11, 2, 20, 11, 11, 2 |
| 1 | 12, 15, 12, 12, 7, 7, 16, 16 | 1, 13, 0, 10, 13, 19 | 2, 2, 2, 2, 11, 20, 20, 11 |
| 2 | 3, 6, 21, 12, 7, 7, 16, 16 | 19, 1, 4, 4, 9, 10 | 2, 11, 2, 2, 11, 2, 20, 20 |

The Chinese remainder theorem determines a unique point on $48\times1728$ for each entry. The three-digit coloring search extends the one in [the previous construction](twin-grid.md). Lean checks the resulting coordinates independently. Since $\tau(48,1728)\le 3\tau(16,64)$, it remains to exclude 23 points on $16\times64$.

## 2. Counting slopes

Suppose there were 23 points. Translate so the section $S$ of even rows is larger, with $m\ge12$ points. Write $T$ for the odd section. Each section embeds after division of height differences by two into $16\times32$, so both sections are present by the [18-point upper bound](../../proofs/Growth/TorusFiveTwinGridWin.lean).

At a point $P$ use the sixteen long directions
$$
  x-x_P = d(y-y_P) \pmod {16},\qquad 0\le d<16.
$$
No two other points can use the same direction at $P$. Every point of the opposite section uses exactly one. Its column parity determines the parity of that direction, with eight possibilities for each parity. Each section therefore has at most eight points of each column parity. In particular $m\le16$ and $|T|\ge7$. See [the projection](../../proofs/Growth/TorusFiveChainGridBoard.lean) and [the eight-slot bound](../../proofs/Growth/TorusFiveChainGridSlice.lean).

Split $S$ into four groups by column modulo 2 and row modulo 4. Call two groups siblings if they have the same column parity. At a point of one group each point in its sibling uses two long slopes. If both siblings are present each has at most
$$
\left\lfloor \frac{16-(23-m)}{2}\right\rfloor
$$
points. Within a group a pair agreeing in column modulo 4 and differing in row modulo 8 uses four directions. If $m\le14$, only seven long slopes at most remain at each point of $S$. No pair may use eight, and three points in a group agreeing in column modulo 4 must agree in row modulo 8. Otherwise one of the three spends four directions twice. See [the slope cost](../../proofs/Growth/TorusFiveChainGridBill.lean) and [the three-point restriction](../../proofs/Growth/TorusFiveChainGridPrice.lean).

## 3. Reducing the cases

Choose the more numerous column parity in $S$. Its size is at least $\lceil m/2\rceil$, strictly greater than twice the sibling bound for $12\le m\le14$. Thus in that range we have at least six points in one group. There is also a point of the opposite column parity in $S$.

[Translation, shear and scaling](../../proofs/Growth/TorusFiveChainGridFrame.lean) let us put one of the six at $(0,0)$ and the opposite point at $(1,t)$ with $t=0$ or $2$. The group of six has even columns and rows divisible by four. We can fix a third point. Set $e=y-tx$. If $t=0$ and all $e$ are multiples of 16, the group can occupy only four directions from $(1,0)$. If $t=2$ and all $e$ are multiples of eight, it can occupy only four directions from $(1,2)$. See [the four directions](../../proofs/Growth/TorusFiveChainGridPivot.lean). Thus some $e$ has first nonzero binary digit $f=4$, or possibly $f=8$ when $t=0$. The transformations
$$
 (x,y)\longmapsto(x+b e,\ y+2c e)
$$
fix the two anchors and have odd determinant. Choose integers $b,c$ so that this third point becomes $(u,tu+f)$ where $u=x\bmod f$. The coefficients exist by dividing the congruences by $f$ and $2f$ respectively and inverting the odd integer $e/f$. See [the normalization](../../proofs/Growth/TorusFiveChainGridTune.lean).

There are [eight small checks](../../proofs/Growth/TorusFiveChainGridNarrow.lean) from these choices. None admits all six points. [The proof of coverage](../../proofs/Growth/TorusFiveChainGridSix.lean) therefore leaves only [the splits 15 plus 8 and 16 plus 7](../../proofs/Growth/TorusFiveChainGridHigh.lean).

Now each column parity in $S$ has seven or eight points. For a point in $T$, at most one long slope remains after allowing for $S$. Two points of $T$ with the same column parity therefore have distinct columns, agree in row modulo 4, and agree in row modulo 8 if their columns agree modulo 4. These facts allow the checker to track how many columns are still available in $T$.

If a group in $S$ has seven or eight points, its sibling is empty. When the group has eight points, a member of the other column parity must differ in row modulo 4. Otherwise $S$ embeds into $16\times16$ by dividing height differences by four, contradicting the square bound. When treating a group of seven we only need the case where the other column parity has both groups occupied. Indeed, if the other parity has a single group, it has size eight and we can use that case.

Normalize as above with $t=2$. For the even columns and rows divisible by four, the line from $(1,2)$ has one of the eight odd labels
$$
 (y/2-1)(x-1)^{-1}\pmod {16}.
$$
Each label occurs at most once. Eight points force all eight labels, while seven leave out exactly one. This enables [the full-row check](../../proofs/Growth/TorusFiveChainGridRow.lean) to choose one point of each remaining label in turn. It suffices to try adding four other odd-column points. With seven points, [the missing-label checks](../../proofs/Growth/TorusFiveChainGridShortRow.lean) exclude even one further odd-column point of row divisible by four. [The proof](../../proofs/Growth/TorusFiveChainGridMode.lean) excludes these possibilities.

## 4. Why four points must come in pairs

All four groups in $S$ are now occupied, each with three or four points. Consider a four-point group $A$ and its sibling $C$. At any point of $A$ or $C$ the points in the sibling and the points in $T$ together use at least $6+7=13$ long slopes. A pair within either group would use at least four slopes if it used any. Thus it uses none. For two distinct points in the same group this forces distinct columns, agreement of rows modulo 8 when columns agree modulo 4, and agreement of rows modulo 16 when columns agree modulo 8.

We show that every $P$ of $A$ has a partner in $A$ differing by 8 in column and by a multiple of 16 in row. If all four columns agree modulo 4 this is immediate. Otherwise choose two points $Q,Q'$ of $C$ in the same column class modulo 4. That choice is possible since $C$ has at least three points.

At an anchor $P\in A$ these two partners in $C$ use four slopes of the same parity. This parity is even when the column of $P$ agrees with theirs modulo 4, odd otherwise. As the anchor ranges over $A$ both parities occur. Each of the two column parities of $T$ consequently has at most four points, hence at least three. Applying the same count from $Q$ to the points of $A$ shows that at most two of those points can have a given column modulo 4. Thus there are exactly two in each class. Choose $P'$ in the same class as $P$. The [two blocks of slopes](../../proofs/Growth/TorusFiveChainGridLanes.lean) and [the resulting counts](../../proofs/Growth/TorusFiveChainGridHouse.lean) justify this step.

Select points $R,R'$ in the column parity of $T$ corresponding to the slopes from $P$ to $Q$, with different columns modulo 8. This is possible since there are at least three distinct columns of that parity, with at most two per residue modulo 8.

### Eight determinants

Work modulo 16. Let $[u,v]$ denote the determinant of two vectors and put
$$
 w=Q-P,\quad z=R-P,\quad x=P'-P,\quad y=Q'-Q,\quad f=R'-R .
$$
Each triple formed by choosing one point from each pair has nonzero determinant. Indeed its difference from an even row to an odd row has an invertible vertical component, so a zero determinant would give a long line. The first coordinates of $x,y$ are divisible by 4 and the second coordinates by 8. The components of $f$ are divisible by 2 and 4 respectively. Therefore $[x,y]=[x,f]=[y,f]=0$. The eight determinants have the form
$$
 [w,z]+\epsilon_1[x,w-z]+\epsilon_2[y,z]+\epsilon_3[w,f],
 \qquad \epsilon_i\in\{0,1\}.
$$
The base determinant is divisible by 4 by the choice of column parity of $R$. Each increment is a nonzero multiple of 4. For the first two, the vertical difference to $R$ is odd. A horizontal difference of 8 within either pair forces its vertical difference to be zero modulo 16. For the last increment, $w$ has even horizontal component and vertical component equal to 2 modulo 4. The horizontal component of $f$ is 2 or 6 modulo 8, or it is 4 modulo 8 and its vertical component is divisible by 8. These checks are in [the determinant lemmas](../../proofs/Growth/TorusFiveChainGridBox.lean).

If the first increment were 4 or 12, the subset sums of the three increments would give all four multiples of 4 modulo 16. This follows by dividing by 4 and adding two nonzero steps to a set of two consecutive residues modulo 4. Each step strictly enlarges the set until it fills the group. One determinant would then vanish. Hence the first increment is 8, forcing the horizontal component of $x$ to be 8. This proves [the partner claim](../../proofs/Growth/TorusFiveChainGridMate.lean).

### The last cases

The two groups in the larger column parity have four points each. In the other parity, choose a group of four. Normalize representatives of these three groups to $(0,0),(0,2),(1,2)$ respectively. Their partners have columns $8,8,9$ and rows congruent to $0,2,2$ modulo 16. There are four possible rows for each. The [last checks](../../proofs/Growth/TorusFiveChainGridPaired.lean) split by the first two partner rows, select the third partner and the remaining two points in each of these three groups, then require just one point in the fourth group. Every case fails. [Lean proves](../../proofs/Growth/TorusFiveChainGridEnd.lean) that a configuration would pass one of those checks.

## 5. How the computations are certified

Each position $(x,y)$ with $0\le x<16$, $0\le y<64$ has bit index $x+32y$. The spare bits permit translations by shifts. A pair excludes every other position on a line they share. The directions used in the test are $(d,1)$ for $0\le d<16$, $(2d+1,2)$ for $0\le d<8$ and $(1,4d)$ for $0\le d<16$. We only need the implication from a hit in a mask to a genuine line. Lean verifies [the arithmetic](../../proofs/Growth/TorusFiveChainGridMask.lean), [the common-line implication](../../proofs/Growth/TorusFiveChainGridRay.lean) and [the packed lookup table](../../proofs/Growth/TorusFiveChainGridSignals.lean).

The [search](../../proofs/Growth/TorusFiveChainGridSearch.lean) keeps a set of possible remaining positions. Besides the line tests it uses the local restrictions above. In the large cases, for each column parity of $T$, count the available columns separately in the two possible row residues modulo 4 and take the larger count. If the two maxima sum to less than seven, the branch fails. [Lean verifies this pruning rule](../../proofs/Growth/TorusFiveChainGridOdd.lean).

The [soundness proof](../../proofs/Growth/TorusFiveChainGridUse.lean) uses decreasing bit indices for points of the same group. [The ordering lemma](../../proofs/Growth/TorusFiveChainGridBatch.lean) permits these choices without loss of generality. Lean evaluates the finite checks in its kernel. The programs that discovered the constructions and suggested the reductions are outside the proof.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
