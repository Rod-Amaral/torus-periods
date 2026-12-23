# A parity proof of the maximum on the 16 by 16 torus

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Kurz already gives the first value in [Table 3](https://arxiv.org/pdf/1401.4333#page=10). This note gives a parity proof and applies it to a rectangle.

[The Lean theorem](../../proofs/Growth/TorusFiveSquareWin.lean) gives

$$
\tau(16,16)=14,\qquad \tau(48,432)=42.
$$

[Kurz, Table 3, p. 10](https://arxiv.org/pdf/1401.4333#page=10) already reported 14, using integer programming and symmetry. Here the upper bound follows from a separate argument about binary digits, determinants and a small finite enumeration. The earlier [42-point configuration](../../proofs/Factors/TorusFiveBinaryThreeCases.lean) supplies the lower bounds for both tori since $\tau(48,432)\le 3\tau(16,16)$ by amplification. No priority claim is made.

This settles one of the three comparisons in the [width 48 reduction](width-forty-eight.md). We have
$$
L(48)=6912 \quad\Longleftrightarrow\quad
\tau(48,864)=3\tau(16,32)\quad\text{and}\quad
\tau(48,1728)=3\tau(16,64).
$$
Both equalities now hold by [the two-section proof](twin-grid.md) and [the final comparison](chain-grid.md). The least period is 6,912.

## How to count directions

Suppose there were 15 points. Split them into four classes by the parity of the two coordinates. Split each class into four cells by the next two bits, one per coordinate. Use $A$ for a class, $x$ for a cell label, $n_A$ for the class size and $c_A(x)$ for the cell count. The labels live in $\mathbb F_2^2$. Addition of labels means bitwise exclusive or.

A nonzero difference vector has a **level** $j$ in $\{0,1,2,3\}$, the first bit position where either coordinate differs. Its direction $d\ne0$ at that level consists of the two differing bits, with 1 for a difference. At each anchor point we have 24 possible line directions, represented by $(1,t)$ for $0\le t<16$ and $(2s,1)$ for $0\le s<8$. These fall into three blocks of eight by parity. A difference of level $j$ in direction $d$ uses at least $2^j$ directions in block $d$. No direction can be used by two different points at an anchor, as that would put three points on one line. The [line proof](../../proofs/Growth/TorusFiveSquareSlots.lean) and [counts](../../proofs/Growth/TorusFiveSquareScore.lean) also exclude coincidences.

Fix an occupied cell $x$ of $A$ and put $B=A+d$. Points of $B$ and points in cell $x+d$ of $A$ account for at least
$$
n_B+2c_A(x+d)\le 8
$$
directions in block $d$. A partner at level two in direction $d$ reduces the right side to 4. A partner at level three reduces it to zero. See [the block argument](../../proofs/Growth/TorusFiveSquareRoom.lean).

Across all blocks the 14 other points each cost one, the other $n_A-1$ in the same class cost one more, and the other $c_A(x)-1$ in this cell cost two more. Thus
$$
n_A+2c_A(x)\le 13.
$$
A partner at level three costs four more, reducing 13 to 9. In particular every class has at most eight points, by taking a largest cell. In each cell we may assume that all points have distinct third-bit labels unless both the 9 bound holds and some block has $n_B=c_A(x+d)=0$. In that exceptional case the checker simply allows the cell to pass the third-bit test. See [the total count](../../proofs/Growth/TorusFiveSquareTotal.lean).

## What the four determinants say

Call a class **thin along $d$** if the difference of any two distinct occupied cell labels is $d$. This includes empty classes and classes using just one cell. Write $[w,z]$ for the determinant modulo 16. If $z$ is a difference between classes and $w$ a nonzero difference within the first class at the same anchor, then $[w,z]\ne0$. Indeed one coordinate of $z$ is a unit.

* A level-two pair $x$ in direction $d$ forces $B=A+d$ to be thin along $d$. For every vector $z$ from the first point to $B$ we have $[x,z]=8$, since it is nonzero and twice it vanishes. Subtraction gives $[x,z-z']=0$, which excludes any level-one difference in $B$ transverse to $d$.
* Suppose both classes contain a level-one pair along $d$. Let their differences be $w,v$ and the vector between their starting points be $z$. Put $D=[w,z]$, $E=[v,z]$, $F=[w,v]$. Both $w-2z$ and $v-2z$ are divisible by four. Thus $4D=4E=0$ and $F=2(D-E)$. The four triples give $D,E,D+F,E+F\ne0$. Checking the four multiples of four forces $F=0$. Consequently any two level-one pairs of $A$ in direction $d$ have determinant zero with each other, by subtracting the pair $v$ from both.

These implications are in the [determinant calculation](../../proofs/Growth/TorusFiveSquareForce.lean) and its [geometric application](../../proofs/Growth/TorusFiveSquarePairs.lean).

There is a further restriction on two cells of $A$ whose labels differ by $d$. Suppose each has a level-two pair in the same direction $e\ne d$. Write these four points relative to the first as $0,x,w,w+y$. For each vector $z$ from the first to $B$, set $D=[w,z]$, $E=[x,z]$, $F=[y,z]$. Now $4D=0$, $2E=2F=8$, $[w,x]=8$ and $[y,x]=0$. The four choices of one point per cell imply
$$
D,\quad D+F,\quad D-E-8,\quad D+F-E-8\ne0.
$$
Checking the possibilities gives $2D=E+F$. Subtract this identity for $z$ and $z'$. The vector $x+y$ is a multiple of eight and $z-z'$ is even. Hence $2[w,z-z']=0$, so $B$ must again be thin along $d$. See the [scalar identity](../../proofs/Growth/TorusFiveSquareLace.lean) and the [four-point argument](../../proofs/Growth/TorusFiveSquareStitch.lean).

## Two forbidden arrangements

If all four cells of $A$ are occupied, pick one representative per cell. Suppose for each $d$ the class $A+d$ contains a pair of cells differing by $d$. With the representatives written $0,x,y,z$, the three opposite pair determinants $[x,y-z]$, $[y,z-x]$, $[z,x-y]$ vanish by the second determinant argument above. Adding the first two equations and subtracting the third gives $2[x,y]=0$. Their distinct leading directions give $2[x,y]=8$.

Likewise four points cannot share a cell if all other classes are occupied. Their third-bit labels must all differ. Halve their differences to obtain vectors at level one. For each of two opposite pairs with halved differences $w,v$ choose a point in the corresponding neighboring class. The vector $z$ to this point satisfies $2[w,z]=2[v,z]=8$. Changing the starting point inside the original cell does not affect these identities, since the original differences are multiples of four. Thus $[w,v]=2([w,z]-[v,z])=0$, and the same contradiction follows. See [both proofs](../../proofs/Growth/TorusFiveSquareFull.lean).

## The finite check

Order the classes by decreasing size. Label the three directions by the differences from the largest class to the other three. This also fixes the directions between the other classes. In each class translate the cell labels to start with a largest cell. Only four counts per class remain.

For every cell containing at least two points with distinct third-bit labels, at least one direction must be available. A direction is available if the corresponding neighbor is thin and the block bound with right side 4 holds. For three or more distinct labels every direction is required, since every three elements of $\mathbb F_2^2$ realize all three nonzero differences. If a direction is the only one available in two cells, the four-point argument applies whenever it is transverse to their separation.

The [finite test](../../proofs/Growth/TorusFiveSquareMenu.lean) enumerates the counts and applies these necessary conditions. Lean proves that an actual configuration would pass by checking [orientations](../../proofs/Growth/TorusFiveSquareAxes.lean), [neighbor information](../../proofs/Growth/TorusFiveSquareLinks.lean), [forced directions](../../proofs/Growth/TorusFiveSquareSound.lean) and [compatibility between cells](../../proofs/Growth/TorusFiveSquareNet.lean). The [kernel computation](../../proofs/Growth/TorusFiveSquareOracle.lean) shows that no tuple of total size 15 passes. The [upper bound](../../proofs/Growth/TorusFiveSquareUpper.lean) follows by restricting any larger configuration to 15 points.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
