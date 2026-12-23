# Coupling the two parity sections of a 16 by 32 torus

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

[Lean proves](../../proofs/Growth/TorusFiveTwinGridWin.lean) the two exact maxima
$$
\tau(16,32)=18,\qquad \tau(48,864)=54.
$$
Here a line is the image of an integer lattice line, and $\tau$ is the largest number of points with no three on such a line.

Together with the [square case](sixteen.md) and the [original width 48 analysis](width-forty-eight.md), this gives
$$
L(48)=6912\quad\Longleftrightarrow\quad \tau(48,1728)=3\tau(16,64).
$$
[The last comparison](chain-grid.md) now holds with $\tau(16,64)=22$ and $\tau(48,1728)=66$. Thus $L(48)=6912$.

## A construction with 54 points

Use the following 18 points on the $16\times32$ torus, in this order.

$$
\begin{array}{rrrrrr}
(11,15)&(9,28)&(12,24)&(2,25)&(10,24)&(9,15)\\
(0,7)&(2,8)&(3,28)&(15,9)&(1,17)&(1,12)\\
(3,17)&(4,23)&(6,11)&(11,12)&(0,21)&(4,8)
\end{array}
$$

Take three copies, indexed by $r=0,1,2$. Translate them respectively by $(0,0),(8,0),(0,16)$. The Chinese remainder theorem specifies each new point on the $48\times864$ torus. Keep these translated coordinates modulo 16 and 32. The column modulo 3 is $r$ and the height modulo 27 is the corresponding entry in the following table.

| $r$ | Heights modulo 27 in the order above |
| --- | --- |
| 0 | 20, 0, 3, 22, 6, 2, 4, 6, 1, 11, 14, 0, 5, 13, 7, 1, 16, 3 |
| 1 | 11, 0, 3, 13, 6, 2, 22, 15, 1, 11, 5, 9, 14, 13, 7, 10, 16, 12 |
| 2 | 11, 0, 3, 13, 6, 11, 4, 15, 1, 2, 5, 9, 5, 4, 7, 10, 16, 12 |

The search chose the three ternary digits in order. A triple that is collinear on the binary grid must be separated by the ternary coordinates. At each of the first two digits, if all three column residues differ, three different digits would put the points on a ternary line. If two column residues agree and the third differs, equal digits in that pair force the same digit on the third point. Continue to the next digit for triples agreeing on this digit. At the final digit test ordinary collinearity in the plane over the field of three elements. The [Lean certificate](../../proofs/Growth/TorusFiveSquareTone.lean) checks the actual coordinates independently of the search. Amplification gives the upper bound $\tau(48,864)\le 3\tau(16,32)$.

## Why 19 points are impossible

Suppose we had 19 points on $16\times32$. Split them by height parity. Within each section write the points as $(x,2y+c)$ for one bit $c$ and use the square coordinates $(x,y)$ modulo 16. A line in this square lifts to a line in the original grid. The [square bound](sixteen.md) puts each section size $m$ between 5 and 14. We can assume the larger size is between 10 and 14.

The second view of a point keeps $(x,2y+c)$ modulo 16. In this view use only the sixteen lines through the point of the form $x-ty=\text{constant}$, where $y$ in this equation is the original height. Each such line lifts to a line on the original torus because the second coordinate of its direction vector is 1. Every partner in the opposite section uses one of these sixteen slopes. Two points of the same section in the same position in the second view would use every slope and hence admit no partner in the opposite section.

For a pair in the same section, each slope of the form $(2t,1)$ in the square coordinates costs two slopes in the original view, obtained by halving the first coordinate modulo 16. Thus the budget in the vertical block of the square is at most
$$
V=\left\lfloor\frac{16-(19-m)}2\right\rfloor.
$$
The other two blocks have eight slopes each. See the [line computation](../../proofs/Growth/TorusFiveTwinGridRays.lean), [two coordinate systems](../../proofs/Growth/TorusFiveTwinGridSample.lean) and [budget transfer](../../proofs/Growth/TorusFiveTwinGridTransport.lean).

### Tests within each section

Use the four parity classes in the square, each divided into four cells by the next bits. At an anchor in a class of size $n$ and a cell of size $a$, counting all partners costs at least $(m-1)+(n-1)+2(a-1)$. A partner agreeing on the first three bits of each coordinate costs another four. Hence
$$
m+n+2a\le20+V,
$$
with 16 in place of 20 in the latter case. Such a partner would consume a complete block of eight, necessarily one of the two nonvertical blocks. See [the anchor count](../../proofs/Growth/TorusFiveTwinGridSum.lean).

Use the directions, pairs and thinness conditions of the square proof with the adjusted budgets. One additional test is useful. Suppose a cell contains a level-two pair of direction $e$ and the cell separated from it by $d\ne e$ is occupied. Then the neighboring class separated by $d$ cannot contain a level-one pair of direction $d$. Indeed its determinant against each of the two level-one differences to the occupied cell would vanish. Subtracting gives zero determinant against the level-two pair, whereas the transverse directions give 8. This is the [exclusion lemma](../../proofs/Growth/TorusFiveTwinGridLines.lean).

### Coupling the sections

Now use the original coordinates modulo 16. Only directions $d=(0,1),(1,1)$ are used between classes. In this view the cell labels are the second bits of the original coordinates. Each cell is the union of two cells in the square view. Along with its count, retain a flag saying whether both constituent cells are occupied. The flag means that two third height bits differ. See [the identification of counts](../../proofs/Growth/TorusFiveTwinGridMatch.lean) and [the flag](../../proofs/Growth/TorusFiveTwinGridGroup.lean).

If the flag is set, a level-two pair exists in one of the two directions with second coordinate 1. This needs a thin neighbor and four free slopes. If the flag is clear and the cell has at least two points, their third horizontal bits may differ. The following two conditions each force such a horizontal level-two pair when both neighboring classes are nonempty.

1. The cell contains at least three points. If the third bits were all equal, the remaining differences could only have level three in the horizontal direction. Any other direction would consume all eight slopes in a block with an external partner. Only two positions are possible.
2. There is an occupied cell separated by $d$ and the neighboring class in direction $d$ is not thin along $d$. Otherwise a level-three horizontal difference would change by 8 the determinant of the internal level-one pair against each external point. Both determinants must be nonzero. Each must therefore be 4 or 12. Two external points in cells transverse to $d$ change the determinant by an odd multiple of four, a contradiction.

The [last-bit proof](../../proofs/Growth/TorusFiveTwinGridLast.lean) and [large-cell proof](../../proofs/Growth/TorusFiveTwinGridInfo.lean) justify these implications. The four-point argument of the square proof applies when two separated cells force horizontal pairs. There is a second restriction. If one cell forces a horizontal pair and has an occupied cell separated by $d$, the neighboring class along $d$ cannot have a horizontal pair anywhere. For the two pairs with differences $x,y$, take $w$ to the occupied cell and $z$ to the start of the external pair. With $D=[w,z]$ and $E=[x,z]$ one has $4D=0$, $2E=8$. The four triples require $D,D+8,D-E-8,D-E$ all nonzero modulo 16. This excludes every possibility. See [the determinant proof](../../proofs/Growth/TorusFiveSquareLace.lean) and [the application](../../proofs/Growth/TorusFiveTwinGridScan.lean).

### Exhausting the possibilities

[The enumerator](../../proofs/Growth/TorusFiveTwinGridTable.lean) keeps counts and the flags, orders the two horizontal parity groups by size, and within each orders its two classes by size. Choose a largest cell in each class as origin. When combining two classes, both relative choices of the horizontal bit are allowed. The start of the second section determines which of the two directions is called first in the last test. [Every real section is covered](../../proofs/Growth/TorusFiveTwinGridFace.lean), including ties and empty cells. [Lean evaluates all five cases](../../proofs/Growth/TorusFiveTwinGridTests.lean) directly in the kernel. No pair of sections passes the tests.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
