# Five rows with counts 2, 2 and 1

> **Research history.** This note records an earlier stage of the width-125 proof. Its progress statements describe that stage. For the final result see the [completed prime-cube classification](../all-prime-cubes.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

This note adds a Lean proof that a [valid width-125 table](../finite-test.md) cannot realize a particular arrangement of five rows. It includes the earlier [heavy group obstruction](heavy-groups.md). Both results restrict possible tables. The proposed value $L(125)=390{,}625$ still depends on excluding all the remaining cases. A simple formula covering all widths is open in this project.

## What is proved

Consider a [table](../../TorusPencilFinite.lean) $T$ of length 125. Take $0\le d\le 3$, an integer $t$, and a vertical coordinate change with integer parameters $a,b$ and $5\nmid b$. A normalized point $(u,v)$ occurs if an input $x$ satisfies

$$
x\equiv t+5u\pmod{125},\qquad T(x)\equiv a+5^{d+1}b v\pmod{5^{d+3}}.
$$

Both coordinates of the normalized point are read modulo 25. For each of the five values $i$ in $\mathbb F_5$, suppose there are integers $X_i,R_i$ with $R_i\ne0\bmod5$, and three vertical coordinates $Y_i(0),Y_i(-1),Y_i(1)$ as follows.

| Input $u$ | Output $v$ | Residue of $v$ modulo 5 |
|---|---|---|
| $i+5X_i$ | $Y_i(0)$ | $c_i$ |
| $i+5(X_i\pm R_i)$ | $Y_i(-1)$ | $c_i-h_i$ |
| $i+5(X_i\pm 2R_i)$ | $Y_i(1)$ | $c_i+h_i$ |

Here $h_i\in\{1,2\}$ may depend on $i$. In each paired cell the two ordinates agree modulo 25. In particular, the statement includes information about the next digit. Just knowing the multiplicities of the first digit does not by itself give the hypotheses of this theorem.

**Theorem.** No valid table contains all these points. See [the precise coordinate assumptions](../../TorusFiveForm.lean) and [the theorem for arbitrary first row](../../TorusFiveNormalize.lean). Neither a successful JavaScript run nor a precomputed list of arrangements is assumed in the theorem.

## Why there are only eleven patterns to check

We can take $c_0=0$ and $h_0=1$ by translating and scaling the output. If necessary the two pairs in a row switch roles. The proof tracks these switches, the new radii and the carries modulo 25.

Consider an inclined line of the residues, $v=si+z$, with $s\ne0$. At each occupied point on this line subtract it and divide by five. The [projected ordinates](../../TorusFiveZone.lean) give a set with no nonvertical triple. A triple in the projection would have a determinant divisible by 25, which gives a [forbidden direction in the original table](../../TorusFiveDetLine.lean). The two projected ordinates of any double cell are distinct since $sR_i\ne0$. Thus the [column bounds](../../TorusFiveColumns.lean) apply.

It is enough to use one of those bounds. If four columns are occupied on the line and two have double cells, the missing column is the midpoint of the doubles. With missing column 4 and occupied columns $0,1,2,3$, two doubles must therefore be in either $\{0,3\}$ or $\{1,2\}$. This gives a test on three unknown rows. Scaling the input by each nonzero field element reuses that test with each of the four possible missing columns other than zero.

The [finite check](../../TorusFiveProfile.lean) examines the ten possible choices for each of the four remaining rows. Lean's kernel checks the result by reduction. The [midpoint argument](../../TorusFiveLineTests.lean) and [decoding](../../TorusFiveShape.lean) show that every radius equals one. The center is either zero throughout or

$$
c_i=A i^2+B i,\qquad A=\pm2,\quad B\in\mathbb F_5.
$$

This gives one constant choice and ten quadratic choices. Each case has a short reason that the next digits cannot be filled in.


## Constant centers

Write the three heights as $-1+5U_i,5E_i,1+5V_i$. With $i\ne j$, put $k=(i+j)/2$, $h=(j-i)/2$ in the field. Consider the left pair in row $i$, the right pair in row $j$ and the singleton in row $k$. Their determinant gives the following quantity in $\mathbb F_5$, using integer representatives $[i]$ from 0 to 4.

$$
D_{ij}=X_i+X_j-2X_k+\lambda\frac{[i]+[j]-2[k]}5-h(U_i+V_j-2E_k).
$$

Initially $\lambda=1$. The [change of input coordinates](../../TorusFiveReindex.lean) preserves this family of expressions and keeps $\lambda$ nonzero. We must avoid zero for each of the four choices of $D_{ij}\pm R_i\pm2R_j$. Thus $D_{ij}=0$ when $R_i^2=R_j^2$, and $D_{ij}=\pm R_i$ otherwise.

If four radii have the same square, relabel those four rows as $1,2,3,4$. A [linear identity](../../TorusFiveBalanced.lean) expresses the nonzero $\lambda$ as a sum of eight terms that all vanish. Otherwise the two classes have sizes two and three. We can assign the first class to $0,1$ and rescale its radii to $\pm1$. Now put

$$
(a,b,c,d,e,f)=(D_{02},D_{03},D_{04},D_{20}/2,D_{21}/2,D_{30}/2).
$$

All six are signs. [Eliminating the remaining terms](../../TorusFiveSigns.lean) gives $a-c+d-e+f=0$ and $b+2c-2d-f=0$. Five signs can sum to zero modulo five only if they are all equal. So $a=-c=d=-e=f$. The second equation then gives $b=0$, a contradiction.

## Quadratic centers

Completing the square and changing the vertical scale turns the three residues into $i^2+h$ with $h=0,2,-2$. Write the corresponding height as $i^2+h+5W_i(h)$. For a line $v=si+z$ passing through three cells, let $e_i=(i^2+h_i-si-z)/5$ and $B_i=W_i(h_i)+e_i-sX_i$. Use the following triples. A cell is shown as $(i,h_i)$.

| $s$ | $z$ | Three cells | Weight |
|---|---|---|---|
| 1 | 4 | $(2,2)$, $(3,-2)$, $(4,2)$ | 1 |
| 2 | 0 | $(0,0)$, $(3,2)$, $(4,2)$ | -2 |
| 2 | 1 | $(1,2)$, $(3,-2)$, $(4,-2)$ | 2 |
| 2 | 2 | $(0,2)$, $(1,-2)$, $(2,2)$ | -2 |
| 3 | 0 | $(0,0)$, $(1,2)$, $(2,2)$ | 1 |
| 3 | 2 | $(0,2)$, $(3,2)$, $(4,-2)$ | 2 |
| 4 | 0 | $(0,0)$, $(1,-2)$, $(3,-2)$ | -2 |

In each row of this table, write $i,j,k$ for the three input indices. Each triple forces

$$
(j-k)B_i+(k-i)B_j+(i-j)B_k=0.
$$

To see why, first take the four triples consisting entirely of doubles. Each term in the expression can be varied by a sign times its coefficient, the slope, and the relevant input displacement. Three nonzero terms with independent signs attain every residue unless all three have the same square. In that exceptional case they attain all nonzero residues. Avoiding a zero determinant therefore forces the displayed equality and gives relations on the squared radii. Those relations make the two varying terms in each remaining triple have different squares. Their signed sums again attain all nonzero residues. This proves the other three equalities.

The weighted sum from the last column cancels all variables and gives $1=0$ in the field. The [seven-line proof](../../TorusFiveSeven.lean) verifies each coefficient and carry.

## Scope of verification

The theorem assumes the coordinate arrangement in the first table. The [computational argument for the whole width](width-125.md) also has to justify when this arrangement arises and rule out the other types of rows. The [finite criterion](../finite-test.md) has been proved in Lean. The exclusion of every valid table has not. This is local research beyond [v1.2.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.2.0), with no claim of publication priority. The bundle also includes [width 27](../ternary.md) and [the formula for separated primes](../linear-range.md).

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../../LICENSE).
