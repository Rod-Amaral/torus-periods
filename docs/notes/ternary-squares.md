# Every parallel class has a missing line on a power-of-three square

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $q=3^d$ with $d\ge2$. On the square torus of side $q$, take any set with no three distinct points on a wraparound line. **At least one column is empty.** More generally, for every integer $s$ each of the two projections

$$X+sY\pmod q,\qquad Y+sX\pmod q$$

omits a value. These describe all primitive parallel classes since at least one coefficient of a primitive linear form is a unit. If there are at least $q$ points, there must also be a line containing two points in each class. See [omissions and all_projections](../../proofs/Lifts/TorusFiveArborGridAll.lean). This does not bound the total by $q-1$. There is a [nine-point cap on the nine by nine square](square-nine.md).

The smallest exponent matters. The parabola $(x,x^2)$ in the three by three square meets every column once.

## Applications inside larger rectangles

On a torus of width $a q$ and height $b q$, fix a column residue $X$ modulo $a$ and a height residue $Y$ modulo $b$, where $a,b>0$. Among the columns $X+au$ with $0\le u<q$, at least one has no point at a height congruent to $Y$ modulo $b$. There are [no coprimality hypotheses](../../proofs/Lifts/TorusFiveArborGridOmit.lean). The proof lifts a line by multiplying its two steps by $a,b$.

For a compatible graph $(x,3z(x))$ on a torus of width $3^A$ and height $3^N$, fix $2\le d\le A$ with $d<N$. In **every** input class modulo $3^{A-d}$, the outputs $z$ must vary modulo $3^{N-d-1}$. This follows by taking $a=3^{A-d}$ and $b=3^{N-d}$.

At width 729 and the smaller candidate height $3^{14}$ the [formal consequences](../../proofs/Lifts/TorusFiveArborGrid729.lean) include all the following.

| Inputs in each group | Fixed input modulo | Forbidden agreement of all outputs modulo |
|---:|---:|---:|
| 9 | 81 | $3^{11}$ |
| 27 | 27 | $3^{10}$ |
| 81 | 9 | $3^9$ |
| 243 | 3 | $3^8$ |
| 729 | 1 | $3^7$ |

The earlier result for nine inputs is stronger. It allows at most seven agreements. These tests leave both candidate periods open.

## A pair that agrees for many digits

Here is the [underlying theorem](../../proofs/Lifts/TorusFiveArborLastUniversal.lean), valid at every height. At width $3^{m+1}$, suppose a compatible graph has all $z$ values congruent modulo $3^t$. There are two inputs differing only at the last input digit with outputs congruent modulo $3^{m+t+1}$. No condition on the number of varying groups is needed.

For $t=m$ use the [last-digit groups](last-groups.md). Call the color of $x$ digit $m$ of $z(x)$. Read the inputs from the units digit. A branch fixes the first input digit. A branch is live here if at least one last-digit group in it uses two colors. We argue by induction on $m$.

* At $m=0$ a permutation of the three colors is impossible by the odd-field arc argument.
* If all three branches are live, at least one branch is [unmarked at the root](../../proofs/Lifts/TorusFiveArborLastThree.lean). Restrict to it and divide both coordinate differences by three. The induction gives a pair agreeing through $2m$ digits in the original coordinates. If it separated at digit $2m$, its nonzero direction would force the omitted colors defining a mark. This [adds the required digit](../../proofs/Lifts/TorusFiveArborLastGood.lean).
* If some branch has no varying last-digit group, its colors are decided before the last input digit. If those colors vary from group to group, the [earlier decomposition at the first varying digit](../../proofs/Geometry/TorusFiveArborLevelZoom.lean) gives a last-digit group in which an extra block of digits can be removed. The odd-field repetition argument then supplies the desired pair. If the colors are constant throughout that branch, divide out one further output digit and use induction. These cases are [single_zoom](../../proofs/Lifts/TorusFiveArborLastQuiet.lean) and [single_cut](../../proofs/Lifts/TorusFiveArborLastGuarantee.lean).

If $t>m$, remove $t-m$ common digits, preserving compatibility. If $t<m$, continue to the first varying digit or to $m$. In the former case the first-variation decomposition leaves a positive number of input digits and again permits the odd-field repetition argument. This proves the general statement.

## From the pair theorem to the square

Suppose a cap meets all columns. Select one point per column, with heights $y(x)$. The case $q=9$ follows from the [seven-column bound](square-nine.md). Otherwise write $q=3^{m+2}$ with $m\ge1$ and let $N=q/3$. The [formal embedding](../../proofs/Lifts/TorusFiveArborGridRaw.lean) uses $z(x)=3^{m+1}y(x)$ at height $q^2$. Multiplying all heights by $q$ preserves the cap property in the enlarged torus by [the equivalence for scaled lines](../../proofs/Lifts/TorusFiveArborPoolEmbed.lean).

Partition the columns by $i=x\bmod3$. Call a choice of $i$ and height residue a cell. In each column class there are $N$ points. For a slope $r\bmod3$ call a value of $y(x)-rx$ modulo three private to class $i$ if it occurs only there.

Apply the pair theorem after the shear $y(x)\mapsto y(x)-rx$. A pair in the same last-digit group has equal sheared height modulo $q$. Its column difference is a unit times $q/3$. Any point of a different column class with the same sheared height modulo three would be collinear with the pair. Thus [each slope has a private value](../../proofs/Lifts/TorusFiveArborGridPrivate.lean). If a column class has no varying last-digit group, the no-variation step of the pair proof works inside that particular class for **each** slope.

Consequently no column class is monochromatic. Otherwise a single point in another column class gives a slope contradicting privacy there. Each column class thus omits at most one height residue. Two distinct slopes cannot both have a private value in the same class. The corresponding lines would have to pass through the same two holes in the other classes. There are three slopes and three classes. It follows that [every class uses exactly two colors and contains a varying last-digit group](../../proofs/Lifts/TorusFiveArborGridHoles.lean).

## Counting in the cells

At an anchor, the $q$ ordinary slopes $s$ in $y=sx+c$ have room for one partner each. The two other column classes already take $2N$ slopes. Each partner with the same color in the same column class but with a different second input digit uses exactly three slopes. Thus [at most $N/3$ such partners are possible](../../proofs/Lifts/TorusFiveArborGridLimits.lean).

In a varying last-digit group take an anchor of either color. The second input digit is fixed in the group because $m\ge1$. At least one of the $N/3$ available columns with this second digit has the other color. So the anchor's cell contains fewer than $2N/3$ points. This works for either color, hence **both occupied cells in every column class contain more than $N/3$ points**.

Choose an occupied cell in class zero. Of the three slopes through it, at most two meet a hole in the other classes. We obtain a [line of three occupied cells](../../proofs/Lifts/TorusFiveArborGridHeavy.lean) modulo three. If the line has equation $y=a+rx$, [use coordinates](../../proofs/Lifts/TorusFiveArborGridLine.lean) $F=x$ and $G=(y-a-rx)/3$ on those cells. No three satisfy $G=sF+c$ modulo $N$.

By the [three-group theorem](three-groups.md), for the three sizes $A,B,C$ there must be an $e<m+1$ with

$$
\lfloor(A-1)/3^e\rfloor+\lfloor(B-1)/3^e\rfloor+\lfloor(C-1)/3^e\rfloor+2\le3^{m+1-e}.
$$

Each floor is at least $3^{m-e}$. This [contradiction](../../proofs/Lifts/TorusFiveArborGridImpossible.lean) proves that a column is missing. Shearing and exchanging coordinates yields the other directions.

The [pair and block results](../../proofs/Lifts/TorusFiveArborLastWideReview.lean) and the [square theorem](../../proofs/Lifts/TorusFiveArborGridReview.lean) were checked incrementally in Lean.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
