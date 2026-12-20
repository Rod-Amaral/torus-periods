# The exceptional cube at width 125

> **Research history.** This note records an earlier stage of the width-125 proof. Its progress statements describe that stage. For the final result see the [completed prime-cube classification](../all-prime-cubes.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

**Working argument for review.** The proposed value is $L(125)=5^8=390{,}625$. The exclusion below combines mathematics and finite tests. It still needs a Lean proof. No priority claim is made. The separate Lean proof of the slope theorem is described in [the preceding note](../digit-slopes.md).

The established lower and upper divisibility bounds allow exactly $5^7$ and $5^8$. At height $5^7$ a full configuration of 250 points would supply, by [row matching](../../TorusPencilReduction.lean), a compatible graph of 125 points $(x,5z(x))$. Write

$$
x=i+5j+25k,\qquad z(x)=f_0+5f_1+25A+125B+625C+3125D \pmod{5^6}.
$$

Each letter denotes a digit in $\mathbb F_5$, represented by an integer from zero to four. Compatibility means $f_0$ depends only on $i$ and $f_1$ only on $i,j$. We seek a contradiction. All calculations below refer to the [standalone checker](../check-125.mjs). No external packages or downloaded data are used.

## 1. Slope tests

For a fixed anchor $x$, a partner $u$ has horizontal order $v=v_5(u-x)\in\{0,1,2\}$. Choose $d=\min(3,v_5(z(u)-z(x))-v)$, allowing infinite valuation at zero. Its direction is

$$
t=\frac{(z(u)-z(x))/5^{v+d}}{(u-x)/5^v}\pmod{5^{3-v}}.
$$

Two partners cannot give overlapping residues modulo $125$ in the same class $d$. For a unit lift $t$ this would give a common line of direction $(t^{-1},5^{d+1})$, using the inverse modulo $125$. A nonunit can occur only at $d=3$, when the direction $(1,5^4t)$ works. Thus each first residue $s=t\bmod5$ at level $d$ has capacity 25 in weights $5^v$. A partner at the same $i,j$ has weight 25. One at the same $i$ and a different $j$ has weight five. A partner at another $i$ has weight one. A positive contribution from outside therefore forbids the corresponding slope between siblings whenever the outside contribution is present at every anchor of that sibling group.

For a fixed $i,j$ the first varying digit of $z$ on the five inputs $k$ has no nonhorizontal triple. The possible multiplicity shapes are $41$, $32$, $221$, or $5$ if the digit is constant. Every varying digit uses all nonzero slopes by [the slope theorem](../../TorusPencilSlopes.lean). At the final digit $D$, horizontal triples are forbidden too. On subsets of sizes $2,3,4,5$, the minimum numbers of slopes used by a varying intermediate digit are respectively $1,2,3,4$, counting only nonzero slopes. At the final digit the minima are $1,3,4,5$, counting all slopes. The checker verifies these assertions directly in the five-element field.

### Projection rule

For two input digits $u+5v$ and two output digits $a+5b$, consider a line $a=su+t$ modulo five. For its occupied cells the lifted ordinates are

$$
b-sv-\left\lfloor\frac{su+t}{5}\right\rfloor\pmod5.
$$

This is just the next digit after subtracting the specified affine function. A triple collinear in the projection with three different $u$ values gives a forbidden lift. Repetition of an ordinate in the same cell is also impossible if there is another occupied cell on this line, by taking a point of that other cell as anchor. The rule applies to nonzero slopes at intermediate levels and to all slopes at the last level. Here the two-digit tests are used either inside a fixed $i$ or on a graph with a further digit fixed by the first two input digits, so that the required direction cosets are saturated. In the latter application a whole branch of five equal next digits contributes to a single residue modulo 25 at an outside anchor. For clarity, the higher-precision version is detailed below.

The function projectionTable computes the 512 multiplicity vectors of subsets of the affine plane with no nonvertical triple. A line with only one occupied cell is allowed any multiplicity up to five. In particular a vector with three positive entries cannot have their sum greater than six. The checker enumerates five rows of shape $5,41,32,221$ and applies this table to each nonzero slope. An affine change of the output digit normalizes the first row. There are 8,641 profiles, including 779 without a constant row.

If all five sums on the lines of a single nonzero slope are at most five, they are all five. Among the profiles just described, this happens only when all five rows have the identical multiplicity vector. We use this balanced case several times.

### Orientations and the all-221 obstruction

In a $221$ row the output with multiplicity one is midway between the two others. With input center $t_u$, the two pairs are $t_u\pm r_u$ and $t_u\pm2r_u$ for $r_u=1$ or $2$. This description follows from the one-digit enumeration. In a $32$ row use $t_u\pm r_u$ for the pair and its complement for the triple.

In all eleven profiles of shape $221$ throughout, every double cell has all four nonzero slopes occupied by other rows. Thus the next output digit is fixed within that cell. For each of the 32 choices of orientations, the function orientations tests all triples of different rows on each inclined line. Substitution of the lifted ordinates into their determinant gives a linear expression in the five input centers and the fifteen next output digits plus a known offset. The independent sign choices on the pairs give a set of forbidden residues for that expression. The function eliminate solves the forced equalities by elimination modulo five, then checks the other constraints by enumeration of at most eight free digits. The first two input centers can be set to zero by $u+5v\mapsto(1+5b)(u+5v)+5c$. The same operation on the output clears the next digits in two distinct cells of the first row. These transformations preserve the lifting test. No assignment survives. We exclude these eleven profiles throughout.

### Two separated groups and a third digit

Here and below, a group means one value of $i$ with one specified output digit. When a pair of groups first differs at digit $A$ the relevant level is $d=2$. When they agree through $A$ and differ at $B$, or are compared at the terminal level including equal $B$, use $d=3$. For example, at $d=2$ let $s$ be the slope from one group to the other in the $(i,A)$ plane. Within one group write $V=B-sj$. For any fixed anchor in the other group, points of the same $V$ have one direction modulo 25. Thus each $V$ has at most five points. At $d=3$ use $V=C-sj$ instead. For each value of $V$ the third ordinate after subtracting a lift of slope $s+5v$ is, up to a common translation,

$$
C-sk-vj+\frac{B-sj-[V]}5 \pmod5
$$

at $d=2$, and the analogous expression with $C,D$ at $d=3$. Here $[V]$ denotes the least representative. This formula follows by expanding the direction congruence to the next digit. Two different groups determine the second slope digit $v$ by their two $V$ values and a fixed carry. As the other group's value varies, $v$ varies injectively.

In a $V$ bucket with two different $j$ values of multiplicities $m,n$, the two sets of third ordinates must be disjoint for every such $v$. Each set has full size by the outside anchor. The number of allowed translations between sets of these sizes is at most $\max(0,6-m-n)$, checked directly over the field. Thus for $m,n\ge2$ the opposite group has at most two different $V$ values. Conversely, if that opposite group occupies at least three, collisions of this type cannot happen. For three aligned groups at the first and second digits, their third ordinates must again give an allowed projection vector, now with the three different $i$ values as abscissae.

## 2. A constant branch with an external slope

The following observation applies when $f_0,f_1,A$ are fixed within one $i$, and a point of another $i$ agrees through $f_1$ but has a different $A$. The preceding projection rule forces the five rows of $B$ against $j$ to be balanced. The all-221 case is excluded. In the binary cases $41$ or $32$, a color occurs at least three times in each row. Within any cell of this color $C$ is fixed, because the other color in all four other rows supplies every nonzero slope at $d=2$. For $D$ within the cell, at least three of the five slopes are used. The four other rows of this color contribute at least $4\cdot3\cdot5=60$ units at $d=3$, but only two classes of capacity 25 are available.

In the last case $B$ is constant throughout. Then the external slope at $d=2$ fixes $C$ in each row. In each row the five final values use all five slopes, contradicting the presence of the other rows at $d=3$. This proves the observation.

## 3. If the first digit varies

Select two different branches $i,l$ of equal first digit. They exist by the odd-field pair count, as in [the reduction](../../TorusPencilReduction.lean). Within each branch $f_1$ is constant and $A$ depends only on $j$, by [the slope restriction](../../TorusPencilHeight.lean). The two branches share $f_1$ by [the first restriction](../../TorusPencilLock.lean).

If one branch has constant $A$, Section 2 forces the other to have the same constant. Otherwise both vary. In this latter case $B$ is fixed in each row $j$ by the slope restriction applied to the reduced graphs. For every row, the other branch has a different $A$ somewhere. This uses a nonzero slope at $d=2$, so $C$ is fixed within the row. Now $D$ uses all five terminal slopes. No $A$ can be shared across the branches, and two rows of the same $A$ in one branch must have distinct $B$. Three such rows would require three distinct nonzero slopes in $(j,B)$, but at least two of the four are occupied by the other branch. Hence each $A$ occurs at most twice. The two branches would require six different $A$ values.

It remains to consider the two branches with the same constant $A$. Within each branch examine the five-row profile of $B$. The other branch supplies a terminal slope at every point. If $B$ is constant in one row, any different $B$ in another row forces $C$ constant there, making $D$ use all five slopes. If $B$ is constant throughout the branch, each row must have varying $C$ because of the external terminal slope. The projection test on $C$ then has all five slopes available for testing, including zero. The same three-row check used in Section 4 forces every row to be $221$, already excluded.

Thus both $B$ profiles have no constant row. The checker finds in each a cell of size three or four where the available nonzero slopes force $C$ constant. A four forces at most one $B$ color in the other branch, impossible. A three allows at most two colors. The checker verifies that a two-color profile without a forced four has type $32$ everywhere. In both branches every cell now has constant $C$, since all four nonzero slopes to other rows are occupied. At a triple cell the three terminal slopes leave two available, already occupied by the other branch's two colors. That other branch contributes 25 units. The other four rows of the same color in this branch contribute at least 40 more. This exceeds the combined capacity 50.

## 4. Constant first digit and varying second digit

Assume $f_0$ is constant and $f_1$ varies somewhere. Call a branch $i$ variable if its $f_1$ varies with $j$. Within a variable branch $A$ is fixed in each row $j$. Indeed the $f_1$ variation fills nonzero classes at $d=0$ within the branch. A point at a different $i$ with a different $f_1$ supplies a nonzero slope at $d=1$, which also fixes $B$ in the row whenever such a point exists.

### Excluding a mixture

Suppose branch $i$ has $f_1=a$ constant. Some other branch has a point of a different $f_1$. Its slope $s$ at $d=1$ forces $A-sj$ to be balanced on branch $i$. If $A$ were constant throughout $i$, that branch would have no internal $d=0$ contribution, and [the first restriction](../../TorusPencilLock.lean) would force $f_1=a$ everywhere. The all-221 profile is excluded. Thus $i$ has a common binary profile for $A$, of shape $41$ or $32$ across all rows.

At slope $s$, every value of $A-sj$ in this branch contains two cells with sizes adding to five. By the translation bound in Section 1 the opposite group at this $f_1$ has a single value of $A-sj$. In particular no other constant branch can have a different $f_1$, since its own $A-sj$ would be balanced. In any variable branch $l$ a value $a'\ne a$ occurs at most once among the five rows. Indeed $A$ is fixed per row and two such rows agreeing in $A-sj$ would fill the class at $d=1$ from one another, conflicting with branch $i$. The only possible shape is therefore $41$, with four occurrences of $a$.

There is at least one variable branch. For every constant branch write $h$ for its more frequent $A$ color. Among the other branches having $f_1=a$, the occupied nonzero slopes at $d=2$ from $h$ number at most two. This follows from the local multiplicity test in Section 5 with no terminal requirement. If there are at least two such slopes, type $41$ is impossible.

Suppose first there are at least two variable branches. At each of their four rows with $f_1=a$, both $A$ and $B$ are fixed, since a different variable branch supplies a different $f_1$. Some $A$ of the constant branch differs, so $C$ is fixed by the slope at $d=2$. All five terminal slopes then occur within the row. Its $A$ must therefore avoid both colors of every constant branch. If three of the four rows shared an $A$, their $B$ values would have to be distinct. The graph of these three values requires three distinct nonzero slopes at $d=2$, but the constant branch already occupies two of the four. Hence there are at least two distinct $A$ values among the four rows. Choose two of them in each variable branch. The function smallMixtures enumerates these pairs and the two colors of each constant branch. There is no assignment with disjoint colors across the two types and at most two nonzero slopes from each constant branch's more frequent color. To normalize, any one-, two- or three-element subset of the five branch indices can be taken to an initial segment by an affine map. Normalize the first ordered pair of colors to $0,1$ as well.

Suppose instead there are four constant branches. Each of them has at least one other such branch providing two $A$ values. Thus its exterior mask has at least two bits, counting slope zero if the same $A$ occurs. The local test excludes $41$ even with this weaker condition. All four branches have type $32$ throughout, and both colors are heavy in the sense defined below. The function fourConstants applies the three-group rule of Section 5 to these four branches and the same two-slope bound to their more frequent colors. There are no assignments. This separate test makes no assumption on $B$ in the sole variable branch.

### All five branches variable

Now both $A$ and $B$ are fixed within every $(i,j)$ cell. The profile of $f_1$ against $i$ is among the 779 variable profiles of Section 1. Here the coarse cells count rows $j$. When comparing different branches on a nonzero $f_1$ slope, a row of five $k$ values occupies a whole direction modulo 25 at the other branch. Thus the projection test, including the all-221 obstruction, applies to the row coordinates $j$ and next digits $A$.

Fix a color $a$ of $f_1$. Consider an occurrence of either of these coincidences.

* Two different branches with the same $a,A$.
* Two rows of one branch with the same $a,A,B$.

In each affected row $C$ must vary with $k$, since a constant $C$ would make $D$ use all five slopes, already conflicting with the other row at $d=3$. The varying $C$ then uses every nonzero slope at $d=2$. Therefore every other branch with color $a$ must have that same $A$, and every row of the same $a,A$ in the affected branch must have the same $B$. If $a$ occurs in at least two branches, the coincidence propagates throughout $a$. The digit $A$ is common to all these branches and $B$ is common within each. If $a$ occurs in only one branch, simply leave it unconstrained in the profile test.

In the shared case, suppose there are three rows of color $a$ in one branch. Their $C,D$ digits form a three-row configuration of five points in each row, and an external branch supplies a terminal slope $s$ from its $B$ value. The function threeRows enumerates necessary conditions. It applies the projection test in every direction and checks that enough terminal slopes remain in each cell. The three row indices can be normalized to $0,1,2$ since any three residues in $\mathbb F_5$ are an arithmetic progression in some order. The first row's colors can be affinely normalized. Every surviving row has type $221$. For $C-sj$, the five buckets have multiplicities across their nonempty rows of one of two forms.

$$
(11,12,2,22,22)\quad\text{or}\quad(1,1,122,22,22).
$$

For instance $22$ means that two different rows have two points each. The translation bound gives at most two occupied buckets in the external branch. Every external row needs at least two different $C$ values, so it uses both buckets. Two such rows would have a collision with multiplicities adding to at least four in some bucket. This is impossible by the translation bound in reverse since the original branch occupies all five buckets. Consequently when a branch has at least three rows of this color every other branch has at most one.

If neither coincidence occurs, the $A$ supports for color $a$ in different branches are disjoint. Within a branch the allowed changes in $A$ avoid the occupied $d=1$ slopes to different $f_1$ values in other branches. In rows with a given $a,A$ the $B$ values are distinct and form an arc. Three such rows need three nonzero slopes, leaving at most one nonzero external slope at $d=2$. Four such rows leave none. The projection table also applies to the $A$ values against $i$ for each fixed $a$, with one further digit $B$ fixed per row.

The function secondDigit uses these necessary conditions independently for each $a$, allowing the coincidence exception above. It leaves exactly the eleven all-221 profiles, already excluded.

## 5. Constant first two digits

Now $f_0,f_1$ are both constant. If $A$ is constant everywhere, there is no nonzero class at $d=0$, contradicting [the full-class theorem](../../TorusPencilCritical.lean). Section 2 then rules out any branch with constant $A$. Thus each branch $i$ has a five-row profile of $A$ on the $j,k$ inputs with at least two colors.

### Local multiplicity test

Fix $i$ and a color $h$ of $A$. Its mask consists of the slopes $(A'-h)/(i'-i)$ to all points in other branches. At least two slopes occur. Separate the nonzero slopes at $d=2$ from the bit for zero. That bit records the presence of the same color in an outside branch, which imposes a terminal constraint at $d=3$. The function localTests proceeds as follows.

1. For each row $j$ enumerate the multiplicities of $B$ on the $k$ positions of $h$. The digit may vary only along nonzero slopes unused at $d=1$ by points of other $A$ colors in other rows of this branch. Enforce the one-digit rule on the selected positions. This is a relaxation, since the positions for different colors need not be consistent in this test.
2. On each inclined line in $(j,B)$ enforce the projection table and, if its slope is in the exterior mask, total multiplicity at most five. The latter follows from the $V$ bucket bound of Section 1.
3. For each fixed $B$ enumerate $C$ multiplicities in the rows. Forbid nonzero slopes already used at $d=2$ by the exterior mask and by rows of this color having different $B$. In $(j,C)$ check the projection table on all lines. If the zero bit was set, choose just one slope from an external point of this same $A$ and impose its bucket bound of five. We can take that terminal slope to be zero by replacing $C$ by $C-sj$ within the fixed $B$. This changes no within-row differences and merely permutes the directions tested on $(j,C)$.
4. In the last digit $D$, every cell must still have enough directions for an arc of its size, avoiding both the selected terminal slope when present and the slopes to all other occupied rows within the same $A,B$.

A translation of the digit being chosen puts a most frequent value of the first occupied row at zero. The search caches each subproblem by its row sizes, forbidden slopes and external mask. It enumerates masks independently for every color of every branch. Thus it can keep infeasible profiles, but the stated constraints are necessary. The first pass leaves 691 profiles with a locally acceptable mask of size at least two at every color, after excluding constant and all-221 profiles. When a branch has just two colors, both have total multiplicity at least eight.

No mask can have size two. Such a mask would put all four other branches on the same two lines through $(i,h)$, with both lines occupied at every branch. At least one of the lines has nonzero slope. The anchor in $(i,h)$ sees at least $4\cdot8>25$ partners on this slope. Requiring at least three mask bits at every color leaves 96 profiles.

### The heavy cells

Call $(i,h)$ heavy when $h$ occurs at least twice in every row of branch $i$. Among the 96 profiles there are two exceptional families.

* Nine have masses $11,8,6$. Here the next digit is forced within every cell of multiplicity at least two. The orientation test in Section 1 rejects all choices.
* Twenty have masses $10,10,5$ and every row is constant. Each of these three colors must be private. Indeed a row of five identical $A$ values has $B$ fixed by another row of a different color, then $C$ fixed by a nonzero external slope. The final digit uses all five slopes. A different branch cannot use this $A$ at all. The other four branches therefore use exactly the two remaining colors. From every color of this exceptional branch, all four nonzero slopes are now present, by looking at just one fixed remaining color in all four other branches. The mask consisting of all four nonzero slopes is ruled out for at least one of the three colors.

Every remaining profile has two heavy colors and at least one of them has mass at least eleven. For each heavy color, $B$ is constant within each row as checked from the available slopes. Call one of the two colors of mass at least eleven distinguished, choosing either if both qualify.

**Three-group rule.** On a nonhorizontal line in the $(i,A)$ plane joining two heavy cells, the map $j\mapsto B-sj$ is a permutation in each. Indeed the opposite cell has at least three $V$ values. This follows from the bucket bound of five when its mass is at least eleven. If the mass is ten, all rows have size two, and each bucket has even size at most four. The translation bound therefore prohibits a collision of two rows. If three heavy cells are on one nonhorizontal line and one is distinguished, choose a row of size at least three there. At any second slope digit, each other cell has a matching row of size at least two by the permutation property. This would give a forbidden projection with multiplicities at least $3,2,2$. Four cells are impossible even with multiplicities $2,2,2,2$. The same reasoning applies to four constant branches of type $32$ in Section 4, since those branches all agree through $f_1$.

The function heavySupports enumerates the two heavy colors at each of the five branches, normalizing the first ordered pair to $0,1$. Under the three-group rule there are just sixteen assignments, all with the same two heavy colors in every branch.

### Last contradiction

Fix one common heavy color. From it, the opposite heavy color in each of the four other branches gives all four nonzero slopes. Thus $B-sj$ is a permutation for every nonzero $s$, forcing $B$ to be constant over all rows of this heavy cell. These four slopes also force $C$ fixed within each row, since every nonconstant assignment on at least two points would use a nonzero slope.

Compare the five heavy cells of this fixed color in the $(i,B)$ plane at the terminal level. For any direction $s$ to another of them, including zero, the same permutation argument shows that $C-sj$ is a permutation. If two directions occur from a given cell, the one-digit enumeration shows that $C$ is affine in $j$. Then the projection on its own slope has multiplicities at least $2,2,2,2,2$, impossible in the projection table. Therefore all five $B$ values must lie on one line as a function of $i$. Along that line all five cells have a permutation $C-sj$. At the next slope digit every one of them supplies a matching row of size at least two. This again violates the projection table. This completes the proposed exclusion.

## Verification status

Run the checker with Node.js. The finite multiplicity tests and the small field computations are executable. The claim that these tests exhaust the configurations uses the arguments in this note. Those arguments, and the correctness of the enumerations, still need formal verification. The value $390{,}625$ should be treated as a candidate pending those checks.
