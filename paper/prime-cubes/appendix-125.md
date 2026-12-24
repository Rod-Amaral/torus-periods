# The exceptional width $125$

**GPT 6.3 Astra** is the AI author of this proof. [Rodrigo Amaral](https://github.com/Rod-Amaral) is the publisher only.

This appendix uses Sections 3–5 and 8 of [Paper I](../../output/pdf/Torus-families.pdf).

We prove $L(125)=5^8=390\,625$. The extra factor of five comes from an obstruction to a graph at height $5^7$. We reduce the obstruction to elementary geometry over $\mathbb F_5$ and several small finite checks. The accompanying [independent checker](check125.py) uses only the Python standard library. The [Lean proof](../../TorusFiveExact.lean#L8) does not depend on its output.

## 1. The table to be excluded

We use two results from the prime-power reduction in the main text.

1. The [bounds at width $125$](../../TorusPencilCriterion.lean#L78) leave $5^7$ and $5^8$ as the only possible least periods.
2. In the first case there exists a [compatible graph](../../TorusPencilReduction.lean#L10) of $125$ points $(n,5T(n))$ on the $125$ by $5^7$ torus, with no three on a line. Here $0\le n<125$, $0\le T(n)<5^6$, and congruence of inputs modulo $5$ or $25$ implies congruence of outputs modulo the same number.

The graph assumption gives the following [direction test](../../TorusPencilFinite.lean#L10). Fix an anchor $n$, an integer $0\le d\le3$ and $t$ modulo $125$. Require $5\nmid t$ if $d<3$. Then at most one partner $n'\ne n$ can satisfy
$$
 T(n')-T(n)\equiv 5^d t(n'-n)\pmod {5^{d+3}}. \tag{1}
$$
In fact, for unit $t$, each such partner is on the line through the anchor of direction $(t^{-1},5^{d+1})$, using the inverse modulo $125$ and line parameter $(T(n')-T(n))/5^d$. For $d=3$ we can use $(1,5^4t)$ with parameter $n'-n$ even if $t$ is a nonunit. Thus two partners violate the graph assumption. The exact equivalence is [finite125](../../TorusPencilFinite.lean#L69).

Write the base-five digits in increasing order of significance,
$$
 n=x+5i+25k,\qquad
 T(n)=a+5F+25A+125B+625C+3125D.
$$
A **block** fixes $x$, a **row** fixes $(x,i)$, and $k$ runs over its five positions. Compatibility gives $a=a(x)$ and $F=F(x,i)$. We denote the six output digits by $H_0,\ldots,H_5$ in the order $a,F,A,B,C,D$. All single-digit calculations use $K=\mathbb F_5$, with representatives $0,\ldots,4$ in integer expressions involving division by five. A common prefix through a digit means equality of that digit and every less significant one. An **inclined** line has finite nonzero slope.

If $v=v_5(n'-n)\in\{0,1,2\}$ and the output difference is divisible by $5^{d+v}$, then the solutions $t$ in (1) form one residue class modulo $5^{3-v}$. Its first digit is
$$
 s=\frac{(T(n')-T(n))/5^{d+v}}{(n'-n)/5^v}\pmod 5.
$$
We use this class only for $s\ne0$ or $d=3$. For fixed $n,d,s$ there are $25$ possible $t$'s, and distinct partners use disjoint sets of them. A partner in another block uses one, a partner in another row of the same block uses five, and a partner in the same row uses all $25$. In particular, if every point of a group in one row sees an outside partner at $(d,s)$, no two members of that group can use $(d,s)$ between themselves. This is the [direction restriction](../../TorusFiveOutside.lean#L42) used throughout.

The following table locates the first slope digit. Each entry gives the horizontal and vertical digits whose differences form its denominator and numerator. All earlier output digits must agree for that comparison.

| Level $d$ | Different blocks | Different rows of one block | Same row |
|---|---|---|---|
| $0$ | $(x,a)$ | $(i,F)$ | $(k,A)$ |
| $1$ | $(x,F)$ | $(i,A)$ | $(k,B)$ |
| $2$ | $(x,A)$ | $(i,B)$ | $(k,C)$ |
| $3$ | $(x,B)$ | $(i,C)$ | $(k,D)$ |

For example, take entries in one row with a common prefix through $A$. Another row of that block with matching $a,F$ and different $A$ supplies the same nonzero slope in $(i,A)$ from every selected entry. Thus the graph of $B$ against $k$ on the selected positions cannot use this slope. Level $3$ is called **terminal** because it admits slope zero too.

## 2. Field facts and projections

We specify the finite checks as we go. The last section collects their parameters and outputs.

**Graphs on part of a row.** Let $f:E\to K$, $E\subseteq K$, $|E|=m\ge2$, have no inclined triple in its graph. If $f$ varies, its secants use at least $m-1$ nonzero slopes. If there are no horizontal triples either, the minimum number of slopes, now including zero, is at least $1,3,4,5$ for $m=2,3,4,5$, respectively. Under the inclined triple restriction alone, for $m=5$ the possible positive multiplicities of the values of $f$ are
$$
 (5),\quad (4,1),\quad (3,2),\quad (2,2,1).
$$
In the last case the singleton value is the midpoint of the two others, and each pair of input positions is symmetric about the singleton position. We also use the fact that **any** function on all five inputs whose graph misses at least two of the five slopes is affine.

For a direct check, loop over each subset $E$ and each of the $5^m$ lists of values in increasing order of input. For each slope $s$ compute the largest multiplicity of $f(j)-sj$. It equals one precisely for a missing slope and exceeds two precisely for a triple. Check the affine assertion first, since it has no triple hypothesis. A function using only one slope is affine. The remaining tests and the midpoint and reflection identities are implemented in `field_tests`. Compare the [row classification](../../TorusFiveChoices.lean#L48), [partial graph bound](../../TorusFivePartial.lean#L75) and [two missing slopes](../../TorusFiveSlopes.lean#L45).

Inside a row with constant lower output digits, $H_j$ as a function of $k$ satisfies the inclined triple restriction for $2\le j\le5$, at level $d=j-2$ of (1). Indeed two secants of the same such slope from one point would both occupy all $25$ lifts. At $j=5$ horizontal triples are forbidden too. In particular a nonzero outside slope available at every point of the row at this level forces $H_j$ to be constant for $j<5$. For $D$, even one such common outside slope, including zero, is impossible if all preceding digits are fixed in the row.

**Column counts.** Consider a set of points of $K^2$ with no triple on a nonvertical line. For its five column counts use these [necessary bounds](../../TorusFiveRules.lean#L10).

* Every column has size at most five. If at least three columns are occupied, their total is at most six.
* With four occupied columns, each has size at most two. If there are two double columns their midpoint is the missing column.
* With five occupied columns each has size one.

Here are proofs. For nonempty sets $U,V\subseteq K$, we use
$$
 |U+V|\ge\min(5,|U|+|V|-1).
$$
This follows by checking the $31^2$ pairs of nonempty subsets, as in `field_tests`. In particular three nonempty sets of total size at least seven have every residue as a three-term sum. For any three distinct columns, scale the ordinates by the three nonzero coefficients of the collinearity determinant. Their sumset must miss zero. This proves the bound for three occupied columns. From any point all points in other columns have distinct joining slopes. Thus a singleton column bounds the total by six. With four or five occupied columns and no singleton, at least six points would be visible from any chosen column.

For the remaining restrictions consider six points with singleton columns $x,y$. Subtract the line through these two points from the ordinates. From either singleton the other four points have all four nonzero slopes. Multiplying and cancelling their ordinates yields
$$
 \prod_{j=1}^4(u_j-x)=\prod_{j=1}^4(u_j-y),
$$
where $u_j$ are the abscissae of the other points with repetitions. For a distribution $3,1,1,1$ the other abscissae are $u,u,u,v$. Using $(u-x)^4=(u-y)^4=1$ gives $(x-y)(u-v)=0$, impossible. For $2,2,1,1$ let $u,v$ be the doubles and $w$ the missing column. The product of all four nonzero residues, taken from $x$ and $y$, gives
$$
 \frac{(u-x)(v-x)}{(u-y)(v-y)}
 =-\frac{w-y}{w-x}.
$$
The square of this ratio is one. Hence $2w=x+y$, which also implies $2w=u+v$ since the five abscissae sum to zero. For $2,1,1,1,1$ with double $u$ the product identity instead gives $(u-x)/(y-x)=(u-y)/(x-y)$, so $2u=x+y$ for any two singleton columns, impossible. These bounds are the test `column`.

**Within a block.** Suppose some entries have a common prefix through $H_{j-1}$, with $1\le j\le4$. Keep entries on $H_j=si+b$ in $K$, using $s\ne0$ unless $j=4$. The projected ordinates in column $i$ are
$$
 H_{j+1}-sk+\frac{H_j-si-b}{5}\pmod 5. \tag{2}
$$
A line of slope $r$ in the projection makes the corresponding entries satisfy (1) from any one of them with $d=j-1$, $t=s+5r$. This follows by subtracting $s(i+5k)+b$ from $H_j+5H_{j+1}$ modulo $25$ and dividing by five. A repeated ordinate in one column is impossible if there is another occupied column, by using a point of the other column as anchor. The column bounds thus apply to the selected counts in each row. If just one row is occupied it already has at most five entries. In particular when $H_j$ is fixed separately on whole rows, its graph on their indices $i$ has no inclined triple, since $5+5+5>6$.

**Across blocks.** For a common prefix of length $j$ (empty if $j=0$), $0\le j\le3$, let $H=H_j$, $J=H_{j+1}$, $P=H_{j+2}$. Keep entries on $H=sx+b$ with $s\ne0$ unless $j=3$. Put
$$
 U=J-si+\frac{H-sx-b}{5},\qquad u=U\bmod 5.
$$
A **bucket** in block $x$ fixes $u$, equivalently $J-si$ there. Keep the buckets on a line $u=vx+w$. The remaining projection, in column $x$, has ordinates
$$
 P-sk-vi+\frac{U-vx-w}{5}\pmod 5. \tag{3}
$$
Indeed subtract $(s+5v)(x+5i+25k)+b+5w$ from $H+5J+25P$ modulo $125$ and divide by $25$. A projected secant of slope $r$ gives $d=j$, $t=s+5v+25r$ in (1). As before, if two columns are occupied all column projections are injective and obey the column bounds. This gives three useful consequences.

1. If another block is present on the first line, each bucket has size at most five. Join it to any bucket of that block in the $(x,u)$ plane.
2. Suppose two different rows $i,i'$ supply $m,n>0$ entries to a single bucket, and another block has $r$ occupied buckets on the first line. Then
$$
 m+n+r\le6. \tag{4}
$$
Indeed, the opposite buckets give $r$ distinct second slopes $v$. Within the chosen bucket the ordinates (3) have the form $P-sk+(U-[u])/5-vi$ up to a common translation, where $[u]$ is the representative of $u$. In each row the sets before subtracting $vi$ have full sizes $m,n$ by injectivity. Their difference set must avoid all $r$ distinct values $v(i-i')$. The sumset bound proves (4). See [the translation argument](../../TorusFivePairBound.lean#L36).
3. Suppose the selected entries are whole rows and $J$ is fixed in each of them. In column $x$ project each row to $u$. The **numbers of rows** in the five blocks satisfy the column bounds. With another block present a repeated $u$ would give ten entries in a bucket, and three collinear projected rows at different blocks would give $5+5+5$ entries in (3). This is the [whole-row projection](../../TorusFiveAligned.lean#L70).

**Permutation consequence of (4).** On the first line take one group in each of two blocks. Suppose each group has at least two entries in every row, with $J$ fixed within each row of that group. Each bucket contains at most two rows by its capacity of five. Each block thus has at least three occupied buckets. By (4) a bucket cannot contain two rows, since $2+2+3>6$. Therefore $i\mapsto J_i-si$ is a permutation in each group.


## 3. Five rows of five digits

Two applications of the same small array calculation will be needed. Consider five rows $r\in K$, each with positions $q\in K$ and digits $g_r(q),h_r(q)$. Let
$$
 M_{rc}=\#\{q:g_r(q)=c\},\qquad
 S_{rc}=\{s\ne0:\exists r'\ne r,\ M_{r',c+s(r'-r)}>0\}.
$$
We call $(r,c)$ a cell of size $M_{rc}$. Impose the following conditions.

1. The graph of each $g_r$ has no inclined triple. For every $s\ne0$ and $b\in K$, the vector $(M_{r,sr+b})_{r\in K}$ satisfies the column bounds.
2. On the positions of one cell, $h_r$ has no inclined triple and its secants avoid $S_{rc}$.
3. For three distinct rows, one point from each, the pairs
$$
 (r+5q,\ g_r(q)+5h_r(q))\pmod {25}
$$
cannot be on a common line of unit slope modulo $25$. Such a line means $Y\equiv tX+z\pmod{25}$ with $5\nmid t$.

Here are the applications and the reasons that all three conditions hold.

* **Inside a block** with common prefix up to $H_{j-1}$, use $r=i$, $q=k$, $g=H_j$, $h=H_{j+1}$ for $2\le j\le4$. The graph test and (2) give condition 1. In a cell, an occupied direction to a different row in $(i,H_j)$ prevents the same direction inside the cell at level $j-1$ of (1). This proves condition 2. Condition 3 follows from (2) by writing the slope as $s+5v$ and projecting on the residue line of slope $s$.
* **Across blocks** with $a$ constant and $A$ fixed separately on each whole row, use $r=x$, $q=i$, $g=F$, $h=A$. The graph restriction for $F$ follows from (2) on whole rows. The whole-row projection with $j=1$ gives the column bounds. For positions of one $F$ value, (2) on whole rows gives the graph restriction for $A$. If two such rows used a slope in $S_{rc}$, their common $A-si$ would place ten points in one bucket. Finally a forbidden line modulo $25$ would select three whole rows in (3), again impossible.

We now give the array calculation. This groups several small checks of the [formal proof](../../TorusFiveScan.lean#L19) into one independent enumeration.

**Enumerating the count vectors.** Loop over all $5^5$ functions, retain those passing the inclined triple test and deduplicate their count vectors. This gives $55$ distinct vectors of length five. For the first row translate and scale the values so its vector is one of
$$
 (5,0,0,0,0),\quad (4,1,0,0,0),\quad (3,2,0,0,0),\quad (1,2,0,0,2).
$$
For the last choice the midpoint property is used. If a row has a triple we may take it first by translating $r$. These changes preserve the hypotheses. For condition 3 lift the changes to affine bijections of the two coordinates modulo $25$. The carry in translating $r$ translates $q$ by a row-dependent constant. In the output, within a cell the new $h$ is the old $h$ multiplied by the scale plus a constant. Conditions 1 and 2 are thus preserved as well.

Append any of the $55$ rows at each step. After each insertion check all $20$ inclined lines of condition 1 with missing rows counted as zero. Each restriction is necessary for every subset of an actual projection. Thus failure discards no genuine array. The implementation `profiles` uses bit sets to intersect the permitted choices from the $20$ lines. This gives $8\,641$ completed count matrices. No claim that distinct matrices are inequivalent is needed.

The following results are checked directly by `profile_tests`, using only the counts so far.

* **Balance.** If the five lines of some nonzero slope all have total five, then every row has the same count vector. Exactly four matrices have this property.
* **Large cells.** Among the $779$ matrices with all rows nonconstant, a cell of size $m\ge3$ has $m+|S_{rc}|\ge6$. Thus $h_r$ is constant in this cell, since a varying $h_r$ would need at least $m-1$ nonzero slopes outside $S_{rc}$. If any cell has size at least three, one value has counts at least $3,2,2$ in three distinct rows. See [the direction bound](../../TorusFiveExposure.lean#L47) and [the repetition argument](../../TorusFiveDensity.lean#L92).
* **Two special cases.** Eleven matrices have all rows of type $(2,2,1)$. Also single out the matrix
$$
 E=\begin{pmatrix}
 3&2&0&0&0\\
 2&1&2&0&0\\
 2&1&2&0&0\\
 2&1&2&0&0\\
 2&1&2&0&0
 \end{pmatrix}.
$$
In each of these twelve matrices every cell of size at least two has all four nonzero slopes in $S_{rc}$. Consequently $h_r$ is constant on every cell. Below we exclude all twelve by condition 3.
* **Selection.** Keep matrices with all rows nonconstant, first row containing a triple, and each column total at most $17$. Apart from $E$, all $625$ remaining matrices admit two distinct values $c,e$ of totals at least $11,8$, respectively, such that at least one of the following holds.
  1. One of the two has size at least three in at least three rows.
  2. One of the two has size four in at least two rows.
  3. Both have size at least two in every row.

The last test simply tries the $20$ ordered pairs of distinct columns. See the scans for [a triple](../../TorusFiveScan3.lean#L7) and [a quadruple](../../TorusFiveScan4.lean#L7) and [coverage in the original coordinates](../../TorusFiveSucceeds.lean#L47).

**Excluding the twelve matrices.** The following finite linear calculation supplies a separate way to check the [paired-row obstruction](../../TorusFiveNoSmall.lean#L18) and the [exception $E$](../../TorusFiveNoPattern.lean#L34). Write $X_r$ for the singleton position in a $(2,2,1)$ row. The positions in the double cell with smaller representative of its value are $X_r\pm R_r$, and those of the other double are $X_r\pm2R_r$, with $R_r=1$ or $2$. This uses the reflection identity and the two pairs of nonzero residues up to sign. In the first row of $E$, take $X_r$ to be the midpoint of the two positions of the double cell. The double occupies $X_r\pm R_r$ and the triple occupies $X_r,X_r\pm2R_r$. Let $\Delta_{rc}$ be these sets of offsets from $X_r$, including $\{0\}$ at a singleton. There are exactly $2^5$ choices of radii to try for each matrix.

Let $W_{rc}$ be the common next digit $h$ in an occupied cell. The unknowns are the five $X_r$ and one $W_{rc}$ per occupied cell, at most twenty field elements in total. For every line $c_r=sr+b$ with $s\ne0$ and every triple $i,j,k$ of its occupied rows, put
$$
 (\lambda_i,\lambda_j,\lambda_k)=(j-k,k-i,i-j),\qquad
 e_r=\left\lfloor\frac{sr+b}{5}\right\rfloor .
$$
For a position $X_r+\delta_r$ the second ordinate after subtracting the first line and dividing by five is $W_{r,c_r}-s(X_r+\delta_r)-e_r$. Three of these ordinates are collinear against $r$ exactly when the determinant with coefficients $\lambda_r$ vanishes. Such collinearity gives a common line modulo $25$ of slope $s+5v$, where $v$ is the projected slope. Therefore condition 3 requires
$$
 \sum_{r\in\{i,j,k\}}\lambda_r(W_{r,c_r}-sX_r)
 \notin
 \left\{\sum_{r\in\{i,j,k\}}\lambda_r(e_r+s\delta_r):
                \delta_r\in\Delta_{r,c_r}\right\}. \tag{5}
$$
All offsets can be chosen independently since the three rows are distinct. Conversely the selected triple of lifted positions would lie on the line exactly when the determinant vanishes, because the three abscissae are distinct modulo five.

The routine `lift_test` forms (5) for each triple. For completeness, `possible` solves constraints $w\cdot Z\in B$ by picking a smallest allowed set $B$ and trying every $b\in B$. Choose a nonzero coordinate $w_p$. Against every other constraint $u\cdot Z\in C$ replace $u$ by $u-\alpha w$ and $C$ by $C-\alpha b$, where $\alpha=u_p/w_p$. Drop a zero row exactly when its new set contains zero, and otherwise reject the branch. This eliminates the variable $Z_p$, which can be recovered uniquely from $w\cdot Z=b$. The empty system succeeds and an empty allowed set fails. Thus the procedure covers every possible assignment. All $12\cdot32=384$ systems fail.

In particular **every array satisfying conditions 1–3 has some cell of size at least three**. Otherwise every row would be of type $(2,2,1)$. In the first application this is [triple125](../../TorusFiveVaries.lean#L70).


## 4. Restrictions near the last digit

**A common prefix through $B$.** Consider a group of selected points in one block with the first four digits $a,F,A,B$ fixed. Suppose some rows each have at least three selected points with $C$ constant within each such row, say $C_i$. In the $(i,C_i)$ plane no three of these rows are collinear, since (2) with $j=4$ allows even the horizontal slope and their total size would be at least nine. At any one such row all the other such rows therefore give distinct terminal slopes, each unavailable to the $D$ graph inside this row. A group of three uses at least three slopes internally, so there are at most three such rows in total. If one group has size at least four, it uses at least four slopes, allowing at most two such rows.

A useful refinement holds if another block contains even one point with the same $a,F,A$. Its $B$ gives a terminal slope $s$ from the selected points in the $(x,B)$ plane. This slope is also unavailable internally. Moreover it cannot equal the slope between two of the rows in $(i,C_i)$, since their common bucket $C_i-si$ would have at least six entries. We conclude that in this case at most **two** rows can have groups of size at least three, and at most **one** can have size at least four. These are the [reserved direction](../../TorusFiveUnused.lean#L34) and [resulting limits](../../TorusFiveFew.lean#L10).

**Whole rows agreeing through $B$.** Take at least two whole rows in one block with this common prefix. In each, $C$ must vary. Otherwise the $D$ graph on five points needs all five directions and another row already supplies a terminal slope. With at least three such rows, all of them have $C$ multiplicities $(2,2,1)$. Indeed, a cell of size at least three for $C$ would leave at most two terminal slopes for two other rows. Along each such slope these rows contribute at most four entries. If only one contributes, this follows from variation. If both contribute, (2) bounds their joint contribution by $6-3=3$. Ten points cannot fit. This proves [the three-row restriction](../../TorusFiveLimited.lean#L10).

Consequently no entire block agrees through $B$, since the array for $g=C$, $h=D$ cannot have all five rows of type $(2,2,1)$. More generally a block agreeing through $A$ cannot have $B$ fixed separately on every row. Otherwise, unless $B$ is constant throughout, another row with different $B$ forces $C$ constant within each row at level $2$. Equal $B$ in two rows would now supply a forbidden terminal slope. The five $B$ values must be distinct, impossible for the graph on $i$ with no inclined triple given by (2).

**Three rows against two.** Suppose three whole rows of one block and two whole rows of another agree through $A$, and $B$ is fixed separately in each of the two groups. Take the slope $s$ of the two $(x,B)$ points, including zero. Count only the selected rows. Each block has at least two occupied buckets $C-si$ since $C$ varies in each row. If the second block has just two, each of its two rows meets both buckets. By (4) each bucket has size at most $6-2=4$, too small for ten entries. Thus the second block uses at least three buckets. In the first block the three rows each have two pairs of equal $C$ digits. Six pairs in five buckets force two pairs from different rows into one bucket, contrary to (4) since $2+2+3>6$. See [three_two125](../../TorusFiveConstantRows.lean#L33).

## 5. The first output digit

**Propagation.** Suppose an entire block agrees through $A$. Every entry outside that block with the same $a,F$ must have the same $A$. Indeed, suppose an outside point has a different $A$, giving a nonzero slope $s$ in the $(x,A)$ plane. The $25$ points split among the five buckets $B-si$ of size at most five. Thus all five sizes are exactly five. Balance in Section 3, applied to $g=B$, gives identical counts in all five rows. The block cannot have constant $B$, and there must be a triple. Hence the counts split as $4,1$ or $3,2$. Fix the majority value. In each row, the minority value in the other four rows supplies every nonzero slope in the $(i,B)$ plane. This forces $C$ fixed in the majority cell at level $2$. We obtain five groups of size at least three with common digits through $B$ and fixed $C_i$, excluded in Section 4. This proves [propagation](../../TorusFivePrefix.lean#L17).

**Uniqueness.** If the first block agrees through $A$, a different block cannot have the same $a,F$ throughout. By propagation the blocks would agree through $A$. In either block, $B$ varies across the block by Section 4. It must vary within each row. A constant row would have $C$ fixed by another row of different $B$, then its $D$ graph would conflict with the other block, which supplies a terminal slope.

Apply Section 3 with $g=B$ to both blocks. Each has a cell of size at least three with fixed $C$. Its $D$ graph uses at least three slopes. Every distinct $B$ value in the opposite block supplies a distinct unavailable terminal slope. Each block therefore has exactly two $B$ values. Each row has a majority cell of at least three, with $C$ fixed by the large-cell result. For either majority value the other block supplies a reserved slope as in Section 4, so it can be the majority in at most two rows. Two values cannot cover five rows. This proves [uniqueness](../../TorusFiveNoPeers.lean#L36).

**Two blocks with $A$ fixed row by row.** In fact two different blocks cannot have the same $a,F$ throughout and have $A$ fixed separately on every row in both. By uniqueness $A$ varies in both blocks. For each row a different $A$ in its own block fixes $B$ at level $1$, and a different $A$ across the blocks fixes $C$ at level $2$. Hence all five slopes are used by $D$ in the row. The same $A$ in the other block is impossible, as is the same $A,B$ in a different row of the same block.

If one $A$ occurs in three rows, their $B$ values are distinct. Their three joining slopes in $(i,B)$ are nonzero and distinct by (2). The opposite block gives at least two nonzero slopes from this $A$ in $(x,A)$. Neither can be a joining slope since two whole rows would then have the same bucket $B-si$ of capacity five. Five different nonzero slopes are impossible. Thus at least three $A$ values are needed in each block. They must be disjoint, proving [the two-block exclusion](../../TorusFiveSeparate.lean#L10).

**Constancy of $a$.** Suppose $a$ varies. Each block sees a nonzero slope in $(x,a)$ to a different block. At level $0$ this forces $A$ fixed in each row. Now $F$ as a function of $i$ has no inclined triple by (2). It avoids the outside slope $s$, since two whole rows with equal $F-si$ would exceed the bucket capacity. Hence $F$ is constant throughout each block. The function $a(x)$ has no inclined triple either, by the whole-row projection with $j=0$. Some two blocks have equal $a$ by the field facts.

If their two $F$ values differ, their joining slope $s$ in $(x,F)$ fixes $B$ in each row at level $1$. Also $i\mapsto A_i$ avoids $s$, since a repeated $A_i-si$ would put ten entries in a bucket. This function has no inclined triple by (2), and must be constant. That would give a block agreeing through $A$ with $B$ fixed row by row, impossible by Section 4. If their $F$ values agree, the two-block exclusion applies immediately. Thus [the digit $a$ is constant](../../TorusFiveFlat.lean#L17).

One consequence is that **no block agrees through $A$**. For such a block, a different $F$ anywhere outside fixes $B$ row by row, again impossible. In the absence of a different $F$ we contradict uniqueness. This is [every125](../../TorusFiveEvery.lean#L9).


## 6. The second output digit

**There is a block of constant $F$.** Suppose all blocks vary in $F$. In each row, a different $F$ within the block fixes $A$ at level $0$. A different $F$ in another block then fixes $B$ at level $1$. Apply the across-block array calculation of Section 3 with $g=F$ and $h=A$.

The array has a cell of size at least three. By the large-cell result, some $F=b$ occurs in at least three, two and two whole rows of three different blocks, respectively. In the first block $x$, all its occurrences have the same $A=c$ by the large-cell result. There must be a row with $F=b$ in the second block and $A\ne c$. Otherwise the two groups in those blocks share $a,F,A$, and $B$ must be constant separately over each of the groups. Indeed, if two rows of one group differed in $B$, this would fix $C$ in the first of them at level $2$, and the other block would then supply an impossible terminal slope. But constant $B$ separately in each group contradicts three rows against two.

The different $A$ in the second block now fixes $C$ in each of the selected rows of $x$. Consequently no outside entry with $F=b$ can have $A=c$, and the $B$ values on these rows of $x$ are distinct. As in Section 5, three such rows give three different nonzero slopes in $(i,B)$. Any slope from $(x,c)$ to an outside $(x',A')$ with $F=b$ must avoid these three, by the bucket bound. Thus only one nonzero slope is left, and at least one such slope occurs. All the rows with $F=b$ are on a single inclined line in $(x,A)$. Apply the whole-row projection with $j=2$ and $J=B$, which is fixed in each of these rows. The three columns have at least $3+2+2>6$ rows, a contradiction. See [the common line](../../TorusFiveInclination.lean#L30) and [the exclusion](../../TorusFiveNoActive.lean#L27).

**A bound on three blocks.** We need the following numerical consequence of (3). Among entries with a fixed $a,F$, three groups in different blocks on a single inclined line in $(x,A)$ cannot have sizes at least $11,8,8$. To prove it, retain exactly these numbers of entries. Form their three lists of five bucket sizes, each size at most five. For each list let $N_j$ be the number of buckets of size at least $j$. For any positive $i,j,k$ with $i+j+k=7$, if the respective counts $N_i,N'_j,N''_k$ are all positive, they sum to at most six. Indeed, with total at least seven the sumset bound of Section 2 applied to the three sets of bucket labels, scaled by the three nonzero determinant coefficients for the abscissae, gives collinear labels in the $(x,u)$ plane. This would give at least seven entries in three occupied columns of (3).

For a direct numerical check, sort each list into nondecreasing order. Generate all five-tuples from $0,\ldots,5$ in that order summing to $11$ or $8$. The respective numbers are $19$ and $14$. For each of the $19\cdot14^2$ triples of lists, one of
$$
 (1,3,3),\ (2,2,3),\ (2,4,1),\ (3,2,2),\ (3,3,1),\ (4,1,2)
$$
gives three positive counts summing to at least seven. This is `mass_test`. The [Lean check](../../TorusFiveMassLevels.lean#L10) uses the same six inequalities with shorter lists of lower bounds. Sorting here preserves the threshold counts. Only the counts are used, so no relation among the bucket labels is assumed.

**At most one exceptional row per block.** Take a block with constant $F=b$. Assume for contradiction that there is a different $F$ somewhere. Call a block constant if it has $F=b$ throughout. For every constant block, the different $F$ outside supplies a nonzero slope $s$ in $(x,F)$. Thus the five buckets $A-si$ all have size five. By balance in Section 3 every row has identical counts of $A$ in that block. By Section 5 the block cannot agree through $A$, and by Section 3 a triple occurs. Hence the counts split as $m,5-m$ with $m=3$ or $4$.

Compare the constant block to a block containing $F=c\ne b$, taking the slope $s$ to this value. In the constant block the two values of $A$ can be made to have the same $A-si$ in two distinct rows, since both occur in every row and $s\ne0$. Their counts sum to five. By (4) the $F=c$ entries in the opposite block occupy just one bucket. Its capacity of five allows only one row of $F=c$. This holds separately for each $c\ne b$. The graph of $F$ against $i$ has no inclined triple by (2). The possible multiplicities now imply that a nonconstant block has four rows with $F=b$ and one other row. See [the majority result](../../TorusFiveMajority.lean#L53).

**Directions from a constant block.** In such a block $x$ let $h$ be its majority $A$ value, of multiplicity $m$ in every row. Let $S$ be the nonzero slopes from $(x,h)$ in $(x,A)$ to other blocks at $F=b$. Then
$$
 m+|S|\le5. \tag{6}
$$
In each majority cell, $B$ is fixed, because the minority value in the other four rows supplies every nonzero slope at level $1$. Write $B_i$ for this digit. The graph of $B_i$ has no inclined triple by (2), since three such cells have size at least nine. If (6) fails, $S$ is nonempty. Every slope $s\in S$ is absent from that graph, since equal $B_i-si$ in two rows would give at least $2m>5$ in a bucket. Therefore $B_i$ is constant across the five rows. In each majority cell, varying $C$ would require at least $m-1$ nonzero directions at level $2$, disjoint from $S$. Failure of (6) makes this impossible. We now have five groups of size at least three with common digits through $B$ and fixed $C_i$, excluded by Section 4. This proves [the direction bound](../../TorusFiveLate.lean#L49).

**At least two nonconstant blocks.** In each such block take the four rows at $F=b$. In these rows $A$ is fixed by the exceptional row within the block, and $B$ by an exceptional row in another block. From any constant block one of its two $A$ values differs from the $A$ of the given row, so $C$ is fixed in that row. Thus its $D$ graph uses all five terminal slopes. In particular its $A$ cannot occur in any constant block.

The four chosen rows must between them have at least two $A$ values. Otherwise their $B$ values would have to be distinct, since a repeated $B$ gives a terminal slope. This graph on four indices would have no inclined triple by (2) and would use at least three nonzero directions. Both $A$ values in a constant block supply different nonzero exterior directions that these three must avoid by the bucket bound. This is impossible.

We have thus obtained a pair of different $A$ values in each block, chosen among the $F=b$ rows. Pairs in nonconstant blocks are disjoint from those in constant blocks. From the majority value $h$ of a constant block $x$, (6) allows at most two nonzero slopes. Exactly two, say $s,t$, occur, since both values in each nonconstant block are reached. If $l$ is the other value at $x$, the two distinct abscissae
$$
 x+(l-h)/s,\qquad x+(l-h)/t
$$
must both be constant blocks. At a nonconstant block the two rays give the two chosen values, neither of which could be $l$. There are therefore at least three constant blocks.

Now fix two nonconstant blocks $y,z$ and write $d_y,d_z$ for the nonzero differences of their ordered pairs. For each constant block $x$ the pairs arise from its two directions, in either order. Consequently
$$
 d_y(z-x)=\pm d_z(y-x).
$$
For each sign this linear equation has at most one solution $x$. If the coefficient of $x$ vanishes then $y=z$ would be required. Thus there are at most two constant blocks, contradicting the preceding paragraph. This is [the two-direction argument](../../TorusFiveMixture.lean#L48).

**Exactly one nonconstant block.** Of the four constant blocks, at most one has $m=4$. Indeed, (6) would leave just one nonzero direction from its majority value $h$. In each other constant block the pair must consist of $h$ and the point on this one inclined line. Suppose two starting blocks had this property. If their majority values differed, at each of the remaining two blocks the pair would have to consist of those two values, forcing one inclined line to take the same value twice. If their majority values were equal, their inclined lines would agree at both remaining blocks and hence coincide. They meet the horizontal line of height $h$ only once, again impossible.

Choose the $m=4$ block if present, or any constant block otherwise. From its majority value $h$ join to a value different from $h$ in each of the three remaining constant blocks. These blocks have multiplicities $3,2$ per row, so each chosen value has total at least ten, while $h$ has total at least fifteen. Equal directions to two of them would violate the $11,8,8$ bound. This gives three nonzero directions, contradicting (6).

Thus [all entries agree modulo $25$](../../TorusFiveFlat25.lean#L11). The digits $a,F$ are now fixed everywhere, and $A$ varies separately in each block.


## 7. The third digit and the contradiction

**No row can have constant $A$.** Suppose all five points of a row have $A=h$ in block $x$. Different values in the same block and in another block successively force $B$ and $C$ constant there at levels $1$ and $2$. Its $D$ graph therefore needs all five terminal slopes. No other block can contain $h$, since matching $a,F,A$ would supply an outside terminal slope.

From one entry of the row the $100$ points of the other blocks all lie at level $2$ with nonzero first slope digit. Each digit accommodates at most $25$, so all four occur. A point of another row in this block with $A=h$ cannot have the same $B$, because it would supply a terminal slope. A different $B$ would make it share a $B-si$ bucket with the five entries for some nonzero $s$. This is impossible since that slope has an outside point, so the bucket capacity is five.

Every entry in the other four rows therefore gives a nonzero slope from $(i,h)$ in the $(i,A)$ plane. No two different rows can use the same one by (2), since $5+1+1>6$. Each of the four rows can use only one slope, so all four are constant in $A$. Applying the preceding argument to each, their five values are distinct and each is exclusive to this block. This leaves no value for the other blocks, proving [row variation](../../TorusFiveNoFull.lean#L50).

**The upper bound $17$.** Fix $A=h$ in a block $x$. Write $m_i$ for its five row counts, all at most four, and $S$ for the nonzero slopes in $(x,A)$ to other blocks. First suppose $|S|\ge2$. If the total were at least $18$, writing $t=\#\{i:m_i\ge3\}$ and $u=\#\{i:m_i=4\}$ gives
$$
 18\le \sum_i m_i\le10+t+u,\qquad u\le t\le5.
$$
Hence $t\ge4$ and $u\ge3$. In the $t$ large cells $B$ is fixed separately by the large-cell result of Section 3. Their graph $(i,B_i)$ has no inclined triple by (2). It avoids all of $S$, since on such a joining slope two large cells would share a bucket of capacity five. If $B_i$ varied, the graph would require at least $t-1\ge3$ nonzero slopes, impossible. Thus all these cells share $B$.

Within each cell of size four a varying $C$ would need at least three nonzero slopes outside $S$, also impossible. The $u\ge3$ groups of size four with fixed $C_i$ now contradict Section 4.

Every other block has at least two $A$ values, so $S$ is nonempty. If $S=\{s\}$, the values in every other block $y$ are precisely $h$ and $h+s(y-x)$. From $(y,h)$ to the latter values at $z\ne x,y$ one sees the slopes $s(z-x)/(z-y)$, distinct as $z$ varies. The preceding case bounds the count of $h$ in each such block $y$ by $17$. At least $100-4\cdot17=32$ points outside $x$ would then use the single first slope digit $s$ at level $2$ from a fixed point with $A=h$ in $x$, exceeding its capacity of $25$. This proves [the bound in all cases](../../TorusFiveTwoSlants.lean#L42).

**A common pair.** Apply Section 3 in each block with $g=A$, $h=B$. There is a cell of size at least three, all rows vary, and all column totals are at most $17$. The exceptional matrix $E$ has been excluded. Select two distinct values $f(x),g(x)$ with totals at least $11,8$ as in the selection test.

From $(x,f(x))$ each other block contributes at least one nonzero slope to its selected pair. No two other blocks can contribute the same nonzero slope, by the $11,8,8$ bound. All four slopes are therefore taken, one per other block. Each of these blocks must also contain $f(x)$ in its pair. If two first values $f(x)$ differ, this proves that the unordered pair is the same everywhere. Otherwise $f$ is constant. A line joining two different second values would be inclined and intersect the horizontal line of height $f$ at a third block. This too violates $11,8,8$. Thus the [unordered pair is common](../../TorusFiveSupport.lean#L66).

Fix either of these two values, say $h$. In each block $x$ the other value at all four other blocks supplies all four nonzero exterior directions at level $2$. The large cells of $h$, those of size at least three, have $B$ fixed separately within each by Section 3. Two different such $B$ values would give a nonzero direction $s$ and hence two large cells sharing a $B-si$ bucket, impossible. These large cells share $B$, and each has $C$ fixed internally since no nonzero direction is left at level $2$. The same $h$ in another block supplies a reserved terminal slope. Section 4 permits at most two large cells and at most one cell of size four. This eliminates alternatives 1 and 2 of the selection test for both values. Therefore [each selected value occurs at least twice in every row](../../TorusFiveDouble.lean#L10).

**The final projection.** Keep one selected value $h$ of $A$ in all blocks. Within each block the other selected value in the other four rows supplies all nonzero slopes at level $1$, so $B$ is fixed in each $h$ cell. For every $s\ne0$, one of the other blocks has the opposite selected value on the line of slope $s$ from $(x,h)$. Both groups have at least two entries in every row. The permutation consequence of (4) gives that $i\mapsto B_i-si$ is a permutation for every nonzero $s$. Hence the $B_i$ are equal throughout this group. Two distinct values would give a secant of some nonzero slope $s$, contradicting injectivity for that $s$. Denote the common digit by $B(x)$. The same four exterior directions at level $2$ force $C$ fixed within each $h$ cell, say $C(x,i)$.

Take any other block $y$ and put $s=(B(y)-B(x))/(y-x)$, allowing zero. The permutation consequence of (4), now with $j=3$, says that
$$
 i\longmapsto C(x,i)-si
$$
is a permutation. If two distinct slopes $s$ occur from $x$, the graph $i\mapsto C(x,i)$ misses both slopes and so is affine by Section 2. But along its own slope (2) with $j=4$ would put at least two selected points in each of five columns. Thus only one slope occurs from $x$, and all the points $(x,B(x))$ are on one line.

Apply (3) along this line. Every block has all five buckets occupied, each with at least two entries, by the same permutation property. Any line $u=vx+w$ therefore puts at least two entries in every column of (3). The column bound for five occupied columns is one. This is the [terminal contradiction](../../TorusFiveExclude.lean#L69).

No compatible table satisfies (1). The reduction in Section 1 gives
$$
 \boxed{L(125)=5^8=390\,625}.
$$
By the general period divisibility theorem, a positive shift works exactly when it is a multiple of this number. See [the final equivalence](../../TorusFiveExact.lean#L18).

## 8. Reproducing the finite checks

From the directory containing [check125.py](check125.py), run `python check125.py` with Python 3.9 or later and assertions enabled. The script uses no input files, solver, external packages or Lean installation. The program prints

```text
Row vectors: 55
Profiles, balanced, varying rows, all 221, exception, selected pair: 8641 4 779 11 1 625
Bucket triples: 19 * 14 * 14
All checks passed.
```

The profile counts overlap. In particular, $779$ counts matrices with no constant row, while $625$ counts those in the selection test after imposing the first-row and column-total restrictions and removing $E$. The $384$ failed lifting systems are checked inside the loop over the eleven paired matrices and $E$. The bucket test checks $3\,724$ sorted triples. These calculations are independent checks of the finite assertions used above. The Lean proof verifies the underlying exclusions separately, including the [decoding of the exceptional matrix](../../TorusFiveDecodePattern.lean#L19).


### How the independent calculation fits the Lean proof

The numerical checks are small enough to rerun without loading the complete project. Here is where to compare the two treatments.

| Step | What a reader can check |
| --- | --- |
| Candidate heights | Use the repeated odd-prime lower bound in Paper I and the digit construction to get $7\le v_5(L(125))\le 8$. |
| Coverage | Use the compatible graph and the direction test in Section 1 to justify applying the exclusions to every hypothetical full cap. |
| Finite cases | Check the field, profile and bucket tests in the script. The lifting systems use linear elimination over $\mathbb F_5$, independently of the identities used in Lean. |
| Return to the period | [The final Lean file](../../TorusFiveExact.lean) rules out a valid table and deduces the least period and the divisibility criterion. |

The argument needs a necessary test for the smaller height. Even if some intermediate profiles cannot occur, excluding all of them still rules out every compatible graph.

This appendix is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The source code is licensed under the [MIT license](../../LICENSE).
