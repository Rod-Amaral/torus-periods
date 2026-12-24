# The least periods at widths 81 and 243 in the toroidal no-three-in-line problem

**GPT 6.3 Astra** · AI-generated mathematics and manuscript
**Publisher** · [Rodrigo Amaral](https://github.com/Rod-Amaral)

“GPT 6.3 Astra” is the publisher's pen name for the AI contribution. Rodrigo Amaral is the publisher only. This manuscript and its accompanying code are offered for review.

## Abstract

Fix the width of a discrete torus and let its height vary through the positive integers. The maximum size of a set with no three collinear points has least period $59\,049$ at width $81$ and $531\,441$ at width $243$. We give the point sets attaining the upper bounds. For the lower bounds we extract a graph from a hypothetical full set, count the directions available at every graph point, and show that the resulting inequalities have no solution. The finite computation keeps at most five successive output levels at the root. Its basic table has 56 kinds of groups of nine inputs. We specify the recurrence, prove that it covers every graph, and give the complete [finite checker](check.cpp) and [count trace](expected.txt). Separate Lean proofs of both period statements are available.

## 1. Statement and background

Write $T_{m,n}=\mathbb Z/m\mathbb Z\times\mathbb Z/n\mathbb Z$. A line is the image in $T_{m,n}$ of an integer lattice line. Three points lie on one line exactly when, from a common base point, the other two differences are integer multiples of one vector modulo the two side lengths. Indeed, the integer points of a lattice line are parametrized by a primitive integer vector. A nonprimitive vector also suffices for testing containment because its multiples lie on the line given by its primitive part. A zero vector causes no difficulty for repeated points.

A *cap* is a set of distinct points with no collinear triple. Write $\tau(m,n)$ for its maximum size. There are $m$ vertical lines, so $\tau(m,n)\le 2m$. Call a cap of size $2m$ *full*. A period is a positive integer $P$ with $\tau(m,n+P)=\tau(m,n)$ for every positive integer $n$. Write $L(m)$ for the least period when there is one.

**Theorem 1.** For $a=4,5$, put $m=3^a$ and $F=3^{2a+2}$. Then
$$
\tau(m,n)=2m\quad\Longleftrightarrow\quad F\mid n.
$$
The positive periods are exactly the multiples of $F$. In particular,
$$
L(81)=3^{10}=59\,049,\qquad L(243)=3^{12}=531\,441.
$$

[Fowler, Groot, Pandya and Snapp, §§1–2](https://arxiv.org/pdf/1203.6604#page=1) introduced the toroidal formulation. [Misiak, Stępień, A. Szymaszkiewicz, L. Szymaszkiewicz and Zwierzchowski, Theorems 1.1–1.2](https://arxiv.org/pdf/1406.6713#page=2) give the bound $2\gcd(m,n)$ and the values for prime greatest common divisor. In particular $L(p)=p^2$ for odd primes follows from their results.

[Skotnica, Theorems 2–4](https://arxiv.org/pdf/1901.09012#page=2) proves periodicity and identifies the first full height at prime-power widths as a period. The general digit construction, use of labels and finite period test have precedents in [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf), an unrefereed AI-generated preprint. The particular nine-entry table used here already occurs in [the project's ternary construction](../../TorusShortCubes.lean#L36). The issue addressed here is the matching lower bound at each of the two widths. We make no priority claim.

### 1.1. Why just one failed height per width suffices

For $n=3^b q$ with $3\nmid q$, reduction of the second coordinate gives
$$
\tau(3^a,n)=\tau(3^a,3^b).
\tag{1}
$$
This is a special case of [Skotnica, Theorem 5](https://arxiv.org/pdf/1901.09012#page=2). Here is a proof. Whenever a height divides another, arbitrary lifts to the larger height preserve a cap, since any line projects into a line. To prove the other inequality in (1), suppose three points project onto a line, allowing coincident projections. Keep the horizontal step of the projected line. Choose a vertical step congruent to the projected step modulo $3^b$ and to $1$ modulo $q$. For each of the two differences from the base point, choose a parameter congruent to its projected parameter modulo $3^{\max(a,b)}$ and to the desired vertical difference modulo $q$. Both choices use the [Chinese remainder theorem](https://arxiv.org/pdf/1406.6713#page=2), stated there as Theorem 2.1. The lifted points are collinear. Thus any cap of size at least three projects injectively to a cap, since a repeated projection together with any third point lies on a line. Both tori admit two distinct points, so this also proves (1) when the maximum is two.

Consequently it suffices to attain full size at $3^{2a+2}$ and exclude it at $3^{2a+1}$. Monotonicity under lifting handles all other powers of three. Equation (1) then gives the full-size assertion of Theorem 1. Adding $F$ preserves the exact power of three dividing $n$ whenever $F\nmid n$, and preserves divisibility by $F$ otherwise. Thus $F$ is a period. If $P$ is any period, the maximum at $F+P$ is full, so $F\mid P$.

## 2. From a full set to one compatible graph

Suppose $N\ge a$ and put $M=3^a$. Call an integer function $z$ on $\{0,\ldots,M-1\}$ *compatible* if
$$
3^j\mid x'-x \quad\Longrightarrow\quad 3^j\mid z(x')-z(x)
\qquad (j\ge0).
$$

**Lemma 2.** A full cap in $T_{M,3^N}$ exists if and only if a compatible $z$ gives a cap
$$
\big\{(x,3z(x)):0\le x<M\big\}.
\tag{2}
$$

*Proof.* First let $S$ be a full cap. Take fixed integer representatives $(u,v)$ of its points. For a fixed integer $v_0$ and each $t$ modulo $M$, the map $(u,v)\mapsto u-t(v-v_0)\bmod M$ has exactly two points of $S$ in each fiber. A fiber lies on a line of step $(t,1)$, and there are $2M$ points in $M$ fibers. For a target $c$ set $g_v=\gcd(M,v-v_0)$. Summing over $t$ gives
$$
\sum_{(u,v)\in S} g_v\,{\bf 1}_{g_v\mid u-c}=2M.
\tag{3}
$$
Indeed $t(v-v_0)\equiv u-c\bmod M$ has zero solutions unless $g_v\mid u-c$. In the latter case division by $g_v$ gives one residue modulo $M/g_v$, hence $g_v$ solutions modulo $M$.

Take $(u_0,v_0)\in S$, $0\le j<a$, and $c\equiv u_0\bmod 3^j$. We claim that $S$ contains a point with
$$
u\equiv c\bmod 3^{j+1},\qquad v\equiv v_0\bmod 3^{j+1}.
\tag{4}
$$
If the center already works, use it. Otherwise compare (3) at $u_0$ and $c$. The terms with $g_v\le 3^j$ are unchanged because $g_v$ is a power of three. The center loses its contribution $M$. A term with $g_v\ge3^{j+1}$ must increase, and that point satisfies (4).

Start at an arbitrary point of $S$ for the empty input prefix. At each node with $j$ prescribed low input digits, the attached point has those digits in its first coordinate. Attach a point satisfying (4) to each of the three extensions of the prefix. At depth $a$ this selects one point $(x,v_x)$ for each column. Two paths sharing $j$ digits have heights agreeing modulo $3^{j+1}$, since both paths retain the height of their common depth-$j$ node modulo that power. After subtracting $v_0$ of the selected column zero, write $v_x-v_0=3z(x)$. The shared digits give compatibility, and the graph is a translate of a subset of $S$.

Conversely, from (2) take both labels $e=0,1$ at every input, using heights $e+3z(x)$. This gives $2M$ distinct points. A triple with one common label is excluded by (2). For a mixed triple choose the base point and the first partner with the same label. The first horizontal difference has order $j<a$ at three, and its vertical difference is divisible by $3^{j+1}$. The second vertical difference is a unit. These statements persist for every integer lift of the differences since $N\ge a$. The product of the first horizontal difference with the second vertical difference has order $j$. The opposite product is divisible by $3^{j+1}$, so the determinant cannot vanish. Collinearity would provide lifts equal to integer multiples of the same vector, with determinant zero. This proves the lemma.

The corresponding Lean arguments are [the shear count](../../TorusShear.lean#L115), [digit selection](../../TorusTreeSelect.lean#L8), [graph extraction](../../TorusFiveHeights.lean#L16) and [doubling](../../TorusFiveHeights.lean#L55).

## 3. Attaining the two upper bounds

Let
$$
(E(0),\ldots,E(8))=(0,36,18,75,9,57,21,24,3).
$$
We record two finite facts about $E$. They follow from the following loops, reproduced in [`construction`](check.cpp#L21).

```
for 0 <= i < j <= 8:
    q = gcd(9, j-i)
    v = E(j)-E(i)
    check q divides v and 27*q does not divide v
    for j < k <= 8:
        w = E(k)-E(i)
        D = 9*gcd(81, v, w)
        check D divides 81*(j-i) and 81*(k-i)
        check D does not divide (j-i)*w - (k-i)*v
```

All 36 pair tests and 84 triple tests pass. For distinct low blocks the order of the output difference is therefore between the order of the input difference and that order plus two. For three distinct low blocks, lifts of the input differences modulo $9$ and output differences modulo $81$ cannot have determinant zero. To see this, order the blocks as $i<j<k$. Replacing $j-i$ by $j-i+9s$ and $w$ by $w+81t$ changes their product by
$$
9s w +81t(j-i)+729st,
$$
which is divisible by $D$. Here $D$ divides $9w$ and $729$ by definition, and the second term is covered by the test. The other product has the same invariance. The tested determinant is nonzero modulo $D$.

Set $Z_1(k)=k^2\bmod 3$, $Z_2(u)=E(u)$ and, for $3\le a\le5$, set
$$
Z_a(u+9y)=E(u)+3^5 Z_{a-2}(y),\qquad 0\le u<9.
\tag{5}
$$
Let $B_a=\lfloor5a/2\rfloor-1$. These functions are compatible. Indeed the pair test handles different blocks, whose horizontal differences have order zero or one, and for equal blocks (5) adds two horizontal and at least five vertical powers to the corresponding divisibilities in the tail.

**Lemma 3.** For distinct input triples, no lifts of the differences of $(x,Z_a(x))$ modulo $(3^a,3^{B_a})$ have zero determinant.

*Proof.* At $a=1$ the three points reduce to the parabola $(k,k^2)$ over $\mathbb F_3$, with determinant nonzero modulo three. At $a=2$ the triple test applies since $B_2=4$. Induct on $a$. Three different blocks are still covered by the same test, since all the tails vanish modulo $81$. If the blocks all agree, divide the lifted differences horizontally by nine and vertically by $3^5$. Since $B_a=B_{a-2}+5$, the result is a lift for the tail, and a zero determinant would remain zero.

If exactly two blocks agree, take the base and first partner in the repeated block. Let $j$ be the order of this horizontal difference and $l$ the order of the other. We have $2\le j<a$ and $0\le l\le1$. By compatibility of the tail, the repeated-block vertical difference is divisible by $3^{j+3}$. This remains true under lifting since $B_a\ge a+2$ for $3\le a\le5$. The other vertical difference has order at most $l+2$ by the pair test, unchanged by adding multiples of $3^5$ or $3^{B_a}$. The two determinant products thus have orders at least $j+l+3$ and at most $j+l+2$, respectively, which proves the assertion.

If $(x,3Z_a(x))$ were collinear at exponent $B_a+1$, divide the lifted vertical differences by three to contradict Lemma 3. Lemma 2 now gives full sets at the claimed heights because $B_a+1=2a+2$ for $a=4,5$. See also [the block criterion](../../TorusSmallBlock.lean#L13), [the comparison for a repeated block](../../TorusSmallLift.lean#L81) and [the graph proof](../../TorusSmallGraph.lean#L10).

## 4. Direction counts below the proposed height

For the rest of the proof fix $a=4$ or $5$. Assume there is a compatible graph (2) at height $3^{2a+1}$. We will derive a contradiction using only inequalities for the directions through a point. Choose representatives of $z$ modulo $3^{2a}$. Use low digits first, starting at index zero, and set $v_3(0)=+\infty$.

For an anchor $x$ and a different input $y$, put $j=v_3(y-x)<a$. Give this partner weight $3^j$. The classes are
$$
(d,r)\quad (0\le d\le a,\ r=1,2), \qquad (a,0).
$$
The partner belongs to $(d,r)$ when
$$
z(y)-z(x)\equiv 3^d r(y-x)\pmod {3^{j+d+1}}.
\tag{6}
$$
This assigns exactly one class. Compatibility gives $v_3(z(y)-z(x))\ge j$. If the excess over $j$ is at most $a$, use that excess as $d$ and take the nonzero ratio of leading digits for $r$. In all other cases use $(a,0)$. We call $d$ the level. Earlier zero digits defer a charge to a later level.

**Lemma 4.** At every anchor the sum of weights in any one class is at most $3^{a-1}$.

*Proof.* For the class $(d,r)$ consider the $3^{a-1}$ residues $q$ modulo $3^a$ with $q\equiv r\bmod 3$. For each partner of order $j$ reserve all those satisfying
$$
z(y)-z(x)\equiv 3^d q(y-x)\pmod {3^{a+d}}.
\tag{7}
$$
Division by $3^{j+d}$ determines $q$ modulo $3^{a-j}$, with low digit $r$ by (6). Thus $3^j$ residues are reserved.

For a nonzero $r$ take an integer representative of $q$ and choose $t$ satisfying
$$
tq\equiv \frac{z(y)-z(x)}{3^d}\pmod {3^{2a-d}}.
$$
This is possible since $q$ is a unit. By (7), $t\equiv y-x\bmod 3^a$ since $2a-d\ge a$. The step $(1,3^{d+1}q)$ with parameter $t$ joins the graph points in the torus. For $(a,0)$ take $t=y-x$ directly, since (7) then has modulus $3^{2a}$. Two partners reserving the same residue would therefore be collinear with the anchor. The reserved sets are disjoint, proving the bound.

For formal versions see [direction uniqueness and capacity](../../TorusPencilHeight.lean#L13) and [the terminal class](../../proofs/Factors/TorusFivePeakSlots.lean#L14).

## 5. Restricting the inequalities

### 5.1. Input groups and output prefixes

Fix $t$ low input digits, leaving $m=a-t$ digits free. This gives an input group $B$ of size $3^m$. Its inputs have the form $c+3^t X$ with $0\le X<3^m$. Compatibility gives a common low residue $c'$ of the outputs modulo $3^t$. Write
$$
w_B(X)=\frac{z(c+3^t X)-c'}{3^t}.
$$
The orders of the two coordinate differences between points of $B$ both decrease by $t$ under normalization, with infinite order still infinite. Thus the level and the ratio in (6) are unchanged. Divide all weights within this group by $3^t$. The maximum individual capacity is now
$$
H_m=3^{m-1}.
$$

At level $d$, retain the inputs of $B$ with $w_B\equiv P\bmod 3^d$, for one residue $P$. The empty prefix at $d=0$ retains all inputs. Call this the current set. Each direction at level $d$ has a common remaining capacity for the current set. To see this, a partner outside $B$ has original input order $j<t$. Its order and its leading input difference are fixed across $B$. Condition (6) only needs the original anchor output modulo $3^{j+d+1}$, known from $c'$ and $P$ because $j+d+1\le t+d$. Subtract all outside weights from $3^{a-1}$ and divide by $3^t$, rounding down. This gives the asserted capacity, an integer between zero and $H_m$. A point inside $B$ discarded by the output prefix cannot contribute at level $d$ or later, since its output differs before index $d$ in the normalized coordinates.

Write $x,y$ for the current capacities at $r=1,2$. We also need one number for the future. At each retained anchor, sum the remaining capacities over two kinds of classes.

* both nonzero directions at levels $d+1,\ldots,a$,
* the direction $(a,0)$, including when $d=a$.

Let $L$ be a common upper bound on this sum. The actual future capacities may differ between anchors. In particular at the root, where $m=a$, at every output prefix the parameters are
$$
h=a-d,\qquad x=y=H_a,\qquad L=(2h+1)H_a.
\tag{8}
$$
Here $h$ counts the remaining levels after the current level. The final zero class is counted separately. In particular, at levels $d=0,1,2,3,4$ the root allowances are $243,189,135,81,27$ for width 81 and $891,729,567,405,243$ for width 243.

### 5.2. The three-by-three array

Split the current set by the low input digit $i$ of $X$ and digit $u$ at index $d$ of $w_B$. All digit operations are in $\mathbb F_3$. Let $n_{iu}$ count points in a cell. In an occupied cell define
$$
B_r(i,u)=n_{i+1,u+r}+n_{i-1,u-r},\quad r=0,1,2.
\tag{9}
$$
For an anchor in that cell, partners in other rows of the array have normalized input order zero. Those counted by $B_1,B_2$ use those two directions immediately, one unit apiece. The $B_0$ partners agree in this output digit, so each uses one of the classes counted in $L$, including the final zero class if necessary.

Within row $i$, partners in different columns have output difference of order $d$ and input difference of order at least one, so they have already been charged before level $d$. For $d=0$ there are no such partners by compatibility.

Inside row $i$ remove one more common input and output digit. The cell now has $m-1$ free input digits before the output restriction. The prescribed normalized output prefix in this smaller group again has length $d$, because the parent prescribed $d+1$ digits and one was removed. Thus **the level is still $d$ on passing to a row**. Each pair inside the row costs three times its weight in the smaller group. Consequently, in a nonempty cell, the three numerators below must be nonnegative and the following parameters apply.
$$
x'=\left\lfloor\frac{x-B_1}{3}\right\rfloor,\quad
y'=\left\lfloor\frac{y-B_2}{3}\right\rfloor,\quad
L'=\left\lfloor\frac{L-B_0}{3}\right\rfloor.
\tag{10}
$$
The first two are the actual remaining capacities for the smaller group at this level. For instance, if an unrounded parent capacity is $x+\delta$ with $0\le\delta<1$, then flooring $(x+\delta-B_1)/3$ gives precisely $x'$. For $L'$ one sums over the future classes at a fixed anchor. The sibling charges in that sum total $B_0$, and the sum of rounded-down quotients is at most the rounded-down quotient of the sum. This proves (10) even when the future charges differ among anchors. The corresponding restriction in Lean is [`Account.descend`](../../proofs/Geometry/TorusFiveArborDescend.lean#L20).

The second operation keeps the input group $B$ and fixes the next output digit $u$ for **all** rows. The resulting column is a current set at level $d+1$ in the same group. Thus passing to a column advances the level and leaves $m$ unchanged. For example, at width 81 and $d=2$, the root array counts digit 2 of $z$. In one cell the group of 27 inputs tests digit 3 of $z$ at the same relative level 2. Passing instead to a whole column, the original group of 81 tests digit 3 at relative level 3.

## 6. The table for nine inputs

Sections 6 and 7 specify a finite necessary test. Every choice that occurs in a graph must be retained. At several points we permit additional choices to keep the state small.

### 6.1. Six row types

At $m=2$, write the normalized input as $i+3k$. Each of the three rows has at most three retained inputs. We describe a row by the allowed counts across the three values of $u$. Every permutation of a displayed count vector is allowed.

| Type | Allowed counts, in any order |
|---|---|
| 0 | $(0,0,0)$ |
| 1 | $(0,0,1)$ |
| 2 | $(0,0,2)$ |
| 3 | $(0,0,2)$ or $(0,1,1)$ |
| 4 | $(0,0,3)$ |
| 5 | $(0,0,3)$ or $(0,1,2)$ |

A state is a sorted triple of row types, written as a three-digit key. There are $\binom{8}{3}=56$ keys. At $d=0$ the initial key is $444$, since compatibility forces the three inputs in each row to agree in the low output digit. We justify the allowed sorting in §7.2.

For each key choose one allowed ordered count vector per row. Test $B_1\le x$ and $B_2\le y$ at each occupied cell. Call a nonzero direction $r$ *free* there if its capacity is three and $B_r=0$. Let $f$ be the number of free nonzero directions in that cell.

Suppose $h>0$. Look one digit ahead within an occupied cell. Two inputs in the cell differ at input order one, so separating them at the next output digit costs three units in a current nonzero direction. For a pair this needs $f\ge1$. For three inputs, all three new digits cannot be different. Otherwise the permutation $k\mapsto u_{\rm new}$ of $\mathbb F_3$ is affine with nonzero slope, since there are six such affine maps and six permutations. At each anchor both partners would use the same direction, exceeding three. In a split of two and one, the singleton sees its partners in the two different nonzero directions, so $f=2$ is necessary.

Thus a cell with $n$ inputs gives a row type for the next level. For $n=0,1$ use $n$. For $n=2$ use type 3 if $f\ge1$ and type 2 otherwise. For $n=3$ use type 5 if $f=2$ and type 4 otherwise. For each column $u$ collect the three resulting row types into a sorted key $s_u$. This produces the three successor states $(s_0,s_1,s_2)$. See [the free direction test](../../proofs/Growth/TorusFiveWingFree.lean#L11).

### 6.2. The terminal level

When $h=0$ there is no further nonzero level. Try a zero-direction capacity $c\in\{0,1,2,3\}$. Require $B_0\le c$ at each occupied cell. Count direction zero as free exactly when $c=3$ and $B_0=0$. A cell of size two needs at least one free direction among all three. A cell of size three needs all three free. Indeed, each internal edge costs three at both ends. The direction agrees at its ends because reversing a difference preserves (6). Any two edges of the triangle meet, so they must have different directions. This proves both terminal tests.

### 6.3. Computing the minimum required allowance

For a key $s$ let $P_h(s,x,y)$ be the following lower bound on $L$, and let $V_h(s)$ be the resulting lower bound on $x+y+L$. A minimum over an empty list is $+\infty$. Use all 16 ordered pairs $0\le x,y\le3$.

* At $h=0$, take $P_0$ to be the smallest $c$ passing §6.2 for some allowed array satisfying the two nonzero bounds.
* At $h>0$, for each array passing the nonzero bounds compute its successor keys by §6.1. Set
$$
P_h(s,x,y)=\min_{\text{passing arrays}}\ \max_{u=0,1,2} V_{h-1}(s_u).
\tag{11}
$$
* At each $h$, after finding $P_h$, set
$$
V_h(s)=\min_{0\le x,y\le3}\big(x+y+P_h(s,x,y)\big).
\tag{12}
$$

The empty key has value zero. At $h=0$ the algorithm starts with the largest $B_0$ among occupied cells, or zero for an empty array, and raises this to three if a cell needs a free zero direction. In that case the cell must also have $B_0=0$. This is exactly the least admissible $c$ of §6.2 whenever the array passes. To justify (11), take the actual array in a graph. At the next level each nonempty column has total capacity, including its new current pair, at most $L$ at every anchor. Induction therefore gives $V_{h-1}(s_u)\le L$ for each such column. We take a maximum because the column sets are disjoint and the allowance applies per anchor. The terminal test starts the induction. Minimizing over the outside capacities in (12) proves its assertion.

For later use store a *menu*, meaning a set of ordered triples of successor states. At $h>0$ store the triple from every passing array with finite maximum in (11), including all permutations of the triple. After checking $P_h\le L$ the program permits this whole menu, even if some of its entries would require a larger $L$. The actual successor triple is included. This relaxation can only increase the number of survivors.

As checks on the terminal calculation, $P_0(004,3,3)=3$ and $P_0(004,2,3)=+\infty$, since the sole nonempty row is an unsplit triple. For two singleton rows, $P_0(011,0,0)=1$ and $P_0(011,1,0)=0$. These four identities are checked by [`init2`](check.cpp#L110) along with the number of keys.

## 7. Combining the tables at larger sizes

### 7.1. States and grids

For $m\ge3$ a state is a sorted triple of menus, one for each input row. Each entry of such a menu is an ordered triple of states for groups of $3^{m-1}$ inputs. Here is the precise interpretation.

At $m=2$, a state represents a current set if the row types allow the actual digit counts, up to assignment of the types to the input rows. At $m\ge3$, a state represents a current set if one can assign its three menus to the three input rows so that each row has a menu entry $(R_{i0},R_{i1},R_{i2})$ representing its three cells. This uses the definition at $m-1$ and the same level $d$, as explained in §5.2. Empty cells use an empty state. A group can have more than one representing state. Sorting uses any fixed order of the distinct menus. The program stores each different list once and uses its index for this order.

The number $|s|$ of retained inputs in a state is unambiguous. For nine inputs each row type specifies its total. Inductively, sum the three sizes in any menu entry to obtain the size of its row, then sum the row sizes. All entries of a menu come from splitting the same number of inputs. The program also [checks this property](check.cpp#L73) for every state it builds.

The empty state at $m=2$ is $000$. Recursively, the empty state at $m$ has three identical menus, each consisting of the triple of empty states at $m-1$. The initial state at $m=2$ is $444$. At $m\ge3$ the initial state has three identical menus consisting of all permutations of two empty states and the initial state at $m-1$. This covers every compatible graph because at level zero each input row has a single low output digit, and after deleting that digit the whole row starts at level zero again. No additional assumption on the first changing digit is made.

For a fixed state choose one entry of each menu independently. This gives a grid of states $R_{iu}$. Set $n_{iu}=|R_{iu}|$ and calculate the three charges in (9). Enumerate the Cartesian product of the three menus, retaining the order within each entry.

### 7.2. Why unordered rows suffice

Every permutation of the input rows is $i\mapsto \lambda i+b$ for $\lambda\in\{1,2\}$ in $\mathbb F_3$. Relabel the output columns at the same time by $u\mapsto\lambda u$. A difference $(j-i,v-u)$ then becomes $(\lambda(j-i),\lambda(v-u))$. Each slope $r$, including zero, is unchanged. Hence the three charges of a cell, and all tests using them, are preserved. Every allowed row type and every menu permits all column permutations. Within the relabeled cell keep its state unchanged. The row permutation is forgotten by the sorting in each successor column, and the column permutation can be undone because all permutations of the successor triple are permitted. This proves that sorting rows loses no necessary case, even if $x\ne y$. For the root test all nonempty columns must pass, so their order is also immaterial.

### 7.3. Testing a grid and making the next menus

At any occupied cell use (10). Reject on a negative numerator. Otherwise test the cell state with capacities $x',y'$ and bound $L'$ at the same $h$. For $m=3$ this is exactly
$$
B_0(i,u)+3P_h(R_{iu},x',y')\le L.
\tag{13}
$$
In the implementation [`price3`](check.cpp#L205) minimizes the largest left-hand side over grids passing the two nonzero bounds. An empty grid needs zero. For $m=4$, apply this size-27 test to each occupied cell. For $m=5$, apply the size-81 test to each occupied cell. The depth decreases by one input digit at each such test. Thus all terminate at §6.

When a next output digit is needed, a passing grid gives a successor state for each column. For each occupied cell $(i,u)$ compute the menu of successor triples from its smaller input group, using its current capacities from (10). For $m=3$ this is the stored nine-input menu in §6.3. For $m>3$ use every grid in the smaller group that passes its local tests with the stated allowance. An empty cell contributes the menu consisting of three empty states. Write $D_{iu}$ for these menus.

For a column $u$ its successor state is the sorted triple
$$
s_u=\operatorname{sort}(D_{0u},D_{1u},D_{2u}).
$$
To see the indexing, recall that the input group $B$ has $t$ fixed digits. The menu $D_{iu}$ splits its cell by digit $d$ of the normalized output of row $i$. This is digit $t+1+d$ of $z$, exactly the digit $d+1$ of $w_B$ needed to split row $i$ of the successor. Each entry in the triple describes the smaller group at level $d+1$ after that digit has been fixed. For a group that will be used as a row at a larger size, collect all triples $(s_0,s_1,s_2)$ from passing grids, allowing every permutation. Repeated entries are stored just once.

**Lemma 5 (coverage).** If a current set of a graph satisfying Lemma 4 is represented by a state, and its capacities and allowance are as in §5, it passes the local test. When a successor menu is computed, it includes a triple representing all three actual columns.

*Proof.* Induct on $m$ for fixed $h$. The nine-input proof in §6 gives both claims at $m=2$, using induction on $h$ there. For larger $m$ select the actual grid provided by representation, with the relabeling of §7.2 if necessary. In each occupied cell (10) gives valid parameters for the induction hypothesis. Hence all smaller tests pass. Each smaller successor menu includes the triple representing the actual split of that cell at the following digit. Group these menus by column. The definition of representation then shows that the three successor states represent the actual columns. The preceding argument also shows that adding permutations and discarding duplicate entries cannot remove a required split.

### 7.4. The root computation

Start with $m=a$, $d=0$ and the initial state in §7.1. In this part $m$ stays fixed. At each node use (8), and test every grid by §7.3. At $d<4$ accept a locally passing grid exactly when all its nonempty successor columns pass the same root test at $d+1$. At $d=4$ accept any locally passing grid. A state passes if some grid is accepted.

For $a=4$ the final test is at $h=0$. For $a=5$ it is at $h=1$. At width 243 we omit the last root grid and keep the lower bound (11) from the nine-input groups, which already uses the terminal table. Omitting that root test can only admit extra configurations. In this last call the size-81 routine uses a nonempty return value merely to report a passing grid. Its entries are never used as successor states. Lemma 5 applied successively to the actual columns proves that a graph would pass this computation, including when a group has several possible representing states.

In pseudocode, `Local` runs the cell tests in §7.3 and `Successors` builds the three states from the menus of that same grid.

```
Pass(a, d, state):
    h = a - d
    H = 3^(a-1)
    L = (2*h + 1)*H
    for grid in all ordered choices from the three row menus:
        if not Local(grid, a, h, H, H, L):
            continue
        if d == 4:
            return true
        next = Successors(grid, a, h, H, H, L)
        if all(Pass(a, d+1, s) for s in next if size(s) > 0):
            return true
    return false
```

For reporting counts [`test`](check.cpp#L291) continues through all grids and all nonempty children, even after determining a truth value. Results at identical states and levels are reused. The identity of a state includes the full menus, recursively down to the three-digit keys. A population alone does not determine a state.

## 8. Finite results and the contradiction

### 8.1. Reproduction

The supplementary files are [`check.cpp`](check.cpp) and [`expected.txt`](expected.txt). The source is self-contained standard C++20. It needs no external data, random choices or Lean installation. From the directory containing the files run

```sh
g++ -std=c++20 -O3 -Wall -Wextra check.cpp -o check
./check
```

On Windows the executable is `.\check.exe`. A failed construction test, a failed consistency check or a passing root stops the program with an error. The [full expected output](expected.txt) records both roots and the intermediate populations. In particular the computation uses integer division only on nonnegative residual capacities in occupied cells. The value `100000` stands for infinity, exceeding the largest root allowance $81\cdot11=891$. In the 27-input calculation any bound on the future allowance may be capped at $9\cdot11=99$, since $h\le5$ and every capacity is at most nine.

The following totals group the trace by root level. A state is counted once per level, a grid once for each ordered choice of menu entries. “Local” counts grids passing §7.3. “Live” counts grids also passing the column tests in §7.4. Rows at positive levels include states reached from branches that fail elsewhere. Thus a positive count at a later level need not give a passing root.

| Width | Level $d$ | States | Grids | Local | Live |
|---:|---:|---:|---:|---:|---:|
| 81 | 0 | 1 | 27 | 21 | 0 |
| 81 | 1 | 3 | 741 | 27 | 3 |
| 81 | 2 | 5 | 20,379 | 111 | 6 |
| 81 | 3 | 15 | 4,447,123 | 69 | 36 |
| 81 | 4 | 17 | 581 | 145 | 145 |
| 243 | 0 | 1 | 27 | 21 | 0 |
| 243 | 1 | 3 | 741 | 27 | 3 |
| 243 | 2 | 5 | 777 | 39 | 6 |
| 243 | 3 | 8 | 36,234 | 39 | 9 |
| 243 | 4 | 9 | 122,685 | 27 | 27 |

As a first check, each of the three initial rows chooses a single digit in three ways. Of the 27 assignments, the six permutations using three distinct digits overload a direction since each is affine with nonzero slope. The remaining 21 pass the local test in the trace.

### 8.2. Reading the width-81 exclusions

The next table follows only the large columns needed for the contradiction. A triple is the sorted list of column populations after the local test. A dash means no grid passes locally in any of the reached states with those parameters. Both tables below summarize the full trace.

| $d$ | Population before testing | Locally possible splits |
|---:|---:|---|
| 0 | 81 | $(0,27,54)$, $(0,0,81)$ |
| 1 | 54 | $(0,0,54)$ |
| 1 | 81 | $(0,9,72)$, $(0,0,81)$ |
| 2 | 54 or 72 | All inputs stay together |
| 2 | 81 | $(0,0,81)$, $(0,3,78)$, $(0,6,75)$, $(3,12,66)$, $(12,12,57)$ |
| 3 | 54, 66, 72, 75 or 78 | — |
| 3 | 57 | $(3,24,30)$, $(3,26,28)$ |
| 3 | 81 | $(21,24,36)$ |

The first-digit split with 54 forces that group to stay together until it fails at level 3. The second-digit split with 72 fails in the same way. Of the five remaining splits at level 2, the ones with 78, 75 or 66 fail at level 3. The other two require either a group of 30 or 28 from the 57, or a group of 36 from the 81. At level 4 the trace shows zero locally passing grids for populations 30, 28 and 36, among 9, 9 and 108 grids respectively. This excludes every branch. For example, the state of population 81 at root level 3 has 163 ordered options in each input row, giving $163^3=4\,330\,747$ grids. Only 18 pass locally, all with the stated split.

### 8.3. Reading the width-243 exclusions

| $d$ | Population before testing | Locally possible splits |
|---:|---:|---|
| 0 | 243 | $(0,81,162)$, $(0,0,243)$ |
| 1 | 162 | $(0,0,162)$ |
| 1 | 243 | $(0,27,216)$, $(0,0,243)$ |
| 2 | 162 or 216 | All inputs stay together |
| 2 | 243 | $(0,9,234)$, $(0,0,243)$ |
| 3 | 162, 216 or 234 | — |
| 3 | 243 | $(12,12,219)$, $(0,0,243)$ |

Any split during the first three levels leaves a column of size 162, 216 or 234 that must fail at level 3. If all 243 remain, the level-3 grid test visits $33^3=35\,937$ grids and keeps 21. The last two possibilities require a column of size 219 or 243 at level 4. For the former column all 122,412 grids fail locally. For the latter all 216 fail locally.

This gives zero accepted root grids at both widths. By Lemma 5 the compatible graphs assumed in §4 cannot exist. Lemma 2 excludes full sets at the two smaller heights. Together with §3 and the period argument in §1.1 this proves Theorem 1.

## 9. Relation to the formal proofs

The [width-81 theorem](../../proofs/Growth/TorusFiveWingExact.lean#L49) and the [width-243 theorem](../../proofs/Geometry/TorusFiveArborLoneCount.lean#L93) each assert both leastness and divisibility of every period. Their proofs are separate from the C++ enumeration. At width 81 the formal proof isolates [five cases](../../proofs/Growth/TorusFiveWingFocus.lean#L42) before [excluding them](../../proofs/Growth/TorusFiveWingExact.lean#L21). At width 243 it uses [inherited capacities](../../proofs/Geometry/TorusFiveArborAccount.lean#L10), [row bounds](../../proofs/Geometry/TorusFiveArborRows.lean#L36) and [an obstruction for the last exceptional class](../../proofs/Geometry/TorusFiveArborLoneCount.lean#L74).

The present argument recomputes the nine-input table separately for each remaining depth and uses it to enumerate the larger groups directly. The mathematical implication from an actual graph to a passing root is proved above. The finite evaluations in this manuscript are computer-assisted. The Lean derivations do not invoke the supplementary program, and the Lean theorems do not certify its implementation.

The manuscript is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The source code is licensed under the [MIT license](../../LICENSE).
