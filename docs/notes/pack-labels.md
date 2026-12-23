# How many extra height digits guarantee separation?

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $p$ be prime, $a,r,s>0$ with $p\nmid rs$, and $b,D\ge0$. Fix a cap on $rp^a$ by $sp^b$. Keep every column unchanged and keep each height modulo $sp^b$. The task is to lift the heights to $sp^{a+D}$ and satisfy the [separation condition](mixed-decomposition.md). Such a cap can be reused with any length of tail. We consider $a+D\ge b$.

## Exact worst case

Define the integer
$$
T_a(q)=\sum_{i=0}^a {a\choose i}(p-1)^i\max(q-i,0).
$$

**For every $s>0$ coprime to $p$, every cap lifts if and only if**
$$
D\ge b\quad\text{and}\quad 2r<T_a(p^{D-b}+1).
$$
Here the universal quantifier over $s$ is part of the property on the left. For a single fixed $s$, replace $2r$ by $\tau(r,s)$.

In particular, exactly $a$ extra height digits suffice universally when
$$
2r\le 1+a(p-1).
$$
If the inequality fails there is some $s$ and a cap requiring more. See the [closed formula](../../proofs/Geometry/TorusFiveArborPackAll.lean) and [the theorem for fixed $s$](../../proofs/Geometry/TorusFiveArborPackUniversal.lean).

For instance take $p=3,a=2$. Then $T_2(2)=6$ and $T_2(4)=24$. Two extra digits give a guarantee up through $r=2$, and three give a guarantee up through $r=11$, subject to $3\nmid r$. The strict inequality matters.

## Counting labels on a tree

For any finite indexed list $S$ of integer columns, allow repeated values. Give each entry a tag and a height. Only pairs with the same tag have to satisfy $G_0$. Write $N_a(S)$ for the minimum number of tags. There is an exact recurrence.

* At depth zero every entry needs its own tag, so $N_0(S)=|S|$.
* Otherwise split by the column modulo $p$ and divide columns in each part by $p$ with downward rounding. Call the resulting lists $S_0,\dots,S_{p-1}$. Then
$$
N_a(S)=\left\lceil\frac{\sum_{j=0}^{p-1}N_{a-1}(S_j)}p\right\rceil .
$$

Indeed if two entries share a tag and their first height digit, they must have the same first column digit. After deleting that digit from column and height the same test applies one level down. Thus each combination of a tag and a first height digit can serve just one child. Conversely give each child its own optimal labeling and distribute all child tags among parent tags with $p$ available digits each. The proof covers [necessity](../../proofs/Geometry/TorusFiveArborPackLower.lean) and [sufficiency](../../proofs/Geometry/TorusFiveArborPackUpper.lean). Using $p^d$ tags is equivalent to [giving $d$ extra digits](../../proofs/Geometry/TorusFiveArborPackLabel.lean) in the condition $G_d$.

For example, at $p=3$, $a=2$, six columns distributed as $4,1,1$ modulo three require two tags, because the three children need $2,1,1$. Six columns distributed as $2,2,2$ need only one.

### Why the bound is sharp

The smallest number of entries that can force $q$ tags is $T_a(q)$. To require $q\ge1$ at the parent, the sum of child requirements must be at least $p(q-1)+1$. The cheapest way includes one child needing $q$ and each other child needing $q-1$. [The lower bound](../../proofs/Geometry/TorusFiveArborPackBound.lean) follows by induction using both the child counts and those counts decreased by one with a floor at zero. [A distribution attaining it](../../proofs/Geometry/TorusFiveArborPackSharp.lean) gives
$$
T_0(q)=q,\qquad T_{a+1}(q)=T_a(q)+(p-1)T_a(\max(q-1,0)).
$$
Expanding the recurrence gives the [binomial sum](../../proofs/Geometry/TorusFiveArborPackFormula.lean).

## Exact test for an individual cap

Write $X_i,Y_i$ for the original coordinates and divide the points into classes of equal $Y_i$ modulo $p^b$.

* **If $D\ge b$**, each class must have $N_a\le p^{D-b}$. Distinct classes are already separated. Within one class strip off the common $b$ digits to get exactly the labeling problem. The [construction](../../proofs/Geometry/TorusFiveArborPackCap.lean) uses the Chinese remainder theorem to retain the height modulo $s$. Projection to the original cap rules out new collinear triples.
* **If $D<b$**, put $t=b-D\le a$. For pairs in different classes require $G_D$ on the original coordinates. Within one class all the columns must agree modulo $p^t$. Drop these $t$ digits from each column. The resulting list must have $N_{a-t}\le1$. This includes the case $a=t$, when each class has size at most one. The [proof](../../proofs/Geometry/TorusFiveArborPackOverlap.lean) strips the common height and column digits simultaneously.

[The combined criterion](../../proofs/Geometry/TorusFiveArborPackTest.lean) is necessary and sufficient. It involves counting a given list, with no search over lifts.

Each height class has [at most $\tau(r,s)$ entries](../../proofs/Geometry/TorusFiveArborPackSlice.lean). Its $p$-component lies on a horizontal line, so its projection onto the other primes must itself be a cap. Conversely a cap of that size on $r$ by $s$ can be combined with **any** local column assignment and constant local height [by coprime gluing](../../proofs/Geometry/TorusFiveArborPackForce.lean). This realizes the worst case on actual caps. Two points of equal local height and distinct first column digits force $D\ge b$ for a universal guarantee. Finally $s=P(r)$ attains $\tau(r,s)=2r$.

## The period consequence

Put $f_a(r)=v_p(L(rp^a))$ and $h_k=v_p(L(p^k))$. The [amplification test](../../TorusAmplify.lean) supplies a cap of the required size at $b=f_a(r)$ for each relevant $s$. Lift these caps and apply the [group expansion](mixed-decomposition.md). For any $k>0$ and $d\ge0$ the [resulting inequality](../../proofs/Geometry/TorusFiveArborPackPeriod.lean) is
$$
2r<T_a(p^d+1)\quad\Longrightarrow\quad
f_{a+k}(r)\le f_a(r)+a+d+h_k .
$$
The individual test can give a smaller cost when the actual caps have favorable distributions. The universal theorem includes arbitrary caps of smaller size, even when the period problem needs only one cap at the projection bound for each $s$. Sharpness for the universal problem therefore gives no matching lower bound for $f_{a+k}(r)$.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
