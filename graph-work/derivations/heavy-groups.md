# A verified restriction on the 125-entry table

> **Research history.** This note records an earlier stage of the width-125 proof. Its progress statements describe that stage. For the final result see the [completed prime-cube classification](../all-prime-cubes.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

This note extends [v1.2.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.2.0). The [finite criterion](../finite-test.md) leaves exactly two possible least periods at width 125. They are $78{,}125$ and $390{,}625$. The larger value is equivalent to the nonexistence of a valid table. We now have a Lean proof eliminating a family of tables in [the proposed exclusion](width-125.md), with earlier cases still open in Lean.

## Statement

Let $T$ be a [valid table](../../TorusPencilFinite.lean) and let $a$ be any integer. Write the inputs as $i+5j+25k$, where each digit runs from zero to four. For each fixed $i$ and color $h$ define five counts

$$
n_{i,h}(j)=\#\{k:T(i+5j+25k)\equiv a+25h\pmod{125}\}.
$$

Call $h$ **heavy** at $i$ if all five counts are at least two. Call it **marked** if it is heavy and at least one of the counts is at least three. In that case the total count for $h$ is at least eleven.

**Theorem.** For every $a$, at least one $i$ has no marked color paired with a different heavy color. This is [Torus.Five.sparse125](../../TorusFiveMarked.lean). It allows the two colors to depend on $i$ and makes no assumption that $T$ has a common residue modulo 25.

For example, suppose an argument forces two colors at every $i$, with one occurring three times and the other twice at every $j$. The theorem rules this out even if the colors and the choice of which is more frequent differ across the five branches. More generally it rules out a table in which each branch uses one of the 67 profiles left after the two exceptional families in Section 5 of the working argument have been removed. The count 67 and the reductions to those profiles come from the separate checker.

**What remains.** [Torus.Five.reduction125](../../TorusFiveMarked.lean) explicitly states the remaining sufficient hypothesis. One needs to show that any putative valid table would force this impossible pattern for some $a$, or give another proof that no valid table exists. The case analysis for the earlier digits, the orientation checks and the local multiplicity search have yet to be verified together in Lean. The current Lean development does not establish $L(125)=390{,}625$. There is no priority claim.

## 1. Projecting the table

Fix $0\le d\le 3$ and nonnegative $j,w$ with $j+w=2$. On a subset of the input indices write

$$
x=x_0+5^jX(x),\qquad T(x)=b+5^d S x+5^{d+2}Y(x),
$$

with integer functions $X,Y$ and $0\le S<5^w$. If $d<3$ require $w>0$ and $5\nmid S$. Reduce the last two coordinates $(X,Y)$ modulo five. Any nonvertical projected line with slope $r$ gives a single direction $S+5^w r$ in the table test. Two partners on this line at the same anchor would violate validity. With at least two occupied columns the same argument shows that projection within any column is injective. See [the lift](../../TorusFiveView.lean) and [the projection](../../TorusFiveShadow.lean).

The [multiplicity rules](../../TorusFiveRules.lean) now follow by arguments in $\mathbb F_5$.

* On three occupied columns the total count is at most six. Scaling the ordinates by the three nonzero coefficients of the determinant gives sets $A,B,D$ with $0\notin A+B+D$. The [translation bound](../../TorusFiveTranslate.lean) gives $|A|+|B|+|D|\le6$.
* From a point in one column, points in the other columns have distinct slopes. Thus three other columns together have at most five points.
* With four occupied columns, all counts are at most two. If two counts are two, the missing column is the midpoint of the two double columns. With five occupied columns, every count is one. See [the six-point argument](../../TorusFiveSix.lean), [the identities](../../TorusFivePatterns.lean) and [the column bounds](../../TorusFiveColumns.lean).

The last step uses a [product identity over any prime field](../../TorusFiveProduct.lean). Suppose two points lie in singleton columns $x,y$ and the remaining $p-1$ points have abscissae $u_i$. Subtract the line through the two points. From either singleton all other slopes except the slope to the other singleton are the nonzero elements of the field, each used once. Taking products cancels the ordinates and gives

$$
\prod_i(u_i-x)=\prod_i(u_i-y).
$$

For example, with three points at $u$ and one at $v$ this says $(u-x)^3(v-x)=(u-y)^3(v-y)$ when $p=5$. Using $(u-x)^4=(u-y)^4=1$ gives $(x-y)(u-v)=0$, which is impossible.

The [independent comparison](../check-projections.mjs) compares the short column rules with a direct enumeration on the five-element plane. Both methods accept the same 512 of the 7,776 possible count vectors. This check is separate from Lean. Only the necessity of the restrictions is needed for the proof.

## 2. Comparing two heavy groups

Fix the residue $a$ modulo 25. On the selected points write

$$
T=a+25(A+5B+25C+125D)\pmod{5^6}.
$$

In a group with $A=h$ that has a second heavy color in its branch, $B$ is fixed within each row $j$. Otherwise a pair of different $B$ values in that row uses one nonzero slope at level $d=1$. The second heavy color occurs at each other $j$, providing every nonzero slope from the first point, a contradiction. See [outside directions](../../TorusFiveOutside.lean), [the two sources of directions](../../TorusFiveGroups.lean) and [the fixed digit](../../TorusFiveAssemble.lean).

Compare two of these groups in branches $i,l$ with distinct colors. Write $s$ for their nonzero slope in the $(i,A)$ plane. Within a group consider the five values $B(j)-sj$. There is an additive constant per group coming from the carry in subtracting a lift of the first slope. It does not change multiplicities.

Every value accounts for at most five points. Indeed a row in the other group fixes the second slope digit and gives another occupied column in the projection. So each value accounts for at most two rows and the five rows give at least three different values in each group. See [the digit calculation](../../TorusFiveLane.lean) and [the capacity bound](../../TorusFiveMeet.lean).

If two different rows $x,y$ of a group have the same value, the sets of next ordinates have sizes at least two by injectivity. As the opposite value varies, at least three distinct second slope digits $v$ occur. In each comparison the two sets, translated by $-vx$ and $-vy$, must be disjoint. The translation bound would give $2+2+3\le6$. Thus $B(j)-sj$ is a permutation of the field. The [same argument](../../TorusFiveExclude.lean) works at the final level with $B,C$ replacing $A,B$, this time allowing $s=0$.

## 3. From marked colors to a common pair

Choose a marked color $f(i)$ and a second heavy color $g(i)$ in each branch, assuming this is possible. No nonhorizontal line through $(i,f(i))$ can meet chosen colors in two other branches. A row of size at least three in that group has a matching row in both other groups by the permutation just proved. Their projection would contain at least $3+2+2$ points in three columns, exceeding six. This is the [three-group rule](../../TorusFiveTrio.lean), applied to [the chosen groups](../../TorusFivePairs.lean).

There is a short way to finish the color argument without enumerating the choices. From $(i,f(i))$ each other branch contributes at least one nonzero slope. They must be distinct. There are four other branches and exactly four available nonzero slopes, so each other branch must also contain $f(i)$. If two marked colors differ, every branch contains both. If the marked color is constant, a line joining two different second colors would meet the marked horizontal line at a third branch, which is forbidden. Thus the unordered pair is constant. See [the support proof](../../TorusFiveSupport.lean).

## 4. Final contradiction

Fix one common color. The other color at all four other branches supplies every nonzero slope $s$. Thus $B(j)-sj$ is a permutation for every nonzero $s$, which forces $B$ to be constant throughout each branch of this color. The same four slopes force $C$ to be fixed in each row. This is [the passage to the last level](../../TorusFiveCommon.lean).

Now write $B(i)$ for the fixed value in branch $i$. For every slope $s$ to another branch in the $(i,B)$ plane, the five values $C(i,j)-sj$ form a permutation. If two such slopes occur at $i$, then $C(i,j)$ is affine in $j$, by [the two missing directions lemma](../../TorusFiveSlopes.lean). Projecting along its own slope gives at least two points in all five columns, contradicting Section 1. Therefore all five $B(i)$ lie on one line. Along its slope every branch supplies a matching row of size at least two, giving the same contradiction. See [the two projections](../../TorusFiveFinal.lean) and [the terminal obstruction](../../TorusFiveExclude.lean).

The [mixed branch lemmas](../../TorusFiveMixture.lean) also verify two abstract exclusions used in Section 4 of the working argument. They require hypotheses about the available colors and slopes. The application of those hypotheses to all mixed branches remains to be formalized.

## Other results in this bundle

The earlier supplements include [the exact period at width 27](../ternary.md), [a formula for separated primes](../linear-range.md), [bounds for mixed widths](../mixed-widths.md) and [the prime-field slope theorem](../digit-slopes.md). A simple formula covering all widths is still open in this project.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../../LICENSE).
