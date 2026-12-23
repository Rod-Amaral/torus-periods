# A recursive test for all widths and a coloring test for one prime

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $m=rp^a$ with $p$ prime, $a\ge1$ and $p\nmid r$. Write $L(m)$ for the least period in height of the maximum number of points with no three on one wraparound line. We give an exact recursive test for $v_p(L(m))\le b$. At exponent $a=1$, the test uses colorings of triples. In that case there is also a way of deciding whether a specified list of points can be lifted at *some* height, entirely in terms of the list and colorings of its sublists.

Both tests still involve search. Their purpose is to understand how a prospective solution can fail and at which digits failure can be seen.

## 1. The input

We use the [amplification criterion](../../TorusAmplify.lean), based on the finite reduction and construction of [Henriksson](https://zenodo.org/records/24969680/files/Torus-Periods.pdf). For each divisor $s$ of the explicit period of $r$, let $k=\tau(r,s)$ be the maximum on the $r$ by $s$ grid. Here the list convention gives $k=2$ on the one-point grid. Each $s$ is coprime to $p$.

Make a table with $k$ entries in each of $p^a$ columns numbered $0,\ldots,p^a-1$. Write $X_i$ for the column of entry $i$. Assign to every entry a point $g_i$ on the $r$ by $s$ grid. The assignment may repeat points. Mark a triple of distinct entries if its three images under $g$ are on a line. Let $E$ be this collection of triples. Our problem is to choose heights $Y_i$ so that on the $p^a$ by $p^b$ grid **none of the marked triples** lies on a line.

The [period theorem](../../proofs/Geometry/TorusFiveArborWindowPeriod.lean) says that $v_p(L(m))\le b$ if and only if for every such $s$ there is some assignment $g$ whose table passes the following recursive test. One direction combines the two grids by the Chinese remainder theorem. The converse uses the [equal column counts](../../proofs/Geometry/TorusFiveArborTiltPeriod.lean) forced at size $kp^a$.

## 2. At most $a$ height digits at a time

At each stage we have a list of entries, $b$ digits remaining and possibly some prescribed initial height digits. Initially none are prescribed.

1. With zero digits remaining, accept precisely if there is no marked triple left.
2. Otherwise choose $a$ base-$p$ digits for each entry, respecting the prescribed digits. Denote the resulting residue by $y_i$.
3. For each marked triple whose lowest digits are not all equal, require noncollinearity for $(X_i,y_i)$ on the $p^a$ by $p^{\min(a,b)}$ grid.
4. Split the list by the lowest digit. Each part must pass independently with $b-1$ digits left and the remaining $a-1$ digits of each $y_i$ prescribed.

In step 2 any digits beyond the available height are padding. They have no effect on the tests. In step 3, if $b\ge a$, it suffices to check
$$
(X_j-X_i)(y_l-y_i)-(X_l-X_i)(y_j-y_i)\ne0\bmod p^a .
$$
A unit difference of heights makes the determinant test exact. See [the digit bound](../../proofs/Geometry/TorusFiveArborWindowLine.lean). When all low digits agree, subtract that digit and divide by $p$. This preserves collinearity with the smaller height, even for lines with nonunit vertical step. See [the division lemma](../../proofs/Geometry/TorusFiveArborWindowScale.lean). These two facts give [the recursion and reconstruction proof](../../proofs/Geometry/TorusFiveArborWindowTest.lean). The width of each height choice stays bounded as the height grows.

## 3. A single factor of $p$

Now $a=1$. Let $c_i=X_i\bmod p$. Call a coloring by $\mathbb F_p$ proper when no marked triple has all three colors equal. In terms of the projected points this means each color class is a cap, using the list convention. A choice $f$ for the next height digit is allowed when
$$
c+t f\text{ is proper for every }t\in\mathbb F_p .
$$
For a triple where $f$ varies, the determinant vanishes exactly when some such coloring is constant on it. If $f$ is constant on the triple, the condition just tests $c$, which is necessary at every height. See [the field calculation](../../proofs/Geometry/TorusFiveArborWindowField.lean). Thus a solution with $b+1$ digits exists precisely when an allowed $f$ exists and each part of the list with a common value of $f$ can be solved in $b$ digits. See [the exact step](../../proofs/Geometry/TorusFiveArborWindowMove.lean).

### Removing the height variable

For any given column coloring $c$, a solution exists at some height if and only if **every sublist containing a marked triple admits an allowed digit that varies on that sublist**. Only the marked triples within the sublist are used. This is [the hereditary criterion](../../proofs/Geometry/TorusFiveArborWindowFree.lean). If the columns are free, one can choose $c$ once for the whole list and use its restriction to every sublist. See [the projection theorem](../../proofs/Geometry/TorusFiveArborWindowEvery.lean).

Indeed a solution restricts to any sublist. Skip its common initial digits to find the required varying digit. Conversely take any allowed varying digit, split, and apply the condition to the smaller parts. For $N$ entries this uses at most $\max(0,N-1)$ digits. Any allowed digit can start a solution if one exists, since the original solution still works inside every part. This can add a digit to the optimum.

### Changing the columns

If $f$ is allowed and the original list has a solution in $b$ digits, then the columns $c+t f$ admit one in $b+1$ digits. Use $f$ first. It is still allowed since adding any multiple of $f$ just permutes the same family of colorings. Within each part the columns changed by a common translation, so the old solution works. See [the switching theorem](../../proofs/Geometry/TorusFiveArborWindowSwitch.lean).

## 4. A single factor of two

At $p=2$ there are just two colorings to check, $c$ and $c+f$. Thus the following two conditions on a fixed list on an odd-by-odd grid are equivalent.

* It can be lifted to a cap by doubling the width and multiplying the height by some power of two.
* Every sublist containing a collinear triple of distinct indices can be partitioned into two caps in at least two ways, counting an exchange of the two parts as the same way.

For the converse, choose any proper coloring of the full list. On each sublist with a marked triple, at least one of the two partitions differs from the current coloring even up to exchange. The difference gives the required varying digit. See [the two-color proof](../../proofs/Geometry/TorusFiveArborWindowLift.lean).

The switching theorem now applies to **any** two proper colorings of a liftable list. Take $f$ to be their difference. Consequently their minimum height exponents differ by at most one. This statement keeps the list of projected points fixed. Optimizing over lists for every divisor $s$ remains part of determining the least period.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
