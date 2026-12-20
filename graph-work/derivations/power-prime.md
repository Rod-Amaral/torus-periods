# A prime power times a large prime

> **Research history.** This note records an earlier stage of intermediate results. Its progress statements describe that stage. For the final result see the [current mixed-width formula](../linear-range.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $L(m)$ for the least positive period of the maximum cap size as the height runs from one onwards. A cap is a set of grid points with no three on a wraparound line. This note extends the two-prime argument from [v1.2.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.2.0). It makes no claim of priority.

## Result

Suppose $q,p$ are prime, $a\ge1$, $w=q^a$ and $p>8w^3$. Then

$$
L(wp)=L(w)\,q^{\lceil\log_q(p+1)\rceil-1}p^2 .
$$

For example, $L(4)=8$ and $2^9<522\le2^{10}$, so $L(2084)=8\cdot512\cdot521^2=1{,}111{,}822{,}336$. The formula is explicit for all powers of two, all odd prime squares, and all odd prime cubes except possibly $125$. For a general power $w$ it reduces the determination of the period at $wp$ to that at $w$.

[The Lean theorem](../../TorusPowerPrime.lean) handles every positive shift. Write $e=v_q(L(w))$. By the [prime-power criterion](../../TorusTransfer.lean) we have $L(w)=q^e$, and $e$ is the smallest $b$ with $\tau(w,q^b)=2w$.

## How many copies can be fitted together?

Consider $t\ge2$ labels. Give each label $w$ occurrences on the $w$ by $q^k$ grid. Require that a line through two occurrences of the same label contain no third occurrence of any label. Even occurrences at the same position are counted separately. The [sharp capacity theorem](../../TorusPowerLabels.lean) says such a configuration exists precisely when

$$
k\ge e+\lceil\log_q t\rceil-1.
$$

Two labels already give a cap with $2w$ occurrences, so $k\ge e$. For $t\ge3$ consider any partition by $x-cy$ modulo $w$, using integer lifts of the coordinates. Each part lies on one line. If a part contains three or more occurrences, all their labels must be different. Thus each part has at most $t$ occurrences, and counting the total forces every part to have exactly one of each label.

If two occurrences of the same label had vertical coordinates differing modulo $q$, their vertical difference would be invertible modulo $w$. We could choose $c$ to put the two occurrences in the same part. Therefore each label has a common vertical digit modulo $q$. Group the labels by that digit, subtract it and divide the vertical coordinate by $q$ within each group. A line at the smaller height lifts to a line at the original height, so the rule persists. At $k=e$ each group contains at most one label. Continuing the count inductively gives $t\le q^{k+1-e}$. When $t=2$, this bound follows from $k\ge e$ directly. Conversely the [construction with repeated labels](../../TorusTransferProduct.lean) gives exactly this capacity, starting from a full cap at height $q^e$.

## Why the number of labels is exactly $p+1$

By the Chinese remainder theorem the torus of width $wp$ and height $q^k p$ is a product of the local grid and the affine plane over the field of $p$ elements. Each fixed horizontal residue $x$ on the local grid projects to an arc in the plane if it has at least three points. It therefore has at most $p+1$ points. At equality in the overall bound $w(p+1)$, each row projects to a maximum arc, or oval.

The [row argument](../../TorusPowerRows.lean) shows all these ovals coincide. Here are the details. Discard points lying on any oval different from their own. Since distinct ovals intersect in at most four points, at most $4(w-1)$ points disappear from each row. Suppose two different ovals remain. If all retained vertical coordinates agree modulo $q^j$, put $d=\lfloor y/q^j\rfloor$. For every $c$ modulo $w$, partition the retained points by $x-cd$ modulo $w$. Each part lies on a local line with direction $(c,q^j)$. Its plane image is an arc of size at least $p+1-4w(w-1)$, since the total loss bounds each part's deficit.

Each such arc lies on a single original oval. Indeed, an arc of size $p+2-h$ meeting an oval in more than $2h+2$ points lies on it, by the [intersection theorem](../../TorusOverlap.lean). If none of the $w$ ovals contained the arc, their intersections could cover at most $w(2(1+4w(w-1))+2)$ points, less than $p+1-4w(w-1)$ under the hypothesis. Only private points were retained, so no part mixes two different ovals.

A pair from different ovals with different next digits would have $d$ values whose difference is a unit modulo $w$. The [slope lemma](../../TorusPowerSlope.lean) would put them in the same part for a suitable $c$. Hence every such pair has the same next digit. Comparison with a different oval gives the same conclusion within any one oval. Induction now forces all retained vertical coordinates to coincide modulo $q^k$, which would place more than $p+1$ points on a single local line.

The common oval supplies exactly $p+1$ labels, each appearing once in every row. Any triple with a repeated label is collinear in the plane, so the local rule above is necessary. It is also sufficient because three different labels on the oval cannot be collinear. Thus the [transition theorem](../../TorusPowerThreshold.lean) gives

$$
\tau(wp,q^k p)=w(p+1)
\quad\Longleftrightarrow\quad
k\ge e+\lceil\log_q(p+1)\rceil-1.
$$

## Passing from the transition to the least period

The [amplification criterion](../../TorusAmplify.lean) requires checking the complementary heights $1,p,p^2$. At height one the condition amounts to a full cap on the local grid. At height $p$ the transition just proved is necessary and sufficient. At height $p^2$ the factor $p$ can multiply any cap on the local grid by $p$ because $p\ge2w$. Thus the transition determines the exponent of $q$ in the period. The exponent of $p$ is two, again because $p\ge2w$. This proves the claimed formula.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../../LICENSE).
