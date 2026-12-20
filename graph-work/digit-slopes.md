# A prime-field slope theorem and a constraint on least periods

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

This note to [v1.2.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.2.0) includes the [linear bound for products of two prime powers with one exponent equal to one](linear-range.md), [the width-27 formula](ternary.md) and [bounds for mixed widths](mixed-widths.md). No claim of priority is made.

## What this tells us about periods

Let $p$ be an odd prime. Write $L(m)$ for the least positive period in the height of the maximum number of points with no three on a wraparound line. For $a\ge2$ we know $p^{2a+1}\mid L(p^a)$. To show equality one needs a construction reaching $2p^a$ points at height $p^{2a+1}$. The theorem below gives a restriction on such constructions at $a\ge4$.

Call a function $z$ on the nonnegative integers compatible with base-$p$ digits if inputs equal modulo $p^j$ give outputs equal modulo $p^j$ for every $j$. Consider the points

$$
(x, p z(x)),\qquad 0\le x<p^b
$$

on the $p^b$ by $p^{2b+1}$ torus. Say that $b$ has a **flat example** if such a compatible function gives no three collinear points and $z$ is constant modulo $p$.

**Necessary condition.** If $a\ge4$ and $L(p^a)=p^{2a+1}$, at least one of $a$ and $a-1$ has a flat example. The [Lean statement](../TorusPencilReduction.lean) only needs that $p^{2a+1}$ be a period. This leaves the existence question open. A simple formula for all widths remains open as well.

For example, before trying to settle $L(p^4)=p^9$ by a construction, one can restrict attention to configurations with a constant first output digit either at width $p^4$ or after passing to a suitable branch at width $p^3$. For $p=3$ a flat example at $b=3$ already exists, given by [the table for width 27](ternary.md). The condition alone therefore does not rule out $L(81)=3^9$.

## 1. Directions in a prime field

**Slope theorem.** Let $f:\mathbb F_p\to\mathbb F_p$ be nonconstant. Suppose no line of nonzero slope contains three points of its graph. Then **every nonzero slope occurs** between two graph points. The hypothesis allows horizontal triples. The [formal theorem](../TorusPencilSlopes.lean) expresses the assumption as distinct nonzero slopes to the other points from each fixed point.

Here is a polynomial proof. Suppose the slope $r\ne0$ is absent. Write $A_y=\{i:f(i)=y\}$ for a nonempty fiber of size $m$. Nonconstancy gives $1\le m<p$. For $x\in A_y$, the following $p-m+1$ field elements are distinct and nonzero.

$$
r^{-1},\qquad\frac{x-i}{y-f(i)}\quad (i\notin A_y).
$$

The fractions are inverses of the secant slopes from $x$ to the points outside the fiber. Call the set $S_x$. Counting these distinct elements gives $m\ge 2$. The complement of $S_x$ among the nonzero elements has size $m-2$.

For a list of field elements $u_i$ put $A(T)=\prod_i(1-u_iT)$. The coefficients below degree $p$ of $A(T)^{p-1}$ are those of $1/A(T)$, since $A(T)^p\equiv1\bmod T^p$. For $S_x$, the product identity

$$
\prod_{u\in\mathbb F_p^\times}(1-uT)=1-T^{p-1}
$$

shows that the coefficient of degree $m-1$ in the reciprocal vanishes. Indeed $m-1<p-1$ and the product over the complement has degree $m-2$.

Treat $x$ now as an indeterminate. The coefficient just considered is a polynomial in $x$ of degree at most $m-1$, with $m$ roots. It is zero. Its leading coefficient is obtained by keeping only the coefficients of $x$ in the list of affine functions. The constant $r^{-1}$ contributes zero, so

$$
[T^{m-1}]\ \prod_{i\notin A_y}(1-T/(y-f(i)))^{p-1}=0 .
$$

See the [coefficient recursion](../TorusPencilSeries.lean) and [vanishing lemma](../TorusPencilMissing.lean).

## 2. Why simultaneous vanishing is impossible

Let $F(X)=\prod_i(X-f(i))$ and $B_y(X)=F(X)/(X-y)^m$. The vanishing above says that $1/B_y(X)$ expanded about $y$ has zero coefficient at degree $m-1$. This follows by substituting $T=y-X$ and multiplying by $1/B_y(y)$. Thus for suitable $c_{yj}$,

$$
K_y=B_y\sum_{j=0}^{m-2} c_{yj}(X-y)^j \equiv 1\pmod{(X-y)^m}.
$$

At every other value in the image of $f$, the polynomial $K_y$ vanishes with at least the multiplicity in $F$. Consequently $F$ divides $\sum_y K_y-1$. The sum has degree less than $p$, so $\sum_y K_y=1$. See [the local expansion](../TorusPencilLocal.lean).

Since $j+1-m$ is nonzero modulo $p$ whenever $0\le j\le m-2$, define

$$
H_y=B_y\sum_{j=0}^{m-2}\frac{c_{yj}}{j+1-m}(X-y)^{j+1},\qquad H=\sum_y H_y.
$$

Every $H_y$ has degree at most $p-1$ and vanishes on the whole image of $f$. Differentiating $H_y/F$ gives $K_y/F$. Equivalently, on clearing denominators and adding over $y$,

$$
FH'-F'H=F.
$$

Now $H\ne0$ and has at least two distinct roots. Put $d=\deg H$, so $2\le d<p$. Then $\deg(FH')=p+d-1$. Since the characteristic is $p$ and $\deg F=p$, we have $\deg(F'H)\le p+d-2$. The left hand side has degree greater than $p$, a contradiction. See [the degree argument](../TorusPencilPrimitive.lean), [the local polynomials](../TorusPencilPiece.lean) and [their sum](../TorusPencilSlopes.lean).

## 3. From slopes to digits

Consider a compatible graph at width $p^b$. At an anchor $x$, a partner $u$ with $u-x$ divisible by exactly $p^j$ contributes weight $p^j$ to slope class $(d,r)$ if

$$
z(u)-z(x)\equiv p^d r(u-x)\pmod{p^{j+d+1}},\qquad r\ne0.
$$

Each class has capacity $p^{b-1}$ at any height. Indeed this counts the lifts $t$ of $r$ modulo $p^b$ that solve the same congruence modulo $p^{b+d}$. Two partners using the same lift would give a collinear triple. See [the arbitrary-height bound](../TorusPencilHeight.lean).

At a digit split write $x=i+pv$ and let $f(i)$ be the first digit of $z(x)$. If $f$ is nonconstant, each secant of nonzero slope from $i$ to $l$ fills the corresponding class $(0,r)$ at every anchor above $i$. There are $p^{b-1}$ partners in branch $l$. Thus those slopes are distinct at $i$, and the slope theorem applies.

Two consequences follow by [induction on the digits](../TorusPencilTree.lean).

* If a particular nonzero class $(0,r)$ is never full, every such class is empty at every anchor. The first digit cannot vary by the slope theorem. In each branch the same unused capacity remains after division by $p$, so induction applies.
* If the first digit varies, all classes $(0,r)$ are empty **within** each branch. Each branch has already spent a full class on an outside branch. Apply the first conclusion inside it.

An empty collection of unit classes means every output difference has at least one more factor of $p$ than the corresponding input difference. At height $p^{2b+1}$ with $b\ge2$, this cannot hold on the entire graph, since dividing out one vertical digit would contradict [the obstruction at height $p^{2b}$](../TorusTreeDescent.lean). Hence every nonzero class $(0,r)$ must be full somewhere. Inside a branch with empty unit classes one can drop one horizontal and two vertical digits, obtaining a compatible graph at exponent $b-1$ with height $p^{2(b-1)+1}$. See [the descent](../TorusPencilCritical.lean).

## 4. A repeated first digit

Suppose the first digit varies at $b\ge4$. There are two different inputs $i,l$ with the same first output digit. Otherwise the graph of $f$ would be an arc with no horizontal pair, contradicting [the odd-field pair count](../TorusTreePlane.lean).

The reduced graph in branch $i$ must have each nonzero class full somewhere. Each such full class corresponds to a full class $(1,r)$ of the original graph, from partners inside branch $i$ alone. The second output digit is fixed in branch $i$. If it differed at any point in branch $l$, that point would contribute in one fixed nonzero class $(1,r)$ at every anchor of branch $i$, contradicting fullness. Thus the second digits agree. See [the first restriction](../TorusPencilLock.lean).

Suppose the first digit of the reduced graph in branch $i$ also varies. Reduce once more in each subbranch. At exponent $b-2\ge2$, every nonzero class is again full somewhere. This time it fills class $(2,r)$ in the original graph. As the two original branches agree in their first two output digits, any point of branch $l$ forces its third output digit on every subbranch of $i$ by the same argument. This contradicts variation. See [the second restriction](../TorusPencilSecond.lean).

Finally, a period of $p^{2a+1}$ implies that $2p^a$ points are attainable at that height. Successive row matching selects a compatible graph from this full set. If its first digit is constant we are done at $a$. Otherwise the repeated branch gives a flat example at $a-1$. This is the [period reduction](../TorusPencilReduction.lean).

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../LICENSE).
