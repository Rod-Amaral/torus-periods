# Digit graphs with unrestricted horizontal lines

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $p$ be an odd prime. Plot one point $(x,f(x))$ in each column of the affine plane over $\mathbb F_p$. Assume a line of nonzero slope meets the graph at most twice. Horizontal lines may contain any number of points.

Write $m_x$ for the number of points in the row through $x$, $g$ for the number of points in rows of size one or two, and $r$ for the number of occupied rows.

* If a row has $m\ge3$ points, then $g+3\le 2m$.
* Either the entire graph is a parabola $ax^2+bx+c$ with $a\ne0$ and $2r=p+1$, or $3r\le p+3$. For example at $p=31$, the values 12 through 15 are impossible.
* For every $t\ge3$, at most $t(t+1)$ rows contain exactly $t$ points. This bound is independent of $p$.

The [digit theorem](../../proofs/Factors/TorusFiveRowDigit.lean) and [multiplicity theorem](../../proofs/Factors/TorusFiveRowRank.lean) apply these conclusions to the leading output digit of every feasible compatible torus graph. The previous restriction theorem lets one repeat the argument inside a fixed input prefix, provided at least one input digit remains. These are necessary conditions. Which graphs can be lifted to a prescribed height remains a separate question.

## 1. A tangent identity with repeated slopes

Call points on rows of size at most two regular. Write $s_{xy}=(f(y)-f(x))/(y-x)$ for $x\ne y$. The only slope that can be repeated at a given point is zero. Set $d_x=\max(m_x-2,0)$ and let

$$
H_x(T)=\prod_{t\text{ missing at }x}(T-t).
$$

The missing slopes are taken from the entire field, including zero. The [count](../../proofs/Factors/TorusFiveRowTrace.lean) gives $\deg H_x=d_x+1$. For $s=s_{xy}$ put $W_{xy}=\prod_{z\ne x,y}(s-s_{xz})$. Clearing denominators and using $\prod_{z\ne x}(x-z)=-1$ gives $W_{yx}=-W_{xy}$. In the list of slopes at $x$, discarding $d_x$ extra copies of zero leaves a list of distinct slopes. Completing it to the whole field gives

$$
H_x(s)W_{xy}=-s^{d_x}
$$

when $s\ne0$ or $d_x=0$. See the [product identity](../../proofs/Factors/TorusFiveRowFactor.lean).

A regular point has one missing slope $t_x$. For any two regular points, combining the two identities yields

$$
2(f(y)-f(x))=(t_x+t_y)(y-x).
$$

Two singleton rows would have $t_x=t_y=0$, so at most one row is a singleton. Fixing two regular points and eliminating a third ordinate gives $t_x=2ax+b$ on all regular points. The chord equation then gives $f(x)=Q(x)=ax^2+bx+c$ there. A zero leading coefficient would give a chord of missing slope. See the [interpolation proof](../../proofs/Factors/TorusFiveRowCurve.lean).

## 2. A gap in possible row counts

Assume $g\ge2$ and let $x$ lie on a row of size $m\ge3$. At a regular point $y$ the product identity gives $H_x(s)=(Q'(y)-s)s^{m-2}$. The chord line through $x$ and $y$ intersects $Q$ at $y$. Its discriminant is $(s-Q'(x))^2-4a(Q(x)-f(x))$. Thus all $g$ slopes from $x$ to regular points are distinct roots of

$$
H_x(T)^2-\big((T-Q'(x))^2-4a(Q(x)-f(x))\big)T^{2(m-2)}.
$$

The leading coefficients cancel and the constant term is nonzero, since this row uses slope zero. The [degree bound](../../proofs/Factors/TorusFiveRowPolynomial.lean) gives $g\le2m-3$. The conclusion also holds for $g<2$.

Let $u$ count the regular rows and $v$ the other occupied rows. Then $2u\le g+1$. If $v>0$, single out one such row of size $m$. Now $p\ge g+m+3(v-1)$, giving $3(u+v)\le p+3$. If $v=0$, the entire graph lies on the parabola and parity gives $2u=p+1$. See [the dichotomy](../../proofs/Factors/TorusFiveRowRange.lean).

## 3. Bounding the number of rows of a fixed size by matrix rank

Fix $t\ge3$. At every point on a row of size $t$ use the homogeneous form

$$
P_x(U,V)=\prod_{w\text{ missing at }x}(V-wU).
$$

This has degree $t-1$. At distinct points on different rows of this size the product identities have equal exponents. Since the slope is nonzero, they imply

$$
(P_x+P_y)(y-x,f(y)-f(x))=0.
$$

On a single such row, some pair $x,y$ gives a nonzero value. Indeed all $P_x(1,0)$ are nonzero and among any three nonzero field elements some two have nonzero sum in odd characteristic.

Choose such a pair $x_i,y_i$ on each row $i$ of size $t$, and let $D_{ij}=(y_j-x_i,f(y_j)-f(x_i))$. The matrix with entries

$$
P_{x_i}(D_{ij})+P_{y_j}(D_{ij})
$$

is diagonal with nonzero diagonal. The first summand has rows in the span of evaluations of the monomials of total degree at most $t-1$ on the $y_j$ points. The second summand has columns in the corresponding span on the $x_i$ points. Each span has dimension at most $t(t+1)/2$. The [linear algebra argument](../../proofs/Factors/TorusFiveRowDiagonal.lean) bounds the number of rows by the sum of those two dimensions. The [polynomial argument](../../proofs/Factors/TorusFiveRowSpan.lean) proves the span bound by multiplying affine forms one at a time.

## 4. A restriction at the lower height

Consider a compatible graph at width $p^a$ and height $p^{2a+1}$ with $a\ge4$. If the first output digit varies, the earlier lock theorem in the project shows that a branch whose first reduced digit also varies must lie over a singleton of the first graph. The singleton result above leaves at most one such branch. The Lean statement is [critical_single](../../proofs/Factors/TorusFiveRowDigit.lean). This does not exclude flat first digits.

These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean proofs are under the [MIT license](../../LICENSE).
