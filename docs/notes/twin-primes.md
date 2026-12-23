# The least period for any two primes with $43\le q<p<2q$

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $\tau(m,n)$ be the largest size of a set of distinct points on the $m$-by-$n$ torus with no three on the image of one integer line. The least positive shift preserving this number for every height $n\ge1$ is $L(m)$.

**Theorem.** For primes $43\le q<p<2q$,

$$
\boxed{L(qp)=(qp)^3.}
$$

In fact $M$ is a period exactly when $M>0$ and $(qp)^3$ divides $M$. The [formal theorem](../../proofs/Factors/TorusFiveTwinNearby.lean) includes $L(59\cdot61)=46{,}617{,}130{,}799$ and $L(101\cdot103)=1{,}125{,}837{,}720{,}827$. No assumption about how many twin primes exist is needed.

The [previous argument](nearby-primes.md) handles $q+4\le p<2q$ already for $q\ge23$. It also explains the reduction of this period question to the strict inequality $\tau(qp,q^2p^2)<2qp$. We use the construction and finite test of [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf) and the odd-prime values following from [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2).

Here we prove the remaining case $p=q+2$ for $q\ge43$. The key is to turn a nearly full plane into a partition by parabolas. Two reflections then force a rule for multiplying labels that cannot hold over the smaller field.

## 1. The exceptional two columns

Suppose there are $2qp$ points. Use the same coordinates $(x,u+qY),(r,z+pZ)$ as in the previous argument. Its Sections 2–3 give a rectangular family of points sharing $u,z$. In one orientation we have all $r$ at each of at least $q-2$ columns $x$. In the other we have all $x$ at each of at least $p-2$ columns $r$. Each pair $(x,r)$ occurs once in this family.

The $p$-plane projection $(r,Z)$ has at most $7p$ empty cells by Section 5 there. Eight distinct nonvertical lines with at most two points each would account for at least $8(p-2)-28>7p$ empty cells. Each extra point over an occupied cell of the $q$-plane projection $(x,Y)$ forces a distinct such line. Thus there are [at most seven extra points](../../proofs/Factors/TorusFiveTwinGrid.lean).

The first orientation would give at least $(q-2)(p-q)>7$ extras. In the second orientation more than $q$ columns $r$ would give at least $q$ extras. This leaves [exactly $q$ columns](../../proofs/Factors/TorusFiveTwinBase.lean), with the two exceptions denoted $a,b$. The main family has $q^2$ points.

## 2. A polynomial detects a single missing point

For fixed main column $r$, the graph $x\mapsto Y_r(x)$ is a parabola by the arc property. For each fixed $x$, the graph $r\mapsto Z_x(r)$ is a parabola on the entire larger field, including the two exceptions. To see why $Z_x(a),Z_x(b)$ are independent of $x$, tilt the section with $x$ fixed by adding a multiple of the difference from the common low digit $u$. This leaves every main column fixed and runs through all $x$ at each exceptional column. The new quadratic and the old one agree on at least three main columns, so they agree everywhere. See [the section identities](../../proofs/Factors/TorusFiveTwinGraphs.lean).

The projection to the $q$-plane has as many missing cells as extra points. If a cell $v$ is missing, choose a product of linear factors vanishing at every other missing cell and at every cell with extras, while nonzero at $v$. Each factor needs only one coordinate, chosen to distinguish the target from that cell. At most $6+7=13$ factors suffice.

On any parabola this product has degree at most $26<q-1$. Its sum along that parabola vanishes by the field power sums. Its sum over the full plane vanishes as well. The difference between the two totals, one taken over all $q$ parabolas and the other over the plane, would therefore equal zero. By construction only the missing cell $v$ contributes, a contradiction. See [the polynomial](../../proofs/Factors/TorusFiveTwinProbe.lean) and [the detection lemma](../../proofs/Factors/TorusFiveTwinDetect.lean).

Thus the $q$-plane projection is bijective. The $p$-plane projection is injective too. A coincident pair there would force a line with only two points in the full $q$-plane. See [both projections](../../proofs/Factors/TorusFiveTwinPerfect.lean).

## 3. Two ways to cut through the parabolas

Subtract the line joining the exceptional points. Replace $r$ by the new coordinate $s=(r-a)/(b-a)$, absorbing the nonzero scale factor into the coefficients. Our $p$-plane curves become
$$
Z_x(s)=\lambda_x s(s-1).
$$
The $\lambda_x$ are distinct nonzero elements, by injectivity at any main column. Exactly one nonzero element $\mu$ is unused. Then $g(x)=\mu/\lambda_x$ is a bijection from $\mathbb F_q$ to $\mathbb F_p\setminus\{0,1\}$. See [the parameters](../../proofs/Factors/TorusFiveTwinParams.lean).

For $t\ne0$, intersect the curves with the [lines](../../proofs/Factors/TorusFiveTwinLine.lean) $Z=\mu t(s-1)$ and $Z=-\mu t s$. Besides a common exceptional point these select $s=tg(x)$ and $s=1-tg(x)$. Omit $x$ when $tg(x)=1$. On each selection the $q$-plane graph has no three collinear since the $p$-points are on a line and both low digits agree. At $t=1$ the selections give full parabolas. See [the reduction](../../proofs/Factors/TorusFiveTwinLink.lean).

Subtract the first full selection $G(x)=Y_{g(x)}(x)$ from each of the $q$ disjoint graphs $Y_{g(i)}(x)$. Each difference vanishes just at $i$, so it is a linear function through that root or a nonzero multiple of $(x-i)^2$. Two of the latter type with a square ratio of coefficients must meet. Thus [at most two](../../proofs/Factors/TorusFiveTwinPartition.lean) are of this type. The linear functions have a common slope since their graphs are disjoint. Subtract this slope times $x$. A remaining quadratic would have at most two available values, each attained at most twice. This is [impossible](../../proofs/Factors/TorusFiveTwinParallel.lean).

Consequently $Y_{g(i)}(x)=G(x)+k(x-i)$ with $k\ne0$. Using the other full selection gives the analogous formula with slope $-k$, since the permutation $s\mapsto1-s$ exchanges a pair of distinct labels. After centering the constant term we obtain
$$
Y_{g(i)}(x)=Q(x)+(D-ki),\qquad
Y_{1-g(i)}(x)=Q(x)-(D-ki),
$$
where $Q$ is quadratic with a nonzero leading coefficient. See [the slopes](../../proofs/Factors/TorusFiveTwinTranslate.lean) and [the centered identity](../../proofs/Factors/TorusFiveTwinCentered.lean).

## 4. A lemma on two partial graphs

**Lemma.** Let $q>5$ be prime, let $Q$ be a quadratic with nonzero leading coefficient and omit one element of $\mathbb F_q$. Suppose both $Q+f$ and $Q-f$ have no three collinear graph points on the remaining domain, and $f$ is injective there. Then $f$ agrees with an affine function there. The proof is [formalized independently](../../proofs/Factors/TorusFiveMirrorReflect.lean).

By translating the missing input to zero, subtracting affine terms and rescaling ordinates we may use $Q(x)=x^2$. For the two graphs, let $H_x^\pm(T)$ be the monic quadratic whose roots are the two finite slopes missing at a nonzero input $x$. For a chord of slope $s$ between $x,y$ on the relevant graph, multiplying differences of slopes gives the [identity](../../proofs/Factors/TorusFiveMirrorIdentity.lean)
$$
xH_x^\pm(s)+yH_y^\pm(s)=0.
$$
The weights $x,y$ occur because the input zero has been omitted. Put
$$
B_x=-x\sum_{y\ne0,x}\frac{f(y)-f(x)}{y-x},\qquad
D_x=x(H_x^+(0)-H_x^-(0)).
$$
The [sums of missing slopes](../../proofs/Factors/TorusFiveMirrorCoeff.lean) are $3x\pm B_x/x$. Substitute $s=x+y\pm(f(y)-f(x))/(y-x)$ into the two identities, subtract and clear the denominator. This gives
$$
K(x,y)=K(y,x),\qquad K(x,y)=U_y+xV_y+x^2W_y,
$$
where
$$
U_y=-2y^2(f(y)+B_y)+yD_y,\quad V_y=8yf(y)-D_y,\quad W_y=2(B_y-f(y)).
$$
See [the symmetry calculation](../../proofs/Factors/TorusFiveMirrorKernel.lean). Evaluating at three distinct nonzero $x$ makes $U,V,W$ [quadratic or lower](../../proofs/Factors/TorusFiveMirrorQuadratic.lean) in $y$. Since $K(x,x)=4x^2 f(x)$, we get
$$
f(x)=a/x^2+b/x+c+dx+ex^2.
$$
Substituting in the sum for $B$ yields [the polynomial identity](../../proofs/Factors/TorusFiveMirrorLaurent.lean)
$$
x^2W_x=-6a-4bx-2cx^2+2dx^3+4ex^4.
$$
It holds on more than four inputs. As $W$ has degree at most two, $a=b=0$. A genuine quadratic cannot be injective even after one input is omitted, so $e=0$. This proves the lemma.

## 5. Multiplying twice gives a contradiction

For $t\ne0,1$, let $m$ be the unique input with $tg(m)=1$. On the other inputs write $g(I(x))=tg(x)$. Section 3 gives two partial graphs of the form $Q(x)\pm(D-kI(x))$. Since $I$ is injective, Section 4 forces [an affine map](../../proofs/Factors/TorusFiveTwinAction.lean) $A_t$ with $A_t(x)=I(x)$ for $x\ne m$.

Use only $t=2$ and $4$. Write $A=A_2$, $B=A_4$, and let $i,j$ satisfy $2g(i)=1$, $4g(j)=1$. Off $\{i,j\}$ we have $A(A(x))=B(x)$, since $A(x)=i$ would force $x=j$. Two affine maps agreeing on at least two inputs agree everywhere. Evaluating at $i$ gives
$$
g(A(A(i)))=g(B(i))=4g(i)=2.
$$
If $A(i)=i$, this would imply $4=1$ in the larger field. Otherwise the doubling rule at $A(i)$ gives $g(A(i))=1$, a forbidden label. Both cases are impossible. See [the affine contradiction](../../proofs/Factors/TorusFiveMirrorTwice.lean) and [its application](../../proofs/Factors/TorusFiveTwinFinish.lean).

These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean proofs are under the [MIT license](../../LICENSE).
