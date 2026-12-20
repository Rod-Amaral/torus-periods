# Least periods at prime-cube widths for primes at least seven

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

## Result

Let $\tau(m,n)$ be the largest size of a set of distinct points in $\mathbb Z/m\times\mathbb Z/n$ with no three on the image of one integer line. For $m>1$ let $L(m)$ be the least positive period of this maximum in $n$, starting at height one. For every prime $p\ge7$,

$$
L(p^3)=p^7.
$$

At widths $343, 1331, 2197$ this gives $823543, 19487171, 62748517$. The formal theorem in [TorusPrimeCubes.lean](../TorusPrimeCubes.lean) gives both directions for every shift. A period at width $p^3$ is exactly a positive multiple of $p^7$.

The lower bound follows from the [digit descent](../TorusOddPowers.lean) for all repeated odd primes. The new ingredient is a two-digit encoding for every prime at least seven, generalizing the fixed table at seven. For all $a\ge1$ it gives a period $p^{\lfloor5a/2\rfloor}$ at width $p^a$. At $a=3$ this equals the lower bound. For $a>3$ minimality of this construction is left open.

For comparison, the single-prime case $L(p)=p^2$ for odd primes follows from [Misiak et al., Theorem 1.2(1) and (3)](https://arxiv.org/pdf/1406.6713#page=2). No claim of priority is made here.

## 1. Choose half of each conic

Work over $\mathbb F_p$. Fix a nonsquare $d$ and partition the digits $x$ according to whether $x^2-d$ is a square. Let $A(x)$ be 1 for a square and 0 otherwise. In the first class take $e=1$ and in the second take $e=d$. Since the product of two nonsquares is a square, in each class we have two points above every input on the conic

$$
Q(x,y)=y^2-e x^2=-ed.
$$

There are exactly two because $e(x^2-d)$ never vanishes. We select a single point at each input so that **every chord between selected points has nonsquare norm**.

Here is the identity behind the choice. For distinct points $P,R,S$ on one conic,

$$
Q(R-P)Q(S-P)Q(S-R)=\bigl(2e\det(R-P,S-P)\bigr)^2 d.
$$

For a verification, write $U=R-P$, $V=S-P$ and $B((x,y),(a,b))=yb-exa$. Then $2B(P,U)=-Q(U)$ and $2B(P,V)=-Q(V)$. Substitute in the determinant of the Gram matrix of $P,U,V$, which is zero. Using $Q(U)Q(V)-B(U,V)^2=-e\det(U,V)^2$ gives the formula. A chord $U$ cannot have zero norm. That would give $B(P,U)=0$ and hence $\det(P,U)=0$, which forces $U=0$ since $Q(P)\ne0$. So the product is nonsquare and the three points are noncollinear.

Fix a point $O$ on the conic. Keep $O$ and all $P$ with $Q(P-O)$ nonsquare. The product identity makes the chord between any two retained points nonsquare in norm. A vertical pair has square chord norm. If $O$ is elsewhere, the product identity applied to $O$ and the vertical pair says that exactly one of their chords to $O$ has nonsquare norm. If $O$ belongs to the pair, it is the one retained. Thus the selection gives a graph on the required inputs. An empty class needs no choice.

All secant slopes avoid the set $M_e$ of $r$ for which $r^2-e$ is square, including zero as a square. Indeed a secant of slope $r$ has norm $(\Delta x)^2(r^2-e)$. The [triangle identity](../TorusCubeConic.lean) and [selection proof](../TorusCubeArc.lean) use only field arithmetic.

## 2. Arrange the missing slopes

An affine map $r\mapsto(r-v)/k$, with $k\ne0$, acts on the slopes by replacing each ordinate $y$ with $(y-vx)/k$. We use different maps on the two classes.

For $A=0$, choose distinct $v,b,h$ in $M_d$. Such a triple exists because $u\mapsto(u+d/u)/2$ on the nonzero elements takes values in $M_d$ and has fibers of size at most two. There are at least $(p-1)/2\ge3$ values. With $k=b-h$ the transformed triple is $0,c,c-1$, where $c=(b-v)/(b-h)$. Neither 0 nor 1 is possible for $c$. If $c=2$, exchange $b,h$ to obtain $1-c=-1$.

For $A=1$ we need to miss $0,c-1,c-2$. Put $t=c-1$ and $\lambda=(t-1)/t\ne0,1$. There are field elements $X,Y$ with $X^2-1=\lambda(Y^2-1)\ne0$. To see this, take $u=-1$ unless $\lambda=-1$, in which case take $u=2$. Set

$$
w=\frac{2(\lambda u-1)}{1-\lambda u^2},\qquad X=1+w,\qquad Y=1+uw.
$$

The denominator and $w(w+2)$ are nonzero since $p\ge7$. With $v=1$ and $k=2/((X^2-1)t)$, the numbers $1,1+kt,1+k(t-1)$ all belong to $M_1$. For the last two, subtracting 1 from their squares gives $(ktX)^2$ and $(k(t-1)Y)^2$, respectively. This proves the required [alignment](../TorusCubeHoles.lean).

Write $B(x)$ for the transformed ordinates. Within either value of $A$ the graph is an arc, the $B$ values are distinct, and for $x\ne y$ with $A(x)=A(y)$ we have

$$
\frac{B(y)-B(x)}{y-x}\ne c-A(x)-A(z)
$$

for every $z$. Also $c-A(x)-A(z)$ is always nonzero. These are precisely the [design properties](../TorusCubeDesign.lean) used below.

## 3. Encode two digits

For each first digit $i$ let $\sigma_i=1$ when its least representative is no larger than that of $-i$ and $-1$ otherwise. Put $\delta_i=-2i$ for $i\ne0$ and $\delta_0=1$. Define

$$
G_i(x)=\begin{cases}A(x)&\sigma_i=1,\\ c-A(x)&\sigma_i=-1,\end{cases}
\qquad J_i(x)=\sigma_i B(x)/\delta_i.
$$

Write $[u]$ for the least representative of a field element. For an input $[i]+p[x]$, the four-digit output is

$$
E([i]+p[x])=[i^2]+p^2[G_i(x)]+p^3[J_i(x)].
$$

A difference of distinct two-digit inputs has output order at least its input order and at most two more. In the same column, equality of $G$ forces different $J$ values. In opposite nonzero columns the two $G$ values differ since $c-A(x)-A(z)$ is nonzero. Other column pairs have different squares.

For three distinct inputs take arbitrary integer lifts horizontally modulo $p^2$ and vertically modulo $p^4$. A zero determinant of the two differences is impossible.

- Three distinct first digits would give three collinear points $(i,i^2)$ modulo $p$.
- In one column, divide horizontal differences by $p$ and vertical differences by $p^2$. A zero determinant would give collinearity for $G_i$. Since $G_i$ takes two values, the three values must be equal. Dividing the vertical differences by one more $p$ would then give collinearity for $J_i$ on that class.
- For two points in column $i$ and one in column $j\ne i$, compare the two differences from the first point. At order one a zero determinant forces $j^2=i^2$, hence $j=-i$. At order two it forces the two internal $G_i$ values to agree. At order three the equality becomes
  $$
  (y-x)(G_j(z)-G_i(x))=(J_i(y)-J_i(x))(j-i),
  $$
  which is exactly the forbidden slope from Section 2.

These arguments use only digits determined by the specified moduli. See [field digits](../TorusCubeDigits.lean), [lifted differences](../TorusCubeHead.lean) and [the three cases](../TorusCubeBlock.lean).

## 4. Repeat the code

Let $F_0=0$ and let $F_1$ use the square digit modulo $p$. For $a\ge2$ set

$$
F_a(x)=E(x\bmod p^2)+p^5 F_{a-2}(\lfloor x/p^2\rfloor).
$$

Use $N=\lfloor5a/2\rfloor-1$ output digits. If all three initial blocks differ, Section 3 applies. If all agree, divide out $p^2$ horizontally and $p^5$ vertically and repeat. If just two agree, their output difference has order at least three above its input order. The pair with different blocks has excess at most two. Thus the two differences cannot be proportional. For this comparison an internal pair of order $j\le a-1$ needs $j+3$ output digits. When a distinct internal pair exists, $a\ge3$ and $N\ge a+2$.

Put a label in the lowest $D$ digits and use $(x,i+p^D F_a(x))$ with $0\le i<p^D$. Two equal labels and a third distinct label are excluded by the order comparison since shared input digits force at least as many shared output digits of $F_a$. Three equal labels reduce to the graph argument. The [product proof](../TorusCubeGraph.lean) combines the labels with a cap at a complementary width $r$ coprime to $p$, taking $D=\lceil\log_p(2r)\rceil$.

This allows replacing the entire factor of $p$ of any period at width $rp^a$ by $p^{N+D}$. In particular $r=1$ requires just one label digit. At $a=3$ this gives $p^7$, and the lower divisor forces every period to be divisible by $p^7$. If $p^3$ divides a mixed width exactly and $2r\le p$, the exponent of $p$ in its least period is likewise exactly seven.

## Reproduction

The entry point is [TorusCubeAll.lean](../TorusCubeAll.lean). The [independent checker](check-cubes.mjs) verifies the finite-field choices at all primes from 7 to 97 and checks full configurations at widths 343, 1331 and 2197. The example at width 1331 contains [2,662 points](../output/width1331.csv). See [the recorded checks](../output/cube-examples.txt). These computations illustrate the proof.

The text is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../LICENSE).
