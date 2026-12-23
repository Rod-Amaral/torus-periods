# Effective periods for the toroidal no-three-in-line problem

This part develops the explicit upper period and the sharp two-prime theorem. The [companion proof](all-widths.md) gives a finite test for the least period at any width greater than one and proves a universal lower divisor.

For positive integers $m,n$ let $\tau(m,n)$ be the largest size of a set in
$T_{m,n}=\mathbb Z/m\mathbb Z\times\mathbb Z/n\mathbb Z$ with no three
distinct points in a coset of a cyclic subgroup. Call such a set a *cap*.
This is the discrete torus version of the problem. Lines can wrap around
the edges. A cyclic coset lies in the image of an integer lattice line,
since we can divide an integer lift of its generator by the gcd of the
coordinates to get a primitive direction. For a zero generator pick any
direction. Conversely, every lattice line projects to a cyclic coset.

[Skotnica (2019), introduction and Theorems 2–4](https://arxiv.org/pdf/1901.09012)
proved periodicity in $n$ and gave a bound for prime-power widths. He
described the general proof as existential. [Henriksson, Lemma 3 and Theorem 4](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=3) gives a digit construction and an explicit upper period. His [Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=7) gives a finite test for the least one. Here we verify a variant of the construction and find the **least** period for an infinite family of composite widths. **Lean 4 verified both theorems** for sets of distinct
grid points. The formal statements are
[`Torus.effective_period`](../Torus.lean) and
[`Torus.exact_set_period`](../TorusExact.lean).
The appendix gives the finite-field proof of the intersection bound used
in the formalization. We make no claim of priority.

## 1. Results

Put $c_p(a)=2a-2$ for $p=2$ and $c_p(a)=3a-2$ for odd primes.
For each exact prime power $p^a\parallel m$ define

$$
B_p=c_p(a)+\left\lceil\log_p(2m/p^a)\right\rceil,\qquad
P(m)=\prod_{p^a\parallel m} p^{B_p}.
$$

**Theorem 1.** For every $m\ge2$ and $n\ge1$,

$$
\tau(m,n)=\tau\bigl(m,\gcd(n,P(m))\bigr),\qquad \tau(m,P(m))=2m.
$$

Consequently $P(m)$ is a period. The least period is computable by finite
search on the divisors of $P(m)$. For odd prime-power widths $m=p^a$ this
gives exponent $3a-1$, below the exponent $(a-1)p+2$ in Skotnica's
Theorem 3 whenever $p\ge5$ and $a\ge2$.

**Theorem 2.** Let $q,p$ be primes with either $q=2,\ p\ge29$ or
$q$ odd, $p>8q^3$. For width $qp$ the least period is

$$
M=q^Kp^2,\qquad K=\begin{cases}
\lceil\log_2(p+1)\rceil,&q=2,\\
\lceil\log_q(p+1)\rceil+1,&q\text{ odd}.
\end{cases}
$$

For every fixed prime $q$, its exponent in the least period can therefore
be arbitrarily large even among squarefree widths. At width $58$ the least
period is $32\cdot29^2=26912$. At width $669=3\cdot223$ it is
$3^6\cdot223^2=36252441$. Both evaluations are checked in
[TorusExact.lean](../TorusExact.lean).

## 2. A product construction

Write $\tau^*(r,s)=\max\{2,\tau(r,s)\}$. This changes only the $1\times1$
case. Equivalently, $\tau^*$ is the maximum length of a list in which no
three distinct indices give entries on one line. A repeated entry together
with any third entry lies on a line, so lists of length at least three
cannot contain repetitions. Fixing the first coordinate partitions a
torus into $r$ cyclic cosets, giving $\tau^*(r,s)\le2r$.

For a prime $p$ with $p\nmid rs$, the Chinese remainder theorem identifies
$T_{p^a r,p^b s}$ with $T_{p^a,p^b}\times T_{r,s}$. A triple lies on a line
if and only if both projected triples do. Indeed, projecting preserves
cyclic cosets. Conversely the product of two cyclic subgroups of coprime
orders is cyclic. This argument also applies to triples with coincident
projections.

The following lemma is the torus case of [Henriksson’s prime splitting construction, Theorem 4](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=4), with a one-digit improvement when $p=2$ and $a=1$. The odd-prime digit map agrees with his equation (5). For binary digits our map uses $3d$ in place of $d$, which multiplies the encoded part by a unit.

**Product lemma.** Let $a\ge1$, $b\ge0$, $p\nmid rs$, and
$t=\tau^*(r,s)$. Then

$$
\tau(p^a r,p^b s)\le p^a t,
\qquad
\tau(p^a r,p^b s)=p^a t
\quad\text{if}\quad b\ge c_p(a)+\lceil\log_p t\rceil .
$$

For the upper bound, fix the first coordinate in $T_{p^a,p^b}$. All
points in this slice project to a cyclic coset in that factor. The list
of their projections to $T_{r,s}$ therefore has length at most $t$.

For the construction, we use the following necessary test for collinearity.
Choose integer representatives for three points in $T_{p^a,p^b}$. Suppose
their first-coordinate differences are divisible by $p^j$ and their
second-coordinate differences by $p^h$, where $0\le j<a$, $0\le h<b$.
Subtract one point and divide the two difference vectors coordinatewise
by $(p^j,p^h)$. If the points were collinear, the resulting determinant
would be divisible by $p^{\min(a-j,b-h)}$. Indeed the two original
differences would belong to a cyclic group intersected with
$p^j\mathbb Z/p^a\mathbb Z\times p^h\mathbb Z/p^b\mathbb Z$. This
intersection is cyclic, and the division identifies the latter product
with $T_{p^{a-j},p^{b-h}}$. In the common modulus the two vectors are
multiples of a single generator.

Let $D=\lceil\log_p t\rceil$. For the base-$p$ digits
$x=\sum_{i=0}^{a-1}d_i p^i$, $0\le x<p^a$, define

$$
f(x)=\sum_{i=0}^{a-1} p^{\ell i} g(d_i),\qquad
g(d)=(d^2\bmod p)+pd,\qquad
\ell=\begin{cases}2,&p=2,\\3,&p\text{ odd}.\end{cases}
$$

Use the least nonnegative remainder in $g$. Take a maximal list
$Q_0,\dots,Q_{t-1}$ in $T_{r,s}$. For each label $z$ and each $x$, take
the product point

$$
\left((x,\ z+p^D f(x)),\ Q_z\right),\qquad
0\le z<t,\quad 0\le x<p^a .
$$

Here the second coordinate is taken modulo $p^b$. Its low $D$ digits
distinguish the labels $z$, so all these points are distinct. Check a
triple by its labels.

* **Three different labels.** The $T_{r,s}$ projection excludes collinearity.
* **Exactly two equal labels.** Call the equal pair $A,B$ and the remaining
  point $C$. Write $k=v_p(x_B-x_A)<a$ and $h=v_p(z_C-z_A)<D$.
  The $y$-difference $y_C-y_A$ has order $h$, whereas $y_B-y_A$ is
  divisible by $p^{D+\ell k}$ because the first $k$ digits of $x_A,x_B$
  agree. After dividing $y$-differences by $p^h$, the determinant has
  order exactly $k$. Its first term has order $k$, and the second is
  divisible by $p^{1+\ell k}$. Since $b-h\ge c_p(a)+1\ge a$, the
  determinant test rules out collinearity.
* **One label.** Now all three $x$ values are distinct. Let $j$ be the
  first digit position, counting from the least significant, where the
  three digits are not all equal. If they are pairwise distinct, $p$ is
  odd. Divide differences by $(p^j,p^{D+3j})$, which leaves at least one
  digit in both coordinates since $j\le a-1$. Modulo $p$ the resulting
  vectors are differences of three distinct points $(d,d^2)$, with
  nonzero determinant by the Vandermonde formula.

  Otherwise let $A,B$ agree at position $j$ and let $C$ differ. Put
  $k=v_p(x_B-x_A)>j$, so $j\le a-2$. Set
  $e=v_p(g(d_j(C))-g(d_j(A)))$. For $p=2$ this is zero. For odd $p$
  it is zero or one, because $g$ separates digits modulo $p^2$.
  Thus $y_C-y_A$ has order $h=D+\ell j+e$, and $y_B-y_A$ is divisible
  by $p^{D+\ell k}$. We have

  $$
  b-h\ge c_p(a)-\ell j-e\ge a-j.
  $$

  The last inequality follows from $j\le a-2$ in both cases. After
  dividing by $(p^j,p^h)$ the two determinant terms have orders $k-j$
  and at least $\ell(k-j)-e>k-j$, respectively. The determinant has
  order $k-j<a-j$, again a contradiction.

All valuation calculations can use the unreduced integer formula for
$y$, since it provides valid representatives. This proves the product lemma.

## 3. Proof of Theorem 1

Any prime powers in $n$ coprime to $m$ may be discarded. Their combined
factor gives a cyclic direct factor of order coprime to the remaining
torus, and thus imposes no condition on projected triples. The remaining
torus has at least two elements, so its list and set maxima agree.

For $p^a\parallel m$, write $r=m/p^a$ and $n=p^b s$, $p\nmid s$.
When $b\ge B_p$, the product lemma at both $b$ and $B_p$ gives the same
answer, since $\tau^*(r,s)\le2r$. Truncate each exponent this way to get
the gcd formula. Starting instead with $n=P(m)$, remove prime powers
from both coordinates via the equality in the lemma. The thresholds
remain sufficient as the remaining width decreases. The factors multiply
to $m$, and the final list maximum is $\tau^*(1,1)=2$.

For an explicit least-period algorithm, compute $F(d)=\tau(m,d)$ by
finite enumeration for each divisor $d$ of $P(m)$. A divisor $M$ of
$P(m)$ is a period exactly when $F(d)=F(\gcd(d,M))$ for every such $d$.
Sufficiency follows by taking the gcd twice. For necessity, choose a
positive multiple of $d$ congruent to $g=\gcd(d,M)$ modulo $M$, possible
by the generalized Chinese remainder theorem. The cap number is monotone
under divisibility of the height, by projecting lines to the smaller torus.
The cap number at $d$ is thus between the values at $g$ and at this multiple,
which coincide. Lean verifies this finite criterion and the characterization
of the least period in [TorusLeast.lean](../TorusLeast.lean).

Equivalently, for each $p^a\parallel m$,
let $E_p$ be the largest $1\le j\le B_p$ for which
$F(up^j)\ne F(up^{j-1})$ for some $u\mid P(m)/p^{B_p}$, or zero if none.
The least period is $\prod_p p^{E_p}$. Truncation to these exponents
preserves $F$ by definition. For necessity, the least period divides
every period by the division algorithm. If its $p$-exponent were below
$E_p$, it would divide $P(m)/p^{B_p-E_p+1}$. In that case the two
arguments $up^{E_p-1}$ and $up^{E_p}$ need not themselves be congruent
modulo the least period. Instead choose two positive integers congruent
to $u$ modulo $P(m)/p^{B_p}$ and congruent respectively to $p^{E_p-1}$
and $p^{E_p}$ modulo $p^{B_p}$, using the Chinese remainder theorem.
Their gcds with $P(m)$ are the two arguments, yet they agree modulo the
least period. The gcd formula gives a contradiction.

## 4. Proof of Theorem 2

The key is the sharp transition proved in
[`Torus.sharp_threshold`](../TorusExact.lean).
$$
\tau(qp,q^k p)=q(p+1)\quad\Longleftrightarrow\quad k\ge K
\qquad (k\ge0).
$$
For odd $q$ and $p>8q^3$ the threshold is thus
$\lceil\log_q(p+1)\rceil+1$. The case $q=2,\ k=1$ overlaps with the
published result on square tori in
[*Ovals in* $\mathbb Z_{2p}^2$, Theorem 2.4](https://link.springer.com/article/10.1007/s00026-020-00503-6),
which rules out $2p+2$ points for every prime $p\ge7$.

### 4.1. An arc bound

An arc is a set with no three collinear. In $\mathbb F_p^2$ for odd
prime $p$ the maximum arc size is $p+1$. Each arc of this size is a
conic, called an oval here. The appendix proves the following bound,
formalized in [`Torus.overlap`](../TorusOverlap.lean). If $A$ is an oval
and $B$ an arc with at least three points, then

$$
B\not\subseteq A\quad\Longrightarrow\quad
|A\cap B|\le 2d+2,\qquad d=p+2-|B|.
$$

In particular, two different ovals have at most four points in common.

Set
$$
\Delta=\begin{cases}4,&q=2,\\4q(q-1),&q\text{ odd},\end{cases}
\qquad T=p+1-\Delta,\qquad t=1+\Delta .
$$
An arc $B$ of size at least $T$ lying in a union of at most $q$
ovals lies on one of them. Indeed, $d\le t$, so otherwise the bound
above would give $|B|\le q(2t+2)<T$. For $q=2$ this last inequality is
$24<26\le T$. For odd $q$ the difference is
$T-q(2t+2)=p+1-8q^3+4q^2>0$.

For comparison, [Ball and Lavrauw, *Planar arcs*, Theorem 1](https://arxiv.org/pdf/1705.10940#page=2)
gives a more general approach using curves. Here the argument uses only
line equations and one-variable polynomial interpolation.

### 4.2. All rows must project to the same conic

The product lemma with local prime $q$ and base $T_{p,p}$ gives the upper
bound $q(p+1)$ and equality when $k\ge K$. To prove necessity, suppose a
cap attains this bound. Write the torus as
$T_{q,q^k}\times\mathbb F_p^2$ and denote the first factor's coordinates
by $(x,y)$. A subset lying over one cyclic coset in the first factor
projects to an arc in the second, with no repetitions if the subset has
at least three points. Thus each of the $q$ rows obtained by fixing $x$
contains exactly $p+1$ points. Its projections give a conic $A_x$.

Suppose at least two conics are distinct. Within each row retain only
points whose projection lies on no conic distinct from its own. Each row
loses at most $4(q-1)$ points, so at least $q(p+1-4(q-1))>p+1$ points
remain. Their $y$ values cannot all be equal, since otherwise the entire
retained set would lie over one cyclic coset.

Let $j$ be the first base-$q$ digit position where those $y$ values
differ, starting at the least significant digit. Let $u$ be their common
residue modulo $q^j$ and write $d=(y-u)/q^j\bmod q$. For each nonzero
$c\in\mathbb F_q$, partition the retained points by
$$
\epsilon=x-cd\pmod q.
$$
Each part lies over the cyclic coset
$(\epsilon,u)+\langle(c,q^j)\rangle$ in the first factor. It therefore
has at most $p+1$ points.

**If $q=2$**, each row retains exactly
$r=p+1-|A_0\cap A_1|\ge p-3=T$ points. The larger part for $c=1$
has at least $r$ points. By Section 4.1 its projections lie on one
original conic. The intersections were removed, so this part consists
of exactly one entire retained row. The other part is the other row.
Thus $\epsilon$ and $x$ both switch with the row, so $d$ is constant,
contrary to the choice of $j$.

**If $q$ is odd**, the $q$ parts have total deficit at most $4q(q-1)$
from $q(p+1)$, so each has at least $p+1-4q(q-1)=T$ points. By
Section 4.1 every part projects to a single original conic. Two retained
points belonging to distinct conics must have equal digits $d$.
Otherwise their rows $x,x'$ are different and choosing
$c=(x-x')/(d-d')$ would put them in the same part. Points belonging to
the same conic also have equal digits, by comparison with a point from
another conic. Again this contradicts the choice of $j$.

### 4.3. Counting labels

The conic is therefore the same for every row. Call its $p+1$ points
*labels*. Each label occurs once in each row. Two occurrences of the same
label and any third point have collinear projections to $\mathbb F_p^2$.
Hence **no cyclic coset through the two local occurrences in**
$T_{q,q^k}$ **can contain any third occurrence**. Local positions are all
distinct, since a coincidence between labels would violate this rule
after taking the first label in a different row. For $q=2$, counting
positions in one row gives $2^k\ge p+1$, as required.

For odd $q$ we prove that every family of labels with this rule has
at most $q^{k-1}$ labels for $k\ge1$. At $k=0$ a single label already
puts $q\ge3$ points in a cyclic group, which is impossible. At $k=1$,
any two labels would form a $2q$-point arc in $\mathbb F_q^2$, since
every triple contains a same-label pair. But $2q>q+1$.

For $k\ge2$ consider the $q^2$ cells $(x,y\bmod q)$. Suppose one label
uses two distinct $y$ residues. Each of its occurrences then has a partner
of the same label whose $y$ residue differs. The difference of the two
local points generates a subgroup of order $q^k$ because its second
coordinate is a unit. The resulting cyclic coset is the full preimage
of the line through their two cells, by equality of sizes. Hence each
cell of that label contains just one occurrence. A label with constant
$y$ residue is impossible. Its cells cover every $x$ at that residue,
so one of them meets this line, which takes every $y$ residue. Thus every
label varies and occupies $q$ exclusive cells. There are at most
$q\le q^{k-1}$ labels.

Otherwise each label uses one residue. Group the labels by that residue
$v$ and replace $y$ by $(y-v)/q$ in each group. The same rule holds on
$T_{q,q^{k-1}}$, since $(x,w)\mapsto(x,v+qw)$ takes cyclic cosets to cyclic
cosets. By induction each group has at most $q^{k-2}$ labels. The total
is at most $q^{k-1}$, proving the claim. In particular $p+1\le q^{k-1}$,
which proves the sharp transition.

### 4.4. Minimality of the period

Discard primes outside $\{q,p\}$ as in Section 3 and write the remaining
second length as $q^k p^b$. At $b=0$ the $p$ factor of the width is
cyclic and coprime to the rest, so the value equals $\tau(q,q^k)$.
At $b\ge2$ the product lemma at local prime $p$ gives $p\,\tau(q,q^k)$,
since $\tau(q,q^k)\le2q<p$. In both cases $\tau(q,q^k)=2q$ for $k\ge2$
by the product lemma. At $b=1$ the sharp transition gives a constant
value from $k=K$ onwards. Since $K\ge2$, the answer depends only on
$\min(k,K)$ and $\min(b,2)$. Thus $M=q^Kp^2$ is a period.

The divisor $M/p$ fails to be a period because the values at $M/p$
and $M$ are $q(p+1)$ and $2qp$. For $M/q$, set $u=q-(p\bmod q)$ and
$n=q^{K-1}pu$. We have $1\le u<q<p$. Adding $M/q$ gives
$q^{K-1}p(u+p)$, whose $p$-exponent remains one while the $q$-exponent
rises to at least $K$. This changes the value by the sharp transition.
Since the least period divides $M$, it must be $M$.

## 5. Numerical checks

Run **node graph-work/check.mjs** from the project directory. This checks
specific witnesses independently of the determinant argument. In a finite
abelian $p$-group two elements generate a cyclic subgroup precisely when
one is a scalar multiple of the other, since subgroups of a cyclic
$p$-group form a chain. The script tests this on the two difference
vectors in every prime component using scalar congruences. It compares
the test with direct enumeration of cyclic subgroups for all
$1\le m,n\le10$ and then checks every triple in 41 constructions.
These checks do not establish the general bounds or minimality.

## Appendix. The intersection bound

Let $p$ be an odd prime. Work over $\mathbb F_p$ and write
$[x,y,z]=\det(y-x,z-x)$. This determinant vanishes exactly for collinear
triples, including repetitions, as verified in
[TorusPlaneLine.lean](../TorusPlaneLine.lean).

### A.1. Maximum arcs and tangent products

Through a fixed arc point there are $p+1$ directions. The other points
use different directions, so an arc has at most $p+2$ points. At equality
every point would have a unique vertical partner, pairing an odd number
of points. The bound $p+1$ is attained. Choose a nonsquare $e$, which
exists because squaring identifies $1$ and $-1$ on a finite field of
odd order. Take $(0,0)$ and $(1,t)/(t^2-e)$ for all $t\in\mathbb F_p$.
With the origin, the determinant has nonzero numerator equal up to sign
to a parameter difference. For three finite parameters, multiply the
homogeneous rows by their denominators to get $(1,t,t^2-e)$. Their
determinant is Vandermonde. See [TorusPlane.lean](../TorusPlane.lean).

Now let $S$ be an arc of size $p+2-d$. Through $x\in S$, the $d$ lines
containing no other point of $S$ are its tangents. Use direction vectors
$r=(1,m)$ and $(0,1)$, with equations $L_r(y)=\det(r,y-x)$. Write
$y-x=c_{xy}r_{xy}$ for $y\ne x$ using the unique representative $r_{xy}$.
Then
$$
\prod_{r\ne r_{xy}} L_r(y)=c_{xy}.
$$
Indeed, for $y-x=(a,b)$ with $a\ne0$, the nonzero values $b-ma$ run
over the nonzero field elements. Their product is $-1$ by pairing
inverses, and the vertical factor is $-a$. If $a=0$, the product is
$b^p=b$.

Divide the product of the $d$ tangent equations at $x$ by
$\prod_{z\in S\setminus\{x\}} c_{xz}$ and denote it by $F_x(y)$.
The omitted secant factors are
$L_{r_{xz}}(y)=[x,z,y]/c_{xz}$. Thus for distinct $x,y\in S$,
$$
F_x(y)=\left(\prod_{z\in S\setminus\{x,y\}}[x,z,y]\right)^{-1}
      =(-1)^{d+1} F_y(x)\ne0.
$$
The sign follows from $|S|-2=p-d$. This is the tangent identity in
[TorusTangents.lean](../TorusTangents.lean).

### A.2. Coordinates on an oval

Take an oval $A$ and any $O\in A$. Here $d=1$, so $F_x$ is an
affine form and $F_x(y)=F_y(x)$ on $A$. Put $W=F_O$ and
$X(y)=[O,u,y]$ for $u\in A\setminus\{O\}$. The forms $W,X$ vanish at
$O$ and are independent, since $W(u)\ne0$ and $X(u)=0$. Write
$$
F_x(y)=a_x W(y)+b_x X(y)+W(x).
$$
By symmetry,
$(a_x-1)W(y)+b_x X(y)=(a_y-1)W(x)+b_y X(x)$ on $A$.
Substitute $y=u$ and then any $y\in A\setminus\{O,u\}$. These two
equations express $a_x-1$ and $b_x$ as linear combinations of
$W(x),X(x)$. Hence $F_x(x)=0$ yields constants $\alpha,\beta,\gamma$
such that
$$
(\alpha W+\beta X+2)W+\gamma X^2=0 \quad\text{on } A.
$$
If $\gamma=0$, the first parenthesis vanishes on the $p$ points other
than $O$. Three of them are noncollinear, so it vanishes everywhere,
contradicting its value $2$ at $O$.

Set $Y=-(\alpha W+\beta X+2)/\gamma$. Then $W,X,Y$ span all affine
forms and $X^2=WY$ on $A$. For $x\ne O$ on $A$, put $t_x=X(x)/W(x)$.
The parameters are distinct because equality would put both points
on one line through $O$. They therefore cover the field. In the
coordinates $(W,X,Y)$ the points other than $O$ are proportional to
$(1,t,t^2)$. These exhaust all solutions of the quadratic with $W\ne0$,
since the constant form $1$ fixes the proportionality factor. The only
solution with $W=0$ is $O$, where $X=0$ as well. This proves the
description used in [TorusChart.lean](../TorusChart.lean).

### A.3. Two restrictions of the tangent products

Let $B$ be an arc of size $p+2-d\ge3$ with $z\in B\setminus A$.
Choose $O\in A\setminus B$, possible since $|B|\le|A|$, and use
the preceding coordinates. From now on $F_x$ denotes the normalized
tangent product for **$B$**. Assume for contradiction that
$S=A\cap B$ has at least $2d+3$ points.

For $x\in S$, each tangent equation through $x$ can be written
$b(X-t_xW)+c(Y-t_xX)$, since it vanishes at $(1,t_x,t_x^2)$.
Consequently there is a polynomial $Q_x$ of degree at most $d$ such that
$$
F_x(y)=W(x)^d (X(y)-t_x W(y))^d Q_x(v)
\quad\text{if}\quad Y(y)-t_x X(y)=(X(y)-t_xW(y))v.
$$
Use the same normalizing scalar as for $F_x$, multiplying the factors
$b+cv$ and dividing by $W(x)^d$. For distinct $x,y\in S$ take $v=t_y$.
The factor outside $Q_x$ is $(W(x)W(y)(t_y-t_x))^d$, so A.1 gives
$Q_x(t_y)=-Q_y(t_x)$. See [TorusResidual.lean](../TorusResidual.lean).

Write $(w,h,j)=(W(z),X(z),Y(z))$ and $D=h^2-wj\ne0$. Let
$U(t)=h-wt$, $V(t)=j-ht$ and $\phi(t)=V(t)/U(t)$ where defined.
Express the tangent lines at $z$ in the basis $W,X,Y$ and evaluate
$(-1)^{d+1}F_z$ at $(1,t,t^2)$ to obtain a polynomial $R(t)$ of
degree at most $2d$. At $x\in S$, symmetry gives
$$
R(t_x)=F_x(z)/W(x)^d\ne0,\qquad
R(t_x)=U(t_x)^d Q_x(\phi(t_x))\quad\text{if }U(t_x)\ne0.
$$
For each factor $H(t)=a+bt+ct^2$ of the restricted product we have
$aw+bh+cj=0$. Expanding gives
$$
U(t)^2 H(\phi(t))-D H(t)=(j-2ht+wt^2)(aw+bh+cj)=0.
$$
Thus $R(\phi(t))=(D/U(t)^2)^d R(t)$, the identity in
[TorusExternal.lean](../TorusExternal.lean).

### A.4. Interpolation forces a contradictory sign

Choose $I\subseteq S$ of size $d+1$. Let $L_i$ be the degree-$d$
Lagrange basis for the parameters $t_i$ with $i\in I$, and put
$$
P(u,v)=\sum_{i\in I} L_i(u) Q_i(v).
$$
For $x\in S\setminus I$, interpolating in $u$ gives
$P(u,t_x)=-Q_x(u)$ by the off-diagonal identity in A.3.
Now fix any $y\in S$. At each $x\in S\setminus(I\cup\{y\})$,
$P(t_y,t_x)=-Q_x(t_y)=Q_y(t_x)$. There are at least $d+1$ such
parameters. Hence $P(t_y,v)=Q_y(v)$ identically. Interpolating again
at all $t_y$ with $y\ne x$ gives $P(u,t_x)=-Q_x(u)$ for **every** $x\in S$.

Define $G(t)=U(t)^d P(\phi(t),t)$ by clearing the first variable's
denominator in each summand. It has degree at most $2d$.
For every $x\in S$ with $U(t_x)\ne0$, the second identity for $P$ gives
$G(t_x)=-R(t_x)$. Since $D\ne0$, $U$ has at most one zero. Thus
$G=-R$ identically by interpolation.

Choose one such $t=t_x$. Direct calculation gives
$U(\phi(t))=D/U(t)$ and $\phi(\phi(t))=t$. The first identity for $P$
now gives
$$
G(\phi(t))=(D/U(t))^d Q_x(\phi(t))
           =(D/U(t)^2)^d R(t)=R(\phi(t))\ne0.
$$
This contradicts $G=-R$ in odd characteristic. Therefore
$|A\cap B|\le 2d+2$, as claimed. The final steps are formalized in
[TorusInterp.lean](../TorusInterp.lean) and
[TorusOverlap.lean](../TorusOverlap.lean).
