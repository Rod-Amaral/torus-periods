# A finite test for least periods on the torus

Let $\tau(m,n)$ be the maximum size of a set of distinct points of
$\mathbb Z/m\times\mathbb Z/n$ containing no three points on a projected lattice line.
Equivalently, no three lie in a translate of a cyclic subgroup.
We use positive widths and heights, and require a period to work starting at height one.

**Scope.** [Henriksson, Theorem 4](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=4) gives the prime-power product construction behind the general upper period. [Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=7) finds each exponent of the least period from changes in a finite table of maxima. The test here instead asks whether attainable sizes can be multiplied by a prime power. We express that question by an exhaustive inclusion-exclusion count. The short formulas for particular families use extra geometric arguments.

**Theorem.** For $m>1$, every positive period is a multiple of the following integer $L(m)$ and every positive multiple of $L(m)$ is a period. In particular

$$
\frac{m^2}{\gcd(m,2)}\mid L(m)\mid P(m).
$$

For width one the sequence begins $1,2,2,\ldots$ and has no positive period.
The Lean statements on actual sets are [in TorusAll](../TorusAll.lean).

## 1. Formula

Write $[A]$ for 1 when $A$ holds and 0 otherwise. Let $\ell_p(k)$ be
the smallest nonnegative $j$ with $p^j\ge k$, so $\ell_p(0)=\ell_p(1)=0$.
For each exact prime power $p^a\parallel m$ put

$$
r=m/p^a,\quad
c=\begin{cases}2a-2 & p=2,\\3a-2 & p>2,\end{cases}
\qquad F_p=2a-[p=2],\qquad B_p=c+\ell_p(2r).
$$

Define $P(m)=\prod_{p^a\parallel m}p^{B_p}$, including $P(1)=1$.
For each $F_p\le b<B_p$ use the finite sum

$$
D_{p,b}=\sum_{s\mid P(r)}\,\sum_{k=0}^{2r}
[b<c+\ell_p(k)]\,[C(r,s,k)>0]\,[C(m,sp^b,p^a k)\le 0].
$$

The exact answer is

$$
\boxed{L(m)=\prod_{p^a\parallel m}
p^{\,F_p+\sum_{b=F_p}^{B_p-1}[D_{p,b}>0]}.}
$$

The only remaining expression $C$ is an integer sum of determinants and gcds.
Testing whether these sums are positive recovers the attainable sizes on the relevant grids.

### The integer sum

For positive $u,v$ and $k\ge0$, let $h=\operatorname{lcm}(u,v)$.
Make a list $R$ of integer rows of length $k$, one for each
$0\le i<j<t<k$ and $0\le\alpha,\beta<h$ with $\gcd(\alpha,\beta,h)=1$.
With $e_i$ the coordinate row, the entry is

$$
\alpha(e_t-e_i)-\beta(e_j-e_i).
$$

For a selection $S$ of row positions let $\Delta_d(S)$ be the gcd of the
absolute values of all $k$-row determinants in the stacked matrix
$\binom{S}{dI_k}$. The determinant in dimension zero is 1. Then

$$
C(u,v,k)=\sum_{S\subseteq R}(-1)^{|S|}\Delta_u(S)\Delta_v(S).
$$

Subsets are taken by position, so coincident rows cause no ambiguity.
Lean allows all ordered choices in each gcd. Row permutations preserve
absolute values, and choices with repeated rows contribute zero.

See [the determinant expression](../TorusClosed.lean) and [the equivalent elimination formula](../TorusFormula.lean).
Both are finite expressions in $m$. The number of terms in $C$ is exponential
in the number of rows. Already $C(6,6,6)$ uses $20\cdot24=480$ rows,
giving $2^{480}$ terms before simplification. This is an exact finite characterization. Finding a simple formula for arbitrary widths remains open in this project.

### Short evaluations

- If $m=2^a$, then $F_2=B_2=2a-1$. Thus $L(2^a)=2^{2a-1}$ for every $a\ge1$. For example, $L(1024)=524288$.
- At an odd prime width $p$, both exponent bounds are 2. This recovers $L(p)=p^2$, which already follows from [Misiak et al., Theorem 1.2(1) and (3)](https://arxiv.org/pdf/1406.6713#page=2). Their three values depend only on $\gcd(n,p^2)$, with $2p$ attained exactly on multiples of $p^2$. More generally a prime $p>2$ of multiplicity one with $p\ge 2m/p$ contributes exactly $p^2$.
- At $m=9$, the expression is $3^{4+[D_{3,4}>0]}$. Here $r=1$, and only $s=1,k=2$ can contribute. The [odd-square obstruction](odd-prime-squares.md) shows that $C(9,81,18)=0$, so $L(9)=243$. In fact $L(p^2)=p^5$ for every odd prime $p$.
- The [higher-power bound](higher-odd-powers.md) adds one factor of $p$ to the lower divisor for every odd $p$ with $p^2\mid m$. At width 343 this lower bound matches the [base-7 construction](seven-powers.md), giving $L(343)=823543$. The [conic construction](prime-cubes.md) gives $L(p^3)=p^7$ for every prime $p\ge7$. The general expression stays valid with its original summation limits.
- For $m=58$ the lower exponents are $1,2$ and the upper exponents are $6,2$, in prime order $2,29$. The [two-prime theorem](../TorusExact.lean) gives actual exponents $5,2$. Hence exactly four binary levels contribute and $L(58)=26912$. At $m=669$ the same theorem gives $3^6\cdot223^2=36252441$.

## 2. Why the determinants count admissible lists

A list of $k$ points is admissible if no three distinct **indices** give
a collinear triple. For $k\ge3$ any repetition contradicts this, since
two coincident points and any third lie on one line. The list maximum
$\tau^*(u,v)$ therefore agrees with $\tau(u,v)$ except on the one-point
torus, where $\tau^*(1,1)=2$. This convention matters when $r=s=1$.

For three points $A,B,E$ on one cyclic coset, write
$B-A=iV$ and $E-A=jV$. Extract $\gcd(i,j)$ into $V$, so the remaining
multipliers are coprime. When both vanish use multipliers $(1,0)$ and
zero direction. Reducing the multipliers modulo $h$ yields
$\alpha(E-A)=\beta(B-A)$ with $\gcd(\alpha,\beta,h)=1$.
Conversely take $x\alpha+y\beta\equiv1\bmod h$.
The direction $V=x(B-A)+y(E-A)$ gives $B-A=\alpha V$ and
$E-A=\beta V$. Thus a forbidden triple is precisely a simultaneous zero
of a listed row in the two coordinates. See [TorusRelations](../TorusRelations.lean).

For an integer row system $S$, the number of solutions mod $d$ is
$\Delta_d(S)$. Here is the elementary proof used in Lean.
Adjoin $dI_k$ to the rows. Bézout combinations give a pivot $(g,w)$
with $g>0$ the gcd of the first column. Subtract an integer multiple
of this pivot from every old row to clear the first column. This preserves
the integral row span when the pivot is retained. The cleared coordinate
row $de_1$ leaves $-(d/g)w$ in the tail. Changing its sign is harmless.

The condition $(d/g)wz\equiv0\bmod d$ on a tail vector $z$ implies
$g\mid wz$. Thus $gx+wz\equiv0\bmod d$ has exactly $g$ solutions for
the first coordinate. The volume calculation gives the same recursion.
By multilinearity, equal integral row spans give the same common divisors
of all maximal minors. In the cleared matrix every nonzero maximal minor
uses the pivot exactly once, and expansion along the first column gives
$g$ times a tail minor up to sign. Both recursions start at 1.
This proves the assertion over every positive modulus.

See [TorusPivot](../TorusPivot.lean), [TorusKernel](../TorusKernel.lean),
[TorusSpan](../TorusSpan.lean) and [TorusMinors](../TorusMinors.lean).
Inclusion-exclusion now counts lists avoiding all simultaneous zeros,
giving $C(u,v,k)>0$ exactly for $k\le\tau^*(u,v)$. See
[TorusSieve](../TorusSieve.lean) and [TorusCount](../TorusCount.lean).

## 3. How one prime exponent is determined

The [product construction](periods.md) gives, whenever $p\nmid rs$,

$$
\tau(m,sp^b)\le p^a\tau^*(r,s),
\qquad
\text{with equality if } b\ge c+\ell_p(\tau^*(r,s)).
$$

In particular $P(m)$ is a period, and the least positive period $L$ divides
it. A [gcd reduction](../TorusLeast.lean) holds for every period $M$,
namely $\tau(m,n)=\tau(m,\gcd(n,M))$. To see this, put $g=\gcd(n,M)$
and choose a positive multiple $u$ of $n$ congruent to $g\bmod M$.
Then $\tau(m,g)\le\tau(m,n)\le\tau(m,u)=\tau(m,g)$, using monotonicity
under divisibility of heights.

Call level $b$ successful if equality in the displayed bound holds for every
$s\mid P(r)$. We claim that success is equivalent to $v_p(L)\le b$.

* If $v_p(L)\le b$, apply gcd reduction with $L$ at a high level $B_p$,
  where equality holds. The reduced height divides $sp^b$. Monotonicity
  and the upper bound give equality at $b$.
* If level $b$ succeeds, then every $p$-free $s$ works at every level
  $j\ge b$. Indeed replace $s$ by $\gcd(s,P(r))$ on the cofactor side,
  use success there, then use monotonicity and the upper bound. Thus
  truncating a height's $p$-exponent to $b$ preserves its value. Applying
  gcd reduction with $L$ after truncation shows that
  $(L/p^{v_p(L)})p^b$ is a period. Divisibility by $L$ gives the claim.

Finally, success implies $D_{p,b}=0$ since every attainable size $k$
on the cofactor side gives an attainable size $p^ak$ on the full side.
If equality fails for some $s$, take $k=\tau^*(r,s)$. The product
construction forces $b<c+\ell_p(k)$ and the two count tests hold.
Thus $D_{p,b}>0$ exactly when $b<v_p(L)$.
See [TorusAmplify](../TorusAmplify.lean) and [TorusFormula](../TorusFormula.lean).

## 4. A geometric lower bound on every period

Let $M$ be any period and put $b=v_p(M)$. Take $s=1$ in the preceding
argument and remove the coprime width factor $r$ by transposition.
A cap of size $2d$ exists on $T(d,p^b)$ with $d=p^a$. Counting at most
two points per second coordinate shows $b\ge a$. Write $b=a+h$.

Fix a cap point $A$. For each $t\bmod d$, each fiber of
$x-t(y-y_A)\bmod d$ is a line, so every residue has exactly two points.
For any target $x$, summing over $t$ gives

$$
2d=\sum_B g_B[g_B\mid x_B-x],\qquad g_B=\gcd(y_B-y_A,d).
$$

Suppose $x\equiv x_A\bmod p^j$ with $j<a$. Comparing the targets $x_A$
and $x$ leaves all contributions with $g_B\le p^j$ unchanged.
If no point matched both $x$ and $y_A$ modulo $p^{j+1}$, every other
contribution at the new target would be zero, losing at least the old
contribution of $A$. Thus a matching point exists. Repeat with that
point as center to fix the remaining digits of $x$ while preserving the
first $j+1$ digits of $y_A$. Consequently at least
$p^{a-j}-p^{a-j-1}$ points $B$ have
$v_p(x_B-x_A)=j$ and $p^{j+1}\mid y_B-y_A$.

Count lines through $A$ using directions $(t,p^i)$ for $1\le i\le h$
and units $t\bmod d$, and $(1,p^h t)$ for nonunits $t\bmod d$.
Each parameter can accommodate at most one other cap point.
Write $X=x_B-x_A$ and $Y=y_B-y_A$. Every point just selected uses at
least $p^j$ parameters.

* If $p^{j+h+1}\mid Y$, solve $tX\equiv Y/p^h\bmod d$. There are
  $p^j$ solutions, all nonunits, giving directions in the second family.
* Otherwise put $i=v_p(Y)-j$, so $1\le i\le h$. Solve
  $t(Y/p^i)\equiv X\bmod d$. All $p^j$ solutions are units, giving
  directions in the first family.

Different $j$ select disjoint points. Each of the $a$ layers uses at least
$d-d/p$ parameters. Hence

$$
a(d-d/p)\le h(d-d/p)+d/p.
$$

This forces $h\ge a$ for odd $p$ and $h\ge a-1$ for $p=2$.
Therefore $v_p(M)\ge F_p$ for every prime dividing $m$, equivalently
$m^2\mid 2M$. See [TorusShear](../TorusShear.lean),
[TorusLayers](../TorusLayers.lean), [TorusDirections](../TorusDirections.lean)
and [TorusFloor](../TorusFloor.lean).

Applying this to $L$, its exponent lies in $[F_p,B_p]$.
Exactly the levels below that exponent contribute in the formula of
Section 1. Multiplying the resulting prime powers proves the theorem.

The [verification record](../verification.txt) covers the formal statements.
The [literature comparison](literature-comparison.md) distinguishes the
earlier results on explicit periods from the least-period question.
