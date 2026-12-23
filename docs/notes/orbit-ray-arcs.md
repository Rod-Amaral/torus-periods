# Cauchy moments and large arcs

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Lean has checked the proof below, an independent approach to a known large-arc theorem. A substantially stronger conic theorem is known from [Ball and Lavrauw, Planar arcs](https://arxiv.org/abs/1705.10940). Our goal is an elementary algebraic proof in Lean which applies without a fixed bound on the deficit.

## Theorem

Let $A$ be a planar arc over the prime field $\mathbb F_p$, $p$ odd, $n=|A|=p+2-d$, $1\le d$ and $2d<p$. Put
$$
B(d)= (4d+1)^2+2d\cdot(d+1)^2.
$$
A sufficient condition for containment in a conic is $n>2B(d)+4d+6$. The cubic growth is deliberately coarse. A [consequence for mixed widths](orbit-ray-mixed.md) is the removal of the fixed $d<2m$ bound from [the common arc result](ahead.md), for sufficiently large $p$ depending on the deficit.

### Starting curve

Use Segre's lemma of tangents as in [the existing proof](../../TorusTangents.lean). Write $T_i(Y)$ for the normalized product of the $d$ tangent line forms at $i\in A$. Write $\epsilon=(-1)^{d+1}$. On arc points $T_i(j)=\epsilon T_j(i)$ and this value is nonzero for distinct points. This includes the equal case with both sides zero.

Some nonzero polynomial of total degree at most $2d$ vanishes on $A$. Otherwise evaluation on $A$ is injective for such polynomials, in particular in degree $d$. Take a linear left inverse to restriction to $A$ in degree $d$. For fixed $Y$, interpolate $i\mapsto T_i(Y)$ by this inverse to obtain a biform $G(X,Y)$ of degree at most $d$ in each variable. For $j\in A$, we get $G(X,j)=\epsilon T_j(X)$ by the tangent symmetry. Hence $G(i,Y)=T_i(Y)$ first for $Y\in A$ and then for all $Y$ by injectivity. This implies $G(X,Y)=\epsilon G(Y,X)$ likewise. For fixed $Y,a$ the polynomial $G(X,(1-a)X+aY)-a^d G(X,Y)$ vanishes throughout $A$, so is zero identically by assumption. Taking three distinct collinear points $X,Y,Z$ gives $G(X,Y)=0$ by going around the three points and using symmetry. Indeed write $Z=X+a(Y-X)$ with $a\ne0,1$. Then
$$
G(Z,X)=\epsilon a^d G(X,Y),\quad G(Z,Y)=(1-a)^dG(X,Y),
\quad G(Z,Y)=((a-1)/a)^dG(Z,X).
$$
This contradicts $G(X,Y)\ne0$ for distinct $X,Y\in A$.

### Local chart

Let $O$ be a point of $A$. Choose one tangent equation $W=0$ at $O$ and another independent affine form $X$ vanishing at $O$. The coordinates of each other point $i$ become $(t_i,z_i)=(X_i/W_i,1/W_i)$ with all $t_i$ distinct. For the argument we may use **any subset** $C\subseteq A\setminus\{O\}$. Transform the rows into polynomials
$$
R_i(t_j,z_j)=T_i(j)/(W_iW_j)^d.
$$
The transformed row has total degree at most $d$. In each linear factor the coefficient of $Z$ is the old form evaluated at $O$, divided by $W_i$. By symmetry with $O$ the leading coefficient in $Z$ of the row is $Q(t_i)$ for one polynomial $Q$ of degree at most $d$ independent of $i$. It is nonzero at every $t_i$. Each tangent factor vanishes at $(t_i,z_i)$, so
$$
R_i(T,Z)=Q(t_i)(Z-z_i)^d+(T-t_i)H_i(T,Z),\qquad \deg H_i\le d-1.
$$
It follows that
$$
(Q(t_i)+Q(t_j))(z_j-z_i)^d
=(t_i-t_j)(H_i(t_j,z_j)+\epsilon H_j(t_i,z_i)).
$$

### From a curve to a smaller curve

Suppose $C$ lies on a nonzero curve $P$ of total degree $h\le 2d$. Transform it in this chart, multiplying by $z^h$ to clear denominators. Write its equation as
$$
\ell(T) Z^s + \sum_{j<s} b_j(T)Z^j=0,
\quad m=h-s,\quad \deg\ell\le m,\quad \deg b_j\le h-j .
$$
Here $m$ is the multiplicity at $O$, so $m=0$ if $P(O)\ne0$. The reduction below applies for $s\ge1$.

Let $D_i(T)=\prod_{j\in C,\ j\ne i}(T-t_j)$. Choose nonzero weights $\lambda_i$ satisfying
$$
\sum_i\lambda_i t_i^r z_i^a=0\quad(r+a\le 2d+h),
\qquad
\sum_i\lambda_i z_i^a H_i(T,Z)=0\quad(0\le a<s).
$$
There are at most $B(d)$ scalar conditions. To force a support of size greater than $L$, add $\sum_i\lambda_i t_i^r=0$ for $0\le r<L$. A nonzero solution exists when $|C|>B(d)+L$ and the support claim follows from univariate Lagrange interpolation.

Define $w_a(T)=\sum_i\lambda_i D_i(T) z_i^a$ initially for $0\le a<s+d$. For every polynomial $g$ of degree at most $2d+h$ the weighted sum with $\lambda_iD_i$ is unchanged by replacing $g(t_i,z_i)$ by $g(T,z_i)$. Indeed the difference has a factor $T-t_i$ which completes $D_i$ to the same full product and the remaining coefficients in $t_i,z_i$ are killed by the weight choice. In particular
$$
\ell w_{s+a}+\sum_{j<s}b_j w_{j+a}=0\qquad(0\le a<d).
$$
Extend $w$ by this recurrence for all indices, over the fraction field if necessary. Also $w_0\ne0$, since evaluation at $t_i$ on the support gives a nonzero value.

For $0\le a,b<s$, multiply the tangent identity by $\lambda_i\lambda_j D_iD_j z_i^a z_j^b$ and sum over ordered pairs $i,j$. The right side vanishes. Split $t_i-t_j=(T-t_j)-(T-t_i)$. In the term with $H_i$, the first part vanishes by the monomial conditions in $j$, and the second by the polynomial conditions in $i$. The term with $H_j$ works the same way. On the left replace $Q(t_i)$ and $Q(t_j)$ by $Q(T)$ using the substitution rule. Divide by $2Q(T)$ to get
$$
\sum_{j=0}^d(-1)^j\binom dj w_{a+j}w_{b+d-j}=0.
$$
By the recurrence in each index this holds for **all** $a,b$. Raising the order from $d$ to $p$ requires only subtraction of adjacent shifts. The binomial coefficients at $p$ vanish internally. Therefore
$$
w_{a+p}w_b=w_aw_{b+p}
$$
for all $a,b$.

### Frobenius collapse

Rescale by $v_a=\ell^a w_a$. The recurrence is now monic with coefficients $c_j=b_j\ell^{s-j-1}$ of degree at most $(m+1)(s-j)$. All $v_a$ are polynomials. Put $\mu=v_p/v_0$. The displayed identity yields $v_{a+p}=\mu v_a$. Applying the recurrence operator $p$ times in characteristic $p$ gives
$$
\mu^s+\sum_{j<s}c_j^p\mu^j=0.
$$
Thus $\mu$ is a polynomial by integral closure of $\mathbb F_p[T]$, or by clearing a coprime denominator. Its degree is at most $(m+1)p$ by comparison of the leading term. Its derivative vanishes. Otherwise differentiate the equation and cancel $\mu'$ repeatedly, since the $c_j^p$ have zero derivative. After $s$ differentiations this gives $s!=0$, impossible for $s<p$. Hence $\mu=V(T)^p$ for a polynomial $V$ of degree at most $m+1$.

At any support point, $v_a(t_i)=(\ell(t_i)z_i)^a v_0(t_i)$ holds for $a<s$ and so for all $a$ by the scaled recurrence and the curve equation. In particular $V(t_i)=\ell(t_i)z_i$. This remains true at zeros of $\ell$. Thus the support lies on a nonzero curve of degree at most $m+1$, namely $\ell(T) Z-V(T)=0$ in the chart, with the corresponding homogeneous equation in original coordinates.

### Finishing

Any nonzero curve of degree at most $2d$ through more than $B(d)+2$ members of $A$ must contain all of $A$. Otherwise take an outside member as $O$, giving $m=0$ and $s=h$. A linear curve cannot contain three points of the arc. In higher degree choose $L=2$ above, obtaining a line through more than two arc points.

Let $h$ be the minimal degree of a nonzero curve through $A$. We have $2\le h\le2d$. If $h\ge3$ choose $O\in A$ of multiplicity $m\le h-2$. Such a point exists because otherwise every secant through two arc points has total root multiplicity at least $2h-2>h$, hence is a line component. Even the $|A|-1$ distinct lines through one member exceed the degree. Now take $C=A\setminus\{O\}$ and $L=B(d)+2$. The support yields a curve of degree at most $m+1<h$ containing all of $A$ by the preceding paragraph. This contradicts minimality. Thus $h=2$, and the arc is contained in a conic.

## Formal status

Lean has checked the central degree reduction in [OrbitRayReduce](../../proofs/Orbit/TorusFiveArborOrbitRayReduce.lean) and its consequence [OrbitRayComplete](../../proofs/Orbit/TorusFiveArborOrbitRayComplete.lean). If $2d+1<p$, a polynomial of degree at most $2d$ vanishing on more than $B(d)+2$ points vanishes on the whole arc. The [starting curve](../../proofs/Orbit/TorusFiveArborOrbitRayStart.lean), [minimal-degree argument](../../proofs/Orbit/TorusFiveArborOrbitRayConic.lean), [nondegenerate quadratic form](../../proofs/Orbit/TorusFiveArborOrbitRayQuadratic.lean) and [extension to a maximal arc](../../proofs/Orbit/TorusFiveArborOrbitRayEnclose.lean) are also verified. The [targeted axiom audit](../../checks/targeted/orbit-ray-arcs-axioms.txt) covers 130 theorems across 35 modules, using only standard Lean axioms. These checks are incremental.

Lean compares the two restrictions of a curve to the line through two arc points in [OrbitRayMirror](../../proofs/Orbit/TorusFiveArborOrbitRayMirror.lean). If the maximal chart power is one at both ends, these restrictions give $t^{h-1}(1-t)c=(1-t)^{h-1}t c'$ identically. After division by $t(1-t)$, the remaining polynomials agree at $p-2>h-2$ field elements. Evaluating at $1$ gives $c=0$ for $h>2$. But at any fixed center some endpoint has $c\ne0$, as it is a nonzero binary form of degree $h-1$ on more than $h-1$ distinct secant directions. This replaces the informal line-component argument.
