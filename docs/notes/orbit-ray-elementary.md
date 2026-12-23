# An elementary secant estimate

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

**Status.** The finite incidence bound and the transfer to least periods now have Lean proofs with no external growth, classification or flattening assumptions. The numerical size requirement is very large, so this gives an asymptotic improvement.

## Statement

Let $D\ge16,\ q\ge D^{600000}$ with q prime. Suppose C is a full graph arc in the affine plane over $\mathbb F_q$, and H is any graph arc disjoint from C, with $|H|\ge q/D$. If none of the secants through distinct points of $V\subseteq C$ meets H, then $|V|<q/D$.

This supplies the incidence input in [Flare](orbit-ray-flare.md). Take $h=\lfloor q/D\rfloor+1,\ n=\lfloor q/D\rfloor$ and $3q\le2^s$. The admissible coefficient R is any natural number satisfying
$$
 R+2((s+4)\lfloor q/D\rfloor+2)<q.
$$
There are no unproved hypotheses in this transfer. With $D=\lfloor q^{1/600000}\rfloor$ it gives $R=q-O(q^{1-1/600000}\log q)$ as q tends to infinity.

## Period consequence

Take primes $q,p$ with $p\ge12q+4$, write $t=p+1,\ B=q^{\lceil\log_q t\rceil},\ g=B-t$, and let $2K_0$ be the smallest binary power at least $qt$. Under the conditions above,
$$
 (q-1)\bigl(K_0+(q+1)g\bigr)<(q-1)qt+Rg
 \quad\Longrightarrow\quad
 L(2qp)=2K_0p^2q^2B.
$$
The right-hand side works as a period and divides every period. For $2\le R$ the formal result also supplies arbitrarily large prime clusters past the previous test using $R-2$.

A simpler but weaker arithmetic version takes a positive integer r. If $q\ge6(21600000r)^{1200000}$, the same result holds for $R=q-\lfloor q/r\rfloor$. For the proof set $s=\lceil\log_2(3q)\rceil,\ D=(2s+16)r$. For every positive integer m one has $s^m\le6m^m q$, since $s\le m2^{\lfloor s/m\rfloor}$ and $2^s\le6q$. Taking $m=1200000$ gives $D^{1200000}\le q^2$. The desired coefficient follows from $\lfloor q/r\rfloor\ge(2s+16)\lfloor q/D\rfloor$.

The rest of this page proves the incidence estimate.

## The projective action

As in Mixing, an affine change puts C in the form $(x,x^2)$. Each center $(u,f)\in H$ now gives the projective involution represented by
$$
 R_{u,f}=\begin{pmatrix}u&-f\\1&-u\end{pmatrix}.
$$
Write $S$ for these permutations of $\Omega=\mathbb F_q\cup\{\infty\}$, $h=|S|$, and $T=S^2\setminus\{1\},\ m=|T|$. Two different interchanged finite points cannot both lie in V. Use these two elementary facts.

* A specified point can be carried to a specified point by at most two members of S, since this is a nontrivial linear constraint on the three-dimensional space of trace-zero matrices. The three entries of each center matrix are proportional to $(u,f,1)$ after fixed signs, so three solutions would violate the arc condition.
* Every element of T has at most two expressions as the product of two elements of S. Indeed, $g=ab$ requires $\operatorname{tr}(ag)=0$, again a nontrivial linear constraint on a since g is nonscalar. Then b is determined.

Thus $h^2/4\le m\le h^2$, T is closed under inverses, and at most $2h$ members of T send a specified point to a specified point.

Let $N=q+1,\ v=|V|$, identify V with its first coordinates, and let $f=N1_V-v$ on $\Omega$, with $F=\|f\|^2=Nv(N-v)$ for counting measure. Suppose $v\ge q/D$. For each $s\in S$, only fixed points contribute to $|sV\cap V|$, which is at most two. Consequently
$$
 \langle sf,f\rangle\le 2N^2-Nv^2\le -Nv^2/2\le -F/(4D).
$$
For $A=\sum_{s\in S}s$, self-adjointness and two applications of Cauchy–Schwarz give
$$
 \langle A^4 f,f\rangle\ge h^4 F/(4D)^4\ge h^4 F/D^6 .
$$
There are at most $2h^3$ summands with one of the first or second pair products equal to the identity, each at most F. Each remaining pair of T elements occurs at multiplicity at most four. The sum of absolute matrix coefficients over ordered pairs in T is therefore at least $h^4F/(4D^7)$.

For $G={\rm PGL}_2(\mathbb F_q)$, double transitivity gives $\sum_{g\in G}\langle gf,f\rangle^2=(|G|/q)F^2\le8q^2F^2$ by expanding the square, using the zero mean of f and bounding the size of G by $(q+1)^3$ since three images determine a projectivity. Write $r(g)=|\{(x,y)\in T^2:xy^{-1}=g\}|$, where $T^2$ here denotes ordered pairs. Inversion preserves T. Another Cauchy–Schwarz inequality gives
$$
 E=\sum_g r(g)^2\ \ge\ h^8/(128D^{14}q^2)\ \ge\ m^3/K,\qquad K=D^{18}.
$$

## Extracting a set with few products

For clarity the dense graph and product-count arguments are supplied here. Join $x,y$ in two copies of T if $xy^{-1}\in P=\{g:r(g)\ge m/(2K)\}$. There are at least $m^2/(2K)$ edges, since unpopular terms contribute at most $m^3/(2K)$ to E and $r(g)\le m$. Also $|P|\le2Km\le K^2m$.

Call an ordered pair on the left bad if it has fewer than $m/K^6$ common neighbors. Some right neighborhood of size $L\ge m/K^3$ contains at most $L^2/16$ bad ordered pairs. Indeed the sum of squared degrees is at least $m^3/K^4$, the vertices of degree below $m/K^3$ contribute at most $m^3/K^6$, and the sum of bad-pair counts over all right vertices is at most $m^3/K^6$. Remove from this neighborhood vertices with more than $L/4$ bad partners there. The remainder X has size at least $m/K^4$. Every ordered pair of X is connected by at least $(L/2)(m/K^6)^2\ge m^3/K^{16}$ paths of length four, taking the middle vertex in the original neighborhood.

A path $x,y,z,w,x'$ records four edge labels $(xy^{-1},zy^{-1},zw^{-1},x'w^{-1})$, determining $xx'^{-1}$ and, with x specified, the whole path. Thus $|XX^{-1}|\le K^{24}m$. Replace X by $X^{-1}\subseteq T$, so that $|X^{-1}X|\le K^{24}m$.

Let $r_X(g)$ count $xy^{-1}=g$ for $x,y\in X$. The sum of its squares also counts quadruples satisfying $x^{-1}x'=y^{-1}y'$. Hence $\sum r_X(g)^2\ge |X|^4/|X^{-1}X|\ge m^3/K^{40}$. Set
$$
 B=\{g:r_X(g)\ge m/K^{41}\}.
$$
It is symmetric, contains the identity, and has size at least $m/K^{41}$ by the same popular-term count. For all $k\ge1$,
$$
 |B^k|\le m K^{65k}.
$$
To see this, fix one factorization $b_1\cdots b_k$ for each element of $B^k$. For each of its at least $(m/K^{41})^k$ choices $b_i=x_i y_i^{-1}$, record $x_1,y_1^{-1}x_2,\ldots,y_{k-1}^{-1}x_k,y_k$. These entries determine the product, hence the chosen factorization, and then the original choices successively. There are at most $m^2(K^{24}m)^{k-1}$ such records.

B cannot fix a common point z. Otherwise at least $m^2/K^{82}$ pairs in $X\times X$ have $xy^{-1}z=z$, whereas for each y at most $2h$ options for x in T send $y^{-1}z$ to z. This is impossible by $m\ge h^2/4,\ h\ge q/D$.

## A large affine stabilizer

For every $z\in\Omega$ put $A_z=B^2\cap G_z$, where $G_z$ fixes z. Taking differences between members of B with a common image of z yields
$$
 |A_z|\ge |B|/(q+1)\ge q/K^{43}.
$$
In coordinates sending z to infinity, $G_z$ consists of $x\mapsto ax+b$ with $a\ne0$. Its subgroup $U_z$ of translations is coordinate-independent.

First suppose $B^{16}\cap U_z$ contains a nonidentity member. Let X be the set of translation parameters in this intersection and Y the slopes of $A_z$. Equal slopes differ by a translation in $B^4$, so $|X||Y|\ge|A_z|$. We claim $B^{144}\cap U_z$ contains at least $q/K^{44}$ translations.

If $|Y|=1$ this already follows. Otherwise consider
$$
 R=\{(x-x')/(y-y'):x,x'\in X,\ y,y'\in Y,\ y\ne y'\}.
$$
There is a parameter $\xi$ of the form $r$ or $r+x_0$, with $r\in R,\ x_0\in X$, such that
$$
 |X+\xi Y|\ge \min(q,|X||Y|)/2.
$$
If R is proper, take a nonzero $x_0\in X$. The field is prime, so some $r\in R$ has $r+x_0\notin R$. For that parameter all sums are distinct. If R is full, the sum over $\xi$ of the collision counts of these sums is at most $q|X||Y|+|X|^2|Y|^2$. Averaging and Cauchy–Schwarz give the assertion.

Multiply $X+\xi Y$ by the denominator $y-y'$ in the chosen representation of r. Each resulting element is a sum of at most six signed terms of the form $u\alpha$ or $u\alpha\beta$ with $u\in X,\ \alpha,\beta\in Y$. Each such term is a translation in $B^{24}$ by conjugating a translation in $B^{16}$ by one or two elements of $B^2$. This proves the claim.

Conjugating by a member of B moving z yields the same number of translations in $B^{146}\cap U_w$ for another point w. In coordinates where $z=\infty,\ w=0$, the products $T_u S_t T_v$, with $T_u(x)=x+u,\ S_t(x)=x/(1+tx),\ t\ne0$, have multiplicity at most two. Indeed their determinant-one matrix representatives can differ only by a sign and the three parameters are recovered from the bottom-left, top-left and bottom-right entries. This gives
$$
 |B^{434}|\ge q^3/K^{133},
$$
contradicting the upper bound $q^2 K^{65\cdot434}$, since $q\ge D^{600000}>K^{30000}$.

## A matching cannot be preserved

Otherwise $B^{16}\cap U_z=\{1\}$ for every z. Commutators of $A_z$ with $B^6\cap G_z$ are translations in $B^{16}$, hence trivial. A nonidentity member of $A_z$ has a second fixed point, since in affine coordinates its slope is different from one. Every member of $B^6\cap G_z$ fixes this same second point, denoted $w(z)$, by commutation. The map w is a fixed-point-free involution since a nonidentity member of $A_z$ also belongs to $A_{w(z)}$. Every $g\in B^2$ preserves the matching, $w(gz)=g w(z)$, by conjugating a nonidentity member of $A_z$ into $B^6\cap G_{gz}$.

Take coordinates with $w(\infty)=0$, and write $c=w(1)$, finite and nonzero. Members of $A_\infty$ act as scalings. The map $g\mapsto g(\infty)$ is injective on $A_1$, because its members fix both $1,c$ and three points determine a projectivity. Discard at most two elements taking infinity to infinity or to zero, leaving a subset J. For $g\in J$, $g(\infty)=x$ is finite and nonzero, so $g(0)=w(x)$ is finite as well, and
$$
 g(t)=\frac{xt-c}{t+x-1-c}.
$$
In particular $x$ determines g. The map from $A_\infty\times J$ taking $(h,g)$ to $hg(\infty)$ has fibers of size at most two. Its value determines $hg(0)$ by the matching. Their ratio $hg(0)/hg(\infty)=-c/(x(x-1-c))$ determines x up to a quadratic, then g and h. Thus $|A_\infty|(|A_1|-2)\le2q$, contradicting the lower bounds. This proves the secant estimate.

## Lean verification

The modules headed `Dawn`, `Rain`, `Rivulet`, `Brook`, `Tide` and `Mist` use the common filename prefix `TorusFiveArborOrbitRay` and namespace `Torus.Duplex.Ridge`. The first five groups prove the dense graph extraction, prime-field ratio argument, projective action, contradiction for sets with few products and the matrix-coefficient estimate. In particular, `Brook.impossible` proves the contradiction using only the elementary hypotheses stated above. The proof checks the exceptional possibility that a projectivity fixing $1,c$ interchanges zero and infinity, by removing both exceptional images before dividing. `Tide.incidence` applies to any suitable set of projectivities with the two multiplicity bounds, even if they are not involutions. `Mist.thin_graph` and `Mist.secants` handle coordinates and caps. The arithmetic consequences are `Mist.least`, `Mist.many` and `Mist.relative_least`. The [targeted axiom audit](../../checks/targeted/orbit-ray-elementary-axioms.txt) covers 202 theorem statements in 48 files and lists only standard Lean axioms.
