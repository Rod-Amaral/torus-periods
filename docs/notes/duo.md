# Two colors and the jump at four times the smaller prime

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the largest number of distinct points with no three on the image of an integer line on the $m$ by $n$ torus. Two points per column is the upper bound. Let $F(m)$ be the first positive height at which $\tau(m,n)=2m$, and let $L(m)$ be the least period of the whole sequence starting at height one. Write $v_p$ for the exponent of $p$ in an integer.

## Results

For **every pair of primes $43\le q<p$**,

$$\boxed{F(2qp)=2(qp)^2\begin{cases}q& p<4q,\\1& p\ge4q.\end{cases}}$$

The [proof](../../proofs/Growth/TorusFiveDuoTwice.lean) removes the extra size condition on $p$ from the [previous result](pivot.md). For the period of the entire sequence, the [two exponent theorems](../../proofs/Growth/TorusFiveDuoOdd.lean) give

$$v_p(L(2qp))=2+\mathbf 1_{p<4q},\qquad v_q(L(2qp))=3\quad\text{if }p<4q.$$

Here the restriction $p<4q$ applies only to the second assertion. In particular, if $p<4q$ the whole period is $2^k(qp)^3$ for some $k$. The finite method confines period primes to the width. The exponent $k$ remains open in general.

| Width | $q$ | $p$ | First full height | Exponent of $q$ proved here | Exponent of $p$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4,042 | 43 | 47 | 351,261,926 | 3 | 3 |
| 7,654 | 43 | 89 | 1,259,549,894 | 3 | 3 |
| 14,878 | 43 | 173 | 110,677,442 | — | 2 |

See the [examples](../../proofs/Growth/TorusFiveDuoValues.lean) and [combined checks](../../proofs/Growth/TorusResearchDuo.lean).

## 1. Two colors force near agreement with a quadratic character

Use the [secant rule](parabola-reflections.md) on two different parabolas over $\mathbb F_p$. Remove their common points, and color every remaining point red or blue. If two distinct points of one color on one parabola have a secant that meets the other parabola at a remaining point, that point has to be the same color. Assume this in both directions. We will prove that **all the remaining points have one color for $p\ge89$**.

Normalize the parabolas to $A(t)=(t,t^2)$ and $B(v)=(v,av^2+bv+c)$ with $a\ne0$. At most two parameters are removed. Write $h(v)=v^2-av^2-bv-c$. At every remaining $v$ the involution $H_v(t)=v+h(v)/(t-v)$, with $H_v(v)=v$, interchanges intersections with $A$ along lines through $B(v)$.

Suppose there is no common constant coloring. Let $S,V$ be the red and blue parameters on $A$, with $s=|S|\le u=|V|$, swapping colors if needed. Let $T$ be the red parameters on $B$.

* For a point $B(v)$ of the opposite color to a class on $A$, the intersection of that class with its image under $H_v$ has size at most three. The only possible members are $v$ and the at most two tangencies. Thus each class has size at most $(p+3)/2$. Indeed, a larger class would force all remaining points on the other parabola to have its color, and then the same applies in reverse.
* In particular $s+u\ge p-2$, $s\ge(p-7)/2$ and $2u\ge p-1$ since $p$ is odd. For each $v\in T$, the union $V\cup H_v(V)$ has size at least $2u-3$ and is disjoint from $S\cap H_v(S)$. The latter intersection therefore has size at most $b_0=p+3-2u\le4$. See the [reflection bounds](../../proofs/Growth/TorusFiveDuoTie.lean).
* For $t,x\in S$, let $n_T(t,x)$ count intersections of the line of slope $t+x$ through $A(t)$ with the red points on $B$, including the case $t=x$. Every intersection at $v$ forces $H_v(t)=x$. Summing gives $\sum_{t,x\in S}n_T(t,x)\le |T|b_0$. Since $|T|\le(p+3)/2$ and $s\ge(p-7)/2$, this is less than $(s-2)(b_0+1)$ for $p\ge89$. Thus at least [three indices](../../proofs/Growth/TorusFiveDuoMass.lean) $t\in S$ have row sum at most $b_0$.

For one such $t$, write $n(t,x)$ for the number of intersections with the whole parabola $B$. For distinct $t,x\in S$ the counts $n$ and $n_T$ coincide by the secant rule. A common point of the two curves on the line would have to be one of the removed endpoints, which is impossible here. For $x=t$ we may gain two. Thus
$$\sum_{x\in S} n(t,x)\le b_0+2,\qquad \sum_{x\in\mathbb F_p}n(t,x)\ge p-1.$$
For the second inequality, each $B(v)$ with $v\ne t$ occurs at $x=H_v(t)$.

Set $m=(p-1)/2$. For the monic squarefree quadratic $Q_t(X)=(t+X-b)^2-4a(tX+c)$, its signature $Q_t(x)^m$ is $-1,0,1$ according as $n(t,x)=0,1,2$. Compare this signature with the function that is $-1$ on $S$ and $1$ elsewhere. Count a disagreement twice. This costs at most $n(t,x)$ on $S$ and $2-n(t,x)$ outside $S$, with one extra unit at each of at most two zeros. Thus the number $E_t$ of discrepancies satisfies

$$2E_t\le 2(b_0+2)+p+3-2s\le18.$$

The final inequality uses $s+u\ge p-2$ and $2u\ge p-1$. See [intersection counts](../../proofs/Growth/TorusFiveDuoLine.lean), [the pointwise inequality](../../proofs/Growth/TorusFiveDuoCharge.lean) and [the nine-error bound](../../proofs/Growth/TorusFiveDuoCount.lean).

## 2. A derivative distinguishes the quadratics

Take two of these three indices, and call their quadratics $Q,R$. Let $B_0$ be the union of their error sets, $k=|B_0|\le18$, and $P=\prod_{x\in B_0}(X-x)$. Since $Q^m-R^m$ vanishes outside $B_0$, the [factorization](../../proofs/Growth/TorusFiveDuoMask.lean)

$$P(Q^m-R^m)=(X^p-X)H$$

holds with $\deg H\le k$. Differentiate in characteristic $p$, evaluate at an agreement point outside $B_0$ with common value $\epsilon$, and multiply by $QR$. Since the derivative of $X^p-X$ is $-1$, we obtain

$$\epsilon\,Pm(Q'R-R'Q)+HQR=0.$$

See the [derivative calculation](../../proofs/Growth/TorusFiveDuoGradient.lean). Each choice of sign occurs at more than $k+4$ agreement points, since both $S$ and its complement have more than $2k+4$ points. For either fixed sign this is a polynomial of degree at most $k+4$. Hence both identities hold identically. Adding gives $2HQR=0$, so $H=0$ and $Q^m=R^m$. As $Q$ is squarefree, it divides $R$, and both are monic quadratics. Thus $Q=R$.

But the constant term $(t-b)^2-4ac$ allows at most two indices for any given polynomial. This contradicts the three indices above. See [the polynomial argument](../../proofs/Growth/TorusFiveDuoAgree.lean), [the contradiction](../../proofs/Growth/TorusFiveDuoClash.lean), and [the color theorem](../../proofs/Growth/TorusFiveDuoColors.lean).

## 3. From two colors to a period

In the [earlier height calculation](parabola-reflections.md), the coloring result is needed only if $2q\le p<4q$. Since $q\ge43$ and $p$ is prime this already implies $p\ge89$. The [successive binary digits](../../proofs/Growth/TorusFiveDuoPrefix.lean), [label count](../../proofs/Growth/TorusFiveDuoRequired.lean) and [height bound](../../proofs/Growth/TorusFiveDuoCost.lean) therefore give the claimed formula for $F$ throughout the range.

For any $c>1$ and prime $p$ coprime to $c$, the [amplification criterion](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusAmplify.lean) gives
$$v_p(L(cp))\le j\quad\Longrightarrow\quad F(cp)\le F(c)p^j.$$
Indeed amplification at $F(c)$ reaches full size there. See the [general lemma](../../proofs/Growth/TorusFiveDuoPeriod.lean). If $p<4q$, our formula exceeds both $F(2q)p^2$ and $F(2p)q^2$. Both exponents therefore exceed two. The labeled product from Henriksson's method bounds them by three since $4p\le q^2$ and $4q\le p^2$. For $p\ge4q$ that same bound already allows exponent two at $p$, which is necessary by the general lower bound. See the [literature comparison](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/graph-work/literature-comparison.md) for context.

[Text license](../../paper/LICENSE.md) · [Code license](../../LICENSE)
