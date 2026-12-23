# Parabola reflections and the first full height at width $2qp$

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the largest number of distinct points with no three on the image of an integer line on the $m$ by $n$ torus. Two points per column is the upper bound. Let $F(m)$ be the first positive height at which $\tau(m,n)=2m$, and let $L(m)$ be the least period of the whole sequence starting at height one. Write $v_p$ for the exponent of $p$ in an integer.

## 1. A jump by a factor of $q$

Let $43\le q<p$ be primes. Define $w(D)=200000D^3$, $u(D)=40w(D)^2$ and $T(D)=41u(D)^2$. If $p\ge T(4)$ then

$$\boxed{F(2qp)=2(qp)^2\begin{cases}q& p<4q,\\1& p\ge4q.\end{cases}}$$

The formal result is [twice_primes](../../proofs/Growth/TorusFiveSpinTwice.lean). The sufficient threshold $T(4)$ is roughly $1.76\cdot10^{33}$. The theorem describes the first height achieving $4qp$ points. Determining the entire sequence's least period still requires the power of 2. See [the two large prime factors](colored-secants.md) for what is known about the odd factors.

The proof below addresses the possibility that raising the power of 2 could reach the maximum earlier than raising the power of $q$. It uses a coloring problem about plane curves. We will apply the same coloring lemma to any small prime $c$.

## 2. Secants constrain both colorings

Take different quadratic polynomials $f,g$ of degree two over the prime field $\mathbb F_p$. Remove the common points of their graphs and call the remaining parameters **regular**. Assign one of $d\ge1$ colors to each remaining point. A secant through distinct points of one graph of the same color must give that color to every remaining point it meets on the other graph. Assume this rule in both directions.

**Claim.** If $p\ge T(2d)$, every remaining point has the same color. See [common](../../proofs/Growth/TorusFiveSpinColors.lean). The theorem also applies to the graph of any function whose graph has no three collinear points, by the earlier quadratic characterization.

Set $D=2d$. Pick a color present on at least $p/D$ points of one graph. Switch graphs if necessary so that its two sets of parameters $S$ and $U$ have sizes $s\ge t$, respectively. An affine change of the second coordinate puts the graphs in the form
$$A(x)=(x,x^2),\qquad B(v)=(v,av^2+bv+c),\quad a\ne0.$$
In this section $c$ is a field element. Write $h(v)=v^2-(av^2+bv+c)$. At a regular parameter $v$, the map
$$H_v(x)=v+\frac{h(v)}{x-v}$$
is a permutation with $H_v(v)=v$ under the convention $0^{-1}=0$. For $x\ne v$ it interchanges the two intersections of the line $A(x)B(v)$ with the first parabola, counting a tangent twice.

For a permutation $P$ let $\ell(P)$ count the elements of $S$ sent outside $S$. This loss is unchanged by inversion and subadditive under composition. Our first goal is to find many reflections with small loss.

Write $w=w(D)$, $u=u(D)$, $e=\lfloor p/w\rfloor$. For a regular $r$ the discriminant for intersecting the chord from $A(r)$ to $A(x)$ with the second parabola is
$$D_r(X)=(r+X-b)^2-4a(rX+c).$$
As a polynomial in $X$, this is monic with discriminant $16a h(r)\ne0$. At most two indices give any one polynomial. Write $\chi$ for the quadratic character, including $\chi(0)=0$, and $W(x)=\sum_{r\in S}\chi(D_r(x))$. The [character estimate](colored-secants.md) applied to pairs of distinct polynomials gives
$$u\sum_x W(x)^2\le s(5ps+2up).$$
Indeed, the product of two different monic squarefree quadratics has a root of odd multiplicity over the algebraic closure. Identical pairs cost at most $p$ each. The [second moment](../../proofs/Growth/TorusFiveSpinMoment.lean), Cauchy–Schwarz and $5p^2+2up\le ue^2$ give $\sum_{x\in S}W(x)\ge-es$.

For $r\ne x$ in $S$, the $1+\chi(D_r(x))$ intersections are regular. A common point of the graphs on this chord would be one of its two endpoints, which are regular. Thus all intersections belong to the chosen color on $B$. Each contributes a pair $(v,r)$ with $v\in U$ and $H_v(r)=x\in S$. Removing the diagonal costs at most $2s$. Consequently
$$s^2+\sum_{v\in U}\ell(H_v)\le ts+(e+2)s.$$
Since $t\le s$ and $4(e+2)\le s$, [at least $s/2$ parameters](../../proofs/Growth/TorusFiveSpinCheap.lean) in $U$ have loss at most $4(e+2)$. Call this subset $U_0$.

## 3. From reflections to translations

The key is to pair reflections in a way that cancels the variable denominator. By counting ordered pairs $v,z\in U_0$ with $v\ne z$ according to $y=H_v(z)$, we [find a regular $y$](../../proofs/Growth/TorusFiveSpinPool.lean) for which
$$V=\{v\in U_0\mid v\ne y,\ H_v(y)\in U_0\},\qquad |V|\ge4,\quad 2p<32D^2|V|.$$
For each $v$ at most two choices of $z$ give a nonregular $y$.

Put $J(v)=a^2(v-y)^2-a(2(1-a)y-b)(v-y)+(1-a)h(y)$, $R(v)=-J(v)$ and $M(v)=v+(J(v)-h(v))/(v-y)$. The [identity](../../proofs/Growth/TorusFiveSpinFlip.lean)
$$h(H_v(y))(v-y)^2=h(v)J(v)$$
shows $R(v)\ne0$ on $V$. [Composing the reflections](../../proofs/Growth/TorusFiveSpinPair.lean) gives, except possibly at $v$ and $y$,
$$H_{H_v(y)}(H_v(x))=\frac{R(v)}{x-y}+M(v)=P_v(x).$$
Thus the permutations $P_v$ have loss at most $E=2\cdot4(e+2)+2$. For fixed $v_0\in V$, the maps $P_vP_{v_0}^{-1}$ are affine with slopes $R(v)/R(v_0)$ and loss at most $2E$.

The points $(R(v),M(v))$ are [noncollinear](../../proofs/Growth/TorusFiveSpinRank.lean). A vertical line meets at most two parameters since $R$ is a genuine quadratic. A relation $M(v)=lR(v)+n$ would give, after multiplication by $v-y$, a polynomial of degree at most three vanishing at four or more distinct parameters. Evaluating at $y$ gives $-ah(y)\ne0$. Taking $v_0$ from a noncollinear triple produces two affine maps that do not commute. Their commutator is a nonzero translation with loss at most $8E$. [Conjugating it by the affine maps](../../proofs/Growth/TorusFiveSpinSpan.lean) gives a set $W$ of at least $|V|/2$ distinct shifts, each with loss at most $b_0=12E$.

Write $K=32D^2$, so $K|W|>p$. Walk around the field by repeatedly adding one nonzero shift of loss at most $b_0$. This visits every element because $p$ is prime. The loss of translation by the running sum changes by at most $b_0$ per step. If it reached $4Kb_0$, there would be $K$ centers with losses in $[4ib_0,(4i+1)b_0]$ for $0\le i<K$. Copies of $W$ translated to these centers would be disjoint by the loss inequalities. This [contradicts their total size](../../proofs/Growth/TorusFiveSpinPacked.lean).

Summing translation losses over the field now gives $s(p-s)<4pKb_0$. The [choice of constants](../../proofs/Growth/TorusFiveSpinRate.lean) ensures $4D(4Kb_0)<p$, forcing $s>3p/4$. For each regular $v$, the intersection $S\cap H_v(S)$ is large enough to avoid $v$ and the at most two tangencies. A secant then forces $v\in U$. Interchanging the two graphs [finishes the proof](../../proofs/Growth/TorusFiveSpinLinked.lean).

## 4. A label used twice

Consider a full cap of width $acp$ and height $bc^kp^2$, with $ab,c^{k+1},p$ pairwise coprime. Here $c$ is prime, $p\ge T(2c)$ and the rectangle $(a,b)$ satisfies [the rigidity condition](../../proofs/Factors/TorusFiveStackRule.lean) for $p$.

Label points by their height modulo $p$. At a fixed column modulo $ac$, each label present gives [a track](../../proofs/Factors/TorusFiveChordFlow.lean) containing one point at every column $r$ modulo $p$. Along this track the height modulo $b$ is constant, and the next height digit modulo $p$ traces a parabola as a function of $r$.

Suppose two different columns modulo $ac$ carry the same label. If the parabolas differ, apply Section 2 to successive base-$c$ height digits at regular parameters. For two points of one track and a point of the other forming a secant incidence, the $p$ component is collinear. In the $a$ component the first two points coincide. The $c$ component must therefore avoid collinearity. The first two points lie in the same column modulo $c$, so [every initial string of low digits they share must also occur on the third point](../../proofs/Growth/TorusFiveSpinDigit.lean). If all regular points share the first $j$ digits, coloring by the next digit satisfies the secant rule in both directions. Induction gives agreement through all $k$ digits, contradicting the existence of a secant through a regular point. Thus [the two parabolas coincide](../../proofs/Growth/TorusFiveSpinPrefix.lean).

For distinct $t,x$, the two points at $t,x$ on one track and the point at $t$ on the other now give the required incidence automatically. The two heights at $t,x$ must differ modulo $c^k$. This needs $p\le c^k$. Therefore if $c^k<p$, each label occurs at most once in a fixed column modulo $p$, and [we must have $2ac\le p$](../../proofs/Growth/TorusFiveSpinRequired.lean).

## 5. The height calculation

At width $cqp$, with $c<q<p$ prime and $43\le q$, [any full height](../../proofs/Growth/TorusFiveSpinCost.lean) has the form $n=d(qp)^2$ with $c^2\mid 2d$. If $q,p$ both fail to divide $d$, [restriction and removal of coprime factors](../../proofs/Growth/TorusFiveSpinPart.lean) give $2q\le p$ and a full cap at height $q^2c^{v_c(d)}p^2$. The rectangle $(q,q^2)$ is rigid. For $p\ge T(2c)$ and $p<2cq$, Section 4 gives $p\le c^{v_c(d)}$.

Take $c=2$ and $p<4q$. Since $d$ is even, a factor $q$ or $p$ in $d$ gives $d\ge2q$. In the remaining case $d\ge p\ge2q$. To achieve equality, start at width 2 and height 2, add $p$ at cost $p^2$, then [add $q$ at cost $q^3$](../../proofs/Growth/TorusFiveSpinReverse.lean) by the Henriksson construction, using $4p\le q^2$. For $p\ge4q$, adding $q$ first and then $p$ costs only $q^2p^2$ by [the spacing rule](spaced-primes.md). This proves the claimed formula.

[Text license](../../paper/LICENSE.md) · [Code license](../../LICENSE)
