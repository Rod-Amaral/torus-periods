# A prime threshold with an arbitrary starting width

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the largest number of distinct points with no three on the image of an integer line on the $m$ by $n$ torus. Two points per column is the upper bound. Let $F(m)$ be the first positive height at which $\tau(m,n)=2m$, and let $L(m)$ be the least period of the whole sequence starting at height one. Write $v_p$ for the exponent of $p$ in an integer.

## 1. A rule for two large prime factors

Fix **any** integer $c>1$. Let $q<p$ be primes and suppose $p\ge65\,600 F(c)^2$. Then

$$\boxed{\quad v_p(L(cqp))=2+\mathbf 1_{p<2cq}.\quad}$$

This is [two_large](../../proofs/Factors/TorusFiveChordPair.lean). The only size restriction on $q$ is $q<p$. The sufficient bound on $p$ is conservative. It can be made fully arithmetic, for instance by replacing $F(c)$ with $c^{K(c)}$ from [the general construction](full-heights.md) in the hypothesis. If also $qp\ge6\,400\,000\,000$ and $2cp\le q^2$, then [second](../../proofs/Factors/TorusFiveChordSecond.lean) gives $v_q(L(cqp))=3$. The exponents of the primes dividing $c$ are still needed to get the full period.

For example, take $c=3$ and $q=1\,000\,003$. Here $F(3)=9$, so the sufficient bound is $5\,313\,600$. The cutoff $2cq$ is $6\,000\,018$.

| $p$ | $m=3qp$ | $v_q(L(m))$ | $v_p(L(m))$ | $F(m)$ |
| ---: | ---: | ---: | ---: | :--- |
| 6,000,011 | 18,000,087,000,099 | 3 | 3 | Larger than $m^2$ |
| 6,000,023 | 18,000,123,000,207 | 3 | 2 | $m^2$ |

[Lean checks both examples](../../proofs/Factors/TorusFiveChordExample.lean), including the primality tests. The outstanding exponent in each example is the exponent of three.

There is also a quantitative difference in the first full height. Suppose $43\le q<p$ and $2c\le q$.

* If $p\ge 2cq$, then $F(cqp)=F(c)(qp)^2$.
* If $p<2cq$, then $F(cqp)>k(qp)^2$ for every integer $0\le k<q$ with $65\,600k^2\le p$.

See [the two estimates](../../proofs/Factors/TorusFiveChordJump.lean). For fixed $c$, the lower bound on $F(cqp)/(qp)^2$ in the second range grows without bound with $q$. The first range gives the constant $F(c)$.

## 2. Using any number of primes

Let $P=p_1\cdots p_s$ with $43\le p_1<\cdots<p_s$ prime, all coprime to $c$. Write $m_i=c p_1\cdots p_i$ and $m_0=c$. The [general statements](../../proofs/Factors/TorusFiveChordArbitrary.lean) are as follows.

* Always $F(cP)\ge F(c)P^2$. If every $p_i\ge2m_{i-1}$, equality holds.
* If every $p_i\ge65\,600 F(c)^2$, equality holds **if and only if** all those comparisons pass.
* Suppose $s\ge2$ and all comparisons before the last pass. If $p_s\ge65\,600 F(c)^2$, then
  $$v_{p_s}(L(cP))=2+\mathbf 1_{p_s<2m_{s-1}}.$$
  Only the final prime needs the large bound here.

The first lower bound uses a general [supermultiplicativity property](../../proofs/Factors/TorusFiveChordFirst.lean). If $u,v>1$ are coprime, then $F(uv)\ge F(u)F(v)$. A full set at height $n$ gives full sets on both factors by slicing. Reduce $n$ by taking its greatest common divisor with the known period of each width. Both reduced heights are full by the finite period method of [Henriksson, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=7). They are coprime divisors of $n$, hence $F(u)F(v)\le n$. For the odd squarefree factor $P$, fullness requires $P^2\mid n$.

The proof of the upper bound uses Henriksson's labeled product at each successful comparison. The difficulty lies in ruling out the same height when a comparison fails. The starting rectangle can now be completely arbitrary. The argument below exploits coincidences between the colors of points in a prime plane.

## 3. Lines through a pair of the same color

**Lemma.** In $\mathbb F_p^2$ take two parabolas that are graphs of degree-two polynomials, with no restriction on their intersection. Color the $p$ points of the first graph with $d$ colors. If $p\ge65\,600d^2$ and $d\ge1$, some two different points of the same color determine a line meeting the second graph. The intersection can be one of the chosen points. See [colored_secant](../../proofs/Factors/TorusFiveChordSecant.lean).

An affine change of the height coordinate makes the graphs $y=t^2$ and $y=At^2+Bt+E$, where $A\ne0$. Let $S$ be a largest color class and $s=|S|\ge p/d$. The line through the first graph at $t,x$ meets the second graph if and only if
$$D_t(x)=(t+x-B)^2-4A(tx+E)$$
is a square, including zero. Suppose all pairs from $S$ miss. For $t\in S$, the monic quadratic $D_t(X)$ has no repeated root, since otherwise it is a square polynomial. Also each polynomial occurs for at most two values of $t$, by its constant term $(t-B)^2-4AE$. See [the discriminant argument](../../proofs/Factors/TorusFiveChordDiscriminant.lean) and [the intersection calculation](../../proofs/Factors/TorusFiveChordHits.lean).

Write $\chi$ for the quadratic character, equal to zero at zero. Put $u=40d$. For distinct polynomials $D_t,D_v$ the [correlation estimate](../../proofs/Factors/TorusFiveChordCorrelation.lean) gives
$$u\sum_{x\in\mathbb F_p}\chi(D_t(x))\chi(D_v(x))\le5p.$$
To see why it applies, a product of two distinct monic quadratics, the first squarefree, cannot be a constant times a rational square. Indeed, after clearing denominators the denominator must divide the numerator. The first quadratic would then divide the polynomial being squared, so it would divide the second, forcing equality. See [the divisibility proof](../../proofs/Factors/TorusFiveChordRadical.lean).

Set $W(x)=\sum_{t\in S}\chi(D_t(x))$. Expanding its square and reserving the trivial bound $p$ for the at most two copies of each polynomial gives
$$u\sum_x W(x)^2\le s(5ps+2up).$$
On $S$ we have $W(x)\le 2-s$, since only $t=x$ can give something other than $-1$. As $s\ge4$, this yields $us^2\le20ps+8up$. Inserting $u=40d$ and $ds\ge p$ gives $s\le16d$, contradicting the size hypothesis. See the [upper](../../proofs/Factors/TorusFiveChordUpper.lean), [lower](../../proofs/Factors/TorusFiveChordLower.lean) and [combined](../../proofs/Factors/TorusFiveChordSparse.lean) estimates.

## 4. A polynomial estimate behind the lemma

We use Stepanov's method for multiplicative character sums, as presented in [Swastik Kopparty, The Weil bounds, Section 2](https://www.math.toronto.edu/swastik/courses/rutgers/finitefields-F13/weil.pdf#page=2). The bound needed here is proved directly in Lean. No unproved character-sum inequality enters the formalization.

Let $D\in\mathbb F_p[X]$ have degree at most four and suppose $D U^2=cV^2$ with polynomials $U,V$ and a field element $c$ always implies $U=0$. Put $h=(p-1)/2$. For $u\ge1$ and $p\ge41u^2$, the [estimate](../../proofs/Factors/TorusFiveChordEstimate.lean) is
$$2u\,\#\{x:D(x)^h=1\}\le (u+4)p.$$
For a product of quadratics, Euler's criterion and the at most four zeros now give the claimed correlation bound.

Use $a=18u^2$, $b=u$ and $k=2u-1$. Look for an auxiliary polynomial
$$R(X)=A(X,X^p)+D(X)^h B(X,X^p)$$
where $A,B$ have degrees less than $a,b$ respectively in their first and second variables. There are $2ab$ coefficients. The operator $D\,d/dX$ preserves this form, since differentiating $X^p$ gives zero. At each step the degrees in the first variable increase by at most four. At any $x$ with $D(x)^h=1$, the value after a step is recovered by adding the two updated polynomials on the diagonal $(x,x)$.

Require those diagonal sums to vanish identically at steps $0,\ldots,k-1$. There are at most $(a+4k+b+1)k<2ab$ coefficient constraints. The [finite counting proof](../../proofs/Factors/TorusFiveChordGenerate.lean) takes the difference of two coefficient tables with identical records. At the target points $D(x)\ne0$, so $k<p$ iterations guarantee [multiplicity at least $k$](../../proofs/Factors/TorusFiveChordRoots.lean).

For clarity, $R$ cannot be identically zero for a nonzero pair of tables. If it were, then
$$D(X)A(X,X^p)^2=D(X)^p B(X,X^p)^2.$$
For each $t\in\mathbb F_p$, reduce modulo $(X-t)^p$. The second argument becomes $t$, and $D(X)^p$ becomes $D(t)$. The resulting degrees are at most $2a+4<p$. Thus [the congruence is a polynomial identity](../../proofs/Factors/TorusFiveChordFreeze.lean). By hypothesis $A(X,t)=0$ for every $t$, forcing $A=0$ since $b<p$. Then also $B=0$ by the same reduction applied to $B(X,X^p)$. See [the nonvanishing proof](../../proofs/Factors/TorusFiveChordAux.lean).

Finally $R$ has degree at most $a+(b+2)p$. Counting the roots with multiplicity gives the estimate.

## 5. From two parabolas to the least period

Take coprime components of dimensions $(a,b)$, $(c,d)$ and $(p,p^2)$, meaning that $ab,cd,p$ are pairwise coprime. Assume the first component is [rigid for $p$](spaced-primes.md). The second component has no rigidity requirement. Assume $p\ge65\,600d^2$.

Suppose $2acp$ points fit. In the prime component write their coordinates $(t,z+pZ)$. Fix a column of the $c$ component. Slicing there attains the upper bound $2ap$, so rigidity applies. Consequently every occupied pair consisting of a column modulo $ac$ and a value $z$ has one point above every $t$. All $p$ points have a common height modulo $b$. Since they are in one column modulo $ac$, their points $(t,Z)$ have no three collinear in the prime plane. They form a parabola by the [full graph theorem](../../proofs/Factors/TorusFiveParabolaQuadratic.lean) and [the projection argument](../../proofs/Factors/TorusFiveChordFlow.lean).

If two different columns use the same $z$, color the first parabola by the height modulo $d$. Apply the lemma to obtain two points with the same color and a third on the second parabola. The original points are distinct even if two projected points agree. The chosen pair have the same location in the $ac$ by $bd$ rectangle. They therefore lie on a line with the third point there. The common $z$ lifts the prime-plane line to the $p$ by $p^2$ rectangle. The Chinese remainder theorem now gives [a forbidden triple](../../proofs/Factors/TorusFiveChordConflict.lean). Thus $z$ is injective at fixed $t$, and slicing at $t$ gives $2ac\le p$.

This proves [the extension test](../../proofs/Factors/TorusFiveChordPeriod.lean)
$$\tau(acp,bdp^2)=2acp
\quad\Longleftrightarrow\quad
\tau(ac,bd)=2ac\ \text{and}\ 2ac\le p.$$
The reverse implication is the usual labeled product. If the smaller rectangle is full, an exponent of two at $p$ in the least period would force fullness on the left by the [amplification criterion](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusAmplify.lean). Exponent two suffices above the cutoff, and three suffices whenever $2ac\le p^2$.

For Section 2 take $(c,d)=(c,F(c))$. At each step take $(a,b)$ to be the product of the preceding prime rectangles $(q,q^2)$, which are rigid by [the spacing argument](spaced-primes.md). The first height divides a period supported on the prime factors of $c$, so the coprimality hypotheses hold. If there is a preceding prime $q$ and all earlier comparisons passed, then $2ac\le q^2<p^2$. See [the induction](../../proofs/Factors/TorusFiveChordMain.lean).

For Section 1 the case $2cq\le p$ follows directly from the product construction. Otherwise the size hypothesis and $c\le F(c)$ imply $q\ge43$ and $q\ge2c$, allowing Section 2. At the second largest prime the [two-prime result](products.md) gives the lower exponent three by descent to $qp$. The product upper bound matches when $2cp\le q^2$.

For the quantitative height estimate, write a full height as $d(qp)^2$, using the mandatory prime squares. If $d<q$, then $c^2\le2d$ by the general lower bound, so $c,d<q$. The extension test with $(a,b)=(q,q^2)$ now rules out $65\,600d^2\le p$ when $p<2cq$. See [the stronger list version](../../proofs/Factors/TorusFiveChordLate.lean).

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
