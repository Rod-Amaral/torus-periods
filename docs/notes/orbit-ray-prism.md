# Four simultaneous centers on a conic

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Take primes q and p in the range of `SeamData q p a b` in [seam](orbit-ray-seam.md), with
$t=p+1,\ K=2^{a+1},\ M=q^b,\ g=M-t,\ X=qt-K$.
In particular $q\ge17,\ X>0,\ g\ge0,\ 10M\le11t$, and
$p\ge129(X+8q)+257$.
[Duet](orbit-ray-duet.md) gave the following sufficient condition for the smaller of the two possible periods, in terms of h compatible centers in [Loom](orbit-ray-loom.md).

$$
 X\le(q-1)g+2(h-1)\left\lfloor\frac{g}{q-1}\right\rfloor
 \quad\Longrightarrow\quad
 L(2qp)=p^2 K q^{b+2}.
$$

Here we prove h = 4 uniformly for all primes $q\equiv23\bmod24$. This gives coefficient 6, previously available in this construction only at $q=17$. For each such fixed q and **every** N, some common a,b have N primes p>N satisfying the hypotheses with
$$
  (q-1)g+4\lfloor g/(q-1)\rfloor+N < X
  \le (q-1)g+6\lfloor g/(q-1)\rfloor.
$$
Thus even coefficient 4 misses arbitrarily many actual instances where the smaller period is correct. The general theorem `Reflection.many` proves this separation for every increase from $h-1$ to h, assuming an h-center scheme exists. These thresholds guarantee an exact answer on their range. They do not prove that the smaller period must fail outside it.

## Construction

Work over $K_0=\mathbb F_q$. The field elements $-1,-2,-3$ are nonsquares. For $-1$, use $q\equiv3\bmod4$. For 2, take $i^2=-1$ in the algebraic closure, so $(1+i)^{q+1}=2$ by Frobenius and $(1+i)^8=2^4$. Since $q\equiv7\bmod8$, division gives $2^{(q-1)/2}=1$. For $-3$, a square root would give a nontrivial cube root of unity, impossible since $q\equiv2\bmod3$.

Choose $a_0^2+b_0^2=-1$ and use the linear map
$$
 V(X,Y,Z)=(a_0(X-Z)+2b_0Y,\ b_0(X-Z)-2a_0Y,\ X+Z).
$$
Its squared norm is $4(XZ-Y^2)$. The parabola with points $V(1,t,t^2)$ and point at infinity $V(0,0,1)$ thus lies on the conic $x^2+y^2+z^2=0$. Use centers
$$
 (1,\pm1,0),\qquad (1,0,\pm1).
$$
All have squared norm 2. Each line joining two misses the conic, since the restricted norms are $2(r^2+s^2)$ or $2(r^2+rs+s^2)$. Every triple of centers is independent. A center has a unique representative $V(1,u,f)$ after scaling, since at $X=0$ the norm would be $-4Y^2$, incompatible with norm 2. The four u are distinct, since a common u would give a joining line through the point at infinity.

Reflect in the hyperplane orthogonal to a center C by $P\mapsto P-(P\cdot C)C$. On a secant through C this swaps the two points of the conic projectively. On the ambient coordinates it exchanges x with y or x with z up to signs. Give a point the binary color defined by the quadratic character of
$$
 (x^2-y^2)(y^2-z^2)(z^2-x^2).
$$
This product does not vanish on the conic, by the nonsquare property of $-2$. Rescaling a point multiplies it by a sixth power, preserving the character. Every one of our reflections negates the product, flipping the color. Normalize the color at infinity to 0. For a center $V(1,u,f)$, the line through it and infinity contains $V(1,u,u^2)$, so all four chosen columns have color 1. This verifies the required chord, arc, avoidance and color properties.

## Lean

Local modules `TorusFiveArborOrbitRayPrism*.lean` in namespace `Torus.Duplex.Reflection`, especially `quad`, `succeeds`, `least`, `many`, `many_four`. The 17 modules passed incremental checks. The [targeted axiom audit](../../checks/targeted/orbit-ray-prism-axioms.txt) covered 49 theorems with only the usual Lean axioms.
