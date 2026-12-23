# Three centers from a cyclic interval

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

For every prime $q\ge5$ such that $q+1$ is not a power of two, we construct a three-center [Loom scheme](orbit-ray-loom.md). In particular all $q\ge17$ in this range gain the coefficient 4 test from [Duet](orbit-ray-duet.md).

Under `SeamData q p a b`, put $t=p+1,\ g=q^b-t$, and $X=qt-2^{a+1}$. Then
$$
 X\le(q-1)g+4\lfloor g/(q-1)\rfloor
 \quad\Longrightarrow\quad
 L(2qp)=p^2 2^{a+1}q^{b+2}.
$$
For each such fixed q and every N some single pair of powers supports N primes p>N satisfying all hypotheses with
$$
 (q-1)g+2\lfloor g/(q-1)\rfloor+N<X\le(q-1)g+4\lfloor g/(q-1)\rfloor.
$$
At $q\equiv23\bmod24$, [Prism](orbit-ray-prism.md) instead gives coefficient 6. The same coefficient 6 is available at $q=17$. This result does not address primes with $q+1$ a power of two, prove an upper bound on the number of centers, or show that the coefficient test is necessary.

## Cyclic indexing

Set $N=q+1=2n$. Choose a nonsquare d in $\mathbb F_q$, and take $T^2=d$ and a primitive N-th root c in the algebraic closure. Since $T^q=-T$, the map
$$
 z(x)=\frac{x+T}{x-T}
$$
satisfies $z(x)^N=1$. It is injective and omits 1. Thus $z(x)=c^{k(x)}$ gives a bijection from the affine field to the indices $1,\ldots,N-1$, with index 0 reserved for infinity. In particular $k(0)=n$.

Use centers $(0,-d),(u,d),(v,d)$ where u,v have indices $a,b$ chosen below. Secants through $(0,-d)$ satisfy $xy=d$ and hence $z(y)=-z(x)$. Secants through $(u,d)$ satisfy $(x+y)u-xy=d$, hence $z(y)z(x)=z(u)$. Thus we need to reverse colors on distinct endpoints under
$$
 k\mapsto k+n,\qquad k\mapsto a-k,\qquad k\mapsto b-k\quad(\bmod N).
$$
Choose both $a+n,b+n$ odd. The joining line through $(0,-d),(u,d)$ would meet the parabola only at some w with $u(w^2+d)=2dw$, forcing $z(w)^2=-z(u)$ and $2k(w)\equiv n+a\bmod N$, a contradiction. Likewise for v. The two remaining centers lie on $y=d$ which has no intersection with the parabola, and all three are noncollinear.

## Colors

For $s\ge2$ let $C_s(k)$ be 1 on residues $1,\ldots,s\bmod 2s$ and 0 elsewhere. A shift by s flips the color. So does $k\mapsto 1-k$. The maps $k\mapsto -k$ and $k\mapsto 2-k$ flip colors except at their fixed points.

* When n is odd, take $a=N-2,\ b=N-4$, and $C_n(k+2)$. The two reflections in this shifted coordinate are $j\mapsto2-j$ and $j\mapsto-j$.
* When n is even, write $n=sm$ with s the exact power of two dividing n. The hypothesis gives $m\ge3$ odd. Take $a=1,\ b=1+2s$, and $C_s(k)$. Both reflections become $j\mapsto1-j$ modulo $2s$. The shift by n reduces to a shift by s.

In both cases $a,b$ are distinct nonzero indices, and both differ from n by parity. Normalize the resulting coloring so that the index 0 has color 0. Its images $n,a,b$ all have color 1 as required.

## Lean

The 11 files with prefix `TorusFiveArborOrbitRayCircle` use namespace `Torus.Duplex.Circle`. Key results are `three`, `succeeds`, `least`, `many_three`. The incremental checks and [45-theorem axiom audit](../../checks/targeted/orbit-ray-circle-axioms.txt) passed. The audit listed only Lean's standard axioms.
