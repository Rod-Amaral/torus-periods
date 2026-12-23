# What a single prime plane can test

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the maximum size of a set of points with no three on the image of an integer line in the $m$-by-$n$ torus. Write $L(m)$ for its least positive period as the height runs from one onward. Assume $m>1$. Let $p$ be an odd prime. Throughout this note assume that each prime $q$ dividing $m$ satisfies at least one of the following conditions.

* $q=2$ and $p\ge17$.
* $p\ge12q+4$.

The powers of these primes in $m$ can be arbitrary.

## 1. One square tests an entire class of grids

Take $n\ge1$ coprime to $p$. Then the following statements are equivalent.

1. $\tau(mp,np)=m(p+1)$.
2. **For every** $r,s\ge1$ with $rs>1$, $\gcd(rs,mn)=1$ and $\tau(r,s)\le p+1$, one has $\tau(mr,ns)=m\tau(r,s)$.
3. On the $m$-by-$n$ grid one can put $m$ points of each of $p+1$ labels such that any collinear triple of distinct indices must have **three different labels**.

These are [the universal test and the label criterion](../../proofs/Factors/TorusFiveUniversalTest.lean). The second statement includes rectangular grids and composite widths. The hypothesis only restricts the prime factors of $m$, the maximum in the added grid and the indicated common factors.

In particular, success for a prime $p$ implies success for **every** smaller odd prime $l$ coprime to $mn$. The smaller prime need not satisfy the size conditions above. For example $m=16$, $n=1024$, $p=31$ passes the test by the [prime-power threshold](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusLinearThreshold.lean). Thus the $16$-by-$1024$ component multiplies the maximum by 16 for every odd-by-odd grid of size greater than one with maximum at most 32.

### Proof

The projection bound and the labeled product construction are due to [Henriksson, Lemma 3 and Theorem 4](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=3). A configuration as in statement 3 gives statement 2 by assigning one label to each point of a maximum configuration on the added grid and using the Chinese remainder theorem. A collinear triple would need three distinct labels and hence three distinct collinear points in that grid. The projection bound proves equality. The internal function in Lean gives two on the one-point grid. Its version of statement 2 also covers that convention, since two labels give $2m$ points. We have excluded this input from the formulation for sets.

Statement 2 gives statement 1 on taking the $p$-by-$p$ square, whose maximum is $p+1$ by [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2).

For statement 1, each horizontal coordinate modulo $m$ contributes at most $p+1$ points. At equality every such part projects to a set of $p+1$ points with no three on a line in the prime plane. Call these sets ovals. We claim **all the ovals agree**.

For a prime power width $q^a$ this follows from [the earlier oval argument](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/graph-work/linear-range.md). For an arbitrary height $n$, remove its part coprime to $q$. A cyclic component of width one and coprime order puts no additional condition on collinearity. For a width $ab$ with $a,b$ coprime, fix the horizontal coordinate modulo $a$ and divide horizontal differences by $a$. A line on the width-$b$ grid lifts to a line in the original one by multiplying the horizontal direction by $a$. Consequently the width-$b$ result gives agreement inside each class modulo $a$. The width-$a$ result gives agreement inside each class modulo $b$. Given any two coordinates, the Chinese remainder theorem supplies a third which shares the first coordinate modulo $a$ and the second modulo $b$. This proves the claim by induction over the prime powers. See [the proof of agreement](../../proofs/Factors/TorusFiveUniversalRigid.lean).

Give each point of the common oval its own label. Each label occurs once for every horizontal coordinate on the original component. A triple using at most two labels is collinear on the prime plane, so it cannot be collinear on the original component. This gives statement 3 by [the extraction proof](../../proofs/Factors/TorusFiveUniversalLabels.lean).

## 2. Recovering a whole period from one progression

Assume in addition that $2m<p$. Consider only the sequence
$$
a_k=\tau(mp,p+p^2k),\qquad k=0,1,2,\ldots
$$
For each positive integer $T$,
$$
\boxed{a_{k+T}=a_k\text{ for every }k\ge0
\quad\Longleftrightarrow\quad L(mp)\mid p^2 T.}
$$
In particular **the least period of this sequence is exactly $L(mp)/p^2$**. See [the equivalence and minimality proof](../../proofs/Factors/TorusFiveUniversalRecover.lean). At $m=6$, $p=83$ it suffices to study heights $83+6889k$. The [earlier bounds](adding-a-prime.md) leave two possible sampled periods, $93{,}312$ and $186{,}624$. This reduction leaves the choice open.

### The part of the proof that uses geometry

For $T>0$, say it passes the following test if for every $n\ge1$ coprime to $p$,
$$
\tau(mp,np)=\tau(mp,p\gcd(n,T)).\tag{1}
$$

Passing (1) already implies **$L(m)\mid T$**. Indeed take $q^a$ to be the exact power of a prime $q$ in $m$. Let
$$
K=v_q(L(q^a))+\lceil\log_q(p+1)\rceil-1.
$$
Apply (1) at $n=q^K$. The factor $r=m/q^a$ is coprime to the other moduli, so we can strip it on both sides. The [sharp prime-power threshold](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusLinearThreshold.lean) gives $q^a(p+1)$ on the left. The right side attains this value only if $q^K\mid T$. On the other hand $2r\le p+1$, so the [transfer bound](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusTransfer.lean) gives $v_q(L(m))\le K$. This works at every prime in $m$. See [the divisibility proof](../../proofs/Factors/TorusFiveUniversalBase.lean).

Now write an arbitrary height as $np^i$ with $n$ coprime to $p$. For $i=0$ the maximum is $\tau(m,n)$ by stripping. For $i\ge2$ it is $p\tau(m,n)$ by the labeled product, since $p>2m$. In both cases we can replace $n$ by $\gcd(n,T)$ using the divisibility just proved. For $i=1$ this is exactly (1). Thus all heights reduce to their gcd with $p^2T$, giving the required period. Conversely any such period implies (1) by the [gcd reduction](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusLeast.lean). This proves [the single-layer criterion](../../proofs/Factors/TorusFiveUniversalLayer.lean).

### Why the progression sees every needed value

Write $L(mp)=Dp^2$ where $p\nmid D$ by [the large-prime calculation](../../proofs/Factors/TorusFiveBigProduct.lean). For $n$ coprime to $p$, the value at $np$ depends only on $\gcd(n,D)$. If $T$ is a period on the progression, choose $x\equiv1\pmod p$, $x\equiv n\pmod D$. The equality for $x$ and $x+pT$ gives the same equality for $n$ and $n+pT$. This is the [shift argument](../../proofs/Factors/TorusFiveUniversalProgression.lean).

Set $g=\gcd(n,T)=\gcd(n,pT)$. The number $g$ is coprime to $p$. Some $g+jpT$ with $j\ge0$ is divisible by $n$. The shift argument makes the values at $gp$ and $(g+jpT)p$ equal. Monotonicity under divisibility places the value at $np$ between them. This proves (1). Conversely a period $p^2T$ clearly gives a shift of $T$ steps on the progression. Neither result evaluates the maxima in (1) in general.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
