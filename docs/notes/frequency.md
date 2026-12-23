# How often the three-prime formulas apply

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $L(m)$ be the least period from height one of the no-three-in-line maximum on tori of width $m$. Let $\pi(X)$ count the primes through $X$. Fix $q=3$ or a prime $q\ge89$. For each prime $p$, put
$$
t=p+1,\qquad A=2^{\lceil\log_2 t\rceil},\qquad B=q^{\lceil\log_q t\rceil},\qquad K=2^{\lceil\log_2(qt)\rceil}.
$$

## Statement

Let $C_q(X)$ count the primes $p\le X$ passing the appropriate test in the table.

| Fixed prime | Test on $p$ | Least period $L(2qp)$ | Eventual bound |
| --- | --- | --- | --- |
| $q=3$ | $p\ge41$, $A+13B<15t$, $3t\le 2A$ | $18ABp^2$ | $\pi(X)\le31\,104\,C_3(X)$ |
| $q\ge89$ | $p\ge12q+4$, $K/2+(q+8)(B-t)<qt$ | $Kq^2Bp^2$ | $\pi(X)\le64q\,C_q(X)$ |

The [period statements](../../proofs/Growth/TorusFiveBandDensity.lean) include divisibility of every period. The last column holds for all sufficiently large $X$ for each fixed $q$. Thus each formula covers a positive lower proportion of the primes. [Lean also proves unboundedness](../../proofs/Growth/TorusFiveBandInfinite.lean), so each row gives infinitely many widths even with $q$ held fixed. The proof does not give a practical starting cutoff or an exact limiting proportion. The denominator here counts primes $p$, and the widths considered are $2qp$.

## 1. Finding long intervals inside the tests

For $q\ge89$, take $n=q^b$ with $b\ge2$ and let $D$ be the greatest power of two at most $qn$. If $5D\le4qn$, use the interval
$$
0.97n < p \le 0.99n.
$$
Here $q(p+1)\le 2D$ and $D+(q+8)(n-p-1)<q(p+1)$. Otherwise use
$$
0.77n < p \le 0.79n.
$$
Here $q(p+1)\le D$ and $D/2+(q+8)(n-p-1)<q(p+1)$. Both give the [larger-prime formula](ridge.md). See the [two intervals](../../proofs/Growth/TorusFiveRidgeSpan.lean).

At $q=3$, for every $b$ one can find $j\in\{0,1,2,3,4\}$ so that $n=3^{b+j}$ has a power of two $A$ between $1.5n$ and $1.8n$. Indeed let $R$ be the largest power of two at most $3^b$. According to where $R/3^b$ falls, try $(j,A/R)$ equal to $(4,256),(1,8),(3,64),(0,2),(2,16)$ in order. Their intervals cover $[1/2,1]$. For any prime $0.99n<p\le n$ with $b\ge4$ we have $p<n$ since $n$ is composite. This $A$ is the least power of two at least $p+1$. The conditions of the [width-$6p$ formula](fair.md) follow. See [both tests](../../proofs/Growth/TorusFiveBandRange.lean).

## 2. Counting primes

We use the formal prime number theorem in [mathlib at the project's pinned revision](https://github.com/leanprover-community/mathlib4/blob/b19a33db3379b26e9dd8e640ee93c4f0548fca0a/Mathlib/NumberTheory/LSeries/WeakPNT.lean). Write $\theta(u)=\sum_{p\le u}\log p$ with the sum over primes. For all sufficiently large $u$,
$$
0.999u\le \theta(u)\le 1.001u,\qquad \pi(u)\log u\le1.01u .
$$
Take an interval $(dn/100,(d+c)n/100]$ with $d\ge50$, $c\ge1$ and $d+c\le100$. If $n$ is sufficiently large, the difference between $\theta$ at its ends is at least $0.008cn$. Every prime counted contributes at most $\log X$ when $n\le X$. Thus for $n\le X\le D'n$, if a set of primes $S$ contains the primes in the interval, then
$$
c\pi(X)\le128D'|S| .
$$
See [the weights](../../proofs/Growth/TorusFiveBandWeights.lean) and [the uniform count](../../proofs/Growth/TorusFiveBandMany.lean).

For $q\ge89$, choose the greatest $q$-power at most $X$ and take $D'=q,c=2$. For three, take $b=\lfloor\log_3 X\rfloor-4$ and choose $j$ as above. Then $n=3^{b+j}\le X<243n$. Take $D'=243,c=1$. This gives the two constants in the table.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
