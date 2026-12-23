# The size of the least period at a typical width

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $L(m)$ denote the least period in height of the toroidal no-three-in-line maximum at width $m>1$. Let $E(m)$ be the smallest integer $j\ge0$ for which some period is at most $m^j$. Equivalently, $E(m)=\lceil\log_m L(m)\rceil$. For the proof use
$$
H(m)=\lfloor\log_{32}\lfloor\log_2 m\rfloor\rfloor,\qquad
B(t)=2^{32^t}.
$$
Thus $H(m)$ is the index of the interval $B(t)\le m<B(t+1)$ containing $m$. See [the definitions and period equivalence](../../proofs/Factors/TorusFiveScaleIndex.lean).

**Two-sided estimate.** For each integer $D\ge2$ and $N\ge B(130D)$, all but at most $9N/D$ of the widths in $[2,N]$ satisfy
$$
\boxed{\quad \frac{H(m)}{130D}<E(m)\le128H(m)+262.\quad}
$$
This is [the theorem band](../../proofs/Factors/TorusFiveScaleBand.lean). It gives bounds proportional to $\log\log m$ at any desired fixed tolerance for the fraction of exceptions. The lower constant depends on this tolerance. The size requirement on $N$ makes these estimates unsuitable for numerical predictions at modest widths.

**A consequence in natural density.** For each positive integer $k$ the proportion of exceptions to
$$
H(m)^k<E(m)^{k+1},\qquad E(m)^k<H(m)^{k+1}
$$
tends to zero. [Lean checks this integer statement](../../proofs/Factors/TorusFiveScaleFinal.lean) with all quantifiers, including the tolerance. Taking logarithms gives the informal real-variable corollary
$$
\frac{\log E(m)}{\log\log\log m}\longrightarrow 1
\quad\text{in natural density}.
$$
Indeed, for large $m$ the ratio $\log E(m)/\log H(m)$ is between $k/(k+1)$ and $(k+1)/k$ off the exceptional set, and $\log H(m)=\log\log\log m+O(1)$. This leaves open the behavior of $E(m)/\log\log m$ at finer scales and the simple exact formula problem.

## Uniform estimates for prime divisors

We refine [the proof for fixed powers](typical-widths.md), which gives the geometric input and references including Henriksson, Misiak et al., Hardy–Ramanujan and Turán. Let $S$ be a set of primes up to $N$. Put $f(m)=\#\{q\in S:q\mid m\}$ and $M=\sum_{q\in S}\lfloor N/q\rfloor$. For arbitrary $N>0$ the joint count for distinct primes is $\lfloor N/(pq)\rfloor$. Replacing $N/p$ by $\lfloor N/p\rfloor+1$ and using $|S|\le M$ and $|S|\le N$ gives [the second-moment bound](../../proofs/Factors/TorusFiveScaleVariance.lean)
$$
N\sum_{m\le N} f(m)^2 \le M^2+4NM .
$$
The diagonal contributes $NM$. The off-diagonal terms are at most $(M+|S|)^2$. Subtracting the squared mean now gives [two tail estimates](../../proofs/Factors/TorusFiveScaleTails.lean). For $r>0$,
$$
M\ge4rN\implies M\#\{m\le N:f(m)<r\}\le8N^2,
$$
$$
M\le rN\implies r\#\{m\le N:f(m)\ge2r\}\le4N.
$$

For a block $y<p\le y^{32}=X$ with integer $y\ge2$, its mass at $X$ is at least $X/2$ by the factorial argument in the preceding note. It is also at most $32X$ since
$$
y^{\sum_p\lfloor X/p\rfloor}
 \le\prod_p p^{\lfloor X/p\rfloor}\le X!\le y^{32X}.
$$
A mass at $U$ is bounded by $2U/V$ times the mass at $V$ whenever every prime being counted is at most $V$, since then $\lfloor V/p\rfloor\ge V/(2p)$. Consequently each complete block contributes at least $N/4$ at $N$, and any block contributes at most $64N$. See the [lower](../../proofs/Factors/TorusFiveScaleBlocks.lean) and [upper](../../proofs/Factors/TorusFiveScaleRange.lean) block estimates.

## The lower estimate

Take positive $K$, $D\ge2$, and $N\ge B(130KD)$. Use $128KD$ blocks beginning at $D$, ending at $Y=D^{32^{128KD}}$. Then
$$
D^2\le N,\qquad (12(D+Y)+4)^{8KD}\le N
$$
by [the power estimates](../../proofs/Factors/TorusFiveScalePowers.lean). At $r=8KD$ the mass is at least $4rN$. The lower tail loses at most $N/D$ widths. The large-square exception loses another $N/D$. As in [the fixed-power argument](typical-widths.md), the remaining widths with $L(m)\le m^K$ all have prime factors satisfying $p^r\le N^K$ and thus number at most $2N/D$. In total
$$
D\#\{2\le m\le N:E(m)\le K\}\le4N .
$$
See [the uniform lower bound](../../proofs/Factors/TorusFiveScaleLower.lean).

## The upper estimate

At every width $m>1$,
$$
L(m)\le m^{\omega(m)+2}
$$
where $\omega$ counts distinct prime factors. Indeed the [period construction](https://github.com/Rod-Amaral/torus-periods/tree/v1.4.0) gives each prime $p^a\parallel m$ a factor at most $m(p^a)^2$, by $p^{\lceil\log_p(2m/p^a)\rceil-1}<2m/p^a$ and $p\ge2$. Multiply over all primes.

If $N\le B(t)$ then the mass of all primes up to $N$ is at most $R(t)N$, where $R(t)=64t+2$. Use the blocks starting at 2 and allow separately for 2 itself. The upper tail gives
$$
R(t)\#\{2\le m\le N:E(m)>2R(t)+2\}\le4N .
$$
See [both upper bounds](../../proofs/Factors/TorusFiveScaleUpper.lean).

## Passing from the sample to an individual width

Set $t=H(N)$ and $K=\lfloor t/(130D)\rfloor$. Then $K\ge1$. Apply the lower estimate at $K$ and the upper estimate at $t+1$, for a combined loss at most $8N/D$. Drop the widths with $m^2<N$ at cost at most $N/D$. The remaining widths satisfy $H(m)\le t\le H(m)+1$. This gives the stated two-sided estimate. For the consequence in density, take $D$ arbitrarily large, then drop the finite initial segment with $H(m)<(130D+391)^{k+1}$. On the remainder both power inequalities follow.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
