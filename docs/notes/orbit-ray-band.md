# How many values of the maximum determine its period?

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

This note continues [the unbounded gap](orbit-ray-west.md). All the threshold tests in this note apply to **every** height, except where the progression $p+p^2k$ is explicitly named. The formulas give partial answers to the arithmetic least-period problem. No priority claim is intended.

## A general test for all widths

Fix $m>1$, let $f(n)=\tau(m,n)$ and let $L(m)$ denote the full least period. A cutoff $h$ gives the binary observation $\mathbf1_{\{f(n)\ge h\}}$. A prime $s$ detects this cutoff at $n$ when
$$
f(n)<h\le f(sn).
$$
A positive integer $r$ is a period of the cutoff **if and only if** every such pair $n,s$ satisfies $v_s(n)<v_s(r)$. For the full sequence, use strict increases $f(n)<f(sn)$ in place of cutoff crossings. These are [the cutoff criterion](../../proofs/Orbit/TorusFiveArborOrbitRayBandIff.lean) and [the full criterion](../../proofs/Orbit/TorusFiveArborOrbitRayWitness.lean).

To see necessity, suppose $v_s(n)\ge v_s(r)$. Then $\gcd(sn,r)\mid n$. Some multiple of $sn$ is congruent to $n$ modulo $r$, by the Chinese remainder theorem. The value there is at least $f(sn)$ by monotonicity under divisibility, contradicting [the period of the cutoff](../../proofs/Orbit/TorusFiveArborOrbitRayBand.lean). Conversely take a divisor $u$ of a successful height that is smallest among successful divisors. For every $s\mid u$ prime, the cutoff is detected at $u/s$. The inequalities imply $u\mid r$. Thus success depends only on the gcd with $r$.

For each prime $s\mid L(m)$ a last strict increase exists with $sn\mid L(m)$ and $v_s(n)+1=v_s(L(m))$. Otherwise $L(m)/s$ would still work. One may start with any witness and replace $n$ by $\gcd(n,L(m))$. The smaller argument preserves both values. Therefore [at most one cutoff per distinct prime factor](../../proofs/Orbit/TorusFiveArborOrbitRaySelection.lean) suffices to recover the full period. For instance choose $f(sn)$ from such a witness for each $s$. This is an existence result. Finding the witnesses still requires information about the values of $f$.

A useful sufficient condition has no choice of separate witness for each factor. Let $m$ be squarefree and $P=mn$ a known working period with all prime factors of $n$ dividing $m$. If
$$
f(n)<h\le \min_{s\mid m,\ s\text{ prime}} f(sn),
$$
then [the single cutoff and the full sequence](../../proofs/Orbit/TorusFiveArborOrbitRayCorner.lean) both have least period $P$. The right side needs only one neighboring height per prime. In applications a construction may supply the upper heights, leaving just the common failing height to exclude.

## An arithmetic cutoff that recovers an unbounded missing factor

Use the [arithmetic hypotheses](orbit-ray-west.md) for primes $17\le q<p$ with
$$
m=2qp,\quad t=p+1,\quad R=q^b<t,\quad K=2^{a+1}\ge qt,\quad
A=2^{\lceil\log_2t\rceil},\quad A_q=2^{\lceil\log_2(q+1)\rceil}.
$$
The exact least period is $L=p^2Kq^{b+2}$. The cutoff $2qt$ has [least period](../../proofs/Orbit/TorusFiveArborOrbitRayBandGap.lean) $p^2Aq^{b+2}$. The smaller arithmetic cutoff
$$
\boxed{h=2qR}
$$
[recovers the full period](../../proofs/Orbit/TorusFiveArborOrbitRaySaddleLevel.lean). The ratio $K/A$ exceeds $q/2$.

Indeed set $n=2^a q^{b+1}p=L/m$. The [two-row argument](../../proofs/Orbit/TorusFiveArborOrbitRaySaddle.lean) gives $f(n)<2qR$. The [neighboring values](../../proofs/Orbit/TorusFiveArborOrbitRaySaddleLift.lean) are
$$
f(2n)=2\tau(qp,q^{b+1}p)\ge2qR,\quad
f(qn)=2qt,\quad f(pn)=4qp.
$$
This gives the three cutoff crossings at the same $n$.

On the progression of heights $p+p^2k$, measured in units of $k$, the cutoff $2qR$ has [least period](../../proofs/Orbit/TorusFiveArborOrbitRayBandSeen.lean) $Kq^{b+2}$. The cutoff $2qt$ has [least period](../../proofs/Orbit/TorusFiveArborOrbitRayBandUpper.lean) $Aq^{b+2}$. The latter is the maximum on this progression. The global maximum is $4qp$, reached [exactly at multiples](../../proofs/Orbit/TorusFiveArborOrbitRayBandMaximum.lean) of $2q^2p^2$.

## How much information may be discarded?

Consider the sequence $g_H(n)=\max(H,f(n))$. This records the actual maximum above $H$ and treats all values at or below $H$ alike. Equivalently [it retains every cutoff](../../proofs/Orbit/TorusFiveArborOrbitRayBandClip.lean) strictly above $H$. Put
$$
\alpha=2\tau(qp,q^{b+1}p),\quad
\beta=2q(p+1),\quad\gamma=2p(q+1),\quad\delta=4qp.
$$
Under the same hypotheses as above, the [least period of every such sequence](../../proofs/Orbit/TorusFiveArborOrbitRayBandList.lean) is as follows.

| Range | Least period |
| --- | --- |
| $0\le H<\alpha$ | $p^2Kq^{b+2}$ |
| $\alpha\le H<\beta$ | $p^2Aq^{b+2}$ |
| $\beta\le H<\gamma$ | $p^2 A_q q^2$ |
| $\gamma\le H<\delta$ | $2q^2p^2$ |
| $\delta\le H$ | $1$ |

The location of the first change uses one smaller torus value. We [prove the arithmetic bounds](../../proofs/Orbit/TorusFiveArborOrbitRayBandLoss.lean)
$$
2qR\le\alpha\le\beta-2(t-R).
$$
In particular the lower cutoff $2qR$ needs no evaluation of that smaller torus. It gives the full period even if $\alpha$ is unknown.

### Why the first two ranges have sharp boundaries

At $2n$ the value equals $\alpha$, which is below $\beta$. The same three crossings therefore work at $\alpha$ itself. This proves the first range.

For any cutoff $h>\alpha$ and heights $vp$ with $p\nmid v$, strip factors outside $2,q$ and write $i=v_2(v)$ and $j=v_q(v)$. The [two projections](../../proofs/Orbit/TorusFiveArborOrbitRayBandSides.lean) give the following bounds.

* If $j\le b+1$, the binary projection bounds the maximum by $2\tau(qp,q^{b+1}p)=\alpha$. The cutoff fails.
* If $j\ge b+2$, the $q$-component has capacity for all $2t$ labels. Already at $j=b+2$, the maximum is $q\tau(2p,2^i p)$. Increasing $j$ cannot raise this. The binary value reaches $2t$ once $2^i\ge A$.

Hence [every cutoff above $\alpha$](../../proofs/Orbit/TorusFiveArborOrbitRayBandHigh.lean) has period $p^2 A q^{b+2}$. To pass back to all heights use the [three height cases](../../proofs/Orbit/TorusFiveArborOrbitRayBandRestore.lean) and the old width period $A_q q^2\mid A q^{b+2}$. The cutoff $\beta$ forces this period in full, proving the second range. See also [the visibility equivalence](../../proofs/Orbit/TorusFiveArborOrbitRayBandLast.lean).

### The recursion for one new large prime

For arbitrary $w>1$ and prime $p>2w$, take $w(p+1)\le H<2wp$. Then the periods of the sequence $\max(H,\tau(wp,n))$ are **exactly** $p^2$ times the periods of $\max(\lfloor H/p\rfloor,\tau(w,n))$. This [recursion](../../proofs/Orbit/TorusFiveArborOrbitRayBandRecur.lean) follows from the [two identities](../../proofs/Orbit/TorusFiveArborOrbitRayBandOuter.lean)
$$
p^2\nmid n\implies \tau(wp,n)\le w(p+1),\qquad
\tau(wp,p^2u)=p\tau(w,u).
$$
The first follows by stripping a coprime factor or applying the prime-plane bound. The second uses the large-prime product construction. A height attaining $2wp$ forces any period in this range to be divisible by $p^2$. On multiples of $p^2$ one can divide by $p$ and compare the smaller clipped values. This proves the last three ranges by applying the recursion at $w=2q$ and [then at width $2q$](../../proofs/Orbit/TorusFiveArborOrbitRayBandPairsClip.lean).

## Arbitrarily many cutoffs can miss arbitrarily large factors

For any integers $c,d\ge0$, there is a fixed prime $q\ge17$ and arbitrarily large primes $p>q$ for which the following are true.

* Keeping **every** cutoff at level $\beta-d$ and above gives a least period $T$ with $cT<L(2qp)$.
* One arithmetic cutoff strictly below $\beta-d$ has least period exactly $L(2qp)$.

This [formal theorem](../../proofs/Orbit/TorusFiveArborOrbitRayBandMany.lean) uses [primes above $R+d$](../../proofs/Orbit/TorusFiveArborOrbitRayBandOccur.lean) in the construction of the preceding note. Choose $q>2c$ and use the short interval starting at $R+d$ with relative length $1/(8192q^2)$. For sufficiently large $R$ this still gives $2048q^2(p-R)\le R$, and the arithmetic bound on $\alpha$ shows that all these cutoffs fit above it. The statement says how much information can be lost when censoring low maxima. It does not assert that every integer between consecutive cutoffs occurs as a value of $\tau$.

The [targeted axiom audit](../../checks/targeted/orbit-ray-band-axioms.txt) covers 82 named theorems across 27 incrementally compiled Lean modules. It reports only standard Lean axioms. The earlier conic module for polynomial slices and its direct dependents were also checked again after a local module naming collision was corrected.
