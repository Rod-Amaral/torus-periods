# An unbounded gap between two period tests at width $2qp$

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

This note continues [the linear separation theorem](orbit-ray-step.md). No priority claim is intended. This gives exact formulas on infinite families, leaving the full arithmetic classification open.

## What is compared

The full least period $L(m)$ concerns the sequence $\tau(m,n)$ at **all** heights $n\ge1$. For distinct odd primes $q<p$, consider the **subsequence** $n=p+p^2k$, $k\ge0$. Every such height has exactly one factor of $p$. Define $T$ as the least positive period in $k$ of the binary sequence
$$I(k)=\mathbf{1}\{\tau(2qp,p+p^2 k)=2q(p+1)\}.$$
Equivalently, $p^2T$ is the corresponding height shift within this subsequence. Here $2q(p+1)$ is the upper bound on this subsequence. It is smaller than the global maximum $4qp$. This test differs from finding the first height attaining the global maximum or testing its recurrence.

Lean verifies [the following unbounded gap](../../proofs/Orbit/TorusFiveArborOrbitRayUnbounded.lean). Given any integer $c\ge0$, there exists a prime $q\ge17$ and arbitrarily large prime $p>q$ for which the width is squarefree with exactly three prime factors and
$$L(2qp)>c\,p^2T.$$
For these widths the omitted factor is entirely a power of two. The argument determines both periods explicitly.

## Arithmetic criterion

Put $t=p+1$, $A=2^{\lceil\log_2 t\rceil}$, $R=q^b$ and $K=2^{a+1}$. Suppose
$$q\ge17,\qquad p\ge12q+4,\qquad b\ge1,\qquad R<t,\qquad 2t\le qR,\qquad qt\le K.$$
Define
$$
d=2q(t-R),\quad u=t-d,\quad
j=\left\lfloor \frac{2\max(0,R-u)}{q-2}\right\rfloor,\quad
M=\max(0,2\max(0,u-j)-R).
$$
Assume the following three conditions.

* $129d+257\le p$.
* Either $(2q+1)(d+8q)+4q\le p$ or $129(d+8q)+257\le p$.
* $K/2 < u+(q-1)M$.

Then [the full least period](../../proofs/Orbit/TorusFiveArborOrbitRayPowerLeast.lean) and [the subsequence indicator period](../../proofs/Orbit/TorusFiveArborOrbitRayPowerPeak.lean) are
$$
L(2qp)=p^2Kq^{b+2},\qquad T=Aq^{b+2}.
$$
Thus $L/(p^2T)=K/A>q/2$. For the indicator alone, $2<q$, $p\ge12q+4$, $R<t$ and $2t\le qR$ suffice.

### Why the lower values matter

When $p\nmid n$ and $n>0$, the [exact criterion for the top value](../../proofs/Orbit/TorusFiveArborOrbitRayPowerStrip.lean) on this slice is
$$
\tau(2qp,np)=2qt\quad\Longleftrightarrow\quad Aq^{b+2}\mid n.
$$
Necessity follows by projection. Sufficiency uses the existing construction with enough $q$-power height to mix both binary columns. Taking $n=1+pk$ gives one residue class modulo $Aq^{b+2}$.

The ordinary period divisibility bounds already put $L$ between $p^2Aq^{b+2}$ and $p^2Kq^{b+2}$ under divisibility. A smaller binary exponent would force
$$
\tau(2qp,2^a qR p)=2\tau(qp,qR p)\ge 2qR=2qt-d.
$$
The [last inequality](../../proofs/Orbit/TorusFiveArborOrbitRayMinimum.lean) uses $R$ of the $t$ available plane colors. At this shorter $q$-power height, the prime-plane peak criterion above cannot apply. But [the near-maximum estimate](orbit-ray-step.md) still gives at least $u$ labels shared across all $2q$ columns. The existing [two-row incidence bound](../../proofs/Growth/TorusFiveInkFormula.lean) now gives $2^a\ge u+(q-1)M$, a contradiction. This [forces the missing binary exponent](../../proofs/Orbit/TorusFiveArborOrbitRayPowerJump.lean) and [proves the formula](../../proofs/Orbit/TorusFiveArborOrbitRayPowerFormula.lean).

### Why the arithmetic criterion occurs infinitely often

For any odd prime $q$, at least one of any two adjacent exponents $b,b+1$ satisfies, for some $a$ and $R=q^b$ at the chosen exponent,
$$2^a + R/16 < qR < 2^{a+1} - R/16.$$
Otherwise powers of two $S,U$ would approximate $qR,q^2R$ to within $R/16,qR/16$. Then $S<U$, $S\mid U$ and $|qS-U|<S$. This would make $q$ a power of two. See [the dyadic gap proof](../../proofs/Orbit/TorusFiveArborOrbitRayPowerGap.lean).

For fixed $q\ge17$ and all sufficiently large $R$, [mathlib's weak prime number theorem](../../proofs/Orbit/TorusFiveArborOrbitRaySmallPrime.lean) supplies a prime $p$ with
$$R<p,\qquad 2048q^2(p-R)\le R.$$
Then $2048q\le R$, $512qd\le R$, $qt\le qR+d$ and
$$qR\le u+(q-1)M+4qd.$$
These [elementary estimates](../../proofs/Orbit/TorusFiveArborOrbitRayPowerSmall.lean) and the dyadic gap [give all the criterion's hypotheses](../../proofs/Orbit/TorusFiveArborOrbitRayPowerWitness.lean). Taking $q>2c$ [gives the claimed ratio](../../proofs/Orbit/TorusFiveArborOrbitRayThreePrimes.lean). This argument has no conjectural prime-gap assumption.

## Checked examples

[Lean verifies](../../proofs/Orbit/TorusFiveArborOrbitRayPowerExample.lean) the following values. Both examples have $b=4$ and use the arithmetic criterion directly.

| $q$ | $p$ | width | $T$ | $L$ | $L/(p^2 T)$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 17 | 83,537 | 2,840,258 | 3,163,759,443,968 | 353,249,199,743,949,521,027,072 | 16 |
| 19 | 130,337 | 4,952,806 | 6,166,397,714,432 | 3,352,099,886,504,363,589,369,856 | 32 |

The [targeted axiom audit](../../checks/targeted/orbit-ray-west-axioms.txt) covers 30 named theorems across thirteen incrementally compiled Lean modules. It reports only standard Lean axioms.
