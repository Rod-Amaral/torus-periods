# Choosing between the two remaining periods at width $6p$

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Local research after v1.5.0.

Write $L(m)$ for the least period of the full sequence $\tau(m,n)$ at heights $n\ge1$. Let $p$ be prime, $t=p+1$, $A=2^{\lceil\log_2t\rceil}$, $B=3^{\lceil\log_3t\rceil}$ and $D=3AB$.

## Exact formula in a transition interval

Suppose
$$
129\max(0,3t-2A-1)+257\le p
$$
and either $A+2B<4t$ or $9A+13B<30t$. Then
$$
\boxed{L(6p)=6Dp^2=18ABp^2.}
$$

The [six-column criterion](mosaic.md) and its [strengthening](lock.md) leave two possibilities, $6Dp^2$ and $12Dp^2$. The earlier sufficient condition for the first value required $2A\ge3t$. [Lean proves](../../proofs/Orbit/TorusFiveArborOrbitRaySpringMany.lean) that arbitrarily large prime $p$ satisfy the new test with $2A<3t$.

[Two checked instances](../../proofs/Orbit/TorusFiveArborOrbitRaySpringExamples.lean) are

| $p$ | $A$ | $B$ | $3t-2A$ | Width | Full least period |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 683 | 1,024 | 729 | 4 | 4,098 | 6,268,179,105,792 |
| 5,471 | 8,192 | 6,561 | 32 | 32,826 | 28,957,823,454,560,256 |

## Reason

Let $d=\max(0,3t-2A-1)$. Each inequality excluding the smallest height $Dp$ implies $B\le2t$. If $s>0$ is coprime to $2p$ and $\tau(3p,sp)\ge3t-d$, [the near-maximum estimate](orbit-ray-step.md) gives at least $t-d$ common plane labels. Since $B/3<t-d$, the three-column label theorem forces $3B\mid s$. This is precisely the condition on near maxima in [the general transfer theorem](orbit-ray-castle.md).

At smaller values of $\tau(3p,sp)$ at most $2A$ labels are needed for binary amplification. At the forced heights, the [six-column construction](six-prime.md) already gives $\tau(6p,2Dp)=6t$. Together these facts [prove](../../proofs/Orbit/TorusFiveArborOrbitRaySpring.lean) $v_2(L(6p))\le\lceil\log_2t\rceil+1$. The [last step](../../proofs/Orbit/TorusFiveArborOrbitRaySpringExact.lean) excludes $12Dp^2$ using its extra power of two. This determines the period over **all** heights. The period of the top-value indicator on the subsequence $p+p^2k$ was already $6D$ in $k$ under the six-column criterion.

## Infinitely many such primes

Apply [power approximation](../../proofs/Orbit/TorusFiveArborOrbitRayBlendPower.lean) to find $a,b$ with $3^b$ arbitrarily large and
$$
1.05\cdot 2^{a+1}\le3^{b+1}\le1.10\cdot2^{a+1}.
$$
With $x=\lfloor2^{a+1}/3\rfloor$ sufficiently large, [the weak prime number theorem in mathlib](../../proofs/Orbit/TorusFiveArborOrbitRaySmallPrime.lean) supplies a prime $x<p\le x+x/3072$. [Direct estimates](../../proofs/Orbit/TorusFiveArborOrbitRaySpringInterval.lean) show that $A=2^a$, $B=3^b$, $2A<3t$, $A+2B<4t$ and $129d+257\le p$.

Five modules passed targeted incremental Lean checks. The [axiom audit](../../checks/targeted/orbit-ray-spring-axioms.txt) covers twelve named theorems and reports only standard Lean axioms.
