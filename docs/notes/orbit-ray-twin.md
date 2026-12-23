# A constant normalized period across a change in ternary height

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Local research after v1.5.0.

Let $p$ be prime, $t=p+1$, $A=2^{\lceil\log_2t\rceil}$, $R=3^b$. Write $L(6p)$ for the least period over **all** heights. Write $T(p)$ for the least period in $k\ge0$ of the indicator of $\tau(6p,p+p^2k)=6t$. This indicator concerns the subsequence with exactly one factor of $p$. Its target is smaller than the global maximum $12p$.

## The interval theorem

For any positive integer $N$, [Lean proves](../../proofs/Orbit/TorusFiveArborOrbitRayTwinBands.lean) there are two ordered sets of primes $I,J$ of cardinality $N$ each, all larger than $N$, and a positive integer $C$ such that

* $L(6p)=2Cp^2$ for every prime from the first prime of $I$ through the last prime of $J$.
* $T(p)=2C$ for $p\in I$ and $T(p)=C$ for $p\in J$.

Thus the normalized full period stays fixed where the period of the peak indicator halves. For any prescribed $N$ this happens within an interval of relative length less than $0.001$. Specifically one can take $C=9\cdot2^aR$ where $2^{a+1}$ and $3R$ are within a factor $1+1/8192$ in either direction. For **every** prime $p$ within a factor $1+1/2048$ of that $R\ge8192$, [the formula](../../proofs/Orbit/TorusFiveArborOrbitRayTwinInterval.lean) is
$$
L(6p)=18\cdot2^aR\,p^2,\qquad
T(p)=\begin{cases}18\cdot2^aR & t\le R,\\ 9\cdot2^aR & t>R.\end{cases}
$$
In this interval $A=2^a$. [The two prime sets](../../proofs/Orbit/TorusFiveArborOrbitRayTwinBlocks.lean) can be chosen so $2A<3t$ throughout $J$, where the older binary bound left the extra factor of two unresolved. Arbitrarily large powers satisfying the approximation follow from the finite pigeonhole argument in [matching](../../proofs/Orbit/TorusFiveArborOrbitRayGrovePair.lean). [The prime count](../../proofs/Orbit/TorusFiveArborOrbitRayTwinShort.lean) follows by iterating the weak prime number theorem in mathlib.

## A more general arithmetic criterion

Let
$$
d=\max(0,3t-2A-1),\qquad h=2\left\lceil10\max(0,t-R)/7\right\rceil.
$$
The same two formulas, substituting $A$ for $2^a$, [hold whenever](../../proofs/Orbit/TorusFiveArborOrbitRayTwinStable.lean)
$$
129d+257\le p,\qquad129h+257\le p,\qquad A+2R<4(t-h).
$$
For $t\le R$ this is [the earlier extension](orbit-ray-spring.md). For $t>R$, the next power of three above $t$ is $3R\ge2t$. The previous lower bound from [near-maximal six-column caps](orbit-ray-step.md) requires an extra binary factor even though [the peak indicator](six-prime.md) misses it. The new upper bound now matches it also when $2A<3t$.

## Amplifying a partial packing

The key new construction works with an arbitrary cofactor. For $r,s>0$, $\gcd(6,rs)=1$, put $t=\tau(r,s)$ and
$$
M=\min(3t,\lfloor(11t+10R)/7\rfloor).
$$
If $3t\le10R$ and $2t\le 2^j$, then [the transfer inequality](../../proofs/Orbit/TorusFiveArborOrbitRayTwinPack.lean) is
$$
\tau(6r,2^j\cdot3R\,s)\ge 2M.
$$

Here $M$ is [the optimal three-column color count](orbit-ray.md) in this range. A separate binary height for every entry would generally require $M$ heights. The construction needs only two per color.

* In an optimal ternary packing, triple colors each occupy their own prefix. Replace each by [the six-cell pattern](six-prime.md) using two binary heights.
* The remaining colors occur in pairs. Give each entry in each pair its own binary height. Repeat that entry once on each binary side at its assigned height. Collinearity with the two copies forces that same height, ruling out a third entry. Otherwise the projected indices remain distinct, so the ternary pair rule applies. This works even for [the ten-pair tile](../../proofs/Orbit/TorusFiveArborOrbitRayTwinPairs.lean).
* The [recursive combination](../../proofs/Orbit/TorusFiveArborOrbitRayTwinJoin.lean) inserts one low ternary digit per level. Two entries of one color at different ternary columns force the third to share the low digit. When their ternary columns coincide, their binary sides differ and their binary heights coincide. That forces the same color on the third entry. One then uses a different pair of ternary columns if needed. [Distributing the colors](../../proofs/Orbit/TorusFiveArborOrbitRayTwinMake.lean) gives exactly $2M$ entries.

For $r=s=p$, the [near-maximum bound](../../proofs/Orbit/TorusFiveArborOrbitRayDirectTrit.lean) gives a matching upper bound on the ternary component whenever it reaches $3t-d$, provided $129d+257\le p$. Thus any such height can be [amplified by two](../../proofs/Orbit/TorusFiveArborOrbitRayTwinGain.lean) at binary height $2A$. Smaller values need at most $2A$ ordinary labels. [Applying the general exponent test](../../proofs/Orbit/TorusFiveArborOrbitRayTwinWindow.lean) now gives
$$
v_2(L(6p))\le\lceil\log_2 t\rceil+1
\quad\text{whenever}\quad129\max(0,3t-2A-1)+257\le p
$$
with no restriction on the ternary power. This removes the hypothesis $3^{\lceil\log_3t\rceil}\le 2t$ from the earlier argument.

Fourteen modules passed targeted incremental Lean checks. The [axiom audit](../../checks/targeted/orbit-ray-twin-axioms.txt) covers 27 named theorems and reports only standard Lean axioms.
