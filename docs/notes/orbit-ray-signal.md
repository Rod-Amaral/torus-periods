# One local yes-or-no test preserves all periods

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

This note continues [the arithmetic cutoff results](orbit-ray-carry.md). These results apply to the entire sequence of positive heights for every fixed width $m>1$. They leave the arithmetic formula in terms of the prime factors alone open. No priority claim is intended.

## A test at the original width

Write $f(n)=\tau(m,n)$ and $R=\operatorname{rad}(m)=\prod_{q\mid m}q$, where all such products range over distinct primes. Keep a single bit at each positive height.

$$
J_m(n)=\mathbf{1}\{\text{for every prime }q\mid m,\ f(n)<f(nq)\}.
$$

The [complete set of periods](../../proofs/Orbit/TorusFiveArborOrbitRaySignalReturns.lean) of $J_m$ is exactly the set of periods of $f$. Moreover, if $U$ is any working period all of whose prime factors divide $m$, the [exact least period](../../proofs/Orbit/TorusFiveArborOrbitRaySignalFront.lean) satisfies

$$
\boxed{L(m)=R\operatorname{lcm}\{d\mid U/R: J_m(d)=1\}.}
$$

The explicit known period of the project is one possible $U$. The set inside the lcm is the same for every such $U$. Thus one can use any stronger supported period bound already established. Every tested height and every immediate neighbor $dq$ divides $U$.

One consequence gives a single-height certificate. Suppose $d$ is supported on the prime factors of $m$ and $dR$ is a working period. If $J_m(d)=1$, then $L(m)=dR$. In fact it suffices to show that at $d$ all the primary projection bounds below are strict. This form may need fewer computations of maxima.

## Primary projections

For $q\mid m$ put $Q=q^{v_q(m)}$ and $r=m/Q$. Projection gives

$$
f(n)\le Q\tau(r,n).
$$

For width one the internal uniform convention is $\tau(1,n)=2$. In particular the convention at the one-point torus is auxiliary. Every final period assertion has $m>1$ and concerns actual point sets.

Say $n$ is saturated if equality holds for at least one of these projections. The [saturation bit](../../proofs/Orbit/TorusFiveArborOrbitRaySignalExact.lean) has exactly the full periods.

One direction follows from [restriction of full periods](../../proofs/Orbit/TorusFiveArborOrbitRaySignalBase.lean) to coprime width factors. For the other, suppose $T$ preserves saturation. At height $n$ coprime to $v$ and width $rv$ with $\gcd(r,v)=1$, the saturation bit equals that at width $r$. Indeed, a prime $q$ of equality must [divide the height](../../proofs/Orbit/TorusFiveArborOrbitRaySignal.lean). Replace $n$ by a representative simultaneously congruent modulo the known period at width $r$ and equal to one modulo $v$. The same replacement after a shift $Tv$ allows [descent to width $r$](../../proofs/Orbit/TorusFiveArborOrbitRaySignalDown.lean). By induction $Tv$ is a full period there, and the factor $v$ can be canceled since it shares no primes with the least period at width $r$.

Thus every primary projection bound $Q\tau(r,n)$ has period $T$. To test amplification at $q$, let $n=sq^{v_q(T)}$ with $s$ a divisor of the known width-$r$ period. A [Chinese remainder argument](../../proofs/Orbit/TorusFiveArborOrbitRaySignalReturn.lean) supplies a height $y=n+kT$ divisible by $sq^b$ for arbitrarily large $b$. At $y$ amplification attains the $q$-projection bound. Consequently $n$ is saturated too. The particular bound attained at $n$ also bounds $f(y)$ by $f(n)$, since that bound has period $T$. This forces [equality for $q$ at $n$](../../proofs/Orbit/TorusFiveArborOrbitRaySignalTransfer.lean). The amplification criterion now proves $T$ is a full period.

## The finite set behind the formula

Let $E(m)$ contain all positive unsaturated heights whose prime divisors divide $m$. Whenever $T$ is a full period and $q\mid m$, [amplification shows](../../proofs/Orbit/TorusFiveArborOrbitRaySignalMissing.lean) that $v_q(n)\ge v_q(T)$ implies saturation. It follows that every $d\in E(m)$ satisfies $dR\mid T$. This makes $E(m)$ finite and [independent of the choice of working period](../../proofs/Orbit/TorusFiveArborOrbitRaySignalCanonical.lean).

Conversely, suppose $T>0$ and $dR\mid T$ for each $d\in E(m)$. Fix a supported working period $U$. Saturation at $n$ depends only on $\gcd(n,U)$ by the projection formulas. If $n$ is unsaturated, write $d=\gcd(n,U)$. Then $dR\mid T$. For any positive $y\equiv n\bmod T$, $d\mid\gcd(y,U)$. If this gcd were strictly larger, some prime $q\mid m$ would give $dq\mid\gcd(y,U)$. Since $dq\mid T$, we would have $dq\mid n$ too, a contradiction. This [proves preservation of saturation](../../proofs/Orbit/TorusFiveArborOrbitRaySignalCriterion.lean), hence the full period property. In particular

$$
L(m)=R\operatorname{lcm} E(m).
$$

The [Lean proof of the identity](../../proofs/Orbit/TorusFiveArborOrbitRaySignalLoss.lean) uses the product of the distinct primes of $m$ directly.

## Why immediate increases suffice

Call $n$ a boundary height if it is unsaturated and $nq$ is saturated for every prime $q\mid m$. Every element of $E(m)$ divides such a height in $E(m)$, by choosing a largest exceptional multiple. At a boundary height, each successor $nq$ reaches some projection bound. All those bounds are nondecreasing under divisibility, and all are strictly above $f(n)$ at $n$. Therefore [all immediate increases are strict](../../proofs/Orbit/TorusFiveArborOrbitRaySignalRises.lean). Conversely $J_m(n)=1$ prevents saturation because equality for $q$ would persist on multiplying the height by $q$. The lcm is consequently unchanged when $E(m)$ is restricted to $J_m(n)=1$.

Any shift preserving $J_m$ is forced to have $v_q(T)>v_q(n)$ for every boundary height and every prime $q\mid m$. Otherwise a shift by a multiple of $T$ could take $n$ to a height divisible by an arbitrarily high power of $q$. Such a height is saturated and fails the test. This proves [the one-bit period equivalence](../../proofs/Orbit/TorusFiveArborOrbitRaySignalReturns.lean). The same proof applies to the indicator of boundary heights themselves.

For fixed arithmetic cutoffs there is an additional [sufficiency criterion](../../proofs/Orbit/TorusFiveArborOrbitRaySignalEnough.lean). A set of cutoffs recovers all periods if for each supported boundary height $d$ it contains some $h$ with

$$
f(d)<h\le\min_{q\mid m} f(dq).
$$

The [initial audit](../../checks/targeted/orbit-ray-signal-axioms.txt) covers 19 named theorems across six incrementally compiled Lean modules. The [follow-up audit](../../checks/targeted/orbit-ray-loss-axioms.txt) covers 40 more across nine modules. Both report only standard Lean axioms.
