# Removing exceptional primes from a family of period bounds

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Local research after v1.5.0.

Let $L(m)$ denote the full least period in height of the maximum cap size at width $m$. Set $c_q(x)=\lceil\log_q x\rceil$ and $E_{q,a}=v_q(L(q^a))$.

## Result

Let $r=u^i v^j$ with primes $u<v$, $i,j\ge1$ and $u^i<v$. In particular **every product of two distinct primes** qualifies. Fix **any** prime $q$ coprime to $r$. Set $B=8192r^2(r+1)$. There are arbitrarily large $k$ such that, for every $A\ge1$ and prime $p$ with
$$
0<r(p+1)-q^{k+1}\le\frac{q^{k+1}}{Bq^A},
$$
we have $2rq^A<p$ and simultaneously for $1\le a\le A$
$$
v_q(L(rq^ap))\le E_{q,a}+k,\qquad
qL(rq^ap)\mid U(rq^a,p).
$$
Here $U$ is the product upper bound in [the earlier work](orbit-ray-orbit.md). If $q>r$, the prime exponent is **exact**,
$$
v_q(L(rq^ap))=E_{q,a}+k,\qquad
c_q(p+1)=k+1,\qquad c_q(r(p+1))=k+2.
$$
For $a=1$ in this exact range we obtain $v_q(L(rqp))=k+2$. The [interval theorem](../../proofs/Orbit/TorusFiveArborOrbitRayQuotaMain.lean) and [prime-power pair corollary](../../proofs/Orbit/TorusFiveArborOrbitRayQuotaPair.lean) have no exceptional primes. For a fixed $A$ the qualifying intervals contain arbitrarily many primes. [Lean also gives](../../proofs/Orbit/TorusFiveArborOrbitRayQuotaAll.lean) a version fixing the same $k$ for arbitrarily large sets of primes $p$.

The [previous result for arbitrary $r$](orbit-ray-orbit.md) allowed finitely many exceptional primes $q>r$. For $q\le r$ the new result gives a strict upper bound. The lower bound need not match.

## More general cofactors

Write $r=mv^j$, $2\le m<v$, where $v$ is prime. For each prime $\ell\mid m$ let $P_\ell$ be the product of the full prime powers of $m$ at primes below $\ell$. The same result holds under the following arithmetic condition. For each $\ell\mid m$ there exists an integer $e\ge0$ such that
$$
P_\ell\ell^e<r<\ell^{e+1}.
$$
When $m=u^i$, take $e=\lfloor\log_u r\rfloor$. For a general $m$ with $P_\ell<\ell$ for each $\ell\mid m$, [there are arbitrarily large primes $v$](../../proofs/Orbit/TorusFiveArborOrbitRayQuotaMore.lean) satisfying the condition with $j=1$. Hence examples without exceptional $q$ exist with arbitrarily many distinct prime factors in $r$.

## Why the estimate works

Take $q^{k+1}$ close to powers of every prime dividing $r$ by [simultaneous approximation](../../proofs/Orbit/TorusFiveArborOrbitRayGrovePair.lean). Write $t=p+1$, $d=rt-q^{k+1}$ and $X=t+q^A d$. The [general transfer argument](orbit-ray-castle.md) only needs a height forced by every cap within $d$ of $rt$ on the $rp$ component, supporting $X$ labels at width $r$.

On the factors dividing $m$, the strict arithmetic condition leaves a fractional reserve. At the final prime $v$, the available label count $Z$ is close to $mX$, possibly just below it. Assign $w=\max(0,mX-Z)$ of the $X$ labels to use the $v^j$ factor first and use $m$ first for the rest. The cost on $v^j$ is then $(X-w)m+w\le Z$. The cost on $m$ is $X-w+w v^j$. The [mixing inequality](../../proofs/Orbit/TorusFiveArborOrbitRayQuotaMix.lean) bounds it by $(1+1/(4r))X$, within the earlier factors' reserve. [Combining](../../proofs/Orbit/TorusFiveArborOrbitRayQuotaTail.lean) the two allocations resolves the equality obstruction at the last factor.

Ten modules passed incremental Lean checks. The [targeted axiom audit](../../checks/targeted/orbit-ray-quota-axioms.txt) covers 23 named theorems with only standard Lean axioms.
