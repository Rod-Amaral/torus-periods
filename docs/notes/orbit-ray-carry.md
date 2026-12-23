# Arithmetic cutoffs for the least period

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

This note continues [the general cutoff criterion](orbit-ray-band.md). Throughout, a cutoff $h$ observes the truth value of $\tau(m,n)\ge h$ at every positive height $n$. The goal is to preserve the full set of periods. The special progression $p+p^2k$ from [an earlier note](orbit-ray-west.md) is a separate question.

## A fixed list for each width

Take $m>1$. For each prime $q\mid m$ write $Q=q^{v_q(m)}$, $R=m/Q$ and $E_q=v_q(L(Q))$. A positive integer $T$ is a full period if and only if it preserves the following cutoffs for every $q$.

* $2Q$
* $Qu$ for integers $q<u\le2R$

The [Lean theorem](../../proofs/Orbit/TorusFiveArborOrbitRayBandTests.lean) only needs arithmetic to specify the list. Determining the periods of these binary observations still needs information about the torus maxima.

The proof uses the primary amplification criterion. First the [cutoff at $2Q$](../../proofs/Orbit/TorusFiveArborOrbitRayBandUnit.lean) forces $v_q(T)\ge E_q$ by restricting to powers of $q$. Write $v_q(T)=E_q+k$. Given an auxiliary maximum $u=\tau(R,s)$ with $q\nmid s$, the ordinary product construction works whenever $u\le q^{k+1}$. Above that bound, the [cutoff at $Qu$](../../proofs/Orbit/TorusFiveArborOrbitRayBandCarry.lean) succeeds at $sq^b$ for large $b$. Since it has period $T$, it also succeeds at $sq^{E_q+k}$. This proves amplification exactly at the requested exponent.

In particular, when a lower bound $v_q(T)\ge E_q+f(q)$ is known one may omit every $Qu$ with $u\le q^{f(q)+1}$. Observing only $\max(H,\tau(m,n))$ also suffices under the same lower bounds if $H<Q(q^{f(q)+1}+1)$ for every prime $q\mid m$. Without any prior lower bound, $H<\min_{q\mid m}2Q$ suffices.

## Adding a large prime

Fix $m>1$ and prime $p>2m$. Assume that each prime $q\mid m$ meets the linear range of the existing mixed theorem, meaning $p\ge17$ if $q=2$ or $p\ge12q+4$ for the odd primes. Put $t=p+1$. Then a shift preserves the full sequence at width $mp$ if and only if it preserves the following [shorter arithmetic list](../../proofs/Orbit/TorusFiveArborOrbitRayBandFilter.lean).

* $mt$
* $Qu$ for each prime $q\mid m$ and integer $q^{\lceil\log_q t\rceil}<u\le Rt$

The first cutoff alone forces $p^2\mid T$ and $v_q(T)\ge E_q+\lceil\log_q t\rceil-1$ for every old prime. Indeed, some height $np$ with $p\nmid n$ [attains $mt$](../../proofs/Orbit/TorusFiveArborOrbitRayBandPeakAny.lean). Moving that witness using the cutoff period and then projecting down to width $Qp$ gives [the old-prime lower bound](../../proofs/Orbit/TorusFiveArborOrbitRayBandForce.lean). The height $pL(m)$ fails this cutoff since $2qR\le2m<p$, whereas $p^2L(m)$ succeeds. This [forces $p^2$](../../proofs/Orbit/TorusFiveArborOrbitRayBandBaseAny.lean).

It remains to check amplification for the old primes. Heights coprime to $p$ use the old construction. Heights divisible by $p^2$ permit the new prime to be added last by a product construction. At heights divisible by $p$ just once, the auxiliary maximum is at most $Rt$. The ordinary label construction handles all values up to $q^{\lceil\log_q t\rceil}$, leaving exactly the displayed range of [additional tests](../../proofs/Orbit/TorusFiveArborOrbitRayBandParts.lean).

As an immediate consequence, the sequence $\max(2p+1,\tau(mp,n))$ still has exactly the full periods. More generally one can replace $2p+1$ by any $H<mt$ satisfying $H<Q(q^{\lceil\log_q t\rceil}+1)$ for every $q\mid m$.

The [targeted axiom audit](../../checks/targeted/orbit-ray-carry-axioms.txt) covers 23 named theorems across nine incrementally compiled Lean modules. It reports only standard Lean axioms. No priority claim is intended.
