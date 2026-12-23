# Restoring discarded points by looking ahead

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

The [common arc theorem](gap.md) extends to **every positive multiplier** $m$, with an explicit size condition on the prime $p$. This addresses one layer of a mixed width. The simple least period formula for general widths remains open.

## Hypotheses and result

Take $m,n>0$, a prime $p\ge7$, $\gcd(mn,p)=1$, $t=p+1$, $d<2m$ and $d+3\le t$. For each prime dividing $m$, let $Q=q^a$ be its full power in $m$. Compute the integers

$$
L_0=Q(7d+10),\qquad L_{i+1}=L_i+Q(2L_i+4).
$$

For every $0\le i<a$ require

$$
L_i+2Q(2L_i+4)<t.
$$

This is [the condition](../../proofs/Depth/TorusFiveArborAheadDense.lean) used in the proof. It can become large for repeated prime factors, but it is independent of the height. The earlier squarefree bound is slightly better when $a=1$.

Any cap of size at least $mt-d$ on the $mp$ by $np$ torus projects to a **single** affine arc of size $p$ or $p+1$. At least $t-d$ plane labels occur in all $m$ columns. See [the general theorem](../../proofs/Depth/TorusFiveArborAheadAll.lean).

## Why a fixed amount of lookahead suffices

Consider one component of width $Q=q^a$ and height $q^k$. An enclosing arc $S$ already contains the projections of one column. Suppose another column contains a point outside it. Use [the same choice of retained points](../../proofs/Depth/TorusFiveArborAheadCore.lean) as in the one-prime argument. This gives a fixed set $V$ of size at least $Qt-L_0$, including every point projecting outside $S$. Each retained point projecting inside $S$ lies, in the plane, on a secant between two outside points from the same column modulo $Q$.

Suppose heights agree modulo $q^b$ on $V$. Put $h=\lfloor y/q^b\rfloor$. We want agreement of $h$ modulo $q$. A tilt has value $x-ch\bmod Q$. A common value puts the points on one line in the small component.

1. Work temporarily on a subset containing all outside points, with total deficit at most $L_i$. In any tilt partition each class has at most $t$ points and therefore at least $t-L_i$. For a class containing an outside point, [the overlap estimate](../../proofs/Depth/TorusFiveArborAheadDense.lean) bounds its inside points by $2L_i+4$.
2. Fix one outside point. If an inside point differs in its next digit then the difference in $h$ is a unit modulo $Q$. Some tilt puts the pair together, so at most $Q(2L_i+4)$ inside points can differ. The original inside column still has at least $t-L_i$ points. Two outside points with different next digits would together account for that whole column, violating the size condition. Thus [all outside points agree](../../proofs/Depth/TorusFiveArborAheadOutside.lean).
3. Remove the disagreeing inside points temporarily. This costs at most $L_{i+1}$ in total deficit. [Iterate](../../proofs/Depth/TorusFiveArborAheadLook.lean) for exactly $a$ steps. The outside points now agree modulo $q^{b+a}$, so their values of $h$ agree modulo $Q$.
4. Return to the original $V$. If an inside point differed at digit $b$, choose its two outside secant witnesses. There is a tilt putting the inside point with the first witness. The second has the same column and the same $h$ modulo $Q$, so it also lies on this line. The triple would be collinear in both components. This proves [agreement on all of $V$ at digit $b$](../../proofs/Depth/TorusFiveArborAheadBack.lean), including every point temporarily discarded.

Repeat from the same $V$ at digit $b+1$. This resets the deficit to $L_0$ each time. At $b=k$ all of $V$ lies on one horizontal line in the small component, contradicting the plane bound. After [this prime-power result](../../proofs/Depth/TorusFiveArborAheadPower.lean), [propagation by gcd](../../proofs/Depth/TorusFiveArborAheadSpread.lean) handles all prime powers together.

## Arithmetic consequences

At width $Qp$ and height $q^k p$, a shortfall of at most $d$ forces

$$
k\ge v_q(L(Q))+\lceil\log_q(t-d)\rceil-1.
$$

If $q^{\lceil\log_q t\rceil-1}+d<t$ and the earlier prime separation hypothesis holds, the [jump theorem](../../proofs/Depth/TorusFiveArborAheadJump.lean) forces the actual maximum to equal $Qt$. This uses the existing exact label capacity for a prime-power grid.

The [mixing theorem](../../proofs/Depth/TorusFiveArborAheadMix.lean) turns the jump into exact individual prime exponents of mixed periods. The [examples](../../proofs/Depth/TorusFiveArborAheadExamples.lean) include

| Width $m$ | Factorization used | Exact part of $L(m)$ |
| --- | --- | --- |
| 390,620 | $2^2\cdot5\cdot19531$ | $v_5=8$ |
| 54,441,076 | $2^2\cdot379\cdot35911$ | $v_{379}=3$ |
| 418,195,917 | $3^2\cdot53\cdot876721$ | $v_{53}=5$ |

These examples determine just the indicated factor. The [axiom report](../../checks/targeted/ahead-axioms.txt) covers 31 named theorems across 14 incrementally checked Lean 4.37.0 modules. The new results also imply a [uniform transfer bound](ratio.md).
