# How many height digits can break agreement?

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $m,n$ be positive, $p$ prime, $p\nmid mn$. Project a full cap of $2mp$ points on the $mp$ by $np^2$ torus to the $p$ by $p^2$ torus. Say the projection agrees if each occupied residue $z=Y\bmod p$ gives exactly one quadratic graph over $X\bmod p$ for $\lfloor Y/p\rfloor\bmod p$, with all $p$ inputs present. Agreement implies that the number of distinct projected positions is divisible by $p$.

The [opposite-order construction](whole-parabolas.md) allows a failure if $m$ has at least two distinct prime factors. It uses $n=m^{m+2p}$. Here is a bound in the other direction.

## Two prime factors

Suppose $m=q^a r^b$ for distinct primes and positive exponents. Put $e=\min(v_q(n),v_r(n))$. If
$$p\ge\big(576m^2(e+1)^2+4\big)^4,$$
then the projection agrees. In particular [a support size indivisible by $p$](../../proofs/Lifts/TorusFiveArborBranchSecond.lean) requires
$$ e+1>\frac{\sqrt{p^{1/4}-4}}{24m} $$
when $p\ge256$. Both height exponents have to grow. For fixed $m$ this gives a lower bound of order $p^{1/8}$ on the smaller exponent, while the construction gives an upper bound of order $p$. The gap remains open.

## Any number of factors

Let $\omega(m)$ count distinct prime divisors. Define
$$K_c(m,n)=m\prod_{\ell\mid m,\ \ell\ {\rm prime}} c\,(v_\ell(n)+1).$$
The following are sufficient for agreement.

* [All factors together](../../proofs/Lifts/TorusFiveArborBranchWhole.lean). With $c=2\omega(m)+1$, it suffices that $p\ge(4K_c(m,n)^2+4)^4$.
* [Omit any one factor](../../proofs/Lifts/TorusFiveArborBranchSecond.lean). Choose any prime $q$ of $m$, write $m=q^a r$ with $q\nmid r$, and put $c=\max(1,4\omega(r))$. It suffices that
$$p\ge\big(36(q^a K_c(r,n))^2+4\big)^4.$$
There is no bound on $v_q(n)$. When $r=1$ the [earlier criterion](whole-parabolas.md) has a smaller constant.

## A selection lemma independent of the curves

Take two indexed lists $U,R$ of $p$ points each on an $m$ by $n$ torus. The points can repeat. Let $S$ be a nonempty set of indices of $U$ whose first coordinates agree modulo $m$. Let $0\le d<p$ and $p\le c(d+1)$. Then we can choose

* a nonempty $A\subseteq S$ with $K_c(m,n)|A|\ge |S|$,
* a set $D$ of at most $\omega(m)d$ indices of $R$,

such that **every pair from $A$ lies on a line with every point of $R$ outside $D$**. The line can vary with the triple. The [Lean proof](../../proofs/Lifts/TorusFiveArborBranchAll.lean) applies at all widths and heights.

First take $m=q^a$, $n=q^b$ for a prime $q$, $a>0$, $b\ge0$. For each index of $S$ choose the last digit depth $j\le b$ at which its height modulo $q^j$ still occurs more than $d$ times in $R$. At zero the count is $p$. At a fixed depth at most $c$ residues can meet this condition. Keep a largest class by depth, then a largest subclass by this residue and the next $a$ digits together. This [selection](../../proofs/Lifts/TorusFiveArborBranchLevel.lean) costs a factor of at most $(b+1)cm$.

At depth $b$ all selected points already coincide modulo both dimensions. Otherwise discard the indices of $R$ with the same height through digit $j+1$, at most $d$. For every remaining point, the difference in height from a selected point has order at most $j$. Two selected points agree through $j+a$ digits. This suffices for [a line through the three points](../../proofs/Lifts/TorusFiveArborBranchProduct.lean).

Combine coprime components by repeating the selection on the retained indices. Costs multiply, and the discarded sets are combined by union. Any remaining height factor coprime to the width goes into a component of width one, where every triple lies on a line.

## Applying the lemma

In two ordinary columns modulo $m$, suppose two distinct quadratic graphs occur at the same $z$. Apply the lemma to their two lists on the $m$ by $n$ grid. The [secant estimate](whole-parabolas.md) supplies a triple outside the discarded set on the $p$ by $p^2$ grid. This [contradiction](../../proofs/Lifts/TorusFiveArborBranchDirect.lean) proves the first criterion.

For the second criterion apply the lemma only to the component of width $r$. Use $d=\lfloor(p-1)/c\rfloor$. At most a quarter of the other list is discarded. On the $q^a$ component, [alternate the two lists](../../proofs/Lifts/TorusFiveArborBranchAlternate.lean), gaining one digit of agreement per step. At each step reselect a subset using the lemma on $r$. The new discarded set can change completely. At least half the other list is reached at every step because the secant estimate loses at most another quarter. The [numerical bounds](../../proofs/Lifts/TorusFiveArborBranchFee.lean) are sufficient and have not been optimized.

The [19 main statements](../../proofs/Lifts/TorusFiveArborBranchReview.lean) passed incremental Lean checks. These bounds concern the shape of full caps. The least period of the sequence of maxima can also depend on configurations below full size.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
