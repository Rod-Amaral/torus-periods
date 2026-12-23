# Faster mixing on parabolas

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

## A smaller sufficient bound

The [coloring theorem](../../proofs/Growth/TorusFiveSpinColors.lean) for two distinct parabolas, with the secant rule in both directions and $d$ colors, now holds for primes

$$p\ge B(2d),\qquad B(D)=\max\{41(10^8D)^2,(32D^2)^2\}.$$

This replaces the degree-twelve threshold $T(D)$ by one of degree four. In the case $d=2$ the sufficient bound drops from about $1.76\cdot10^{33}$ to $6.56\cdot10^{18}$. Both numbers are still very large. The previous [parabola argument](parabola-reflections.md) remains valid under the old sufficient bound, called `former_threshold` in the [source](../../proofs/Growth/TorusFiveSpinRate.lean). The [first full height for twice a product of two primes](../../proofs/Growth/TorusFiveSpinTwice.lean), the [odd case](odd-triples.md) and the [triangle argument](triangles.md) now allow $B$ in place of $T$ in their coloring hypotheses. These concern the first full height. Other parameters still enter the least period.

## The second moment

Keep the notation of sections 2 and 3 of the [earlier proof](parabola-reflections.md). Put $D=2d$, $u=10^8D$ and $e=\lfloor s/4200\rfloor$. For $s\ge p/D$ and $p\ge B(D)$ we have
$$5ps+2up\le ue^2,\qquad 512E<s,\qquad E=8(e+2)+2.$$
See the [integer estimates](../../proofs/Growth/TorusFivePivotBudget.lean). Retaining $s$ in the second moment gives
$$u\sum_x W(x)^2\le s(5ps+2up)\le sue^2.$$
By [Cauchy–Schwarz and counting secants](../../proofs/Growth/TorusFivePivotMoment.lean), at least $s/2$ reflections have loss at most $4(e+2)$. Recall that loss counts the elements moved outside the chosen set of $s$ parameters.

## Products of slopes

The previous pairing of these reflections gives a set $V$ of parameters with $2p<32D^2 |V|$, and affine maps of loss at most $2E$ with nonzero slopes in a set $A$, where $2|A|\ge |V|$. In particular $|A|^2>p$. Two of these affine maps have a commutator that translates by a nonzero $z$, with loss at most $8E$. Conjugate that translation **twice**. For every $a,b\in A$ this [gives a translation](../../proofs/Growth/TorusFivePivotSpan.lean) by $abz$ with loss at most $16E$.

The following elementary addition and multiplication argument converts these translations into all translations at a bounded cost.

* Let $n=|A|^2$. For $c\in\mathbb F_p$ project $(x,y)\in A^2$ to $x+cy$. The sum over $c$ of the counts of ordered pairs with equal projections is at most $pn+n^2$. A pair of different points can coincide for at most one $c$. Since $n>p$, some projection has fewer than $2n^2/p$ collisions. Cauchy–Schwarz gives $|A+cA|>p/2$. See the [collision count](../../proofs/Growth/TorusFivePivotCount.lean) and [projection lemma](../../proofs/Growth/TorusFivePivotRatio.lean).
* This same projection identifies two different points since $n>p$. Thus $(u-v)c=a-b$ for $u,v,a,b\in A$ with $u\ne v$.
* Scale $A+cA$ by $(u-v)z$. Every entry is the sum of four signed products times $z$. The set has more than half the field, so its differences cover the whole field. Every translation therefore has [loss at most](../../proofs/Growth/TorusFivePivotReach.lean) $8\cdot16E=128E<s/4$.

The mean loss over the translations is $s(p-s)/p$. Hence $s>3p/4$. The previous secant argument now forces the two colorings to be constant with the same color. See the [assembly](../../proofs/Growth/TorusFiveSpinMajority.lean) and [combined checks](../../proofs/Growth/TorusResearchPivot.lean).

[Text license](../../paper/LICENSE.md) · [Code license](../../LICENSE)
