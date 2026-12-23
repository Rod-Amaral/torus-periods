# Decomposition with different numbers of preserved digits

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> For the later criterion without a decomposition assumption, see [Choosing the last digit](ternary-extension.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $p$ be a prime and take one group for each $0\le i<p^a$. Group $i$ consists of the $p^k$ inputs $i+p^a j$ with $0\le j<p^k$. Let $z$ be an integer output on the inputs, respecting congruences modulo powers of $p$. We seek a [repeatable block](repeat-directions.md) of width $p^a$ and exponent $a+d+1$. Its graph has points $(i,pv(i))$, no collinear triple at that height, and
$$v_p(v(j)-v(i))<v_p(j-i)+d+1\qquad (i\ne j).$$
An equal pair of outputs has valuation infinity. Output digits below refer to $z$ or $v$, before multiplying by $p$.

## An automatic test

The group sizes need not be small. The procedure avoids joint search over choices of representatives, precisions, and corrections.

1. For each $i$, take an output $w(i)$ of its group agreeing with **strictly more than half** the outputs for the largest possible number of digits, capped at $a+d$. Agreement through $a$ digits is automatic. Ties are harmless. See [the majority rule](../../proofs/Lifts/TorusFiveArborPrunePoll.lean).
2. For each $i$, find the **smallest** $c_i$ in $0,\ldots,d$ for which the raw graph $(j,pw(j))$ has no collinear triple containing $i$ at width $p^a$ and height $p^{a+c_i+1}$. Reject if no such number exists, or if a strict majority of group $i$ fails to agree through $a+c_i$ digits. See [local precision](../../proofs/Lifts/TorusFiveArborPruneDemand.lean).
3. For each $i\ne j$, set $e=v_p(j-i)$. If $w(i)\equiv w(j)\pmod {p^{e+d+1}}$, require
$$\boxed{a+\min(c_i,c_j)\ \le\ e+d.}$$

**These checks are exact for the following method.** Allow arbitrary $w$ and arbitrary $c_i$ between zero and $d$. Require the indicated majorities through $a+c_i$ digits. Require every triple to be safe at the height using the smallest $c_i$ among its three points. Seek a repeatable block preserving $w(i)$ through $a+c_i$ digits. The test passes exactly when such choices exist. [Lean checks the optimization](../../proofs/Lifts/TorusFiveArborPruneAuto.lean), [the repair equivalence](../../proofs/Lifts/TorusFiveArborPruneExact.lean) and [the transfer of local clearance](../../proofs/Lifts/TorusFiveArborPruneStable.lean). The input $z$ needs compatibility only for the construction. Failure can leave other constructions possible.

Indeed, majority prefixes are nested because two strict majorities overlap. Thus every successful choice can be replaced by the outputs from step 1 while retaining its precisions. The triple requirement is equivalent to local clearance at each point's precision. In one direction use any point attaining the minimum. In the other direction increase the height by divisibility. Reducing each precision to the minimum from step 2 retains the required majorities and makes the pair inequality weaker.

## Why the repairs are independent

Join $i,j$ when their outputs agree through $a+\min(c_i,c_j)$ digits. **These edges form a matching.** Two edges at one vertex would make the three points agree in height through $a+1+\min(c_i,c_j,c_l)$ digits. They would lie on a horizontal line at precisely the forbidden height.

On each edge choose the end $i$ with smaller $c_i$, breaking ties by smaller input. Set
$$v(i)=w(j)+p^{a+c_i},\qquad v(j)=w(j).$$
Keep every other output and extend periodically. The two corrected outputs now differ at digit $a+c_i$, numbering from zero. The inequality in step 3 guarantees separation on every edge where it was originally absent. Where it already held, the new first difference can only be earlier or unchanged on an edge. On all other pairs the original first difference is preserved. The congruence and line requirements survive because the preserved digits already decide them. Conversely a failed inequality leaves the offending equality fixed in all allowed outputs. See [the simultaneous correction](../../proofs/Lifts/TorusFiveArborPruneMove.lean).

## A shortcut using only pairs

Suppose now that $z$ is feasible at the original width $p^{a+k}$ and some height $p^n$. Take any representatives $w$ and precisions $c_i\le d$. Write $g_{ij}=v_p(w(j)-w(i))-v_p(j-i)$. For every pair require that their two group counts at precision $a+\min(c_i,c_j)$ sum to more than $p^k$. This allows one end to have a small count.

For every triple $i,j,l$ with $b=\min(c_i,c_j,c_l)$ require that **some** pair in it has gain at most $b$. The [slope argument](../../proofs/Lifts/TorusFiveArborPruneSlope.lean) and [group counts](../../proofs/Lifts/TorusFiveArborPruneLive.lean) force every pair in a collinear triple at this precision to have gain at least $b+1$. Hence the triple requirement holds. Together with step 3 this is sufficient for a block even with the two-count rule. See [build](../../proofs/Lifts/TorusFiveArborPruneExact.lean).

Here is a simpler sufficient rule with uniform majorities through $a+d$ digits. For every colliding pair with $g_{ij}\ge d+1$, require that $b=e+d-a\ge0$ and at least one endpoint has gain at most $b$ with **every other** point outside that pair. Change that endpoint by adding $p^{a+b}$, breaking ties by choosing the smaller input. Leave the other endpoint alone. [The choice](../../proofs/Lifts/TorusFiveArborPruneChoose.lean) and [its correctness](../../proofs/Lifts/TorusFiveArborPruneBlock.lean) are formalized. This rule allows the location of the change to vary from pair to pair.

## At width 729

Use $a=5,k=1,d=6,p=3$. Passing the automatic test implies **$L(729)=3^{14}$** and $h_{5t+r}\le12t+h_r$ for $t\ge0,r\ge1$. Among feasible graphs at width 729 and exponent 14, existence of one passing the test is equivalent to existence of a reusable block at 243 and exponent 12. See [the period statements](../../proofs/Lifts/TorusFiveArborPrune729.lean). No such example at 729 is known in this project.

The [previous majority test](majority-lines.md) asked for two agreeing values through eleven output digits in all 243 groups. The automatic test has the following **necessary** counts. A group can count at several rows.

| Required digits of agreement | Required groups within each class | Total at least |
| ---: | --- | ---: |
| 11 | 3 among all 243 | 3 |
| 10 | 3 per residue modulo 3 | 9 |
| 8 | 3 per residue modulo 9 | 27 |
| 7 | 3 per residue modulo 27 | 81 |

To see why, for any $a=k'+r$ fix a class modulo $p^{k'}$. If $r+b+1<h_r$, the restricted graph after removing $k'$ input and output digits must have a collinear triple at exponent $r+b+1$. Restoring those digits produces a line at exponent $a+b+1$. All three members must have $c_i>b$. The same argument adds $D$ to this lower bound if the restricted graph can lose another $D$ output digits while retaining compatibility. See [the general proof](../../proofs/Lifts/TorusFiveArborPruneForce.lean) and [the ternary bounds](../../proofs/Lifts/TorusFiveArborPruneTally.lean).

## A strict improvement on a small example

Take $p=3,a=1,k=1,d=2$. The outputs
$$0,0,3,\quad27,54,30,\quad27,54,6$$
give a feasible graph on $9$ by $729$. Every choice of original representatives leaves the first two outputs equal modulo $27$. The [earlier correction](correcting-representatives.md) requires all three values in each group to agree modulo 27, which fails in the third group. The new test works. See the [example and failed alternatives](../../proofs/Lifts/TorusFiveArborPruneExample.lean).

All [95 named results](../../proofs/Lifts/TorusFiveArborPruneReview.lean) passed targeted Lean checks and reported only standard axioms.

At powers of three the [last digit criterion](switch-directions.md) determines exactly which final directions can be freed in an existing feasible graph. It gives a repair even when the stability test fails in a checked example on $9$ by $243$.

The [active-line test](active-majorities.md) repairs a 27-input example where all nine groups fail the higher majority and automatic stable repair is impossible.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
