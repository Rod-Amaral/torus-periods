# Correcting a digit after grouping the inputs

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> For the later criterion without a decomposition assumption, see [Choosing the last digit](ternary-extension.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

A [later test](variable-repair.md) chooses the required precision separately for each group and can correct multiple collisions.

## Automatic repair at width 729

Consider a [feasible graph](two-digit-threshold.md) $(x,3z(x))$ on $3^6$ by $3^{14}$. Check two conditions.

1. For every $0\le i<243$ the three values $z(i),z(i+243),z(i+486)$ agree modulo $3^{11}$.
2. For $0\le i<j<243$ with $81\nmid j-i$, put $t=v_3(j-i)$. Require
$$
z(i)\not\equiv z(j)\pmod {3^{t+7}} .
$$

**We can ignore all pairs with $81\mid j-i$ in the second test.** There are 81 disjoint sets of three neighboring groups, and the test omits all 243 pairs inside them.

Call group $i$ strong if its three values also agree modulo $3^{12}$. For $0\le i<243$ put
$$
w(i)=
\begin{cases}
z(i)&\text{if group }i\text{ is strong},\\
z(i)+3^{10}\lfloor i/81\rfloor&\text{otherwise}.
\end{cases}
$$
Extend $w$ periodically with period 243. Then $(i,3w(i))$ forms a reusable graph at width 243 and exponent 12. In particular **$L(729)=4\,782\,969$** and $h_{5t+k}\le12t+h_k$ for all $k\ge1,t\ge0$ if such an initial graph exists. Here $L(3^j)=3^{h_j}$.

The [Lean equivalence](../../proofs/Geometry/TorusFiveArborStretchBlock.lean) proves that existence under the two conditions is equivalent to existence of a reusable graph of that size. The outstanding issue is existence. A counterexample to the two conditions would leave other feasible graphs to consider.

The [majority test](majority-lines.md) allows two votes out of three at eleven digits, and requires separation between every pair of groups. The present test needs all three votes, and drops the separation requirement for neighboring groups. The [ten-digit test](last-digit.md) has different hypotheses and can require solving a system of equations.

## General form

Take an odd prime $p$, $a,d\ge1$ and a feasible graph on $p^{a+1}$ by $p^{a+d+3}$. Its $p^a$ groups are the classes modulo $p^a$. For each group $i$ use $z(i)$ as its representative. Assume the following conditions.

* The $p$ outputs in each group agree through $a+d$ digits.
* Whenever $t=v_p(j-i)<a-1$ for two representatives, the outputs differ modulo $p^{t+d+1}$.
* Among groups equal modulo $p^{a-1}$, at most two have any particular value of $z(i)\bmod p^{a+d}$.

Call a group strong if its outputs agree through $a+d+1$ digits. Keep its representative. In every other group add $p^{a+d-1}\lfloor i/p^{a-1}\rfloor$ to its representative. The corrected graph is feasible at width $p^a$ and height $p^{a+d+1}$, and all pair gains are strictly less than $d+1$. Here the gain is the order of the output difference minus the order of the input difference. This is [correct](../../proofs/Geometry/TorusFiveArborStretchBlock.lean).

At $p=3$ the third assumption follows from the first. Three groups violating the third would give nine inputs in one class modulo $3^{a-1}$ with a common output through $a+d$ digits. The [seven-column bound](square-nine.md) forbids even eight. See [few](../../proofs/Geometry/TorusFiveArborStretchNine.lean).

## Why changing one digit is safe

At a group which is not strong, the first internal variation of the output occurs at digit $a+d$ when counting from zero. The [direction bound](../../proofs/Geometry/TorusFiveArborStretchStrong.lean) excludes external pairs of gain exactly $d$ from this group. At a strong group [every external gain is less than $d+1$](../../proofs/Geometry/TorusFiveArborLocalRepeat.lean).

Suppose three of the original representatives form a line at width $p^a$ and the lower height $p^{a+d}$. Take a group $x$ on the line. Among the other two choose $y$ with smallest $j=v_p(y-x)$. The [count of possible directions](../../proofs/Geometry/TorusFiveArborStretchSpan.lean) forces the gain between $x$ and $y$ to be at least $d$. Indeed, otherwise two of the groups would need $2p$ distinct lifts of a direction through one point, and only $p$ are available.

If $x$ is not strong, the gain must then be at least $d+1$. The second assumption forces $j=a-1$. The other group has the same input distance from $x$, so the argument also applies to it. This would give [three neighbors with equal outputs through $a+d$ digits](../../proofs/Geometry/TorusFiveArborStretchTwo.lean), contradicting the third assumption.

Consequently any lower line uses only strong groups. A line created by the correction would project to such a line because the correction leaves the lower height unchanged. All its representatives were left alone. Applying the same count at the higher precision would force a gain of at least $d+1$ at a strong group, which is impossible. This proves [absence of lines](../../proofs/Geometry/TorusFiveArborStretchAmend.lean).

For separation, any pair with an unchanged early difference is safe. Suppose one group is not strong and the two original outputs agree through $j+d$ digits. The missing gain $d$ forces agreement through $j+d+1$. Thus $j=a-1$, neither group is strong, and their outputs agree modulo $p^{a+d}$. Their final input digits differ, so [the correction separates them](../../proofs/Geometry/TorusFiveArborStretchApart.lean).

## An example where every choice of representatives fails

At $p=3,a=1,d=2$, take the nine outputs
$$
(0,0,3,\ 27,54,30,\ 27,54,30).
$$
All three groups agree internally modulo 27, and all three fail agreement modulo 81. Every choice in groups zero and one gives two values equal modulo 27. Hence no choice of actual representatives has all gains below three. The corrected outputs are $(0,9,21)$ and work at width three and exponent four. [The example and impossibility of selection](../../proofs/Geometry/TorusFiveArborStretchExample.lean) are checked in Lean.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
