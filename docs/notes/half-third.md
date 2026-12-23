# Arbitrary direction levels at the third height for powers of three

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

**Update.** The [general direction theorem](every-direction.md) now covers all eligible levels and all primes with the original height test.

Use the [direction loads and height index](half-five.md). Let $L(3^a)=3^{h_a}$. Write $m$ for the number of input digits and $n$ for the height exponent.

**Theorem.** For a feasible graph on $3^m$ inputs, any $0\le d\le m-2$ with
$$
n\le\min(2m+3,h_{m-d}+2d)
$$
and either $r=1$ or $r=2$, some input has $2L_x(d,r)\ge3^{m-1}$. See [halfAllThree](../../proofs/Geometry/TorusFiveArborLevelAllThree.lean). The input can depend on the direction.

This covers the original range $n\le h_{m-d}+2d$ with $m-d\le7$, by [the two-step upper bound](two-digit-threshold.md) and the known exponents through five. Together with [halfFive](../../proofs/Geometry/TorusFiveArborLevelFive.lean) it covers every eligible level for $m\le13$. A failure at three now requires **all** of $d\ge6$, $m-d\ge8$, $m\ge14$ and $n\ge2m+4$. See [ternaryTail and ternaryNecessary](../../proofs/Geometry/TorusFiveArborLevelThirdTail.lean).

## Counting unused capacity twice would be a mistake

At a fixed input $x$ and slot $(e,r)$ let the peak be the largest load of that slot among inputs with the same output as $x$ modulo $3^e$. The gap is the peak minus the load at $x$. Load plus gap is at most the capacity $H=3^{m-1}$. If the target direction stays strictly below half at every input, its **peak** also stays below half. This leaves another half-slot unused even after paying for its gap.

Let $E$ be the sum of the six loads at levels zero through two at $x$. At $n\le2m+3$ the total unused capacity is at most $7H$, counting the two nonzero slots at each level through $n-m-1$ and the final zero slot. For $d\ge3$ subtract $6H-E$ for the early levels and $H/2$ for the target. Thus
$$
\sum_{\text{slots at levels }\ge3}\operatorname{gap}_x\ \le\ H/2+E.
$$
This is [thinReserve](../../proofs/Geometry/TorusFiveArborLevelReserve.lean). It works for all primes with the matching number of initial levels and matching height bound.

Restrict to a child whenever the parent has at least three common output digits. No point outside that child contributes at an early level. The early loads and the capacity both scale by three. The gap in the parent is at least three times the corresponding gap inside the child. Thus the same inequality passes down unchanged, even though the height bound need no longer hold locally. See [Budget.down](../../proofs/Geometry/TorusFiveArborLevelReserveRow.lean).

## The difficult case at local level two

Follow [the induction for arbitrary levels](half-all-levels.md), increasing the height allowance by one. The argument using empty levels now works from local level three onward. Local levels zero and one are unchanged. At local level two we may have a moving row with majority color $V$ and a constant row of a different color $U$.

Inside that constant row, one direction at level two is everywhere below half because of the contribution of the moving row. The row has two common output digits, so the [dichotomy](../../proofs/Factors/TorusFivePeakGap.lean) makes that direction identically zero. Successive divisions show that **all six early loads vanish internally**. See [heavySplit](../../proofs/Geometry/TorusFiveArborLevelSplit.lean). In the parent the only early loads in this row come from points of color different from $U$, at level two.

Apply the [uniform gap bound](gap27.md) in this row, which has at least 27 inputs. At one input the sum of the gaps is at least $16/9$ times the row capacity. Its six early gaps are zero. Restoring to the parent, with $H$ now denoting its local capacity, gives
$$
16H/9\le H/2+E,\qquad E\ge 23H/18>H.
$$
Each point of a different color contributes at most one unit to $E$. Each row has $H$ points. Thus **at least two rows have a point of color different from $U$**. See [Budget.row](../../proofs/Geometry/TorusFiveArborLevelReserveRow.lean) and [anotherMove](../../proofs/Geometry/TorusFiveArborLevelMoreOne.lean).

## Combining the rows

As in the [earlier induction](half-five.md), each moving row retains some color. If a retained color meets a different color outside its row, it passes to the parent. If every retained color is blocked, one moving row retains only $U$ and all other rows are constant $U$. Its majority color differs from $U$. Then a constant row must supply a retained $U$ by the early vanishing above and the same division argument used for two constant rows of different colors. See [solidPay](../../proofs/Geometry/TorusFiveArborLevelSplit.lean) and [anySecond](../../proofs/Geometry/TorusFiveArborLevelTwoAll.lean).

Suppose the parent retains only $U$. A moving row retaining a different color gives an immediate majority for that other color, since every other row must have that color. Otherwise all moving rows retain only $U$. If a constant row has color $W\ne U$, every moving majority and constant row must agree with $W$ by the same solidPay argument. This gives a majority for $W$.

In the remaining case every row contains $U$. All moving majorities agree on one color $V\ne U$ by [the two-row direction comparison](../../proofs/Factors/TorusFiveVoteRay.lean). If every row moves, this suffices. If there is a constant row then at least two rows move, by the gap comparison above.

A moving row at local level one retaining only $U$ has at least **seven ninths** of its points of color $V$. Indeed it has a moving subrow, since otherwise two colors would be retained. That subrow retains every color it contains. Any color other than $U$ must be blocked by the other two subrows, so they are constant $V$. Within the moving subrow the color is determined by the first digit and $V$ occurs at least once among the three digits. This gives $2/3+1/9=7/9$. Two such rows give $14/27>1/2$ of the parent. See [manySecond and majorityFromPair](../../proofs/Geometry/TorusFiveArborLevelPairSize.lean).

This completes the [local step](../../proofs/Geometry/TorusFiveArborLevelTwoAll.lean) and [the arbitrary-depth induction](../../proofs/Geometry/TorusFiveArborLevelLongVote.lean). As before, a minimal failure must have $d$ common output digits. The common-prefix half-capacity theorem then rules it out.

## Other conclusions

* At any odd prime, if no input has two distinct empty slots with full witnesses of the same output residue at their respective levels, the first $m-1$ output digits are constant. No extra height bound is required for this statement. See [lateAny and doubleHole](../../proofs/Geometry/TorusFiveArborLevelDoubleHole.lean).
* An earlier proof obtained the third-height result under $2d\le m+4$ using [two witnessed holes](../../proofs/Geometry/TorusFiveArborLevelThird.lean). A separate [localization lemma](../../proofs/Geometry/TorusFiveArborLevelFrontBound.lean) for a nonquiet ternary graph on at least 27 inputs shows that if the total gap at every input is at most $17H/9$, some input has gap greater than $25H/18$ in the first three levels. The peak estimate above makes both intermediate bounds unnecessary for the theorem.

The new modules passed targeted Lean checks. The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
