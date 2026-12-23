# Every direction level at the first two possible heights

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

**Update.** The [general direction theorem](every-direction.md) now covers all eligible levels and all primes with the original height test.

Use the [graph and load definitions](half-five.md). Let $p$ be an odd prime, $m$ the number of input digits, $n$ the height exponent, and $L(p^a)=p^{h_a}$. The graph $(x,pz(x))$ on the $p^m$ by $p^n$ torus must be compatible and contain no collinear triple.

## Result

Suppose $0\le d\le m-2$ and $n\le h_{m-d}+2d$. For every nonzero $r\in\mathbb F_p$ there is an input $x$ with
$$
2L_x(d,r)\ \ge\ p^{m-1}
$$
in any of the following cases.

| Sufficient condition | Lean proof |
| --- | --- |
| $d\le5$ | [halfFive](../../proofs/Geometry/TorusFiveArborLevelFive.lean) |
| $n\le 2m+2$, with no further limit on $d$ | [halfAllTwo](../../proofs/Geometry/TorusFiveArborLevelAllTwo.lean) |
| $p=3$ and $n\le2m+3$, with no further limit on $d$ | [halfAllThree](half-third.md) |
| $m-d\le3$, or $m-d\le5$ and $p\ne5$ | [halfTail](../../proofs/Geometry/TorusFiveArborLevelTail.lean) |
| $m\le9$, or $m\le11$ and $p\ne5$ | [halfWindow](../../proofs/Geometry/TorusFiveArborLevelWindow.lean) |
| Every descendant satisfies the condition on quiet children below | [orderedHalf](../../proofs/Geometry/TorusFiveArborLevelAllTight.lean) |

The input can depend on both $d$ and $r$. The condition $n\le h_{m-d}+2d$ matters even at the second height.

* At $n=2m+1$ it always holds, by $h_a\ge 2a+1$ for $a\ge2$.
* For $p=3$, $m\ge4$ and $n=2m+2$, the result applies simultaneously to every $0\le d\le m-4$ by [the lower bound at powers of three](../../proofs/Geometry/TorusFiveArborNineTimes.lean). See [ternaryLevels](../../proofs/Geometry/TorusFiveArborLevelTail.lean).
* For a failure of the general assertion, we now need $d\ge6$, $n\ge2m+3$ and at least six remaining input digits, or four at five. This is [obstruction](../../proofs/Geometry/TorusFiveArborLevelWindow.lean). At three, [the stronger bound](half-third.md) requires $n\ge2m+4$ and at least eight remaining input digits.

## Why two levels of loss suffice

We use the [five-level induction](half-five.md). Fix $a=m-d\ge2$ and write $n=h+2d$ with $h\le h_a$. Here we keep the actual height, so $h\le2a+2$ throughout the induction. [The descent](../../proofs/Geometry/TorusFiveArborLevelTrace.lean) keeps the record of each restriction of an input digit and each division of a quiet output. A smaller counterexample at level $d'$ has $a+d'$ input digits and height exponent $h+2d'$, so it still satisfies the same bounds.

The earlier proof considered the first varying digit of $z$ if it occurred before $d$. It combined the colors retained in different children. The only step that needed $d\le5$ was a comparison at a node with a varying child and a constant child. A sole retained color in the varying child forces another color to have a strict majority there. We must show that this majority color agrees with the constant child.

Let $t$ be the local index of the varying digit. For $t=1$ the varying child retains at least two colors by [the initial comparison](../../proofs/Geometry/TorusFiveArborLevelVote.lean). At $t=0$ every child is constant. Thus only $t\ge2$ needs attention.

If the colors differ, the majority uses more than half of a direction at level $t$ at every input of the constant child. That child still has $t$ common output digits after restriction. By the [half-capacity dichotomy](../../proofs/Factors/TorusFivePeakGap.lean) the internal load of this direction must vanish everywhere. Dividing repeatedly shows that **all nonzero directions at levels below $t$ are empty throughout that child**. This is the [early-level argument](../../proofs/Geometry/TorusFiveArborLevelDryAgree.lean).

The child has at least two input digits left. The [strict-loss theorem](../../proofs/Factors/TorusFiveLossStrong.lean) supplies a single input with another empty direction, certified by a full witness elsewhere, and a distinct direction with strictly deficient load. Both must occur at levels at least $t$. The witnesses survive when we restore the preceding input digits. During these restorations, every parent has at least $t$ common output digits, so no external partner can fill any of the levels below $t$. See [allDry and Dry.keep](../../proofs/Geometry/TorusFiveArborLevelDry.lean).

Thus at one input we have $t(p-1)+1$ completely empty directions and a strict loss in a different one. The total unused capacity in units of $p^{m-1}$ is at most $(n-2m)(p-1)+1$. Hence $n>2m+t$. The [general counting lemma](../../proofs/Geometry/TorusFiveArborLevelDryBound.lean) proves this for any number of early empty levels. Taking just two contradicts $n\le2m+2$.

This [completes the voting step](../../proofs/Geometry/TorusFiveArborLevelDryVote.lean) for arbitrary $d$. The first $d$ output digits are therefore fixed in a minimal counterexample. As before, $h_m\ge h_a+d$ lets us apply the original common-prefix bound, giving the contradiction.

## A second route at larger heights

Call a graph quiet if every pair of outputs agrees for at least one digit longer than the inputs. Consider any graph obtainable by restricting input digits and dividing quiet outputs, in any order. If it is nonquiet and its first output digit is constant, require that all its immediate children be nonquiet.

Under this condition, the [comparison with a nonquiet child](../../proofs/Growth/TorusFiveRiseVote.lean) proves agreement for every $t>0$. A minimal counterexample with $d>0$ is nonquiet, since one division and one restriction would give a smaller counterexample. This proves [the induction](../../proofs/Geometry/TorusFiveArborLevelOrdered.lean) with no upper bound on $d$ or extra bound on $n$. The condition follows from [metric rigidity](metric-rigidity.md) at $n\le2m+1$. The argument using losses above needs no such assumption at $n\le2m+2$.

The new modules passed targeted Lean checks. The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
