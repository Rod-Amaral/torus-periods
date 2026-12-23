# One possible position for the first changing digit

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

**Result.** Let $A\ge5$. Suppose a compatible graph $(x,3z(x))$ on the $3^A$ by $3^{2A+1}$ torus has no collinear triple. Then all $z(x)$ agree modulo $3^{A-4}$, and they do not all agree modulo $3^{A-3}$. See [onePlace](../../proofs/Geometry/TorusFiveArborOnePlace.lean). This is a necessary condition at the smaller candidate height.

At width 243 the first differing digit is the second from the right in base three. The same file proves [exception243](../../proofs/Geometry/TorusFiveArborOnePlace.lean). Exactly one input class modulo nine differs from the rest modulo nine. The 216 values in the other eight classes agree even modulo 27. This uses the [ordinary branch and repeated pair](two-trits.md) results. At width 729 the first differing digit is the third from the right, and the [sparse digit theorem](sparse-digit.md) confines the exceptional inputs to one class of 27.

## How to remove the penultimate possibility

The [last-four bound](last-four.md) gives agreement modulo $3^{A-4}$, and the [three-group argument](arbor.md) rules out agreement modulo $3^{A-2}$. Assume for contradiction that there is agreement modulo $3^{A-3}$. The goal is to gain one more common digit.

Apply the eight-ninths bound to the next digit. Fix the low $A-5$ input digits and divide away the same number of output digits, retaining 243 inputs. In each of the three children with 81 inputs, at least eight of the nine input classes agree in the next digit. Their common value is shared by the three children when measured relative to a common base.

Take one of the children. Its first output digit is fixed. The first two directional levels are intact. The sum of its two level-two capacities on the common residue is at least 45 out of 54. In fact the two neighboring groups lose at most nine points each from the common residue. Their combined charge is at most 18. [Divisibility of the charges by nine](../../proofs/Geometry/TorusFiveArborMargins.lean) keeps division by three exact. This gives a bound of 48 when starting with both capacities 81. A more general version only needs 153 in total before deducting the charge, with both parent capacities divisible by three.

## Why an exception inside 81 fails

Write $x,y$ for the losses from 27 at level two in the selected child. Suppose $x+y\le9$ on the common residue. Split the input into three rows of 27, each with three groups of nine. If the second digit varies, exactly one group of nine differs. The two other groups in its row have a common third digit by [the repeated-pair argument](../../proofs/Geometry/TorusFiveArborGuard.lean). This gives the [local starting configuration](../../proofs/Geometry/TorusFiveArborSplit.lean).

In the [width-81 calculation](uniform.md), charge $a$ was deferred and $b,c$ belonged to the two nonzero directions. Here use $a-x-y,b+x,c+y$ with the deferred charge truncated at zero. [The bounds remain valid](../../proofs/Geometry/TorusFiveArborBuffer.lean) for the stated range of total loss. The two groups of nine [stay together](../../proofs/Geometry/TorusFiveArborTwins.lean) at a common fourth digit. Moreover, [all 54 points](../../proofs/Geometry/TorusFiveArborLarge.lean) of the other two rows have the same first three output digits as the pair.

At the common fourth digit the pair has size 18. Consider the next allocation. [The finite tests](../../proofs/Geometry/TorusFiveArborTwinTable.lean) with [their application](../../proofs/Geometry/TorusFiveArborMatched.lean) give only two alternatives.

* With zero loss at level two, both remaining direction allowances in the row equal four.
* With loss nine at level two, the two allowances sum to at least 15.

Each of the other two rows can place at most 18 points at that digit by [the row bound](../../proofs/Geometry/TorusFiveArborOther.lean). At least 18 of their 54 points therefore consume the two nonzero directions. This leaves at most $(54-18)/3=12$ units for the pair, excluding loss nine.

With zero loss, [both directions are tight](../../proofs/Geometry/TorusFiveArborNoNine.lean). Write $b_0,b_+,b_-$ and $c_0,c_+,c_-$ for the counts in the other two rows, starting at the common fourth digit and then moving one forward and one backward. The direction capacities must be
$$
 X=12+b_++c_-,\qquad Y=12+b_-+c_+.
$$
Both are at most 27. Each nonzero count at a displaced digit must be at least six. For example, if $b_+>0$, then $18+c_-\le X$. Thus all four displaced counts are either zero or between six and 15.

[There are 27 possibilities](../../proofs/Geometry/TorusFiveArborPrints.lean) for the three counts in one of these rows together with the restrictions at its central digit. The [coverage proof](../../proofs/Geometry/TorusFiveArborRecord.lean) uses the actual grid. For each pair of records satisfying $X,Y\le27$, [the pair test](../../proofs/Geometry/TorusFiveArborBlocked.lean) gives one of [eleven impossible allocations](../../proofs/Geometry/TorusFiveArborBars.lean) at the central digit of the first neighbor. This excludes the exception by [Early.extend](../../proofs/Geometry/TorusFiveArborExtend.lean).

All three groups of 81 therefore agree on the digit. [The induction](../../proofs/Geometry/TorusFiveArborUniform.lean) applies this to every group of 243 and uses the common majority to put them back together. The resulting longer prefix contradicts [noLongPrefix](../../proofs/Geometry/TorusFiveArborExclude.lean).

The modules passed individual Lean checks. The [next argument](ternary-five.md) excludes position $A-4$ for every $A\ge5$.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
