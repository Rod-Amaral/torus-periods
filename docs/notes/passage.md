# Looking one digit deeper in a group of 243

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Suppose there is a feasible graph on 729 inputs at exponent 14. Suppose also that its first four output trits are common. Write $f$ for the fifth trit. Fix a group of 243 inputs, given by a residue modulo three, throughout which $f=A$. Write $g$ for trit six inside it. The statements are invariant under adding a constant to all values of $g$.

* Each of the three subgroups of 81 [has at least two values of $g$](../../proofs/Depth/TorusFiveArborPassageFresh.lean).
* Suppose every final trio in the 243 has at least two values of $g$. Then [two different values win majorities](../../proofs/Depth/TorusFiveArborPassageSplit.lean). Each occurs at least 82 times. The third occurs at most 27 times. Within each trio, the two majority points agree on **ten** original trits.
* Under the same trio hypothesis, if all three values of $g$ occur, [at least 675 of the 729 inputs have $f=A$](../../proofs/Depth/TorusFiveArborPassageCounts.lean).

A group of size $3^k$ fixes the input modulo $3^{6-k}$. These results restrict a branch of the case with four common trits. They leave the least period at width 729 open.

## Counting at a fixed level

For any prime $p$, suppose that the outputs at width $p^{m+1}$ agree through $d$ digits. Count the [direction costs](branch-ray-flow.md) from level $d$ to any fixed last level above it. For an input in one child, all $(p-1)p^m$ outside partners have unit input difference and contribute to this interval. In addition the parent pays at least $p$ times the child's cost on the same interval. Thus [each restriction](../../proofs/Depth/TorusFiveArborPassageCharge.lean) reduces the normalized upper bound by $p-1$.

At 729, the levels 4 through 7 allow nine units. We can apply the restriction twice since the 243 has four common trits after removing one input and output trit. Each 81 therefore has a budget of $5\cdot27=135$. A single $g$ on this 81 would give four common local trits, contradicting [Confluence](confluence.md).

There is also a separate way to pass strict load bounds to the 81s. If the exterior inputs of color $A$ vary at trit six, an exterior point can be chosen to differ from any given value of $g$. The [slope through that point](../../proofs/Depth/TorusFiveArborPassageLine.lean) takes space at level five. The other mixed 81s give the corresponding strict bound at level four. Together they supply [the earlier hypotheses for a group of 81](../../proofs/Depth/TorusFiveArborPassageOutside.lean). This applies whenever [two different groups of 243 are entirely $A$](../../proofs/Depth/TorusFiveArborPassagePair.lean). The rest of the proof does not need this extra hypothesis.

## Why the same value cannot win every trio

Assume all trios split, with the same winner $B$. Each 81 has 54 points of color $B$. Write $b_r$ for the exterior charge at level four from the 243 on sign $r$, $c_r$ for the charge from an 81 toward the two other 81s at that level for color $B$, and $w_r$ for the peak internal load in this 81 on that sign for $B$. The signs are $1,2$.

* $c_1+c_2=54$. If $b_r>0$, projection from one exterior point gives $54+c_r=81$. Also $b_r\le81$ from the [projection bound](../../proofs/Branch/TorusFiveArborBranchRayForayOutside.lean).
* [Capacity across both cuts](../../proofs/Depth/TorusFiveArborPassageCost.lean) gives $b_r+3c_r+9w_r\le243$.
* If a $B$ point in this 81 costs 135, its cost from level five is $135-w_1-w_2$. The other 81s contribute 108 matching points and the other 243s contribute $486-b_1-b_2$. At the root the budget from level five is $7\cdot243$. Consequently $324\le b_1+b_2+9(w_1+w_2)$.

[These inequalities](../../proofs/Depth/TorusFiveArborPassageShare.lean) give either $w_1+w_2=36$ or $5\le w_r\le18$ for each sign. In [Rime](branch-ray-rime.md) the equality came from a stronger budget in the 243. We use only the assumptions in the 81 to [locate a point of cost 135](../../proofs/Depth/TorusFiveArborPassageRows.lean). At this point each $w_r$ is three times the corresponding charge in a selected 27 plus a remainder, and the two nonnegative remainders sum to at most four. Each charge in the 27 is either zero or at least six. A projected sign excludes six on that sign. Thus the new alternative would require both charges to equal six. The equality case fails by the original argument. See [the calculation](../../proofs/Depth/TorusFiveArborPassagePinch.lean) and [the conclusion](../../proofs/Depth/TorusFiveArborPassageUniform.lean).

The [trio count theorem](branch-ray-fern.md) now gives two winners, their counts and the ten-trit agreement. The local agreement in the normalized 243 is nine trits.

## Bounding the exterior by the third value

Let $0<s\le27$ be the count of the third value $C$. Write $s_l$ for its count in a particular 81. If an exterior sign is occupied, the direction through that cell meets $81-s_l$ points in the other two 81s. For $s_l>0$ the opposite direction meets at most 81. The two counts add to $162-(s-s_l)$, giving $2s_l\le s$. This [triangle inequality](../../proofs/Depth/TorusFiveArborPassageCounts.lean) holds at every ternary scale.

On one occupied sign the exterior charge is at most $3s_l$ for any positive cell, hence at most $3s/2$. When both signs are occupied the two projections give $3s_l=s$ in every cell, so each charge is at most $s$. Thus there are at most $2s\le54$ inputs with $f\ne A$.

The [25 named theorems](../../checks/targeted/TorusFiveArborPassageCheck.lean.txt) passed targeted Lean checks. The [axiom report](../../checks/targeted/passage-axioms.txt) lists only standard Lean axioms. Parts of the local argument adapt earlier Rime proofs with weaker hypotheses.
