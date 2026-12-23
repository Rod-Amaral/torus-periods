# Why the first trit must be constant at every width $3^A$ from 81 onward

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $L(3^A)=3^{h_A}$. For $A\ge2$ the [earlier lower bound](digit-delay.md) gives $h_A\ge2A+1$. Equality is equivalent to the existence of a compatible graph $(x,3z(x))$ with no collinear triple at height $3^{2A+1}$. These results describe necessary conditions for equality. The value of $h_4$ is still open.

**Theorem.** For every $A\ge4$ such a graph has constant $z\bmod 3$. Its values agree modulo 9 off at most one input class modulo 9. See [no_first and two_trits](../../proofs/Growth/TorusFiveDepthAll.lean). This extends the [width-81 exclusion](width81-trits.md). The argument below proves an obstruction at width 27 independent of the number of remaining output digits.

## What survives when we restrict to a smaller graph

Use the loads and gaps from [Partially filled directions](partial-directions.md). At width $3^m$ write $H=3^{m-1}$, let $E$ be the sum of the four loads at levels 0 and 1, and number the digits of $z$ starting at zero. A branch fixes the first input digit and removes one input and output digit. Call it live when some pair of inputs has the same number of initial matching digits as its outputs. A quiet branch gains at least one matching digit on every pair. In that case we may divide out another common digit of the outputs.

Assume that the first trit varies. Take two branches where it repeats. Each loses one entire direction at level zero. In either branch, restrict and then divide out one further digit. The resulting graph has width exponent $m=A-1$ and height exponent $2m+1$. It is live and has its first $m-2$ output digits constant, by [the repeated-branch lemma](../../proofs/Growth/TorusFiveRiseBill.lean). The two branches agree through the first $A-1$ digits of the original outputs. Thus in particular the loads corresponding to levels 0 and 1 of the smaller graph receive no external contributions. See [the calculation](../../proofs/Growth/TorusFiveDepthFirst.lean).

A gap at any later allowed direction survives the restriction and division in normalized units. The lost direction and four early loads give, at every input and each such direction,
$$
2H+G(d,r)\le E,\qquad d\ge2. \tag{1}
$$
This follows by summing unused capacities at distinct directions in the original graph. The original total is at most three units of capacity. See [seven](../../proofs/Growth/TorusFiveDepthBank.lean).

Suppose the first two output digits agree throughout the smaller graph. Then each of the four early loads comes entirely from its own branch. Consequently (1) passes to every branch. The [no-exit lemma](metric-rigidity.md) supplies liveness. We can now descend to width 27 with at least one constant initial trit. At this width (1) actually forces two constant trits. The proof is the repeated-pair argument of the [width-81 note](width81-trits.md), with one change. When comparing the two members of a pair to the opposite singleton, the two nonzero directions suffice. Agreement of the two match indicators for each nonzero direction forces the same trit on both members. This works even when the level being compared is earlier than the last. See [the comparison](../../proofs/Growth/TorusFiveDepthLock.lean) and [the use of liveness](../../proofs/Growth/TorusFiveDepthAlone.lean).

Joining the branches back up increases the common prefix in the restricted graph to $m-1$. Applying this result on both original branches gives one more shared digit by critical matching. We can therefore keep both level-2 loads without any contribution from outside. This gives
$$
4H\le E+L(2,1)+L(2,2). \tag{2}
$$
The longer prefix lets us pass (2) down to width 27 as well. See [the induction](../../proofs/Growth/TorusFiveDepthCore.lean) and [its application](../../proofs/Growth/TorusFiveDepthAll.lean).

## Three incompatible counts at width 27

Here $H=9$. Divide the 27 inputs into three groups of nine by their first digit. Both initial output trits are fixed. In each group the second output digit after restriction, originally digit 2, takes the three values with multiplicities **1, 4, 4** in some order. This follows from (1), the three-column test and the synchronization argument in [Tight.shape](../../proofs/Growth/TorusFiveDepthTight.lean). The test also finds a value $c$ of multiplicity four occurring twice in one column and once in each other column.

For a fixed input, each other group contributes one or four points to each nonzero level-2 direction. The contribution from its own group is a multiple of three. Hence each level-2 load is congruent to two modulo three and at most eight.

Look at either of the two repeated entries for the designated $c$. The first two levels use at most $3\cdot7=21$ units. By (2) the two level-2 loads sum to at least 15. Both must therefore equal eight. In particular neither direction has a gap inside the group. Indeed an internal gap of one would give a gap of at least three, and the total load cannot exceed nine. The [four-entry comparison](../../proofs/Growth/TorusFiveDepthEmpty.lean) now forces both internal level-2 loads to vanish. It uses only nonzero directions. All eight units for each slope come from the other two groups, four from each. See [Team.center](../../proofs/Growth/TorusFiveDepthCenter.lean).

As the slope varies over the two nonzero values, the two target trits in each other group are exactly the values different from $c$. Both occur four times. Thus **each group selects a value that is common in that group and rare in both other groups**. This is impossible. The selections of the first and second groups must coincide because both are rare in the third. The common selection would then be both rare and common in the first. See [Team.impossible](../../proofs/Growth/TorusFiveDepthThree.lean).

This contradiction proves that the initial trit is constant. The conclusion modulo 9 follows by [the earlier single-exception theorem](ternary-gaps.md).

Lean code is licensed under MIT. Notes are licensed under CC BY 4.0.
