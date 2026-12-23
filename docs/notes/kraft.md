# A prefix code for the first two directions

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> Research history. The [complete proof at 81](ternary-four.md) supersedes the earlier open cases. The [next two powers](full-proof-status.md) have separate results.

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Consider an odd prime $p$, $a\ge2$ and a compatible graph $(x,pz(x))$ on the $p^a$ by $p^{2a+1}$ torus with no collinear triple. Inputs agreeing modulo a power of $p$ have outputs $z$ agreeing modulo that power. The given height is the smallest still possible under the [general lower bound](digit-delay.md).

## One mark on each path

Read the digits from the units digit upwards. Mark a prefix of $d<a$ input digits if varying digit $d$ of the input changes digit $d$ of $z$ for some pair with that prefix. Compatibility ensures the output digit depends only on these $d+1$ input digits. Then **each input has exactly one marked prefix**.

For the proof use the [distance theorem](metric-rigidity.md). The full graph is live, meaning some pair agrees to precisely the same order in input and output. At any live node with no mark, all its children are live by the no-exit theorem. A live node with one remaining input digit is marked. At a marked node every child is quiet by the [unit direction restriction in v1.4.0](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusPencilHeight.lean). Quiet means all pairs gain at least one digit of agreement. This persists through every further input restriction. Thus each path encounters its mark and can never encounter a second mark. See [the induction](../../proofs/Growth/TorusFiveKraftMark.lean).

The marks form a complete prefix code. If $w_d$ counts marks of length $d$, their disjoint sets of descendants give the Kraft equality
$$
 \sum_{d=0}^{a-1} w_d p^{a-d}=p^a .
$$
Here a possible mark at the root has length zero. See [the count and the specialization to four input digits](../../proofs/Growth/TorusFiveKraftSum.lean).

## Exact distribution at powers of three

Take $p=3$, $H=3^{a-1}$. A direction at level zero uses the first nonzero ratio of output difference to input difference when the two orders agree. The two [loads](partial-directions.md) have the following joint distribution.

| Load in direction 1 | Load in direction 2 | Number of inputs |
|---:|---:|---:|
| $H$ | $0$ | $H$ |
| $0$ | $H$ | $H$ |
| $H$ | $H$ | $H$ |

At a marked node the three output digits are nonconstant, with one value taken twice. Indeed the earlier [repeated digit theorem](../../proofs/Factors/TorusFiveWeaveActive.lean) rules out three distinct digits. The singleton has one neighbor in each nonzero direction. The two members of the pair each have one nonzero direction and those directions differ. Each child has the same number of descendants. The contribution from any earlier digit is zero, and every later contribution at level zero vanishes by quietness. This proves the three counts. Lean [checks the local cases](../../proofs/Growth/TorusFiveKraftDeal.lean) and [proves the distribution](../../proofs/Growth/TorusFiveKraftLaw.lean) for an arbitrary test function on pairs of loads.

In fact for each integer $s$ with $0\le s<3^a$ and $3\nmid s$, exactly $2H$ of the inputs $x$ have a partner $y\ne x$ with
$$
 z(y)-s y\equiv z(x)-s x\pmod{3^a}.
$$
The set of such inputs depends only on $s\bmod 3$. For example, at width 81 it has size 54 for each such slope. A partner forces a positive load. The load is a multiple of $H$ by the digit recursion. At full load every lift of the first slope digit has a partner since each lift can have at most one. These latter facts work for arbitrary prime $p$ on compatible graphs at any feasible height. See [the lift argument](../../proofs/Growth/TorusFiveKraftLift.lean) and [the projection theorem](../../proofs/Growth/TorusFiveKraftSecant.lean).

## Checking the effect on the width-81 experiment

In the [last experiment](envelope.md) the exceptional branch of nine inputs was removed. Its level-one charges on the two ordinary first branches were retained. On the two ordinary rows of its own branch the nine removed inputs all have input difference of order one and output difference of order one. Each contributes three to the same level-zero class. Restoring those 27 units alone rules out a split on the final input digit in those rows. This already removes the 52 leftover arrays, as seen in the [control program](../../experiments/fuse81forced.cpp) and [its log](../../experiments/fuse81forcedE.log).

The [second program](../../experiments/fuse81metric.cpp) also uses the one-mark rule. On a final triple with no level-zero charge from an earlier difference, the mark must be on the last digit. The three output digits must split into a pair and a singleton. Compared to the earlier table search, this reduced [the case with fixed second digit](../../experiments/fuse81metricF.log) from 61,104,350 terminal checks to 7,224,624. The [case with an exception](../../experiments/fuse81metricE.log) used 2,581,318 terminal checks. Neither left a record.

Compile each file in C++20 mode. Use argument 1 for the exception case and 0 for the fixed case. As before, Lean has not verified the completeness of the C++ enumeration. Whether the least period at width 81 is 19,683 or 59,049 is still open in this proof package.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and search code are under the [MIT license](../../LICENSE).
