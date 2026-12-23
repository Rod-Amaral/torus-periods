# A short list of terminal loads at width 81

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> Research history. The [complete proof at 81](ternary-four.md) supersedes the earlier open cases. The [next two powers](full-proof-status.md) have separate results.

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

A group of nine input positions can make demands in three directions. We can replace a search through its last digits by 33 minimal allocations. The list is exact for a local load problem. It gives a necessary condition on a full graph at height $3^9$ and leaves the [least period at width 81](width-eighty-one.md) open.

## A local question

Use the [direction weights](fuse.md) of a compatible graph $(x,3z(x))$. Write $x=h+3i+9j+27k$ with all digits in $\mathbb F_3$, read from the units digit. Fix $h,i$ and an integer $P$. Retain just the inputs with $z(x)\equiv P\bmod 729$. Put
$$
 M(j,u)=\#\{k:z(x)\equiv P+729u\bmod 2187\}.
$$
For each of the three slopes $r$ at level four, the load from outside this input residue modulo nine is common to the retained points. Indeed a partner there first differs at input digit 0 or 1. Its charge depends on the anchor only modulo nine in input and modulo 729 in output. Subtract this outside load from 27, truncate at zero and divide by nine, rounding down. Call the result $C(r)$. See [the definitions](../../proofs/Growth/TorusFiveEnvOutside.lean).

A cell with positive count sees the two other rows along a line of slope $r$. Their combined count is
$$
 B(j,u,r)=M(j+1,u+r)+M(j-1,u-r).
$$
Every point counted here costs nine in direction $r$ at the anchor. The local problem asks for an array with prescribed row types under three rules.

1. For each occupied cell, $B(j,u,r)\le C(r)$ for every $r$.
2. If the count is two, some direction must have $C(r)=3$ and $B(j,u,r)=0$.
3. If the count is three, every direction must have $C(r)=3$ and $B(j,u,r)=0$.

For rule 2 the pair in the same cell costs 27 at level four. For rule 3 the three edges between the points of that cell must occupy distinct directions. In one row, three distinct occupied cells would already overload a direction at level three. Every permutation of the three colors is affine with nonzero slope. See [the accounting](../../proofs/Growth/TorusFiveEnvCost.lean), [the pair calculation](../../proofs/Growth/TorusFiveEnvEdge.lean) and [the proof of all the rules](../../proofs/Growth/TorusFiveEnvAdmit.lean).

## The minimal allocations

Give a row its type according to the multiset of its three counts.

| Type | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| Counts | 000 | 001 | 002 | 011 | 003 | 012 |

Sort the three row types to get a three-digit key. Sort the three capacities as well. A key is feasible in the local problem exactly when the sorted capacities dominate one of the vectors in its entry, coordinate by coordinate. All unlisted keys are impossible.

| Key | Minimum | Key | Minimum | Key | Minimum |
|---|---|---|---|---|---|
| 000 | 000 | 022 | 023 | 122 | 233 |
| 001 | 000 | 023 | 223 | 123 | 233 |
| 002 | 003 | 025 | 223 | 125 | 233 |
| 003 | 000 | 033 | 111 | 133 | 112 |
| 004 | 333 | 035 | 223 | 135 | 233 |
| 005 | 003 | 055 | 223 | 155 | 233 |
| 011 | 001 | 111 | 002 or 111 | 222 | 333 |
| 012 | 023 | 112 | 033 or 223 | 233 | 333 |
| 013 | 011 | 113 | 111 | 333 | 112 |
| 015 | 023 | 115 | 133 or 223 | 335 | 333 |

For example, three singleton rows can lie on a single line, requiring two units in one direction. If they form a triangle, one unit is needed in each direction. These possibilities for key 111 cannot replace one another. We kept both, removing all larger demands they cover. This is the Pareto frontier of the allocations.

For necessity, a translation and a tilt $u\mapsto u+s+jt$ put the first two row offsets at zero. The tilt permutes the three capacities. There are seven row representatives since 012 has two orientations under cyclic shifts. There are $7^3\cdot3\cdot4^3=65\,856$ normalized cases including all possible capacities. Lean [checks them](../../proofs/Growth/TorusFiveEnvCode.lean) by kernel reduction and proves the [coordinate change](../../proofs/Growth/TorusFiveEnvTurn.lean) and the [result for concrete graphs](../../proofs/Growth/TorusFiveEnvTerminal.lean). Conversely every listed minimum has a witness matrix. Enlarging capacities preserves all three rules up to the bound three. The [equivalence](../../proofs/Growth/TorusFiveEnvLearn.lean) quantifies over arrays of the prescribed sorted types with the given sorted capacities. It does not assert that every witnessing array extends to a torus graph.

## Before digit six is chosen

One can also test a group knowing only the number of retained points in each row and the prior charges at level three. The two nonzero directions at that level each count as free if there is no contribution from outside the input residue modulo 27. This is determined by the six known output digits.

A pair can split at digit six only with at least one free direction. A triple can split only with two, as the singleton sees its two partners in opposite directions. The [outside charge](../../proofs/Growth/TorusFiveEnvBranch.lean), [population](../../proofs/Growth/TorusFiveEnvCount.lean) and [restriction on splits](../../proofs/Growth/TorusFiveEnvEligible.lean) justify this test. Use types 0 and 1 unchanged. For two inputs use 2 or, when a split is allowed, 3. For three inputs use 4 or, when a split is allowed, 5.

To avoid trying both types, read 3 and 5 as permission to split, with the unsplit option still available. Using the largest permitted type in each row changes only these four entries.

| Key | Minimum with optional splits |
|---|---|
| 023 | 023 |
| 033 | 023 or 111 |
| 113 | 033 or 111 |
| 223 | 333 |

Lean [verifies this equivalence](../../proofs/Growth/TorusFiveEnvFlex.lean) and [applies the compressed table](../../proofs/Growth/TorusFiveEnvCompress.lean) to every group in any assignment satisfying the load conditions.

## Search comparison

The [C++ comparison](../../experiments/fuse81table.cpp) tries the permitted types in the first table. Compile in C++20 mode as for the [previous search](fuse.md). With argument 0 it made [61,104,350 table calls](../../experiments/fuse81tableF.log) and returned no records. With argument 1 it made [3,390,549 calls](../../experiments/fuse81tableE.log) and returned the same 52 records excluded by the previous theorem. The search order, preceding reductions and completeness remain experimental. The Lean proofs are independent of this program.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and search code are under the [MIT license](../../LICENSE).
