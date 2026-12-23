# The least period at width 81 is 59,049

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

**Result.** For every positive integer $n$, the largest number of points with no three on a toroidal line on the $81$ by $n$ grid is unchanged when $59\,049$ is added to $n$. Every period valid for all positive heights is a multiple of $59\,049$.

The [Lean theorem](../../proofs/Growth/TorusFiveWingExact.lean) is `Torus.Pencil.Fuse.Wing.width81`. It has no hypotheses. This settles the question left open in [the earlier width-81 note](width-eighty-one.md). The exploratory C++ programs helped find the relevant restrictions. The proof checks the coverage and all exclusions in Lean.

## The idea in plain language

Fix the width at 81. Each vertical line can hold at most two points, so 162 is the most we can hope for. At height 59,049 we can reach that number. The hard question is whether we could already do it at height 19,683. An earlier theorem for widths that are powers of a prime shows that these two checks settle the period.

To test the smaller height, we write positions in base three. Each new digit separates points into smaller groups. A choice that looks possible now can leave too few directions for points that must separate later. We borrow an idea from dynamic programming and keep a table of what each group will need later. That table has just 56 types of groups.

This leaves five cases. Across them there are 25,755 combinations of counts to consider. Working with counts lets us rule out many proposed arrangements of points at once. Lean checks both that every candidate would give one of the listed combinations and that every combination fails.

## Why one height is decisive

The prime-power reduction identifies the least period with $3^e$, where $e$ is the first exponent for which the maximum reaches $162$ at height $3^e$. The [two-step construction](../../proofs/Factors/TorusFiveWeaveSteps.lean) gives $e\le10$. If $e\le9$ then [the graph equivalence](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusFiveHeights.lean#L99) gives a compatible graph $(x,3z(x))$ at height $3^9$. We prove this impossible. No assumption that the auxiliary direction tests suffice to build a graph is used.

Three steps reduce this to a small problem.

1. [Two digits are forced](uniform.md). All $z(x)$ are equal to one value $P$ modulo nine. The proof of this step uses [a common table of future costs](wing.md).
2. [Five cases suffice](focus.md). For some $u$ the residue $Q=P+9u$ modulo 27 gives one of five configurations across the three first input digits $h$.
3. In each of these configurations, assigning the remaining digits would violate a directional capacity. We explain the last step here.

## What each branch records

Fix $h,Q$. Use the two nonzero outside charges $3a,3b$ and the arrays of types from the [five-case reduction](focus.md). The rows are indexed by the second input digit $i$. The columns are indexed by the next output digit $v$, giving $Q+27v$ modulo 81.

At each occupied cell $(i,v)$ retain the type code $k$ and the two free capacities $x,y$ at level two, measured in units of nine. Store these as
$$
 16k+4\min(x,y)+\max(x,y).
$$
Empty cells have code zero. Sorting the three cell codes gives a triple $L_v$ for the column. We also know $n_h(v)$, the total number of points there. For each column define
$$
 A_r=n_{h+1}(v+r)+n_{h-1}(v-r),\qquad r=0,1,2.
$$
These are the level-three charges contributed by the other first branches. At a nonempty column $A_1,A_2\le27$. The [charge identity](../../proofs/Growth/TorusFiveWingWitness.lean) gives equality with the actual outside contributions for that part of the charge.

The triples $L_v$ impose restrictions on the three numbers $A_r$. The [table](../../proofs/Growth/TorusFiveWingRulebook.lean) records 54 such restrictions on 35 different column triples. Each one specifies $L_v$ and thresholds $s,t,w$ for which the following are impossible together.
$$
 \left\lceil\min(A_1,A_2)/3\right\rceil\ge s,\quad
 \left\lceil\max(A_1,A_2)/3\right\rceil\ge t,\quad
 \left\lceil A_0/3\right\rceil\ge w.
$$

## Proving the restrictions

For each cell code, list all possible triples of next type codes as we vary the next output digit. [The list](../../proofs/Growth/TorusFiveWingDeck.lean) covers the cell codes needed in the exclusions. A missing list imposes no restriction. [The finite check](../../proofs/Growth/TorusFiveWingDeckCheck.lean) and [the transfer to an actual graph](../../proofs/Growth/TorusFiveWingField.lean) justify this even when an optional split does not occur.

At a fixed column, choose a permitted triple in each row, and again let $D$ count its points. For one order of the two thresholds, each occupied cell in this new array must satisfy
$$
 d=s+B_D(i,j,1)\le9,\qquad e=t+B_D(i,j,2)\le9,
$$
$$
 w+B_D(i,j,0)+3S(R,\lfloor(9-d)/3\rfloor,\lfloor(9-e)/3\rfloor)\le27.
$$
Here $j$ indexes the new columns and $R$ denotes that cell's type code. This follows by [rounding the outside contributions](../../proofs/Growth/TorusFiveWingGranular.lean) in the stationary bound. We allow either order of $s,t$. [The first 51 checks](../../proofs/Growth/TorusFiveWingTested.lean) exhaust these arrays. [Row permutations](../../proofs/Growth/TorusFiveWingActions.lean) and [the application to thresholds](../../proofs/Growth/TorusFiveWingBanned.lean) justify the use of sorted data.

The other three checks require a shared allocation at the terminal level.

| Sorted triple $L_v$ | Thresholds $(s,t,w)$ | Forced types in a common column |
|---|---|---|
| $(18,1793,1793)$ | $(5,9,4)$ | $(1,112,112)$ |
| $(1952,1952,1952)$ | $(0,5,5)$ | $(122,122,122)$ |
| $(1792,1952,1952)$ | $(0,6,5)$ | $(112,122,122)$ |

For example, the middle case has three groups of five. Each is forced to use the same next digit. It is necessary to find a single allocation of outside points that works for all three groups. At the final level, rounding each outside contribution up in units of three gives three integers from 0 to 9, with sum at least $w$. Subtract them and the charges from the neighboring rows. The remaining capacities, converted to units of nine, must meet the [terminal list](envelope.md) at every occupied cell. See [the common allocation](../../proofs/Growth/TorusFiveWingSettled.lean), [the permitted last splits](../../proofs/Growth/TorusFiveWingExtended.lean), [the exact finite checks](../../proofs/Growth/TorusFiveWingThree.lean) and [the three contradictions](../../proofs/Growth/TorusFiveWingHard.lean). [The combined table](../../proofs/Growth/TorusFiveWingSigned.lean) points to a proof of every restriction.

## Why the checks cover every candidate

A branch reports three population counts and the applicable restrictions in their corresponding columns. [The branch tables](../../proofs/Growth/TorusFiveWingForms.lean) and [the full-branch checks](../../proofs/Growth/TorusFiveWingWhole.lean) give all necessary choices in the five cases. [Rotation](../../proofs/Growth/TorusFiveWingNormalize.lean) permits a largest entry of a chosen row to occupy the first position. We do not permit the restrictions from different entries of one row to be chosen independently.

Group reports by their three population counts. To check three proposed population vectors, a report for each branch must be compatible with the counts of the other two. Thus it suffices to try the possible reports separately for each branch once the three vectors are fixed. [The grouping](../../proofs/Growth/TorusFiveWingBundles.lean) is verified. [Rotations and reflection](../../proofs/Growth/TorusFiveWingOrient.lean) let us put the first branch's counts in increasing order.

| Case from the five-case reduction | Ordered choices for the first branch after sorting | Choices for each other branch | Triples of population vectors |
|---|---:|---:|---:|
| I | 10 | 49 | 24,010 |
| II | 5 | 13 | 845 |
| III | 4 | 9 | 324 |
| IV | 3 | 12 | 432 |
| V | 1 | 12 | 144 |

[Case I](../../proofs/Growth/TorusFiveWingAll.lean) and [cases II through V](../../proofs/Growth/TorusFiveWingJoin.lean) have no compatible triples. Every candidate graph would give such a triple by [the charge calculation](../../proofs/Growth/TorusFiveWingWitness.lean) and [the table coverage](../../proofs/Growth/TorusFiveWingChart.lean). This proves $e>9$ and hence $e=10$. The [final step](../../proofs/Growth/TorusFiveWingExact.lean) uses the [general least-period theorem](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusAll.lean#L13) in the v1.4.0 sources to obtain the assertion about every period. This resolves width 81. Finding a simple formula that works at every width is a separate open problem for this project.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
