# Why the first change has only two possible positions

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

**Result.** Suppose $A\ge5$ and a compatible graph $(x,3z(x))$ on the $3^A$ by $3^{2A+1}$ torus has no collinear triple. The first varying digit of $z(x)$ must have index $A-4$ or $A-3$, starting at zero for the units digit. This is [twoPlaces](../../proofs/Geometry/TorusFiveArborTwoPlaces.lean). It combines the [last-four theorem](last-four.md) with [noLongPrefix](../../proofs/Geometry/TorusFiveArborExclude.lean), which rules out agreement modulo $3^{A-2}$.

Assume for contradiction that this agreement holds. The [first reduction](../../proofs/Geometry/TorusFiveArborLong.lean) gives a group of 81 inputs in case I or V of the [five-case reduction](focus.md), with both capacities at direction level three equal to 27 on its main output residue. The case and the capacities refer to the restricted graph described below.

## Why an earlier branch matters

Consider splitting inputs by their units digit, then reading the remaining input digits within each branch. Divide the outputs in the branch by the prime $p$, rounding down. An input from another branch can consume some of the room in a direction that a later calculation needs. The original [width-81 proof](ternary-four.md) has no ancestors, so it cannot be applied directly.

For a graph on $p^a$ inputs, write $C(x,d,r)$ for the number of units still available at input $x$ for the direction with first nonzero digit $r$ at level $d$. Include the zero digit only at the terminal level $b$. Here $b$ stays fixed at the original width exponent. The [three requirements](../../proofs/Geometry/TorusFiveArborAccount.lean) are as follows.

* The capacity is the same at inputs whose outputs agree modulo $p^d$.
* It covers the directional load and is at most $p^{a-1}$.
* For every input, the sum of capacities is at most $(a(p-1)+p)p^{a-1}$.

Start with all individual capacities full. To pass from $a+1$ to $a$ remaining input digits, subtract the charge from other branches and divide by $p$, rounding down. Every outside point contributes at least once to the sum of charges. This pays for the reduction of the total allowance. [The induction](../../proofs/Geometry/TorusFiveArborDescend.lean) works at every prime. Along a common output prefix the first directions also stay [fully available](../../proofs/Geometry/TorusFiveArborIntact.lean). The [one-mark rule](kraft.md) is maintained on [unmarked paths](../../proofs/Geometry/TorusFiveArborSite.lean).

## Arbitrarily many remaining output digits

Stop at $a=4$ and $p=3$. The individual bound is 27 and the total is 297. Use the same 56 states and cost table as in the [stationary bound](wing.md). For each output prefix, add the capacities already assigned at earlier levels, the outstanding outside charge and nine times the cost of the current state. The [bound](../../proofs/Geometry/TorusFiveArborDepth.lean) says this sum is at most 297. It holds for any number of further output digits. The [last step](../../proofs/Geometry/TorusFiveArborRows.lean) allows a demand of three to drop to two at the terminal digit.

If the first two output digits agree and levels zero through two retain full capacities, the [five cases still apply](../../proofs/Geometry/TorusFiveArborFocus.lean). Call a digit selected by that reduction the main digit. It is the third digit of the restricted output.

| Case | Points at the main digit | Points at the other two digits, in either order |
| --- | ---: | --- |
| I | 81 | 0 and 0 |
| II | 78 | 3 and 0 |
| III | 75 | 6 and 0 |
| IV | 66 | 12 and 3 |
| V | 57 | 12 and 12 |

For the argument it suffices to bound the other counts in cases III and IV by 12 each. The [counting lemma](../../proofs/Geometry/TorusFiveArborSurvey.lean) uses that weaker information.

## Why some group recovers both capacities

Take a group of 243 inputs after $A-5$ restrictions. It has three common output digits and four intact levels by the [restriction theorem](../../proofs/Geometry/TorusFiveArborWindow.lean). Consider its three children indexed by $i$ modulo three. Let $n_i(u)$ be the count with third output digit $u$ in child $i$, divided by three. We measure the digits from a common reference. For a main digit $u$ of child $i$, the [exact loss in direction $r$](../../proofs/Geometry/TorusFiveArborFee.lean) at level three is
$$
 n_{i+1}(u+r)+n_{i-1}(u-r).
$$

First all three children select the same main digit. Each loss is at most 17. To see the bound, arrange the retained inputs in the next three-by-three population table used in the width-81 proof. At least 57 inputs remain and each cell has at most 18. A loss of at least 18 would leave at most nine for the other cells on a parallel line through any occupied cell. Thus even a line meeting several occupied cells holds at most 18 in total. The three lines could hold at most 54. This is the [parallel-line lemma](../../proofs/Geometry/TorusFiveArborIncline.lean). A sibling selecting a different main digit would cost at least $57/3=19$ in one direction. Now each loss is at most eight, by the counts at the other two digits. See [the deduction](../../proofs/Geometry/TorusFiveArborDue.lean).

Write $x,y$ for the two losses. If $a,b,c$ are the two nonzero and the deferred charges used in a width-81 column test, the relevant three quantities become $a+x,b+y,c-x-y$. The subtraction occurs because assigning fewer units now leaves more units later. [The proof](../../proofs/Geometry/TorusFiveArborCharge.lean) keeps the last comparison in the equivalent form with $x+y$ on the other side, so there is no truncation at zero. Of the original 54 exclusions, 51 are independent of terminal depth. The [modified list](../../proofs/Geometry/TorusFiveArborCuts.lean) adds three exclusions, and [the transfer](../../proofs/Geometry/TorusFiveArborPermit.lean) applies them to actual graphs.

1. For all $0\le x,y\le8$ the [third](../../proofs/Geometry/TorusFiveArborCheckIII.lean) and [fourth](../../proofs/Geometry/TorusFiveArborCheckIV.lean) cases fail.
2. Now the two neighbors can only be I, II or V. Their possible contributions give $x+y\le2$, or the unordered pair $(4,4),(4,5)$ or $(8,8)$. The [second case](../../proofs/Geometry/TorusFiveArborCheckII.lean) fails at all these choices.
3. Two cases remain. A child in case V cannot have either neighbor also in case V, since this would give $(4,4)$ or $(8,8)$, both [excluded](../../proofs/Geometry/TorusFiveArborScreen.lean). Thus either all children are in case I, or exactly one is in V. In the first situation choose any child. In the second choose the child in V. Its two neighbors are both in case I, so both losses are zero. This proves [the selection step](../../proofs/Geometry/TorusFiveArborIsolate.lean).

## Excluding case I with no losses

An occupied cell of the next table is a group with a fixed input digit and a fixed next output digit. Record how its points can split by the following digit. In case I with both losses zero, [the finite check](../../proofs/Geometry/TorusFiveArborCheckA0.lean) and [its application](../../proofs/Geometry/TorusFiveArborReport.lean) force one output digit to contain three groups of sizes 18, 9 and 9 with specific internal restrictions.

By [the next split](../../proofs/Geometry/TorusFiveArborClash.lean), the 18 split as $0,9,9$ and each 9 as $0,4,5$, up to permutation. The first four levels have used 216 units from the total allowance of 297. The [cost bound](../../proofs/Geometry/TorusFiveArborBills.lean) leaves 81 units. There are three orders of the first row and six orders of each of the others. The [test](../../proofs/Geometry/TorusFiveArborHeavyTest.lean) covers all of these orders and both remaining directional capacities from 0 to 27. They cannot meet the required costs simultaneously. This proves [Level.noFirst](../../proofs/Geometry/TorusFiveArborNoFirst.lean).

## Using the neighbors of case V

The only remaining group of 243 is one V with two I neighbors. Each I loses four units in each direction and has 24 to 30 points at each next output digit. V has at most 33 there. These are [the group bounds](../../proofs/Geometry/TorusFiveArborCluster.lean).

For an I neighbor, the [second finite check](../../proofs/Geometry/TorusFiveArborCheckA4.lean) forces a digit with three groups of nine. Each stays together at the following digit. Two have additional cost constraints. With $297-208=89$ units left, [the test for these rows](../../proofs/Geometry/TorusFiveArborPairedTest.lean) rules out having both level-four capacities in the range from 3 to 26 inclusive for each of the three output digits. See [Level.noFour](../../proofs/Geometry/TorusFiveArborNoFour.lean). This step only uses the two neighbors' restrictions. It avoids an earlier tentative direct exclusion of V that rounded one bound too aggressively.

At any such digit the external charge to the I neighbor is between 24 and $30+33=63$, by [the exact count](../../proofs/Geometry/TorusFiveArborOutside.lean). The parent capacity $C$ lies between this charge and 81. After subtracting the charge and dividing by three, the child capacity is at most 19. If both parent capacities were at least 72 throughout, the child capacities would be at least $(72-63)/3=3$, a contradiction.

Thus at one input a parent capacity must be between 24 and 71 inclusive. At the same input the [parent counts](../../proofs/Geometry/TorusFiveArborTotals.lean) are $81+81+57=219$ on its output residue modulo 81 and 12 on each of the other two residues with the same first three digits. [signal243](../../proofs/Geometry/TorusFiveArborSignal.lean) collects these facts.

## The contradiction at every depth

At $A=5$ every initial capacity is 81. At $A\ge6$ take one step further back, to a group of 729. The restriction theorem gives full capacity 243 through level four. Each of its three groups of 243 satisfies the preceding conclusion.

For the input and direction requiring a capacity between 24 and 71, each of the two neighboring groups contributes a count for one residue modulo 81. Each count is 0, 12 or 219. The value 0 covers an absent residue. If either contributes 219, the available capacity is at most $(243-219)/3=8$. If neither does, the capacity is at least $(243-24)/3=73$. Both are impossible. This is [the final contradiction](../../proofs/Geometry/TorusFiveArborExclude.lean).

These modules passed individual Lean checks. They do not decide whether either of the two earlier positions can occur.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
