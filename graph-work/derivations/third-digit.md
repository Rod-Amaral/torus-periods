# When agreement modulo 125 spreads

> **Research history.** This note records an earlier stage of the width-125 proof. Its progress statements describe that stage. For the final result see the [completed prime-cube classification](../all-prime-cubes.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

At width 125 the [least period has two possibilities](../finite-test.md). It is $78{,}125$ if a valid table of 125 entries exists and $390{,}625$ otherwise. This bundle rules out another family of tables. It also contains the [preceding restriction modulo 625](branch-digits.md).

## Result for the original table

Divide the inputs into five blocks by their remainders modulo five. Any one block has the form $x+5i+25k$, where $x$ is fixed and $i,k$ each run from 0 to 4. We call the five entries for one $i$ a row.

**Propagation.** Suppose every entry in one block is congruent to $a$ modulo 125. Then every entry anywhere in the table which agrees with $a$ modulo 25 also agrees with it modulo 125. This is [propagate125](../../TorusFivePrefix.lean).

**Consequence.** If the whole table agrees modulo 25, then every block varies modulo 125. Indeed, the preceding result would otherwise give a table constant modulo 125. That contradicts the [general direction requirement](../../TorusFiveDrift.lean) for a valid table.

This proves the exclusion in Section 2 of the [working argument](width-125.md). Other steps in the proposed exclusion of every valid table still need a Lean proof.

## A point outside the block

Suppose, for a contradiction, there is an input $y$ outside the block such that

$$
T(x+5i+25k)=a+125Z_{ik},\qquad T(y)=a+25v,\quad 5\nmid v.
$$

Put $f_i(k)=Z_{ik}\bmod 5$ and $s=v/(y-x)$ in $\mathbb F_5$. All 25 entries lie in one of the five buckets given by $f_i(k)-s i$. For any bucket $z$, lift $s$ to $s+5w$ so that

$$
v-(s+5w)(y-x)-5z\equiv0\pmod{25}.
$$

Since $y-x$ is a unit modulo five, this is always possible. The [projection for this slope](../../TorusFiveExternal.lean) puts the entire bucket in one column and the outside point in a different one. The first column holds at most five points. As there are 25 points, every bucket has exactly five.

## A balanced direction forces identical rows of counts

Here we use the following four conditions.

* The graph of each $f_i$ has no triple on a line of nonzero slope.
* Some value occurs at least three times in some row.
* In the plane of rows and values, each inclined line meeting at least three rows carries at most six entries, counting multiplicities.
* For one nonzero slope $s$, all five parallel lines have exactly five entries.

Then every row has **the same number of occurrences of each value**. The order of the entries can still differ.

The [previous proof](branch-digits.md) supplies the first two conditions. For the third, [the column bounds](../../TorusFiveSparseLine.lean) give six for three columns. With four occupied columns, any three have at most five entries in total. Adding the four inequalities gives three times the total at most twenty. Five occupied columns have one entry each. The outside point gives the last condition.

1. Each row has one of [55 vectors of counts](../../TorusFiveTest.lean). Lean verifies coverage by [checking the ten possible triples](../../TorusFiveChoices.lean) of each graph of five values.
2. Start the numbering of rows with a row containing a value at least three times. Translate and rescale the values so the repeated value is zero and a second value, if one exists, is one. Renumber the inputs by an affine bijection so the balanced direction has slope one. The first row now starts with $(3,2)$, $(4,1)$ or $(5,0)$ and has three zeros after these entries. The [change of coordinates](../../TorusFiveIdentical.lean) preserves the hypotheses used in the test.
3. Build the choices for rows 1 and 2, then separately for rows 3 and 4. A choice is discarded if it already violates a line bound with row 0. For the balanced lines the sum of the five counts, weighted in order by $1,6,36,216,1296$, has to be $7775$. Only pairs with this combined weight need checking. [Soundness of the filters](../../TorusFiveSound.lean) uses only the forward implication of this identity.
4. The kernel evaluates the remaining line tests in the cases of [three](../../TorusFiveCheck3.lean), [four](../../TorusFiveCheck4.lean) and [five](../../TorusFiveCheck5.lean) occurrences. In each case all four other vectors coincide with the first.

## Contradiction at the final digit

If all 25 entries have the same value of $f_i(k)$, the block is constant modulo 625. This contradicts [the earlier theorem](../../TorusFiveVaries.lean).

Otherwise fix a value occurring at least three times in every row. The second value in the other four rows supplies every nonzero slope from this value. This [forces agreement on the next digit](../../TorusFiveLocked.lean) within each row among the selected entries. Thus they have the form

$$
T(x+5i+25k)=a'+625C_i+3125D_{ik}.
$$

Three points $(i,C_i)$ on a common line would give a projection with at least nine selected entries in three columns, exceeding six. At this last level even slope zero is tested. Hence from each row, [the four other rows represent four different directions](../../TorusFiveStack.lean).

Each direction is unavailable to partners within the row itself. Yet any anchor has at least two other selected entries in its row. Their two directions must be distinct, and only one of the five directions remains. [The contradiction](../../TorusFiveStackLimit.lean) completes [the exclusion of the outside point](../../TorusFiveNoPartner.lean).

## Verification status

This work extends [v1.2.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.2.0). It makes no claim of publication priority. The larger value $390{,}625$ still relies on the separate computational argument and awaits a complete Lean proof. The general simple formula for all widths is open in this project. The archive includes [the exact period at width 27](../ternary.md), [the theorem for separated primes](../linear-range.md) and [the heavy group obstruction](heavy-groups.md).

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../../LICENSE).
