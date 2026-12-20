# Two restrictions on rows at width 125

> **Research history.** This note records an earlier stage of the width-125 proof. Its progress statements describe that stage. For the final result see the [completed prime-cube classification](../all-prime-cubes.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

At width 125 the [least period has two possibilities](../finite-test.md). It is $78{,}125$ if a valid table of 125 entries exists and $390{,}625$ otherwise. We proved [all entries would have to agree modulo five](first-digit.md). Here are two more restrictions, one forcing repetitions and one ruling them out near the last digit.

Write the inputs as $x+5i+25k$. A fixed $x$ gives a block. Fixing $i$ as well gives a row with five entries.

## A value repeated at least 3, 2 and 2 times

Suppose a block agrees on its first two or three output digits, taken from the least significant end. Look at the next digit. If it varies in every row, then **one value must occur at least three times in a row and at least twice in each of two other rows**. This is [dense125](../../TorusFiveDense.lean). It does not specify which value or which rows.

The [previous result](branch-digits.md) supplies a triple somewhere in the block. The rest of the argument applies to any five rows of five digits with these properties.

* The graph within each row has no three points on an inclined line, meaning a line of nonzero finite slope.
* Between rows the [projection bounds](../../TorusFiveRules.lean) hold for every inclined line. In particular a line meeting three rows has at most six entries in those rows, counting repeated values.
* Each row varies, and a triple occurs in at least one row.

Mark one most frequent value in each row. Each mark has weight at least two by the [possible multiplicities](../../TorusFiveChoices.lean). If its weight is less than four, a second value in the row also has weight at least two.

Suppose the conclusion fails. From a mark of weight at least three, all the directions to values of weight at least two in the other four rows are distinct. A shared inclined direction would contribute at least seven entries. A shared horizontal direction would give the desired repetitions. There are just five directions. Thus at most one of the other four rows can have a mark of weight below four. Repeat the count from one of the marks of weight four. This shows [at least four rows have marks of weight four](../../TorusFivePacked.lean).

The five marked points have no collinear triple. Changing any one mark to a different occupied value in the same row still cannot create an inclined triple. Such a triple would have weight at least $1+2+4=7$. But the [elementary five-point check](../../TorusFiveRigid.lean) shows that in at least one of the first two rows, every different value creates an inclined triple. It tests the ten triples after translating the first mark to height zero. This proves [the general claim](../../TorusFiveDensity.lean).

## Three rows in one block exclude two in another

Here the values refer to the full output entries. Suppose in one block there are three rows in which all fifteen outputs agree on $c$ modulo 625. Choose any $e$ congruent to $c$ modulo 125. **In any different block, at most one row can have all five entries congruent to $e$ modulo 625.** See [three_two125](../../TorusFiveConstantRows.lean).

This proves a restriction used in Section 4 of the [working argument](width-125.md). It replaces the enumeration of three-row patterns there with the following counting proof.

Assume two such rows exist in the second block. Inside each block on the chosen rows, write the output as $a+125b+625C+3125D$ modulo $15625$. The first three digits $a$ are common to both blocks. The fourth digit $b$ is fixed separately in each. The digit $C$ [varies in each selected row](../../TorusFiveComing.lean), since otherwise the final digit would require all directions, conflicting with another row.

**Ten entries cannot fit.** If the first block had a triple of equal $C$ in one row, the final digit of that triple would leave at most two available directions to the other two rows. Each such direction can carry at most four entries from those rows. If it touches both, the projection bound gives at most $6-3=3$. If it touches just one, the variation of $C$ gives at most four. The two rows contain ten entries. This [contradiction](../../TorusFiveLimited.lean) means each of the three rows has multiplicities $2,2,1$.

**Comparing the blocks.** Let $s$ be the slope between their $(x,b)$ points, including slope zero. Group entries by $C-si$ in each block. If two rows in one block contribute positive counts $m,n$ to the same group and there are $r$ occupied groups in the opposite block, then

$$
m+n+r\le 6.
$$

Indeed each occupied group on the opposite side determines a [different second digit of the slope](../../TorusFiveOther.lean). In the resulting projections the final ordinates in each of the two rows are distinct, and the two sets of ordinates stay disjoint under the corresponding relative translations. The [translation bound](../../TorusFiveTranslate.lean) gives the [inequality](../../TorusFivePairBound.lean).

Each block uses at least two groups because $C$ varies in each row. If the second block used only two, both its selected rows would occupy both groups. The inequality would allow at most four entries in each group, too few for ten entries. So the [second block occupies at least three groups](../../TorusFiveBins.lean).

In the first block each of the three rows has two values occurring twice. This gives six pairs in five groups. Two different rows must contribute a pair to the same group, which gives $2+2+3>6$. That [finishes the proof](../../TorusFiveThreeTwo.lean).

## Status

These results extend [v1.2.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.2.0). The proposed period $390{,}625$ still relies on the separate computational argument and awaits a complete Lean proof. The project has no simple formula for every width and makes no claim of publication priority. The archive also includes the [exact period at width 27](../ternary.md), [the theorem for separated primes](../linear-range.md) and [the heavy group obstruction](heavy-groups.md).

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../../LICENSE).
