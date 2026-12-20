# A valid table must have constant residue modulo five

> **Research history.** This note records an earlier stage of the width-125 proof. Its progress statements describe that stage. For the final result see the [completed prime-cube classification](../all-prime-cubes.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

The [criterion at width 125](../finite-test.md) has two cases. The least period is $78{,}125$ if a valid table of 125 entries exists and $390{,}625$ otherwise. We now know that **every such table must use just one output residue modulo five**. This is [flat125](../../TorusFiveFlat.lean). It settles Section 3 of the [working argument](width-125.md).

## What the proof excludes

Represent an input as $x+5i+25k$, with each digit between zero and four. Fixing $x$ gives a block of 25 entries. Fixing $i$ within that block gives a row of five.

The main step is [separate125](../../TorusFiveSeparate.lean). Suppose two blocks agree throughout on the same output value modulo 25. Suppose also that the outputs in each individual row agree modulo 125. The two blocks must be the same.

If the table varied modulo five, the [odd-field repetition theorem](../../TorusPencilReduction.lean) would give two distinct blocks sharing the first output digit. The [first digit restriction](../../TorusPencilLock.lean) and [descent](../../TorusPencilHeight.lean) imply exactly the hypotheses of the main step. [These deductions](../../TorusFiveCopy.lean) preserve the index of every table entry. This would make the two distinct blocks identical, a contradiction.

## Why the main step holds

Suppose there are two distinct blocks as above. Write their outputs as

$$
a+25A+125B+625C+3125D \pmod {15625}
$$

with the same $a$ for both blocks and with $A,B,C,D$ digits from zero to four. The digit $A$ is fixed along each row, and it must take at least two values in each block by [uniqueness](unique-block.md).

**Two more digits become fixed along each row.** A row in the same block with a different $A$ supplies a nonzero direction forbidden within the row at the level of $B$. A varying digit on a whole row would require all four nonzero directions, so $B$ is constant there. Another block with a different $A$ somewhere gives the analogous conclusion for $C$. See [the full row lemma](../../TorusFiveRowPrefix.lean) and [the resulting form](../../TorusFiveStable.lean).

**No two blocks can share an $A$ value under these hypotheses.** The five entries of a row now use all five directions at the last digit $D$. An entry in the opposite block with the same $A$ would already occupy one of them. Likewise, within one block, rows with the same $A$ must have different $B$. See [apart and different](../../TorusFiveApart.lean).

**Each value of $A$ occurs in at most two rows of either block.** If it occurred in three rows, mark their points $(i,B_i)$. A common line would give a projection with five entries in each of three columns, exceeding the bound of six in total. So the three points determine [three different nonzero directions](../../TorusFiveAngle.lean).

The opposite block supplies at least two nonzero directions from this $A$ to its own $A$ values. For each of these directions $s$, the entries with the original $A$ and any one specified value of $B_i-si$ occupy a [bucket of size at most five](../../TorusFiveOuterBound.lean). If a pair of rows used $s$ as its joining direction, both rows would land in the same bucket and fill ten positions. [The two sets of directions are therefore disjoint](../../TorusFiveAvoids.lean). Three plus two exceeds the four nonzero directions in the field.

Now [each block needs at least three distinct values](../../TorusFiveLarge.lean) of $A$ to cover its five rows. The two blocks would need six distinct digits in base five.

## Status

The first digit is fixed. Two cases remain to be formally excluded at width 125, according to whether the second digit varies or is fixed. The proposed period $390{,}625$ still relies on the separate computational argument. The general simple formula for every width remains open in this project.

This work extends [v1.2.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.2.0), with no claim of publication priority. The archive includes the [exact period at width 27](../ternary.md), [the theorem for separated primes](../linear-range.md) and [the heavy group obstruction](heavy-groups.md).

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../../LICENSE).
