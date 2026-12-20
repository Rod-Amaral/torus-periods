# An entire block agrees modulo 25

> **Research history.** This note records an earlier stage of the width-125 proof. Its progress statements describe that stage. For the final result see the [completed prime-cube classification](../all-prime-cubes.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

At width 125 the [least period has two possibilities](../finite-test.md). It is $78{,}125$ if a valid table of 125 entries exists and $390{,}625$ otherwise. We proved [all entries would have to agree modulo five](first-digit.md). The new result is [block25](../../TorusFiveBlock25.lean).

**In every valid table there is a remainder $x$ modulo five such that all 25 outputs at inputs with remainder $x$ agree modulo 25.**

This excludes the case of five variable blocks in Section 4 of the [working argument](width-125.md). It uses the two [row-counting results](row-counts.md). The proof no longer needs the separate search through second-digit assignments.

## Grouping the 125 entries into 25 rows

Write an input as $x+5i+25k$, where $x$ labels a block, $i$ a row and $k$ an entry. Use digits in order from the least significant end. By compatibility and the first-digit theorem the output can be written as

$$
a+5F(x,i)+25A+125B+625C+3125D.
$$

Suppose that in every block the digit $F$ varies with $i$. In each row, $A$ is then fixed by the presence of a different $F$ in another row of the block. The digit $B$ is fixed there by a different $F$ somewhere in another block. This follows from the [direction restriction](../../TorusFiveRaise.lean) and [the digit calculation](../../TorusFiveActive.lean).

Each row can now act as one point in a smaller problem. The horizontal position is $x+5i$ and the vertical position is $F(x,i)+5A(x,i)$, both modulo 25. The graph of $F$ within any block has no inclined triple.

For a nonzero slope $s$ and an intercept $t$ in the five-element field, select all the rows satisfying $F(x,i)=sx+t$. The counts of selected rows across the five blocks satisfy all the usual [projection bounds](../../TorusFiveRules.lean). To see this, project the next digit by subtracting a lift of the line, including the carry. A repeated projected value in a block would put ten entries in one column of capacity five if any other block is present. A projected triple across blocks would put at least fifteen entries in three columns where at most six are possible. Consequently the projected values give an arc. See [the full-row argument](../../TorusFiveFullLine.lean) and [the proof of the count bounds](../../TorusFiveAligned.lean). The same operation works one digit further for $A$ among rows sharing one $F$.

## Ruling out a triple in the second digit

If there is a triple repetition of $F$ in some block, the [row-counting theorem](../../TorusFiveDensity.lean) provides three distinct blocks with one value $b$ occurring at least three, two and two times respectively. Choose one such triple of blocks.

In the first block the occurrences of $b$ all have the same $A$ value, say $c$. The [proof](../../TorusFiveMacro.lean) combines the number of slopes supplied by other blocks with the number needed for variation in a row of at least three positions.

Consider the $A$ values at occurrences of $b$ in the other blocks.

1. If a different block also has $A=c$, it supplies a direction on the final digit. Variation of $B$ among those rows of either block would fix $C$ in a row, which would then need all five directions for $D$. Thus $B$ is fixed within each such group. The [three-against-two result](../../TorusFiveConstantRows.lean) now excludes two rows with $A=c$ in the second block. In particular at least one occurrence there has $A$ different from $c$.
2. That different $A$ forbids one nonzero slope and fixes $C$ in the first block's selected rows. Hence no outside occurrence of $b$ can have $A=c$. The selected rows of the first block must have distinct $B$ values, since a repetition would create a conflict on the final digit.
3. Any three such rows in the first block have three distinct nonzero joining directions in the $(i,B)$ plane. The exterior occurrences of $b$ must avoid these directions in the $(x,A)$ plane. At most one nonzero slope remains. This forces [all the occurrences of $b$ onto one inclined line](../../TorusFiveInclination.lean) in the $(x,A)$ plane.
4. Applying the full-row projection to that line gives a total of at most six in the three blocks. The required $3+2+2$ exceeds six.

Thus [each block has two pairs and one singleton](../../TorusFiveSmall.lean) for $F$. The same theorem shows that the two entries of each pair agree on $A$.

## Eliminating the paired case

An inclined line modulo 25 through three points of the smaller problem with distinct first coordinates modulo five is impossible. Each contributes five actual entries to its column, a consequence of [the exact congruence calculation](../../TorusFiveGridView.lean).

The [earlier paired-row obstruction](paired-rows.md) can be expressed using just this property. After a translation and a rescaling, the possible centers of the pairs are constant or quadratic. The constant case fails by the [eight-term identity](../../TorusFiveGridUniform.lean). The quadratic case fails on [seven projected lines](../../TorusFiveGridCurve.lean). These results apply to the smaller grid via [a change of coordinates](../../TorusFiveGridForms.lean). This [contradiction](../../TorusFiveNoActive.lean) proves that at least one entire block agrees modulo 25.

## What remains

The new result leaves the mixed case in Section 4 and the constant second digit case in Section 5. The proposed period $390{,}625$ still relies on the separate computational argument and awaits a complete Lean proof. The project has no simple formula for every width and makes no claim of publication priority.

This work extends [v1.2.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.2.0). The archive includes the [exact period at width 27](../ternary.md), [the theorem for separated primes](../linear-range.md) and [the heavy group obstruction](heavy-groups.md).

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../../LICENSE).
