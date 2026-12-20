# A block with three constant digits is unique

> **Research history.** This note records an earlier stage of the width-125 proof. Its progress statements describe that stage. For the final result see the [completed prime-cube classification](../all-prime-cubes.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

At width 125 the [least period has two possibilities](../finite-test.md). It is $78{,}125$ if a valid table of 125 entries exists and $390{,}625$ otherwise. We prove one more restriction on any such table.

## The new restriction

Split the inputs into blocks $x+5i+25k$, one block for each remainder $x$ modulo five. Within a block we call the five entries for a fixed $i$ a row.

**Uniqueness.** Suppose a block has every output congruent to $a$ modulo 125. If another block has all outputs congruent to $a$ modulo 25, the two blocks must be the same. See [unique125](../../TorusFiveNoPeers.lean).

By the [propagation theorem](third-digit.md), the second block would also agree with $a$ modulo 125. The proof below excludes that possibility for two distinct blocks. This settles the case of two blocks with the same three constant digits in Section 3 of the [working argument](width-125.md).

## Why the two blocks cannot coexist

Suppose there are two such blocks. In either block, write each output as

$$
a+125B+625C+3125D \pmod {15625}
$$

with $B,C,D$ digits from zero to four. A cell consists of the entries with a specified value of $B$ in a single row.

1. **Every row has at least two values of $B$.** The whole block cannot have constant $B$ by the [earlier restriction modulo 625](branch-digits.md). If a row has constant $B$, a different value in another row [forces constant $C$](../../TorusFivePeers.lean) in the first row. The five entries then use every direction on the final digit. The other block supplies a forbidden outside direction.
2. **Every cell with three or more entries has constant $C$.** In fact, for any digit value that fills no row, a cell of size $m\ge3$ has [at least $6-m$ nonzero directions](../../TorusFiveExposure.lean) to other rows. A varying digit on $m$ entries would itself need at least $m-1$ nonzero directions. These two sets must be disjoint, which is impossible with only four nonzero directions. See [the partial graph argument](../../TorusFivePartial.lean) and [cell_fixed](../../TorusFiveCell.lean).
3. **Each block has exactly two values of $B$.** The [row theorem](../../TorusFiveVaries.lean) gives a cell of at least three entries in each block. Within that cell, three points on the final digit occupy [three different directions](../../TorusFiveFreedom.lean). Each value of $B$ in the opposite block needs a different one of the two remaining directions. This bounds the number of values there by two. The first step also gives the lower bound. See [Peer.two](../../TorusFiveAvailable.lean).
4. **Each value of $B$ can be in the majority in at most two rows.** For a fixed $B$, the two available directions are determined by the two values in the other block, independently of the row. If three rows had a majority of that $B$, mark their three points $(i,C_i)$. A common line would put at least nine entries in three columns of a projection where at most six are possible. Consequently the three joining directions are distinct. All would have to belong to the same set of two available directions. This is the [triangle argument](../../TorusFiveTriangle.lean).
5. Each of five rows has a majority of one of two values. The previous step allows at most four rows, giving the [contradiction](../../TorusFiveNoPeers.lean).

## A separate obstruction

We also excluded a [specific arrangement with totals 11, 8 and 6](../../TorusFiveNoPattern.lean). For some $A\ne0$, one row contains three copies of $c-A$ and two of $c$. Each of the other four contains two copies of $c-A$, two of $c+A$ and a single $c$. The extra point in the first row [restricts the orientations of the other pairs](../../TorusFiveExceptional.lean), which forces an inconsistent set of equations. The theorem assumes this row pattern. Totals alone do not form its hypotheses.

## Status

This work extends [v1.2.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.2.0). The proposed value $390{,}625$ still relies on the separate computational argument and awaits a complete Lean proof. The project has no simple formula for every width and makes no priority claim. The archive also includes the [exact period at width 27](../ternary.md), [the theorem for separated primes](../linear-range.md) and [the heavy group obstruction](heavy-groups.md).

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../../LICENSE).
