# The exact least period for every prime-cube width

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

For a fixed grid width $m$, let $L(m)$ be the smallest positive shift in height that always preserves the maximum number of points with no three on one wraparound line. Heights start at 1. A wraparound line is a translate of a cyclic subgroup, and point sets consist of distinct grid points.

**For every prime $p$, the least period at width $p^3$ is**

$$
L(p^3)=
\begin{cases}
2^5 & p=2,\\
5^8 & p=5,\\
p^7 & p=3\text{ or }p\ge 7.
\end{cases}
$$

Every valid period is a positive multiple of this number, and every positive multiple works. The [unified Lean theorem](../TorusFivePrimeCubes.lean) is `Torus.all_prime_cubes_iff`. The least-element form is `Torus.all_prime_cubes_least`.

| Prime | Grid width | Least period |
| ---: | ---: | ---: |
| 2 | 8 | 32 |
| 3 | 27 | 2,187 |
| 5 | 125 | 390,625 |
| 7 | 343 | 823,543 |
| 11 | 1,331 | 19,487,171 |

The exception at 125 means that a single rule $p^7$ for all odd primes would give the wrong answer. In particular, a shift of 78,125 fails for at least one height. [The width-125 proof](../TorusFiveExact.lean) proves this failure, the least period and the divisibility test without assuming the output of any external program.

## Guide to the proof

The case $p=2$ follows from the [power-of-two theorem](../TorusAll.lean). For $p=3$ a [nine-entry construction](ternary.md) meets the lower bound. For $p\ge 7$ the [general construction](../TorusPrimeCubes.lean) gives $p^7$ and the odd-power bound proves it is minimal. The rest of the proof concerns $p=5$.

### Why there are just two candidates at 125

The [lower and upper bounds](../TorusPencilCriterion.lean) imply that $L(125)$ is either $5^7$ or $5^8$. The [finite criterion](../TorusPencilFinite.lean) shows that the smaller value would require a table with 125 inputs and integer outputs between 0 and 15,624. Its outputs must respect congruences, and certain triples must avoid common slopes. These conditions are formalized in `Torus.Pencil.Valid`. The [finite-test note](finite-test.md) explains how they arise from the original point-set problem.

Write an input as $x+5i+25k$, where $x$ indexes a block, $i$ a row and $k$ a position. Each index takes five values. Write the six base-five digits of each output as $a,F,A,B,C,D$ starting at the least significant digit.

### Where a table could still vary

The [first digit](derivations/first-digit.md) is constant. One [constant block](derivations/constant-block.md) for $F$ implies agreement of $F$ on [at least 21 rows](derivations/four-rows.md). A [two-direction argument](derivations/constant-prefix.md) then rules out even a single exceptional row. Thus all outputs would have to agree modulo 25.

By contrast, [no row can be constant modulo 125](../TorusFiveNoFull.lean). In each block a third digit $A$ occurs at most 17 times. The [counting argument](derivations/mass-bounds.md) also gives an obstruction for three blocks. A line of nonzero slope in the $(x,A)$ plane cannot contain three distinct blocks with counts at least eleven, eight and eight respectively.

### Finishing the count argument

Consider the frequencies of $A$ in each of the five rows of one block. The points within a row avoid nonhorizontal triples in the five-element field. Their frequency vectors are among [55 possibilities](../TorusFiveChoices.lean), five of which would give a constant row. The [paired-row obstruction](derivations/paired-rows.md) and its [application to blocks](derivations/branch-digits.md) ensure some row has a triple. Reindex that row as zero and label its repeated value zero. Rescale a second value to one. The first row now starts with multiplicities three and two or four and one.

For an inclined line through the five rows in the $(i,A)$ plane, sum the counts it meets. If three or more rows contribute, that sum cannot exceed six. The [row check](../TorusFiveScan.lean) applies this restriction, first to partial rows and then to all five. Both [the triple case](../TorusFiveScan3.lean) and [the quadruple case](../TorusFiveScan4.lean) use Lean kernel reduction. The [coverage proof](../TorusFiveDecode.lean) shows that no allowed profile is discarded. The only exceptional pattern of totals eleven, eight and six is [identified](../TorusFiveDecodePattern.lean) and [excluded geometrically](../TorusFiveNoPattern.lean).

The [conclusion of this check](../TorusFiveSucceeds.lean) in the original coordinates is as follows. In each block choose two different values with counts at least eleven and eight respectively. They can be chosen so that one of these alternatives holds.

1. One of the chosen values occurs at least three times in three different rows.
2. One of them occurs four times in two different rows.
3. Both values occur at least twice in every row.

The eleven, eight and eight obstruction lets us apply [the two-value support lemma](../TorusFiveSupport.lean). The selected pair is the same in all five blocks, possibly in a different order. From either value the other gives all four nonzero exterior directions. The same value in another block also reserves a terminal direction.

For either chosen value, groups of three or more share a fourth digit, and the fifth digit is fixed within each group. Each other large group requires a distinct terminal direction. None can use the [reserved direction](../TorusFiveUnused.lean), since two groups of size three would overflow a projection of capacity five. A triple leaves at most two directions free. A quadruple leaves at most one. These [limits](../TorusFiveFew.lean) exclude alternatives 1 and 2.

Thus both values occur at least twice in every row. The value occurring at least eleven times occurs at least three times in some row. This is precisely [the condition](../TorusFiveDouble.lean) that the [heavy-group obstruction](derivations/heavy-groups.md) rules out. Hence there is no valid table. The smaller period fails and $L(125)=390{,}625$.

## Scope and reproducibility

The [final Lean entry point](../TorusResults.lean) collects the results, including the [mixed-width formula](linear-range.md). For example, the [cube-product corollary](../TorusFiveCubeProduct.lean) gives $L(31{,}375)=3{,}076{,}220{,}703{,}125$ and $L(78{,}875)=97{,}207{,}275{,}390{,}625$. The [earlier computer search](derivations/width-125.md) motivated parts of the argument. Its code and the intermediate research notes are included for context. The kernel checks the proof independently.

For general widths the [finite characterization](../TorusAll.lean) still requires a combinatorial calculation. A simple formula for every width remains open. This project makes no claim of publication priority or external peer review.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../LICENSE).
