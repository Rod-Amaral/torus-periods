# Five necessary cases at width 81

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> Research history. The [complete proof at 81](ternary-four.md) supersedes the earlier open cases. The [next two powers](full-proof-status.md) have separate results.

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

The [two-digit theorem](uniform.md) forces every output $z$ of a compatible graph at width 81 and height $3^9$ to equal a common $P$ modulo nine. In this part we reduce all possibilities to five cases. Everything through [the final reduction](../../proofs/Growth/TorusFiveWingFocus.lean) is checked in Lean.

## From nine inputs to a short list

Write $x=h+3i+9j+27k$ with digits in $\mathbb F_3$. Among inputs with fixed $h,i$, group points by their next output digit $u$, meaning $z\equiv P+9u\bmod 27$. Denote the number in this group by $n$. As in the [block argument](uniform.md), the three choices of $k$ at fixed $j$ stay together, so $n$ is 0, 3, 6 or 9. The counts for the three $u$ are either $0,0,9$ or $0,3,6$ in some order.

For this group write $x,y$ for the free capacities at level one in the two nonzero directions, in units of nine after rounding down. We reuse the notation $x$ for a capacity only after the input digits have been fixed. The following table describes how the group can split by the next output digit $v$, where $z\equiv P+9u+27v\bmod81$.

At each $v$, record a three-digit code. Its entries are the types of the three rows indexed by $j$ at the following stage, in increasing order. The six types are $000,001,002,011,003,012$, numbered from zero. Use the more flexible split type whenever a split is allowed. As in [the stationary bound](wing.md), both staying together and splitting are covered. Leading zeros in the codes may be dropped. The table gives unordered triples of these codes over $v$.

| Label | $n$ | Free capacities | Possible triples |
|---|---:|---|---|
| 0 | 0 | any | $(0,0,0)$ |
| 1 | 3 | some capacity below 3 | $(0,0,4)$ |
| 2 | 3 | both 3 | $(0,0,5)$ |
| 3 | 6 | both below 3 | $(0,0,44)$ |
| 4 | 6 | just one 3 | $(0,0,44)$ or $(0,4,4)$ |
| 5 | 6 | both 3 | $(0,0,55)$ or $(0,4,4)$ |
| 6 | 9 | both at least 2, some below 3 | $(0,111,222)$ or $(0,112,122)$ |
| 7 | 9 | both 3 | the options for 6, also $(1,11,233)$ or $(1,22,112)$ |

For $n=9$ neither of the first three input digits has changed the output at that same digit. The [prefix-code equality](kraft.md) therefore forces each of the three final input rows to split. This is [the last mark](../../proofs/Growth/TorusFiveWingMark.lean). A group of nine cannot have either free capacity below two. See [the table check](../../proofs/Growth/TorusFiveWingCatalog.lean) and [the deduction](../../proofs/Growth/TorusFiveWingRegister.lean).

## Three rows at a time

Fix $h$ and let $M(i,u)$ count the points with output digit $u$ as above. Write
$$
 B_M(i,u,r)=M(i+1,u+r)+M(i-1,u-r).
$$
Since all outputs agree modulo nine, the outside charge at level one in a nonzero direction $r$ is exactly $3B_M(i,u,r)$. Thus $M$ determines the labels in the table. At each $u$, sort the three labels for $i$ to obtain a code $g$. [Only seven unordered triples of codes](../../proofs/Growth/TorusFiveWingSeven.lean) occur across $u$.

| Codes across $u$ | Numbers of points divided by three, in the same order |
|---|---|
| 000, 000, 777 | 0, 0, 9 |
| 000, 001, 566 | 0, 1, 8 |
| 000, 011, 446 | 0, 2, 7 |
| 000, 111, 333 | 0, 3, 6 |
| 000, 113, 133 | 0, 4, 5 |
| 001, 011, 344 | 1, 2, 6 |
| 001, 033, 113 | 1, 4, 4 |

For the next test fix $h,u$. Let $N(h,u)$ be the population in the right column, so the outside charges from other first branches in the two nonzero directions at level two are $3a,3b$ with $a=B_N(h,u,1)$ and $b=B_N(h,u,2)$. The charge from these branches in direction zero is $3(18-a-b)$.

Take one choice in each row of the first table and arrange the three entries on the digits $v$. Let $D(i,v)$ be the resulting number of points, read by summing the sizes of the three types in each entry. For example $112$ has size $1+1+2=4$. At each occupied cell we need
$$
 s=a+B_D(i,v,1)\le9,\qquad t=b+B_D(i,v,2)\le9.
$$
The [four-digit bound](../../proofs/Growth/TorusFiveWingCosts.lean) also gives, with $R$ the three types in the entry,
$$
 18-a-b+B_D(i,v,0)
 +3 S(R,\lfloor(9-s)/3\rfloor,\lfloor(9-t)/3\rfloor)\le45.
$$

There is a useful counting shortcut for $g=777$. If $a\ge5$, look at the three parallel lines of slope 1 in the array $D$. A line with at least two occupied cells has total at most eight, because at each occupied cell all the others together have weight at most four. A line with one occupied cell has total at most six by the first table. Thus 27 points would need to fit in space for at most 24. This [parallel-line argument](../../proofs/Growth/TorusFiveWingLines.lean) also gives $b\le4$.

## The five cases

After [checking the other rows](../../proofs/Growth/TorusFiveWingRuling.lean) and [combining their restrictions](../../proofs/Growth/TorusFiveWingRouted.lean), we obtain a digit $u$ with one of the following five triples across $h$. Each entry gives the code $g$ and the smaller and larger of $a,b$. The second entry occurs twice.

| Case | One branch | Each of the two others |
|---|---|---|
| I | $(777,0,0)$ | $(777,0,0)$ |
| II | $(566,0,0)$ | $(777,0,1)$ |
| III | $(777,1,1)$ | $(566,0,1)$ |
| IV | $(033,0,0)$ or $(113,0,0)$ | $(777,1,4)$ |
| V | $(001,0,0)$ | $(777,4,4)$ |

The last two cases separate the possible alignments of rows with the same population pattern. The conclusion at this stage is necessary. It asserts no existence in any of the five cases.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
