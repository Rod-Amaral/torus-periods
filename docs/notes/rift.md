# A pair that must lose agreement at width 729

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $z$ be a [feasible graph](two-digit-threshold.md) at width $729=3^6$, height $3^{14}$. Suppose its outputs agree modulo $243$. The [two-point theorem](../../proofs/Depth/TorusFiveArborRiftWitness.lean) gives inputs $x,y<729$ and $1\le j\le5$ such that

$$
3^j\mid y-x,\qquad
3^6\mid z(y)-z(x),\qquad
3^{6+j}\nmid z(y)-z(x).
$$

Thus among inputs of some color at digit five, agreement on $j$ initial input digits does not buy $j$ additional output digits. We count from digit zero. The [equivalent exclusion](../../proofs/Depth/TorusFiveArborRiftMain.lean) says it is impossible to have [gain six](canopy.md) on every color. All three colors are allowed. There can be any number of monochrome trios. This strengthens the [earlier result for split trios](chord.md).

This is a necessary condition on one branch of the width-729 problem. It leaves open whether the least period is $3^{14}$ or $3^{15}$.

## Every block at larger powers of three

The [general version](../../proofs/Depth/TorusFiveArborRiftEvery.lean) applies for $m\ge6$ at width $3^m$ and height exponent $2m+2$ if all outputs agree modulo $3^{m-1}$. In **every** input residue class modulo $3^{m-6}$ there are two inputs $x,y$ and an integer $\max(1,m-6)\le j<m$ with
$
3^j\mid y-x,\qquad 3^m\mid z(y)-z(x),\qquad 3^{m+j}\nmid z(y)-z(x).
$
Thus at least $3^{m-6}$ disjoint pairs are required. The proof fixes the first $m-6$ input digits and removes the same number of output digits. On the resulting 729 inputs the counting argument uses direction levels $m$ and $m+1$ in place of six and seven. The available capacity is unchanged. The proof below treats $m=6$.

## Proof by contradiction

Assume gain six on all colors. A row is one class modulo three, a trio one class modulo 243. All points in a trio are either the same color or have a two-to-one split. In row $i$ and color $A$ write

* $M_{iA}$ for the number of trios with majority $A$, including monochrome trios,
* $S_{iA}$ for the number of trios containing $A$,
* $K_{iA}$ for the number of trios entirely colored $A$,
* $z_i=\sum_A K_{iA}$ for the number of monochrome trios in that row.

The number of points of color $A$ in row $i$ is $b_{iA}=M_{iA}+S_{iA}+K_{iA}$. Write $T_A=\sum_i b_{iA}$. The row sums of $M$ and $S$ are $81$ and $162-z_i$ respectively. Each $T_A$ is at most 298 by the [integer bound](../../proofs/Depth/TorusFiveArborCanopyBound.lean), so each is at least 133.

### Rules for the three rows

Take distinct rows $i,j,k$ and distinct colors $A,B,C$. The [slope argument](chord.md) still gives
$$
 M_{iA}>0\implies M_{jB}+S_{kC}\le81,\qquad
 S_{kC}>0\implies M_{iA}+M_{jB}\le81.
$$
With [a monochrome trio](../../proofs/Depth/TorusFiveArborBloomCover.lean) we also have
$$
 K_{iA}>0\implies S_{jB}+S_{kC}\le81.
$$
Indeed, project from a point of color $A$ in that trio. An overlap of the two sets of shortened slopes would place all three copies of $A$ and one point of $B$ in a single group of three slots viewed from $C$.

At least one monochrome trio exists by [the previous theorem](../../proofs/Depth/TorusFiveArborChordWhole.lean). Every color wins somewhere. Otherwise either one color wins everywhere or two win and the third occurs in at most one third of the trios. The [induction for the third color](../../proofs/Depth/TorusFiveArborBloomTable.lean) only needs the second displayed rule when the third color never wins. Both alternatives contradict $133\le T_A\le298$. See [all_win](../../proofs/Depth/TorusFiveArborRiftGroup.lean).

### Cost of monochrome trios

The main [numerical inequality](../../proofs/Depth/TorusFiveArborQuotaLimit.lean) is
$$
 b_{iA}\le119,\qquad T_A+5b_{iA}+16K_{iA}\le810.
$$
Summing it over colors or rows, respectively, and using $3K_{iA}\le b_{iA}$ yields
$$
 z_i\le30,\quad T_A+2\sum_iK_{iA}\le303,\quad K_{iA}\le21.
$$

Here is how to obtain the numerical inequality. Within any input block let $h$ count the points of the chosen color, $g$ count its monochrome trios and $p$ bound the [direction charges](reserve.md) at levels six and seven for each such point, measured in the block's own units. At the root $p=1215$. For a nonempty child of population $h'$ we can take a bound $p'$ with
$$
 h+3p'\le h'+p.
$$
This follows by [charging all like-colored exterior points](../../proofs/Depth/TorusFiveArborQuotaStart.lean). A monochrome trio requires at least three units by the [basic reserve bound](../../proofs/Depth/TorusFiveArborReserveBill.lean). Thus a block of nine containing one has $p\ge h+6$, and a block of 27 containing one has $p\ge h+24$.

In a block of 81 let $h_j,g_j$ be the counts in its three blocks of 27. For every $g_j>0$,
$$
 p\ge h+2h_j+72\ge h+6g_j+72.
$$
If all three are positive then $3p\ge5h+216$. These are [local inequalities](../../proofs/Depth/TorusFiveArborQuotaInner.lean). When $240\le e\le316$ and $3p\le e+h$, they imply
$$
 3h+16g+135\le e.
$$
For $g>0$ split according as the largest $g_j$ is at least three, two or one, treating the case of three twos separately. The [arithmetic](../../proofs/Depth/TorusFiveArborQuotaTight.lean) uses $3g\le h$. For $g=0$ the [integer recurrence](../../proofs/Depth/TorusFiveArborQuotaData.lean) suffices.

For a row of 243 write $b=b_{iA}, K=K_{iA}$ and $P$ for its charge bound, so $T_A+3P\le1215+b$. The recurrence forces $b\le119$ and gives the result directly when $K=0$. Otherwise $e=P-b\ge240$ by the 81-point estimate. If $e\le316$, [sum over the three blocks of 81](../../proofs/Depth/TorusFiveArborQuotaUpper.lean) to obtain $6b+16K+405\le3P$. If $e>316$, use $T_A\ge133$ and $3K\le b$.

### Why the row counts are impossible

[Every color wins in every row](../../proofs/Depth/TorusFiveArborRiftActive.lean). Suppose $A$ does not win in $i$. Then $B,C$ both do since $M_{iB},M_{iC}\le59$. Let $A$ win in $j$, with $k$ the remaining row. The first slope rule gives $S_{kB}+S_{kC}\le81$, so $S_{kA}\ge51$. If $B$ wins in $j$, then $S_{kA}+S_{kC}\le81$ and $S_{kB}\ge51$. Thus $C$ cannot also win in $j$, since then all three counts in $k$ would be at least 51. The two large counts force $M_{jA},M_{jB}\le30$ by using $C$ in $i$, impossible. The case where $C$ wins in $j$ is symmetric.

Consequently $M_{iA}+S_{jB}\le81$ whenever $i\ne j$ and $A\ne B$. Summing gives $2S_{iA}\le81+M_{jA}$. If $K_{iA}>0$, the monochrome rule in both orders implies
$$
 S_{jA}+S_{kA}\ge162-z_j-z_k\ge102.
$$
Write $E=z_j+z_k$. The previous bounds now give $M_{iA}\ge81-E$, $M_{jA}+M_{kA}\ge162-2E$ and $S_{iA}\ge162-2E-z_i$. Adding and applying the column inequality yields
$$
 264+3\sum_l K_{lA}\le6E+z_i.
$$
Hence every row contains a monochrome trio. An empty row would give $E\le30$ for a nonempty one. At least two rows have $z_i>21$. Otherwise the remaining row would have at most six monochrome trios of each color, at most 18 altogether. Applying the inequality to one of the first two rows would then give $E\le39$, again impossible. See [the row bounds](../../proofs/Depth/TorusFiveArborRiftRow.lean).

There is [no choice](../../proofs/Depth/TorusFiveArborRiftColumn.lean) of monochrome trios of three distinct colors in three distinct rows. For such a choice the six off-diagonal entries of $S$ would total at least $3\cdot102$ by the exterior lower bound, but at most $3\cdot81$ by the monochrome rule. On the other hand, if $A$ occurs as a monochrome trio in all three rows, summing the exterior lower bounds gives $\sum_i S_{iA}\ge243-\sum_i z_i$. Then $\sum_i M_{iA}\ge243-2\sum_i z_i$. The column inequality forces at least 61 monochrome trios of colors other than $A$.

Take the two rows with more than 21 monochrome trios. Each contains at least two colors of such trios. Choose a monochrome trio of color $A$ in the remaining row. Each of the two larger rows must offer another color. These choices must agree, say $B$, and neither of those rows can offer a third color. Both therefore offer $A$ as well. The remaining row cannot offer a third color either. Hence at least 61 monochrome trios have color $B$, which means all three rows offer $B$ since each has at most 21 of any color. Applying the same argument to $B$ forces at least 61 of color $A$. This [contradicts](../../proofs/Depth/TorusFiveArborRiftEndgame.lean) the total limit of 90.

## Verification

The 24 new modules passed targeted Lean checks with warnings treated as errors and cached dependencies. The axiom logs cover [13 results on counting](../../checks/targeted/bloom-axioms.txt), [23 on direction charges](../../checks/targeted/quota-axioms.txt) and [30 on the contradiction and the witness](../../checks/targeted/rift-axioms.txt). Only standard axioms occur. The exploratory numerical optimization is unnecessary for verification. The small tables in the proof use kernel evaluation.
