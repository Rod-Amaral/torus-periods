# Splitting by directions at each digit

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Fix a prime $p$. At the first position where two pairs of base-$p$ digits differ, the two digit pairs determine one of the $p+1$ directions of the affine plane over $\mathbb F_p$. A direction is a slope, including the vertical direction. We read from the units digit upwards. Stop after $m$ positions. Two entries still equal at that point do not conflict.

At each position, for each common prefix of digit pairs, choose a set of directions. A pair conflicts if its first difference lies in a chosen direction at that prefix. An independent layer is a set of entries containing no conflicting pair. Assign each entry $i$ a nonnegative integer $w_i$ saying how many layers must contain it. Entries can be repeated in the data, with a separate index and demand for each occurrence.

**Theorem.** Suppose each choice selects at most two directions or leaves out at most two. The minimum number of independent layers is
$$
\max_{S\ \mathrm{pairwise\ conflicting}}\ \sum_{i\in S}w_i.
$$
This works for every finite list, with no geometric hypothesis. Choices may vary by position and prefix. For $p=2,3$ every choice is allowed. See [the local theorem](../../proofs/Lifts/TorusFiveArborPerfectFree.lean) and [the weighted statement](../../proofs/Lifts/TorusFiveArborPerfectLayers.lean).

The size criterion is sharp even for caps. At any positive number of digits, the guarantee for **every** fixed set of $k$ directions on **every** square cap holds exactly when $k\le2$ or $p+1-k\le2$. See [Five.classification](../../proofs/Lifts/TorusFiveArborPerfectSharp.lean). This is a guarantee by size. The theorem does not classify the individual direction sets between the two ranges.

## The proof

The language is that of perfect graphs. A clique is a set of pairwise conflicting vertices. Any decomposition into layers must use at least the largest total demand on a clique. To prove sufficiency we exhibit an independent set meeting each clique whose demand already equals the available number of layers. We insist on meeting it in a vertex of positive demand. Take this set as one layer, subtract one at the participating vertices, and repeat.

* With two chosen directions, use their line labels as coordinates. Two different digit pairs conflict precisely when in the same row or column. A clique in the resulting rook graph lies within one row or column. Place the demands in a square matrix with row and column sums at most $k$. A matching in its positive entries can meet every row and column of sum $k$. To see this, temporarily add edges between every row and column both below $k$. For Hall's condition on a set of rows, count their entries if all the rows are tight. Otherwise every column outside the neighborhood is tight, and counting those columns gives the same inequality. Take a perfect matching and discard added edges. [Lean uses Hall's theorem](../../proofs/Lifts/TorusFiveArborPerfectHall.lean). The ordinary edge-coloring interpretation is [Kőnig's theorem](https://www.math.lsu.edu/~bogdan/7410/handout.pdf#page=109). For fewer directions an unused coordinate can be filled with a unique label.
* Complementation exchanges cliques and independent sets. The general principle is due to [Lovász](https://www.sciencedirect.com/science/article/pii/0012365X72900064). In our [weighted proof](../../proofs/Lifts/TorusFiveArborPerfectDual.lean), two demands $w,g$ with respective clique and independent-set bounds $k,n$ satisfy $\sum_i w_i g_i\le kn$. Indeed each of the $k$ layers for $w$ has $g$-weight at most $n$. If no clique meets all the tight independent sets in positive weight, assign each positive vertex its frequency among those sets. Every clique then has frequency sum strictly below the number of tight sets. Counting the dot product gives a contradiction. See also [Lovász's characterization](https://sites.math.washington.edu/~billey/classes/562.winter.2018/articles/Lovasz.1972.pdf).
* To [substitute a smaller problem](../../proofs/Lifts/TorusFiveArborPerfectJoin.lean) at each digit pair, take the maximum clique weight within it as its new demand. Conflicts between different parts depend solely on their labels. Every tight clique uses tight cliques in the parts it meets. A layer meeting all tight cliques can thus be selected first among the labels and then inside each selected part. [Iterating through the digits](../../proofs/Lifts/TorusFiveArborPerfectTree.lean) proves the theorem.

For the converse take $p\ge5$ and the five points
$$
(0,0),\quad (1,0),\quad (1,2),\quad (4,2),\quad (4,4).
$$
They form a cap already modulo $p$. Horizontal, vertical and slope one pick out the consecutive pairs, including the last with the first. The five other pairs use at most four further slopes. The resulting cycle of length five has clique number two and cannot be colored with two colors. Its complement is again a cycle of length five. Extra directions unused by the ten pairs can be included as needed to cover every intermediate size.

## Scope

These are direction constraints on pairs. [The frequency bounds](direction-frequency.md) instead count how often a cap must contain pairs in a chosen direction. Neither assertion supplies an unrestricted formula for the least period. The [combined axiom check](../../proofs/Lifts/TorusFiveArborUltraReview.lean) was run incrementally.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
