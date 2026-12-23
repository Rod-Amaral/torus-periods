# No solid block of 81 after five common trits

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Statement

Let $z$ be a feasible graph on $729=3^6$ inputs with height exponent 14. If $z$ is constant modulo $3^5$, **every input class modulo 9 takes at least two output residues modulo $3^6$**. This is [Confluence.no81](../../proofs/Depth/TorusFiveArborConfluenceConclusion.lean). It allows all three colors. The proof uses only the local hypotheses [Vale.Bank](../../proofs/Branch/TorusFiveArborBranchRayValePlate.lean) inherited by a solid class of 81. In particular it needs no exterior points of prescribed colors. The earlier [two-color exclusion](screen.md) and this argument still leave the case with three colors and no solid block of 81 open.

## A counting argument at two scales

Fix points with the same color sharing $d$ output trits. Split them into three input rows. A distinguished row has $k$ members, all with the same next output trit $B$. The others have at least $j$ members each, where $j<k$. Suppose the load on each nonzero direction at this level is strictly below $k+j$ on the selected set. Suppose also that at a chosen point in the distinguished row the charge at this and later levels is at most $3c+k+j$, and its restricted charge from the next level on is at least $c$. Here charge means the quantity [need](reserve.md), with the specific numbers of levels in [gather](../../proofs/Depth/TorusFiveArborConfluenceSame.lean).

Then all members have next trit $B$. Indeed, a member with a different trit looks at the $k$ distinguished points along one sign $r$. No other member can see all $k$ along the opposite sign, since both peaks must fit within $k+j<2k$ after paying the reserved $3c$. In the third row, every member with a different trit thus lies along $r$ as viewed from the first differing member. Every member there with trit $B$ lies along the opposite sign. These two signs already use at least $k+j$ places together. A member of trit $B$ outside the distinguished row would add [at least one to the later charge](../../proofs/Depth/TorusFiveArborConfluenceReserve.lean). Thus every member of that third row lies along $r$, contradicting the strict load bound. See the [finite-set argument](../../proofs/Depth/TorusFiveArborConfluenceConsensus.lean).

## Counting seventh trits

Suppose a solid 81 exists. After stripping two input and output trits, count the next variable trit $g$ in each of the three rows of 27. Write $M_{iu}$ for its counts. Let $P_r$ be the largest value of $M_{i+1,u+r}+M_{i-1,u-r}$ over occupied entries. All indices are taken modulo 3.

* For an entry of size $n\ge13$ facing both signs, the [row restrictions](../../proofs/Depth/TorusFiveArborConfluenceRows.lean) give four or five members in each nine. The argument above applies first inside a nine with five members, with $(k,j,c)=(2,1,1)$, then inside 27 with $(5,4,6)$. This yields a [lower bound of $n+13$](../../proofs/Depth/TorusFiveArborConfluenceHigh.lean) on the later charge at some point in the 27. The 81 has charge at most 135. Consequently
  $$
    P_1+P_2+\sum_l M_{lu}+2n\le96.
  $$
* A row with two entries of size 12 is subject to the [Twin exclusion](../../proofs/Depth/TorusFiveArborConfluenceBounds.lean). Under its explicit directional inequalities, each entry has four points in each nine and [one common next trit](../../proofs/Depth/TorusFiveArborConfluenceSix.lean) across all twelve points. The resulting arrangement contradicts the [earlier local obstruction](branch-ray-prism.md).
* After translating trits, the first row has 24 possible count vectors and the other two have 51 each. The [test](../../proofs/Depth/TorusFiveArborConfluenceTest.lean) on these $24\cdot51^2=62,424$ ordered triples leaves only identical rows with maximum 12. This is a finite check on counts. Lean reduces it in six batches with `decide +kernel`. The minimum in each row is then 3 by [Screen](screen.md). The common pattern is a permutation of $(12,12,3)$.
* Each nonzero direction costs at least 24 at the 3-entry. This bounds the later charge on each 12-entry by 21. The [last argument](../../proofs/Depth/TorusFiveArborConfluenceFinal.lean) uses three slope residues. Four contributions from the same row and at least three from a different row would have to fit in three groups of capacity two.

The [targeted check](../../checks/targeted/confluence-axioms.txt) covers 53 named theorems using existing compiled dependencies. It reports only standard Lean axioms. These local developments have not been included in a release or rebuilt together from scratch.
