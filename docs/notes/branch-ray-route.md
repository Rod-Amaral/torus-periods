# A solid 81 forces a companion

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Statement

At width $729$ and height exponent $14$, let $z$ be a feasible graph constant modulo $243$, and suppose its next output trit $f$ takes at most two values A and B. Either one whole class of $243$ inputs with a fixed first trit has constant $f$, or two classes of $81$ in the same class of $243$ have **the same constant value of $f$**. In the second case the third class of $81$ contains the other value. The Lean theorem is [Route.twin729](../../proofs/Branch/TorusFiveArborBranchRayRouteConclusion.lean).

A class of $81$ consists of all inputs in one residue modulo $9$. The theorem starts from the [previous 81-point result](branch-ray-rim.md). It excludes the isolated case, which had been reduced to [seven profiles](branch-ray-peak.md) once [variation in each 27](branch-ray-summit.md) was known. Width 729 remains open.

## Why the seven profiles disappear

Choose a solid A class of 81 and suppose both siblings contain B. Its local graph on $81$ inputs has the properties called *Shelf* in [PeakShelf](../../proofs/Branch/TorusFiveArborBranchRayPeakShelf.lean). Write $g$ for the next trit after $f$. The three blocks of $27$ each have the same counts, in the same order. Fix one of them. Within it, use a matrix $M$ with three 9-point rows and three columns indexed by $g$. Write $n$ for a column total. The two exterior B anchors imply $3L_r<n$ for the level-4 load $L_r$ of each point in this column, for each sign $r$.

* In the first five profiles the minimum column total is at least 6 and the maximum is at most 12. A [finite check](../../proofs/Branch/TorusFiveArborBranchRayRouteMenu.lean) supplies a cell of size at least $n/3$, with a common following trit $w$. A point of that column with a different value would meet every point in this cell, violating $3L_r<n$. Further, each nontrivial cell has positive exterior loads of both signs at level 3. This forces the extra agreement within the trios as well. The [Quorum argument](../../proofs/Branch/TorusFiveArborBranchRayRouteChord.lean) now applies. Two different majority labels in the nine final trios would limit the remaining label to three occurrences, whereas one majority label throughout gives a column of 18. Both contradict these profiles.
* The remaining profiles have a column of 18. Call this label $a$. Each 9-point row contains exactly six points with this label, two per trio. Record their $w$ counts in a new matrix $Y$ with row sums 6. A row concentrated at one value of $w$ would force that value across all 18 points, costing more than the direction budget of 27.
* Inside each row, count $w$ again by trio, obtaining three rows of sum 2 each. At least one of these rows has both points together. If every 9-point block has only two $g$ labels, every such pair stays together. The [small table](../../proofs/Branch/TorusFiveArborBranchRayRouteTrace.lean) and [load bounds](../../proofs/Branch/TorusFiveArborBranchRayRouteRegular.lean) force the two exterior contributions at level 3 to be exactly 3 each. Every entry $m=Y_{iu}\ge3$ includes a pair from one trio.
* For that pair, [two further agreements](../../proofs/Branch/TorusFiveArborBranchRayRoutePush.lean) follow by lifting through the load bounds. If $s$ is the corresponding column total of $Y$, the direction cost from level 5 onward at one point of the pair is at least $s + 2m + 3$. The [remaining finite checks](../../proofs/Branch/TorusFiveArborBranchRayRouteCheckRows.lean) use that a line from any occupied cell in either nonzero direction meets at most five points in the other two rows. If each 9-point block has only two $g$ labels, there is a cost of at least 21, plus peaks of at least 4 in each sign at level 4, exceeding 27. Otherwise the three $g$-totals are $18,6,3$, and there is a cost of at least 18. The 81-point budget gives $54+2\cdot18+3\cdot18\le135+2\cdot3$, again impossible.

## Checks

All 14 new modules passed targeted Lean checks. The [axiom log](../../checks/targeted/branch-ray-route-axioms.txt) covers all 54 named theorems with only the standard Lean axioms. The finite tables use Lean's kernel. These incremental checks used cached dependencies.
