# Fourth digits in the two matching rows at width 729

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Assume a graph for the smaller candidate height exponent 14. Let $z(x)$ be its output before the final factor of three. A row is a residue class of inputs modulo 3, a group a class modulo 9 and a cell a class modulo 27. They have 243, 81 and 27 inputs respectively.

## Result

Suppose the first base-three digit of $z$ varies. The earlier [twin729](../../proofs/Geometry/TorusFiveArborTwin729.lean) gives two distinct rows whose 486 outputs agree modulo 27. [Cypress.split729](../../proofs/Depth/TorusFiveArborCypressConclusion.lean) adds the following alternative.

* In one of these rows, all 243 outputs agree modulo 81.
* In each of the two rows some group of 81 outputs agrees modulo 81.

The common fourth digits in the second alternative can differ. This is a necessary condition on one branch of the width-729 problem.

## Proof

Call the fourth digit the color. Work in a row where all three groups use at least two colors and suppose that the opposite row uses at least two colors too. We prove a contradiction.

1. Removing the first input digit gives a quiet graph on 243 inputs. In particular every cell of 27 has a single color. Three different colors in a group would lie on a line over the three-element field and exceed a direction capacity. Every group therefore has one color in two cells and another in its last cell.
2. [A choice of group](../../proofs/Depth/TorusFiveArborCypressChoose.lean) gives one with repeated color $A$ such that both other groups contain $A$ and the same additional color $B$. Indeed, distinct repeated colors in two groups exclude the third color from the remaining group by the direction bound. If two repeat one color and the third repeats another, choose the third group. When all repeat the same color, two of the three remaining cells share their color. Choose the group outside that pair.
3. [The quiet levels](../../proofs/Depth/TorusFiveArborCypressBlock.lean) give each cell four consecutive unused levels after the first three input digits have been removed. This uses a different color in the cell's group, in a neighboring group and in the opposite row. For each of these levels there is a direction with slack at every point. Successive restrictions and the quiet division lemma convert this slack into vanishing loads.
4. If $A$ also occurs in the opposite row, every occurrence in the first row agrees through the fifth digit. Otherwise [a contact at level four](../../proofs/Depth/TorusFiveArborCypressNear.lean) would give one more level of slack in a cell. It would require height exponent at least $7+5=12$ when only 11 remain.
5. The [27-point estimate](../../proofs/Depth/TorusFiveArborCypressRise.lean) uses 54 units of internal load and at least 19 more from the [waste bound](wave.md). For a color agreeing through the fifth digit, the budget remaining outside a group containing this color is at most $729-9\cdot73=72$ in the row coordinates. Applying this to one of the other groups leaves the two repeated cells and at least one further cell outside it, requiring $54+27=81$. So $A$ is absent from the opposite row.
6. Both other colors now occur in the opposite row. This gives slack in both directions at level three on the two repeated cells. The appearances of $B$ in the two other groups give slack in both directions at level two. [Advance](../../proofs/Depth/TorusFiveArborCypressCode.lean) twice forces the two cells to agree through four digits in group coordinates. [The impossibility of such a pair](../../proofs/Depth/TorusFiveArborCypressEdge.lean) follows from the same 27-point estimate, since $243-3\cdot73=24<27$.

The [combined result](../../proofs/Depth/TorusFiveArborCypressDual.lean) applies with the two rows interchanged as well.

## Verification

The 23 local modules received incremental Lean checks with warnings treated as errors. [Axiom queries](../../checks/targeted/TorusFiveArborCypressCheck.lean.txt) for all 49 named theorems produced [this log](../../checks/targeted/cypress-axioms.txt). Only Lean's standard axioms occur. These post-release checks used previously built dependencies.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
