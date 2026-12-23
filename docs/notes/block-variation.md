# Variation across blocks of last-digit groups

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $m=k+a$ with $k,a\ge0$. At width $3^{m+1}$ and height $3^{2(m+1)+c}$ assume a compatible graph $(x,3z(x))$ with no three on one line. Assume all $z(x)$ agree through $m$ ternary digits, counting from the units digit. Equivalently, one can start with one point per column on the $3^{m+1}$ by $3^{m+1+c}$ torus and multiply all heights by $3^{m+1}$.

Fix the first $a$ input digits. The resulting block has $3^k$ groups of three, with the three members differing only at the last input digit. The color of an input is digit $m$ of $z(x)$, starting with digit 0. Call a block constant if that digit has just one value across the entire block. Let $B$ be the number of constant blocks and $C$ the number of last-digit groups containing a pair with equal outputs through $2m+1$ digits.

[Lean proves](../../proofs/Lifts/TorusFiveArborPaletteCost.lean)
$$3^a\le 3C+9B.$$

This allows **every single group of three** to have constant color within the group. Two different groups within a block can supply its variation. The [earlier block test](last-groups.md) required variation within at least one group of every block.

The [later height bound](prefix-height.md) allows every block to be constant and works with other prefix lengths.

## Consequences for the height

For every integer $b$ with $(b-3)3^a\ge 9bB$,
$$3+2(m+1)<4b\,3^{k+c+3}.$$

* If $B=0$ take $b=3$.
* If $36B\le3^a$ take $b=4$, including when the constant blocks are all adjacent.
* Fix $k,c$. At every sufficiently large $m$, every graph of this form has more than $3^{m-k}/36$ constant blocks. Taking larger fixed $b$ raises the guaranteed fraction to any constant below $1/9$.

No assumption about the number of common digits can yet be dropped from this argument.

## Proof

Use the marking rule from [the last-digit argument](last-groups.md). At a ternary split, a mark at one child requires the other children to omit the colors prescribed by a line of nonzero slope through a color used at that child. When each child uses at least two colors anywhere in it, each child has at most one omitted color. The [three-child argument](../../proofs/Lifts/TorusFiveArborPalette.lean) then gives an unmarked child. If the parent already omits a color, no child can be marked. At unmarked children the [carry lemma](../../proofs/Lifts/TorusFiveArborLastCarry.lean) retains every counted pair upon returning to the parent.

Charge $C+3B$ to a node. Stop when $k$ digits remain before the last digit. Each stopping block supplies at least one pair by the [unconditional pair theorem](ternary-squares.md) applied within the block. The [induction](../../proofs/Lifts/TorusFiveArborPaletteCount.lean) shows that the charge covers every block below a node missing a color, and at least a third of the blocks below any node.

Indeed, a constant child already supplies a third of the blocks under the node, each counted with weight three. When all children vary and no child is marked, add the three bounds. If there is a mark, an unmarked child necessarily omits a color. It pays for its whole third of the blocks. This proves the count. The hypothesis on $b$ then gives $3^a\le bC$. Apply the [rectangle estimate for long agreements](../../proofs/Lifts/TorusFiveArborLastBlocks.lean) at density $1/(b3^k)$.

[The 16 targeted axiom checks](../../proofs/Lifts/TorusFiveArborPaletteReview.lean) use only Lean's standard axioms.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
