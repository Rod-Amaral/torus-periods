# Two gaps in the same budget

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

This is the equality case of the [earlier strict inequality](sparse-digit.md). The argument uses a three-symbol code for local point distributions and checks compatibility between codewords. Everything below is internal to the Lean development.

## Hypotheses and result

Start with any feasible ternary graph at height exponent at most twice its width exponent plus one. As in [the earlier note](constant-trit.md), we can restrict an input digit and remove the corresponding output digit, or remove an extra common digit when every pair gains a digit. In a live descendant with width exponent $m\ge3$, suppose at least $m-2$ output digits are constant. Let $H=3^{m-1}$, and write $E$ for the sum of the four loads at levels 0 and 1. At each anchor require
$$
E \ \ge\ (5/3)H + G(2,r) + G(d,s)
$$
for each nonzero $r$ and each allowed direction $(d,s)$ with $d\ge3$. Also require the analogous bound retaining only the level-2 gap. The precise indexing of the available levels is in [Demand](../../proofs/Growth/TorusFiveDuplexPrice.lean).

**Conclusion.** Some level-1 direction is completely filled at some anchor. See [Demand.unpin](../../proofs/Growth/TorusFiveDuplexEnd.lean). This is weaker than filling each of the two directions, which follows from the strict inequality in the preceding result. It covers the previously unresolved equality in the budget.

## Reduction to three groups of nine

Assume both level-1 directions stay below capacity everywhere. When two initial trits are fixed, each of the four early loads comes entirely from its own input branch. Thus after restriction the inequality holds again, since both gaps survive, and both directions remain below capacity. Descend to width 27, where at least one initial trit is fixed.

In fact the first two trits are fixed at width 27. Otherwise consider a width-nine child with a varying low trit, and one of its repeated columns. It misses one whole unit direction. Neither level-1 direction can be full, and at that column both loads are multiples of three by compatibility and the constant first trit. Each is at most six. The three points in the column have to delay their split because either immediate nonzero direction would require all nine slots. The delay produces a later gap of at least nine at some point. This requires an early total of at least $15+9=24$, while the upper bound is $9+6+6=21$. See [Demand.flat](../../proofs/Growth/TorusFiveDuplexPrice.lean).

Every group of nine therefore has a constant first digit after restriction. By liveness, digit 2 of the original graph varies within each of the three columns of the group. In each column its distribution is two copies of one value and one of another.

## Two possible codewords

For each group record the multiplicities of the three values of digit 2. The two level-1 directions have capacity three in the group's units and stay below three. Counting the other two columns leaves two possibilities up to permutation of colors, by [the code classification](../../proofs/Growth/TorusFiveDuplexProfile.lean) and [the transfer to charges](../../proofs/Growth/TorusFiveDuplexCost.lean).

* **6, 3, 0.** All three columns repeat the same color. In each column both level-1 loads at the repeated entry are one. Thus $E\le5$ in units where $H=3$.
* **5, 4, 0.** Two columns repeat the majority color and the third uses it once. In the first two columns the repeated entry has $E\le6$ in the same units.

At a point of color $c$ in group $i$, the other two groups contribute
$$
B(i,c,r)=F_{i+1}(c+r)+F_{i-1}(c-r)
$$
to direction $(2,r)$, where $F_j$ is the count in group $j$. Add three times the local charge to obtain the total, bounded by nine. For each fixed slope, compare $B$ across all occupied colors of all groups. All 27 outputs agree through two digits, so every such comparison is available in the definition of the level-2 gap.

## Which counts have to be maximal

For **6, 3, 0**, let $c$ be the majority color. Whenever $B(i,c,r)>0$, it must be as large as every other external count at slope $r$. Indeed, local capacity in that direction is then at most two. The two repeated entries in each column agree on the next trit because both level-1 directions are already occupied. Thus an incidence with another repeated column contributes two. If every column had such an incidence, three columns would have to split into pairs, since seeing both others would cost four. The [isolated column argument](../../proofs/Growth/TorusFiveDuplexUnified.lean) produces a repeated point with no local charge. Its budget permits zero gap, giving the maximum assertion.

For **5, 4, 0**, let $c$ again be the majority color. If both $B(i,c,r)>3$, each local charge on that color is at most one. A difference on the next digit between the singleton and either repeated pair would give two hits at the singleton. Thus [all five agree](../../proofs/Growth/TorusFiveDuplexStill.lean). Their two local level-2 loads vanish. By the [five-entry synchronization argument](ternary-gaps.md) some repeated entry incurs at least one unit of gap locally at a later level. This uses all the slack from $E\le6$, so the simultaneous level-2 gap must vanish too. Both external counts must be maximal. See [late_cost](../../proofs/Growth/TorusFiveDuplexGaps.lean) and [the two comparisons](../../proofs/Growth/TorusFiveDuplexReject.lean).

There are just twelve codewords per group, six permutations of each count pattern. The [finite check](../../proofs/Growth/TorusFiveDuplexCheck.lean) tests all three groups together. For any assignment respecting the capacity bounds, at least one required maximum fails. Lean checks the finite statement by kernel reduction and [applies it](../../proofs/Growth/TorusFiveDuplexEnd.lean) to the actual counts.

Lean code is licensed under MIT. Notes are licensed under CC BY 4.0.
