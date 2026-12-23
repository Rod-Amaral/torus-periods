# An exact five-point deficit on three columns

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

For any prime $p=3^b+2$ with $p\ge1430$,

$$
\boxed{\tau(3p,3^{b+1}p)=3(p+1)-5.}
$$

The [lower bound](../../proofs/Depth/TorusFiveArborPlusProduct.lean) is the triple and pair construction from [the extra period factor](plus.md). The [upper bound](../../proofs/Depth/TorusFiveArborTritExact.lean) is a recursive packing obstruction. It uses no search through large caps.

## A bound for labeled lists

On a $3$ by $3^{b+1}$ torus let a list of points have labels. Points of one label occupy different columns, and the line through any two positions of one label must avoid all other indices. Let $F$ count the labels occurring three times and $H$ count those occurring **at least** twice, including the $F$ full labels. Set $R=3^b$. The [packing theorem](../../proofs/Depth/TorusFiveArborTritMerge.lean) gives

$$
F+1<R\quad\text{or}\quad 2F+H\le3R.
$$

At $b=0$, a full label and a second repeated label would give five points with no collinear triple on a plane where the maximum is four. Without a full label we need $H\le3$. If $H\ge4$, keep only the repeated labels. At least eight positions remain, and they are all distinct since any coincident position together with a partner violates the rule. For each of the three slopes $c$, the parallel lines $y-cx=e$ have at most three points each, so at most one such line has at most two points. A same-label pair must take an entire such line. At each slope there can be at most one participating label, and each label uses some slope. See [the line count](../../proofs/Depth/TorusFiveArborTritPairs.lean) and [the base case](../../proofs/Depth/TorusFiveArborTritLeaf.lean).

For $b>0$, if $F<2$ or $H<3$ the bound already holds. Otherwise the low digit of the height is constant within each label.

* If a full label has constant low digit, it meets every tilted class $x-cy=e\bmod 3$. Two points of another label with different digits would share one tilted class with a point of the full label.
* Suppose instead that every full label varies in this digit. For either nonzero $c$, two of the three points in each full label have the same $x-cy$ modulo 3. This follows by the [three-value calculation](../../proofs/Depth/TorusFiveArborTritSplit.lean), since the exceptional case would put all three together in the opposite tilt.
* Choose two full labels. At each tilt they occupy two distinct classes with repeated pairs, and these classes exclude every other label. A third repeated label must put both its positions into the remaining class in both tilts. Then their column coordinates agree, which is impossible. See [digit agreement](../../proofs/Depth/TorusFiveArborTritAgree.lean).

[Split into three children](../../proofs/Depth/TorusFiveArborTritDown.lean) by the common low digit and divide away that digit. By induction each child has at most $R/3$ full labels. If $F\ge R-1$, each child has at least $R/3-1$ full labels. Hence the second inequality applies to all three children and summing proves the bound.

## Applying it to a torus

Put $t=p+1=R+3$. If a cap had at least $3t-4$ points, [the common arc theorem](gap.md) with $q=3,d=4$ would put all projections on one arc, using at most $t$ labels. The original columns have distinct projected points. Thus the hypotheses on repeated labels hold. For a list of size $N$, we have $N\le t+H+F$ and $H\le t$. In the first branch $F\le R-2$ gives $N\le3t-5$. In the second, $F\ge N-2t$ implies $2N\le3t+3R=6t-9$, again giving $N\le3t-5$. This rules out a loss of only four.

The [axiom report](../../checks/targeted/trit-axioms.txt) covers 35 named results across ten incrementally checked Lean 4.37.0 modules.
