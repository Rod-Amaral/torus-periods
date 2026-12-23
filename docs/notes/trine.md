# Concentration of the next ternary digit

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Write $L(3^v)=3^{h_v}$. A feasible graph on $3^m$ inputs has points $(x,3z(x))$ on the $3^m$ by $3^n$ torus. It has no three collinear points, and $z$ preserves congruences modulo powers of three. Digits here refer to $z$.

Assume $m=t+1+k$, $k\ge1$, $c\ge0$, $n=2m+c$ and
$$h_k\ge 2k+c,\qquad h_{k+1}\ge 2(k+1)+c.$$
Suppose the first $t$ output digits are constant. All three next digits are allowed. There is some input $x$ for which the fraction of inputs $y$ with $z(y)\not\equiv z(x)\pmod{3^{t+1}}$ is at most
$$\frac{6(5+2c)\,100^{12c+26}}{2t+5}.$$
See [agreement](../../proofs/Depth/TorusFiveArborTrineResult.lean). This removes the restriction on the number of values in [the two-value theorem](duet.md), at the price of a larger constant.

At $c=2$ and $k\ge4$, [ternaryLower](../../proofs/Geometry/TorusFiveArborNineTimes.lean) supplies the two smaller-width hypotheses. The numerator becomes $54\cdot10^{100}$. The theorem gives a uniform asymptotic restriction as $t$ increases. It cannot settle $m=6$, or exclude a few exceptional inputs at any large $m$.

## Local argument

Set $D=t+1$. Call an input marked if all pairs of inputs in its class modulo $3^D$ gain $D$ extra output digits internally. More precisely, agreement modulo $3^i$ for $i\ge D$ implies agreement of their outputs modulo $3^{i+D}$. Write $H$ for the number of marked inputs. The [energy estimate](../../proofs/Depth/TorusFiveArborTrinePrice.lean) gives
$$(2t+5)H\le 3(5+2c)\,3^m.$$

Give each input the color of its digit at position $t$, starting at zero. Descend by fixing successive input digits from the units place, removing one digit of the output at each step. The local color position falls by one each time. The required internal gain $D$ stays fixed, and marks pass exactly to the children. The [local assumptions](../../proofs/Depth/TorusFiveArborTrineNode.lean) keep track of the available directions for each color.

1. **Counting exceptions in neighbors.** If one child has at most $q$ exceptions to color $B$, each other color has at most $48q+H$ occurrences in the parent. See [spread](../../proofs/Depth/TorusFiveArborTrineNear.lean). When a color occurs essentially in one child, [the sum of the two direction counts](../../proofs/Depth/TorusFiveArborTrineCost.lean) controls it. Otherwise [the affine plane over three elements](../../proofs/Depth/TorusFiveArborTrineNeighbor.lean) limits the third color in the relevant child. For that child only one direction has a small count. Project along it. A projected value with more than $q$ occupants in one row cannot occur in another row. The [pigeonhole argument](../../proofs/Depth/TorusFiveArborTrinePrivate.lean) and [projection step](../../proofs/Depth/TorusFiveArborTrinePass.lean) propagate agreement. The [count across children](../../proofs/Depth/TorusFiveArborTrineTally.lean) handles sparse rows and charges the third color once. This gives [the one-direction estimate](../../proofs/Depth/TorusFiveArborTrineSlim.lean).
2. **Marked colors.** Call a color witnessed if it has a marked input. In a node where every color has more than $H$ exceptions, at most one color lacks a witness. Indeed two different unwitnessed colors present together must each occur in at least two children. They meet again in a common child, which [gives a contradiction by descent](../../proofs/Depth/TorusFiveArborTrineShadow.lean). If a color is absent entirely, [the two-value argument applies](../../proofs/Depth/TorusFiveArborTrineUnique.lean). A witness outside a chosen child [preserves agreement](../../proofs/Depth/TorusFiveArborTrineCarry.lean) of its own color through $D$ local digits on descent.
3. **A limit on the length of a path.** A color occupying at least a sixth of the current inputs occupies at least a sixth of some child's inputs. Follow such children as long as agreement through $D$ digits persists and the color has a witness at the end. Write $M$ for the number of inputs in the node, $s$ for the color count and $L$ for the selected input's direction load at levels at least $D$, including the top category. On ascent, $L_{\rm parent}\ge 3L_{\rm child}+s_{\rm parent}-s_{\rm child}$. Combining this with the initial contribution of a marked input gives
   $$(12k+2j)M/3+6s\le6L+6M$$
   after $j$ steps. The [upper bound](../../proofs/Depth/TorusFiveArborTrineLength.lean) on load then gives $j\le6c+12$.
4. **Handling rare colors.** Put $K=100^{6c+13}$. Suppose every color has more than $KH$ exceptions, color $A$ lacks a witness and a different color $B$ has agreement through $D$ digits. In every child $A$ still lacks a witness. Step 1 keeps the children sufficiently mixed for $6c+13$ steps, as the required threshold falls by a factor of 100 at each step. Thus $B$ must occupy [less than a sixth](../../proofs/Depth/TorusFiveArborTrineStable.lean) of the inputs or Step 3 gives a contradiction. In fact its count is [at most $KH$](../../proofs/Depth/TorusFiveArborTrineThin.lean). Otherwise some child exceeds $K$ times its own marked count. In this child $B$ occupies less than half the inputs, so every color still has more than $K$ times the child's marked count in exceptions. The other children witness $B$, so agreement persists and the argument repeats.
5. **All three colors together.** Suppose every color agrees within itself through $D$ digits. When all children have more than $2KH$ exceptions to each color, [every child witnesses every color](../../proofs/Depth/TorusFiveArborTrineMissing.lean). If a child lacks a witness for $A$, some $B\ne A$ occurs more than $KH$ times there. By Step 4 neither sibling can witness $B$. Applying the same reasoning to one sibling forces the other to lack two different witnesses, contradicting Step 2. Thus if every color had more than $2K^2H$ exceptions at the root, all colors would keep their agreement for $6c+13$ steps. Following a frequent color contradicts Step 3. The resulting [bound on exceptions](../../proofs/Depth/TorusFiveArborTrineFull.lean), together with the energy estimate, gives the stated result.

## Verification

The 23 new proof modules were checked incrementally in Lean 4.37.0 with warnings treated as errors. The [declaration list](../../checks/targeted/TorusFiveArborTrineCheck.lean.txt) and [axiom output](../../checks/targeted/trine-axioms.txt) cover 64 named theorems with only the standard axioms.
