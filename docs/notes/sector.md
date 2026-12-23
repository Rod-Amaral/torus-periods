# Two groups seen from one outside point

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Write $m=k+t+1$ and assume $k,c\ge0$, $k+c>0$. Consider a compatible graph $(x,3z(x))$ without a collinear triple at width $3^m$ and height $3^{2m+c}$. Number digits of $z$ starting at zero in the units place.

Suppose the first $t$ digits are constant. The next digit takes two values and in each class of inputs modulo $3^t$ the **same** value $A$ occurs $2\cdot3^k$ times among the $3^{k+1}$ members. The [direction count](../../proofs/Depth/TorusFiveArborSectorHeight.lean) gives $2t\le3c$. The [parity refinement](transversal.md) strengthens this to

$$2t<3c.$$

At width $729$ and height $3^{14}$ this excludes $t=3,4,5$. It handles a different pattern from [alternating majorities](halves.md). A mixture of local majorities, a constant local group or a third value may invalidate the hypotheses.

## The outside point

For any prime $p$, consider $p^m$ inputs. Use coordinates $(x,z(x))$ to discuss slopes. Take an input $x$ and a point $w$ in a different residue class modulo $p$. Suppose the slope from $w$ to $x$ has valuation $d$ and leading coefficient $r$. Fix $1\le j<m$. Consider all $y$ with
$$y\equiv x\pmod{p^j},\qquad z(y)-z(x)\equiv p^d r(y-x)\pmod{p^{d+j+1}}.$$

* There are at most $p^{m-j-1}$ such inputs, **including** $x$. Each has a slope coefficient from $w$ modulo $p^m$ after removing $p^d$. They have the same first $j+1$ digits, and no two can have the same coefficient modulo $p^m$, since that would give a collinear triple with $w$. See [projection](../../proofs/Depth/TorusFiveArborSectorProjection.lean).
* This passes to smaller input classes by removing one common digit from input and output. At each step a new level is covered if an outside point is available for each leading coefficient. When every sibling contains the other value, the sibling can be chosen by solving a linear equation modulo $p$. See [Shield.down](../../proofs/Depth/TorusFiveArborSectorDescend.lean).
* In a local node of size $3H$ suppose the members colored $A$ in each of two children agree through $D$ child digits. If the two parts separate at a covered level below $D$, the same direction contains **both** parts. The [two-part bound](../../proofs/Depth/TorusFiveArborSectorJoin.lean) makes their combined size at most $H$. This is impossible when both exceed $H/2$.

## Applying the bound

Put $D=t+1$ at the root and keep $D$ fixed as we descend. In the last split, the $A$ parts occupy two whole children, by compatibility. Earlier in the tree their density in each child is $2/3$. The [open-direction argument](barrier.md) supplies the required gain inside the last children. The two-part bound proves by [upward induction](../../proofs/Depth/TorusFiveArborSectorLeaf.lean) that all the $A$ outputs in every node agree through $D$ local digits.

Each $A$ point needs at least $2k$ units of load inside the last child at levels $D$ and above. One unit is the local direction capacity, a third of the local number of inputs. The last split adds one unit. Each of the $t$ earlier splits adds $4/3$ units, since two siblings each supply $2/3$ of a unit. Thus [every such point](../../proofs/Depth/TorusFiveArborSectorPressure.lean) requires at least $2k+1+4t/3$ units. The height allows $2(k+c)+1$. The argument extends to a third color under the explicit recursive visibility hypothesis [Lit](../../proofs/Depth/TorusFiveArborSectorLeaf.lean).

## Verification

The 12 new modules passed targeted Lean 4.37.0 checks with warnings treated as errors. The [declaration list](../../checks/targeted/TorusFiveArborSectorCheck.lean.txt) and [axiom output](../../checks/targeted/sector-axioms.txt) cover 35 named theorems using only standard axioms.
