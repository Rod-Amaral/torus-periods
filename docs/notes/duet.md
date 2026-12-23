# Concentration when two values occur

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Write $L(3^v)=3^{h_v}$. A compatible graph has $3^m$ inputs, a congruence-preserving output $z$ and no collinear triple on the graph of $3z$ at height $3^n$. All references to the digits below concern $z$.

Assume $n=2m+c$ with $c\ge0$. Fix $m=t+1+k$ with $k\ge1$. Suppose
$$h_k\ge 2k+c,\qquad h_{k+1}\ge 2(k+1)+c.$$
Suppose the first $t$ output digits are constant and the next digit lies in a fixed pair of values. Let $s$ be the number of inputs giving the less frequent value, counting a missing value as zero. The [minority theorem](../../proofs/Depth/TorusFiveArborDuetMinor.lean) gives

$$(2t+5)s\le 42\cdot 3^{2c+2}(5+2c)\,3^m.$$

This bounds the minority across the **entire** graph. There is no assumption of a constant input row or accurate predictions in individual rows. At $c=2$ and $k\ge4$ the two assumptions on smaller widths follow from [ternaryLower](../../proofs/Geometry/TorusFiveArborNineTimes.lean). The constant then equals $275562$. This estimate is asymptotic and gives no improvement at width 729.

## How to count two values along a common path

Call an input marked if its class modulo $3^{t+1}$ gains $D=t+1$ extra output digits internally. This means that two inputs there agreeing modulo $3^i$, $i\ge t+1$, agree in their outputs modulo $3^{i+D}$. Write $H$ for the number of marked inputs. The [energy bound](energy.md) applied separately to representatives of the two colors gives
$$(2t+5)H\le 2(5+2c)\,3^m.$$
The [tile count](../../proofs/Depth/TorusFiveArborDuetShare.lean) transfers the estimate on representatives to all inputs. A representative's color is only used to partition the representatives.

* At an input node, descend by fixing the next ternary input digit and dividing the output by three with integer rounding down. The local color position falls by one. Keep $D$ fixed. The bounds on smaller widths ensure the [prohibited gain condition](barrier.md) at every step.
* A color thin outside one child has limited room for internal directions in that child. The [small load argument](../../proofs/Depth/TorusFiveArborDuetCeiling.lean) shows that if each sibling contains at most $q$ of that color, with $q$ smaller than a whole child, the child contains at most $4q$ unmarked inputs of the color. This uses the two-value assumption.
* When both colors have more than seven times the local marked count, both occur in every child. Each color has marked witnesses in at least two children by [the branching lemma](../../proofs/Depth/TorusFiveArborDuetSides.lean). A witness outside a chosen child [forces another digit of agreement](../../proofs/Depth/TorusFiveArborDuetWall.lean) for its own color inside. Consequently agreement through $D$ digits persists for each color on descending.
* The [selection lemma](../../proofs/Depth/TorusFiveArborDuetPick.lean) keeps both counts above $q$ in a common child if both exceed $3q$ at the parent and $6q$ is less than the size of one child. Otherwise two children predict opposite colors with greater than five sixths accuracy, contradicting [agreement of predictions](orchard.md).
* Choose one marked input of each color at the bottom of the resulting path of length $j$. For each of these inputs the last $k$ input levels contribute at least $2k$ units of direction load at levels at least $D$, using $3^{m-1}$ as one unit. At every ascent each outside input agrees to $D$ digits with one of the two selected inputs. Together they gain at least two more units. The [path theorem](../../proofs/Depth/TorusFiveArborDuetPath.lean) gives $4k+2j$ units in total. The available directions give only $4(k+c)+2$ units, so [the length satisfies](../../proofs/Depth/TorusFiveArborDuetLength.lean) $j\le 2c+1$.
* For $j=2c+2\le t$, a minority larger than $21\cdot3^j H$ would let us make all $j$ steps, a contradiction. Substituting the bound on $H$ gives the theorem. For shorter prefixes the trivial count suffices.

## Verification

The 15 new proof modules were checked incrementally in Lean 4.37.0 with warnings treated as errors. The [declaration list](../../checks/targeted/TorusFiveArborDuetCheck.lean.txt) and [axiom output](../../checks/targeted/duet-axioms.txt) cover 55 named theorems. The three-value case and the general arithmetic formula remain open in this argument.
