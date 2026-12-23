# How often a digit can split

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Uniform bound

Consider a feasible graph of width $3^m$ at height $3^{2m+2}$. Suppose all values of its reduced output $z$ agree modulo $3^t$. Color each input by the next output digit, numbered from zero. Let $B$ count residue classes modulo $3^t$ of inputs in which the color varies. For **every** such $t$, when $m\ge 2\,324\,523\,004$ we have
$$
 9B\le 7\cdot 3^t,\qquad
 9B\le 5\cdot 3^t\quad\text{if any color is absent}.
$$
The hypothesis concerns the width exponent. This threshold is huge. These are restrictions on hypothetical graphs and leave their existence open.

The short-prefix argument works more generally at height $3^{2m+c}$. Put $A=m-t-1\ge 2$. Suppose $1\le K\le A$, the least-period exponents satisfy $h_v\ge 2v+c$ for $K\le v\le A$, and
$$
 4\cdot 3^{3(K-1+c)+4}\le 3+2A .
$$
Then both conclusions hold. For $c=2$ take $K=4$, using the existing lower bound. If $t\le70$, the stated uniform threshold leaves $A\ge 2\,324\,522\,933$. For $t\ge71$ the [prefix bound](prefix-height.md) leaves $A\ge4$, so the earlier [count](barrier.md) gives $(2t+5)B\le81\cdot 3^t$, enough for both conclusions.

## Tracking shared colors

Put $D=t+1$. Successively fix the low input digits and pass to child graphs. With $b$ digits left to fix, the current width exponent is $A+b+1$, the height exponent is $2A+c+D+1+b$, and the color is read at digit $b$. Track the following facts.

* For each color and each direction level strictly between $b$ and $D$, one nonzero coefficient has spare capacity everywhere on that color. This begins vacuously. A sibling with a split provides a point of a different color for each chosen color, leaving spare capacity for the new level in the child.
* An input is a witness if for some $k$, for each nonzero coefficient there is an input agreeing through $k$ input and $D+k$ output digits at which that level-$D$ load is full. Child witnesses lift to parent witnesses.
* Witnesses of the same color agree through $D$ output digits. This holds at the root by the choice of color. It passes to a child whenever each color of its witnesses also occurs on a witness in a sibling. Indeed, comparison to that sibling forces one extra digit of agreement, since a difference there would use a direction already full. Restriction then removes one digit.

At $b=0$ a split would make every child silent through the first $D$ levels by the spare capacity argument. Minimality at width exponent $A$ then gives witnesses at every input. Two children repeat a color by the first-digit obstruction. Agreement through $D$ digits on that pair contradicts the [deep matching bound](concord.md) under the displayed size hypothesis.

Count split leaves recursively. A node with more than a third of its leaves split has two distinct witness colors. At the final level this follows from a split. Otherwise one child exceeds a third and another has a split, so the first tracking fact passes to the first child and induction applies.

If one witness color is missing, at most one child exceeding a third gives an overall fraction at most $(1+1/3+1/3)/3=5/9$. If at least two exceed a third, they each have both available witness colors. Agreement passes to each such child, so induction gives the same bound.

With all colors available, a child at or below a third gives the bound $7/9$. Otherwise all three children have at least two witness colors. If all are shared, descend in every child. If one child has a private witness color, the other two share the two remaining colors. Applying the previous bound to those two gives at most $19/27$.

An independent estimate for arbitrary primes extends [the density argument](density.md) to nodes with the spare capacity hypothesis and no silent descendant at the specified depth. In equal rows of size $U$, let $X$ count one color in a row and $Y$ the points on a nonzero slope through that cell in the other rows. Then $pX+Y\le pU$ or $pX+4Y\le(p+2)U$. In particular if one row has more than $p/(p+1)$ of one color, every row reaching that fraction for any color must use the same one.

## Lean checks

The 13 modules from [Exposed](../../proofs/Depth/TorusFiveArborFringeExposed.lean) to [All](../../proofs/Depth/TorusFiveArborFringeAll.lean) compile incrementally. The general size hypothesis is used in [Main](../../proofs/Depth/TorusFiveArborFringeMain.lean). [The 39 declaration checks](../../checks/targeted/TorusFiveArborFringeCheck.lean.txt) report [only standard Lean axioms](../../checks/targeted/fringe-axioms.txt).
