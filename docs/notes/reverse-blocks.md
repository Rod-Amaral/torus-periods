# When a construction can be taken apart

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> For the later criterion without a decomposition assumption, see [Choosing the last digit](ternary-extension.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $L(p^m)=p^{h_m}$. At width $p^m$ and height $p^n$, call a graph $(x,pz(x))$, $0\le x<p^m$, feasible if $z$ respects agreement modulo powers of $p$ and no three of its points lie on one torus line. Output digits refer to $z$. For a pair of different inputs, write $j=v_p(y-x)$ and call $v_p(z(y)-z(x))-j$ the gain, allowing infinity for equal outputs.

## The exact rule

The [repetition theorem](repeat-directions.md) builds examples by putting a short graph in front of another graph. There is a converse. Cut the $m=a+k$ input digits after the first $a$, read from the units place. Suppose for some $D>0$ the two kinds of pairs separate as follows.

* Pairs that agree through the first $a$ inputs have gain at least $D$.
* Pairs that differ within the first $a$ inputs have gain strictly below $D$.

It is enough to check the second condition on the $p^a$ representatives $0,\ldots,p^a-1$. Replacing an input by its representative changes the output by a multiple of $p^{a+D}$ by the first condition.

For any prime, $0<k\le h$, at exponent $n=a+D+h$, the [exact criterion](../../proofs/Geometry/TorusFiveArborDivideCriterion.lean) is that both of the following must hold.

1. The restriction to the representatives is itself feasible at width $p^a$ and height $p^{a+D}$.
2. Each class $u\bmod p^a$ carries its own feasible graph $w_u$ at width $p^k$ and height $p^h$ with
$$
z(u+p^a y)-z(u+p^a x)=p^{a+D}(w_u(y)-w_u(x)).
$$

The smaller graphs in the second condition can be chosen independently. In particular [such a cut exists](../../proofs/Geometry/TorusFiveArborDivideLaw.lean) if and only if $h_k\le h$ and there is a feasible graph on the representatives at exponent $a+D$ missing some direction at level $D-1$. This last graph can be sheared to make the missing direction zero. It can then be repeated any number of times.

## Why the first part survives projection

An arbitrary projection could create collinear triples. The strict gap between the gains gives a way to lift a hypothetical line back to the original graph. This is a digit-by-digit correction in the spirit of Hensel lifting.

Suppose three different representatives lie on a projected line with direction $(U,V)$. Use the first as origin on the line. Let $R$ be a parameter giving the second point, whose input first differs from the first at digit $j<a$. Then $p^j\mid RU$ and $RV$ has exact order $\ell\le j+D$ because $p z$ has one extra digit. For any $i\ge a$, changes to the parameter by multiples of $R p^{i+D-\ell}$ preserve the horizontal coordinate modulo $p^i$ and allow [arbitrary corrections](../../proofs/Geometry/TorusFiveArborDivideSlope.lean) by multiples of $p^{i+D}$ vertically, to any finite precision.

Suppose the point already agrees with the line to $i$ horizontal and $i+D$ vertical digits. Correct the vertical error for one more digit and take as new input the new horizontal coordinate reduced modulo $p^m$. As long as $i\le m$, the input still agrees with the old one through digit count $i$, so the change in $p z$ vanishes modulo $p^{i+D+1}$. The correction remains valid. Once $i\ge m$ the input stays fixed. [Iterate](../../proofs/Geometry/TorusFiveArborDivideStep.lean) to the required precision, independently at the second and third points. They retain different initial classes. The result is a line through [three points in the original graph](../../proofs/Geometry/TorusFiveArborDivideProject.lean), a contradiction.

For the other direction of the criterion, three different classes project to the first graph, and three equal classes reduce to [one tail](../../proofs/Geometry/TorusFiveArborDivideTail.lean). With exactly two classes the unequal gains of two pairs [prevent proportional differences](../../proofs/Geometry/TorusFiveArborDivideParts.lean).

## How much this excludes

At an odd prime the first graph costs at least $2a+1$ for $a\ge1$, even at $a=1$ since every direction occurs in a minimum one-digit graph. The rest costs at least $2k+1$ if $k\ge2$. Hence no such cut exists at $n\le2m+1$ with $a\ge1$ and $k\ge2$. For $p=3$, $m\ge6$ the [same conclusion holds at $2m+2$](../../proofs/Geometry/TorusFiveArborDividePrice.lean). If $a\ge3$ the first part costs at least $2a+2$ by the width-27 obstruction and the general ternary lower bound. If $a\le2$ then $k\ge4$ so the extra digit is needed in the second part.

The [overlap theorem](../../proofs/Geometry/TorusFiveArborDivideOverlap.lean) gives actual pairs witnessing the obstruction. Among pairs with $j\ge a$ there is one attaining the minimum gain, and some pair of representatives with $j<a$ has at least that much gain.

For $k=1$ at the minimum tail cost $h=2$, the result is especially sharp at odd primes. It suffices that the first $a$ input digits determine the first $a+D$ output digits. Then all $p$ directions including zero occur in each one-digit tail, using up the capacity at level $D$. This enforces the strict upper bound on gains between different classes automatically. See [the converse for the last digit](../../proofs/Geometry/TorusFiveArborDivideLast.lean).

## Allowing one exceptional class

Retain the strict upper bound on the gains between the $p^a$ representatives. Require the lower bound within each class except possibly one. For **any prime** the [projection to the representatives](../../proofs/Geometry/TorusFiveArborLocalProject.lean) is still feasible at exponent $a+D$.

Here is why one exception is allowed. A line through three representatives would contain at least two from ordinary classes. Use the remaining representative as a fixed point on the line. The [digit corrections](../../proofs/Geometry/TorusFiveArborLocalLift.lean) for the other two never leave their respective classes, so we still obtain a forbidden triple. Also, [any one ordinary class](../../proofs/Geometry/TorusFiveArborLocalTail.lean) yields the full lower bound on the cost of the tail.

For odd primes and $a>0$, $0<k\le h$, $D>0$, the [existence of such a graph](../../proofs/Geometry/TorusFiveArborLocalCost.lean) is therefore equivalent to existence of one with no exceptional classes. The replacement can change the graph. The bounds excluding cuts continue to hold under this weaker assumption. When $k=1$ and $h=2$, [the upper bound between representatives is automatic](../../proofs/Geometry/TorusFiveArborLocalRepeat.lean). Every pair contains at least one ordinary representative whose group already uses every direction at level $D$.

## What this says at width 729

At $p=3,m=6,n=14$, [the following are equivalent](../../proofs/Geometry/TorusFiveArborDivideExample.lean).

* A feasible graph has some cut of the kind above, at any $1\le a\le5$ and any $D$.
* A feasible graph exists in which the first five input digits determine the first twelve output digits.
* At width 243 and exponent 12 a feasible graph misses one of the three directions everywhere at level six.

Any such cut forces $a=5,D=7$ and gives $L(729)=4\,782\,969$ as well as $h_{5t+k}\le12t+h_k$ for all $t\ge0,k\ge1$. Whether such a cut is possible remains open. Even exclusion of every cut would leave graphs with overlapping gains to consider. At every odd prime, the analogous test for $m=4,n=9$ with the first three input digits determining seven outputs is the missing-direction test on $p^3$ at exponent seven.

The [one-exception theorem at 729](../../proofs/Geometry/TorusFiveArborLocal729.lean) adds a fourth equivalent condition. At width 729 and exponent 14 there exists a feasible graph for which at least 242 of the 243 triples
$
\{x,x+243,x+486\},\qquad 0\le x<243,
$
each have all three outputs equal modulo $3^{12}$. The common value can vary from one triple to the next. If a repeatable width-243 graph cannot exist, any feasible graph at the smaller candidate must therefore have **at least two triples** with disagreement within the first twelve output digits. This leaves the existence question open.

The [independent representative theorem](independent-groups.md) extends the method to an unbounded number of exceptions and gives a family of examples at every odd prime.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
