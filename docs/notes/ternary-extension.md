# Can we choose the last digit at width 729?

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

**The two possible least periods are $3^{14}=4\,782\,969$ and $3^{15}=14\,348\,907$.** We can now test a proposed assignment of the first **twelve** ternary digits of $z(x)$ for the smaller height. The test is exact for each assignment. It leaves open whether any assignment passes.

Here $x$ runs from $0$ to $728$ and the point attached to it is $(x,3z(x))$. A table is compatible if inputs agreeing modulo $3^j$ give outputs agreeing modulo $3^j$ for all $j$. For a finite table one can extend it periodically to all natural inputs. The [prime-power criterion](../../proofs/Geometry/TorusFiveArborNineTimes.lean) reduces the period question to whether a compatible graph avoids all collinear triples at $3^{14}$. The factor of three multiplying $z$ leaves thirteen output digits, of which we seek the last.

## What to check

More generally take width $3^{a+1}$ and height $3^{a+d+2}$, where $d>0$. At 729 use $a=5,d=7$. Fix compatible outputs $z$ modulo $3^{a+d}$. Put two indices into the same **bundle** when they agree modulo $3^a$ and their outputs agree modulo $3^{a+d}$. Each bundle has at most three indices.

1. **Permanent triples.** Check collinearity one height digit lower, at $3^{a+d+1}$. On every collinear triple, require $3^{e+d}\mid z(j)-z(i)$ for each pair, with $e=v_3(j-i)$. A violation survives every final digit. This is the [base condition](../../proofs/Lifts/TorusFiveArborMeanBase.lean).
2. **External directions.** A slope $S$ is external at $i$ when some $j$ different from $i$ modulo $3^a$ satisfies
   $$z(j)-z(i)\equiv 3^d S(j-i)\pmod {3^{a+d}}.$$
   A three-member bundle must have no external directions. A pair must miss at least one of the three possible residues of $S$ modulo 3. A singleton has no restriction. See [the precise condition](../../proofs/Lifts/TorusFiveArborOrbitRate.lean).
3. **Common lines.** Use the [bundle equations](bundle-means.md#the-exact-rule-at-powers-of-three), with $w=z$. For this test use only the equations for $M,D$ and the shared mean variables. The stronger preliminary separation constraints there serve the different purpose of building a repeatable block. A row of total weight three requires $D\ne0$, one of weight four requires $D=0$, and higher weight is impossible. The same unknown must work on every row through its bundle.

These three steps are [necessary and sufficient](../../proofs/Lifts/TorusFiveArborOrbitPeriod.lean) for an extension. No majority, missing global direction or presumed decomposition enters the equivalence. There may still be as many as 729 unknowns at this stage. Linear inequalities over the three-element field can be expensive to satisfy simultaneously.

## Why this works

An external direction forces distinct projections of the final digits within a bundle. In an odd prime field a full graph of $p$ points with no three collinear cannot project bijectively along a finite slope. Shear by that slope and use the repetition theorem for arcs. This rules out a full bundle with an external direction at [every odd prime](../../proofs/Lifts/TorusFiveArborOrbitSize.lean). Two points determine an internal slope, so the pair must have a direction available for it.

Conversely, solve the mean equations over the three-element field. In a bundle with an external direction choose a missing slope for each pair and translate the resulting line to have the prescribed mean. A singleton simply receives its mean. For an isolated bundle write $X$ for digit $a$ of the input, counting from zero, and set the new output digit to $X^2$. No three points of this parabola are collinear. These isolated bundles occur in no common-line equation. This avoids any division by three. See [the construction](../../proofs/Lifts/TorusFiveArborOrbitMake.lean) and [the proof that every triple is safe](../../proofs/Lifts/TorusFiveArborOrbitArc.lean).

## What a successful review could change

A single successful prefix proves the smaller candidate. The larger one requires excluding **all** prefixes. Failure to construct a repeatable graph at width 243 would only exclude one strategy. The two directions are formalized as [width729 and larger729](../../proofs/Lifts/TorusFiveArborOrbitPeriod.lean).

If the smaller value holds, [adding two input digits at a time](../../proofs/Factors/TorusFiveWeaveSteps.lean) gives $h_{6+2t}\le14+5t$ for all $t\ge0$, where $L(3^j)=3^{h_j}$. This would improve the existing upper bound at every even exponent from six on. If the larger value holds, the rule $h_j=\lfloor5j/2\rfloor$ continues through six. Neither outcome proves that rule at all larger exponents.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
