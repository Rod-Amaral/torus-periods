# A finite slope test for prime-power periods

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

This note extends [v1.2.0](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.2.0). It includes [the linear bound for mixed widths](linear-range.md), [the prime-field slope theorem](digit-slopes.md) and [the exact period at width 27](ternary.md). No priority claim is made.

## Established in Lean

The initial bounds at width 125 leave two possible least periods, **78,125** and **390,625**. Lean verifies the following equivalence.

$$
L(125)=390{,}625\quad\Longleftrightarrow\quad
\text{no valid table of 125 entries exists}.
$$

Each entry ranges from zero to 15,624. Validity requires only integer congruences, as specified below. See [the finite criterion](../TorusPencilFinite.lean) and [the two period bounds](../TorusPencilCriterion.lean).

## Resolution at width 125

The [Lean proof](../TorusFiveExact.lean) rules out the smaller value. The [proof guide](all-prime-cubes.md) describes the completed argument. The [earlier exploration](derivations/width-125.md) and its [finite checks](check-125.mjs) can be compared with the [recorded run](../output/check-125-run.txt).

## The general test

For an odd prime $p$ and $a\ge2$ set $m=p^a$. Consider a table $z(x)$ for $0\le x<m$ with entries in $[0,m^2)$. It is valid if the following two conditions hold.

1. For $0\le j<a$, equal inputs modulo $p^j$ give equal outputs modulo $p^j$.
2. For every $x$, $0\le d\le a$ and $0\le t<m$ with $p\nmid t$ or $d=a$, there is at most one $u\ne x$ satisfying

$$
z(u)-z(x)\equiv p^dt(u-x)\pmod{p^{a+d}} .
$$

Then $L(p^a)=p^{2a+1}$ if and only if a valid table exists. This is a finite test for attaining the lower bound. A simple formula for the least period at all widths is still open in this project.

### Why the test is exact

If the lower bound is attained, take a full set at height $p^{2a+1}$ and select a compatible graph $(x,pz(x))$ by [row matching](../TorusPencilReduction.lean). Two different partners satisfying the same congruence would be collinear with the anchor. For unit $t$ use the direction $(t^{-1},p^{d+1})$ with the inverse taken modulo $m$. For a nonunit the rule requires $d=a$, so $(1,p^{a+1}t)$ works. Reducing the outputs modulo $m^2$ preserves all these tests.

Conversely, any collinear triple of the graph has integer lifts with proportional difference vectors. The first lifted horizontal difference has order $k<a$. The corresponding vertical difference is divisible by $p^{k+1}$ by compatibility. Divide the first vector by $p^k$ to get $(u,pv)$ with $u$ a unit. Put $d=\min(a,v_p(v))$, allowing $d=a$ when $v=0$. Choose $t$ representing $(v/p^d)/u$ modulo $m$. Proportionality forces both partners into the same congruence above, a contradiction. See [the direction proof](../TorusPencilDirection.lean).

Finally, add a second copy of the graph translated vertically by one. A triple using both copies has two points in one copy. Their vertical difference has strictly higher order than their horizontal difference, whereas the vertical difference to the point in the other copy is a unit. Proportionality is impossible. The resulting set has size $2m$, so [the prime-power period criterion](../TorusTransfer.lean) applies. See [the doubling construction](../TorusPencilCriterion.lean).

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs and software are under the [MIT license](../LICENSE).
