# How the period grows at prime powers

[Follow-up at widths 81 and 243](../docs/results.md#powers-of-three) · [Current proof index](../docs/index.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

When the width changes from $p^a$ to $p^{a+1}$, the least period grows by a factor of $p$, $p^2$ or $p^3$. For $p=2$ the factor is exactly four by the known binary formula. Here $p$ is prime and $a\ge1$.

Write $L(p^a)=p^{h_a}$. The [step theorem](../TorusFivePowerStep.lean) bounds $h_{a+1}-h_a$. It also narrows the fourth-power case.

| Width | Remaining possible least periods |
| --- | --- |
| $2^4$ | $2^7$ |
| $5^4$ | $5^9,\ 5^{10},\ 5^{11}$ |
| $p^4$ for other odd primes | $p^9,\ p^{10}$ |

This table records the bounds from the step theorem alone. The [later argument at $p=3$](../docs/notes/ternary-four.md) gives $L(81)=59\,049$.

## The proof

1. For $b\ge a$, [the graph criterion](../TorusFiveHeights.lean) characterizes $b\ge h_a$ by the existence of a function $z$ respecting congruences modulo every power of $p$. The $p^a$ points $(x,pz(x))$ must have no collinear triple at height $p^b$. A full configuration gives such a graph by choosing representatives. Two translated copies of a suitable graph attain the full size $2p^a$.
2. [Restricting to one residue class](../TorusFiveRestrictions.lean) in a graph for $a+1$ and removing a digit gives a graph for $a$ with height exponent smaller by one. This proves $h_{a+1}\ge h_a+1$.
3. [Prepending a digit](../TorusFivePrefixing.lean) sends $x=i+pu$ to the new function value $(i^2\bmod p)+pi+p^s z(u)$, where $0\le i<p$ and $s$ is three for odd primes or two for the binary case. [The lifting proof](../TorusFiveGrowth.lean) rules out collinear triples and gives $h_{a+1}\le h_a+s$.
4. For odd primes the [earlier lower bound](../TorusOddPowers.lean) gives $h_4\ge9$. The [prime-cube result](../TorusFivePrimeCubes.lean) gives $h_3=7$ except at $p=5$, where $h_3=8$. Combining these inequalities produces the table.

The related [minimum-height lemma](../TorusFiveMinimum.lean) gives a further constraint on a graph realizing the least possible height. For width $p^{a+1}$ with $a\ge1$, each nonzero direction at the first digit attains its counting bound at some anchor point. The anchor may depend on the direction.
