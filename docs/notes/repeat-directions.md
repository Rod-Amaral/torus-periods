# Repeating a graph with one missing direction

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $L(p^a)=p^{h_a}$ for a prime $p$. Use the [feasible graph criterion](two-digit-threshold.md). A graph at exponent $N=a+d+1$ has points $(x,pz(x))$ on the $p^a$ by $p^N$ torus. It has no collinear triple and $z$ respects congruence modulo powers of $p$.

**Repetition theorem.** Suppose some direction $s\in\mathbb F_p$, possibly zero, is unused everywhere at the last level $d$. Then for all $t\ge0$ and $k\ge1$,
$$
h_{ta+k}\le tN+h_k.
$$
This is [from_missing](../../proofs/Geometry/TorusFiveArborChainShear.lean). It gives both constructions and obstructions, using [the price of an unused direction](../../proofs/Geometry/TorusFiveArborChainCost.lean).

* At width $27$ and height $3^7$, **all three directions at level three must occur**. A missing one would give $h_4\le7+2=9$, contradicting the [proved value ten](ternary-four.md).
* At any odd prime, a graph of width $p^3$ and height $p^7$ with a missing final direction would settle $h_4=9$ and give $h_{3t+k}\le7t+h_k$.
* A graph of width $243$ and height $3^{12}$ with one unused direction at level six would settle $L(729)=4\,782\,969$ and give $h_{5t+k}\le12t+h_k$. This is a sufficient condition. We have no such graph and have not shown that the smaller period at 729 requires one.

## The construction

For $x\ne y$, write $j=v_p(y-x)$. A direction $s$ at level $d$ is used by this pair if
$$
z(y)-z(x)\equiv p^d s(y-x)\pmod {p^{j+d+1}}.
$$
Subtract $p^d s x$ from $z(x)$. The resulting [shear](../../proofs/Geometry/TorusFiveArborChainShear.lean) preserves feasibility because $p^{d+1}p^a=p^N$. In these coordinates the unused direction is zero. Thus every pair satisfies
$$
v_p(z(y)-z(x))\le j+d.
$$
Call a graph satisfying this inequality a block. See [the equivalence](../../proofs/Geometry/TorusFiveArborChainShort.lean). A block need not have optimal height for its width.

For a feasible graph $w$ on $p^k$ inputs at height $p^M$, $M\ge k$, write the new input as $u+p^a v$ with $0\le u<p^a$. At height $p^{N+M}$ use
$$
Z(u+p^a v)=z(u)+p^Nw(v).
$$
The [congruence proof](../../proofs/Geometry/TorusFiveArborChainOrder.lean) verifies compatibility. Here is why three points cannot be on a line.

1. With three distinct $u$ values the points project to a forbidden triple for $z$.
2. With just one $u$, dividing input differences by $p^a$ and output differences by $p^N$ would give a forbidden triple for $w$.
3. With two $u$ values, compare the pair with equal $u$ to a pair with different $u$. For the first pair, the output difference gains at least $d+1$ digits of agreement over the input. For the other it gains at most $d$. The [integer lift argument](../../proofs/Geometry/TorusFiveArborChainAdjacent.lean) shows these bounds prevent proportional differences, including at the boundary $M=k$.

See [the three cases](../../proofs/Geometry/TorusFiveArborChainTriples.lean) and [the iteration](../../proofs/Geometry/TorusFiveArborChainRepeat.lean). If $w$ is itself a block, then so is $Z$. Thus [width and height exponents add](../../proofs/Geometry/TorusFiveArborChainAdd.lean) when composing any two blocks for the same prime. This extends the [two-digit construction](two-digit-threshold.md).

## Testing a proposed block

The block property also [survives the reduction](../../proofs/Geometry/TorusFiveArborChainInside.lean) at the first varying digit of a graph. At width 243, in coordinates with zero missing, if the first two output digits are constant and the third varies, two input digits cannot determine the third output digit. Otherwise the reduction would produce the impossible block at 27.

For a nonzero direction $r$ at any level $D\le d$, its [load](every-direction.md) in the combined graph is [exactly](../../proofs/Geometry/TorusFiveArborChainLoad.lean) $p^k$ times the load in the original block at the corresponding prefix. Partners within the prefix contribute zero and every other prefix contributes $p^k$ copies of its original weight. The capacity also grows by $p^k$.

Consequently, a nonzero direction at level $D\le d$ must reach at least half the capacity somewhere whenever there is a $k>0$ with
$$
D\le a+k-2,\qquad N+h_k\le h_{a+k-D}+2D .
$$
For an odd prime at $N=2a+1$, this works even for $D=a-1$ by taking $k=1$. At width 243 and exponent 12, each nonzero direction at level two must reach at least 45 out of 81. These [extra tests](../../proofs/Geometry/TorusFiveArborChainExtra.lean) assume the block coordinates with zero missing.

The [reverse construction](reverse-blocks.md) shows exactly when a larger graph can be taken apart. At an odd prime, a single final input digit carrying a minimum tail forces the preceding graph to be repeatable if those preceding inputs already determine the corresponding output digits.

At powers of three the [last digit criterion](switch-directions.md) determines exactly which final directions can be freed in an existing feasible graph. It gives a repair even when the stability test fails in a checked example on $9$ by $243$.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
