# A uniform gap at the prime three

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Take a compatible graph $(x,3z(x))$ on the $3^A$ by $3^N$ torus, with $A\ge2$ and $N>A$, having no collinear triple. Use the loads, gaps $W_x$ and capacity $H=3^{A-1}$ defined in [Partially filled directions](partial-directions.md).

* [Trio.ternary_short](../../proofs/Growth/TorusFiveTrioHeight.lean) gives $\max_x W_x/H\ge5/3$ for **every** such $A,N$. The earlier argument with this constant used $A=2,N=5$.
* [Trio.wide_residues](../../proofs/Growth/TorusFiveTrioWide.lean) applies for $A\ge4$ and $N=2A+1$. If $z$ is constant modulo three, then it is constant modulo nine outside at most one class of inputs modulo nine. Thus at least eight ninths of the inputs agree on both digits. This extends the conclusion at width 81 to all higher powers of three.

## Why extra height does not remove the gap

The new step is the width-nine case at arbitrary height. Follow the [earlier case analysis](partial-directions.md), removing common extra output digits whenever possible. The difficult case has constant lowest digit and three nonconstant second-digit columns, indexed by the lowest input digit. A repeated value in each of two columns also occurs once in the third. The five entries share their first two digits.

Suppose the four repeated entries incur no additional gap from level two onward. If the five outputs agree up to level $D$, the counts from outside their own columns at that level depend only on the next five trits. For either nonzero direction, the four counts agree modulo three. Indeed, the four total loads must coincide and contributions from inside a column are multiples of three. The count at the singleton cannot exceed three.

Now [Trio.sync](../../proofs/Growth/TorusFiveTrioSync.lean) checks all $3^5$ choices for the five trits. The conditions for the two nonzero directions force all five trits to agree. The check uses kernel reduction. [Aligned.lock](../../proofs/Growth/TorusFiveTrioLock.lean) repeats this argument as far as the final level. There the zero direction also counts. The same requirements including zero are impossible by [deep_gap](../../proofs/Growth/TorusFiveTrioBreak.lean). This supplies the remaining unit of gap when $H=3$.

The [width-nine bound](../../proofs/Growth/TorusFiveTrioFull.lean) now passes to larger widths by going down an input branch and lifting the normalized gap back. In the proof about agreement modulo nine, the direction budget at the critical height is three. The [count on grandchildren](../../proofs/Growth/TorusFiveTrioBudget.lean) can now use $5/3$ at every remaining depth of at least two. This gives the claimed single exceptional class. The existence of a critical graph at width 81 remains open here.

[Text license](../../paper/LICENSE.md) · [Code license](../../LICENSE)
