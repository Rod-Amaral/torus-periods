# Two bounds on the first changing bit

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

## The statement

Use the notation of [the one-class theorem](one-class.md). Write $A$ for the number of input bits and $t$ for the first bit of $z$ that varies on the input, numbering the least significant bit zero. For $A\ge4$,
$$
\boxed{t\le A-3,\qquad A\ge7\ \Longrightarrow\ t\le A-4.}
$$
In the application to a period at width $3\cdot 2^A$ that misses a factor of $27\cdot 2^{2A}$, the necessary graph also has $t\ge1$. See [the combined statement](../../proofs/Factors/TorusFiveFlipPeriod.lean). This leaves earlier changes to investigate.

## The last available shear

The [map](../../proofs/Factors/TorusFiveFlipStrip.lean) $z(x)\mapsto z(x)+2^{A-2}x$ preserves feasibility at height $2^{2A-1}$, since the vertical coordinate is $2z(x)$. It toggles bit $A-2$ at odd inputs.

Suppose all lower bits were constant. By the one-class theorem, bit $A-2$ is constant with [at most two exceptions](../../proofs/Factors/TorusFiveFlipSmall.lean). The same holds after the shear. The combined exceptions miss an even and an odd input. This gives a pair on which bit $A-2$ is equal both before and after toggling just one of the two bits, a contradiction. See [last_flip](../../proofs/Factors/TorusFiveFlipLast.lean).

## Counting twice on a thinner grid

Assume now $A\ge7$ and $t=A-3$. Put $H=2^{A-1}$. On one input parity the first $t+1$ bits are fixed. On the other parity, all but four inputs share those same bits, by the one-class theorem.

On the first parity, all but at most four inputs actually agree through **one more bit**. Here are the details. In the coordinates obtained by restricting to this parity and dividing differences by two, slope groups below $t$ are full. Group $t$ has the same internal load fraction $1-4/H$ everywhere. The missing weight comes from the four opposite-parity exceptions.

For such a branch with the first $t$ bits fixed, if bit $t$ varies, the [strict capacity bound](../../proofs/Factors/TorusFiveFlipSplit.lean) forces it to vary in both children. Each child has its earlier groups full, so its less frequent bit value occupies just one class by [the inductive theorem](../../proofs/Factors/TorusFiveSingleMain.lean). The [exclusion of a strictly partial load](../../proofs/Factors/TorusFiveSingleJump.lean) on that class implies that the opposite child supplies the entire prescribed fraction. The [half bound and counts](../../proofs/Factors/TorusFiveFlipValue.lean) give the same four exceptions in total on the branch. If the bit is constant the conclusion holds directly. See [long_branch](../../proofs/Factors/TorusFiveFlipFlat.lean).

Fix one of the resulting sets $S$ of size at least $H-4$ on the first parity. Take the $H-4$ inputs $T$ on the other parity agreeing with it through bit $t$. Measure the size of the residue class modulo $2^{A-1}$ of a fixed member of $S$, once before and once after the shear.
* All inputs in $S$ count both times.
* Every input in $T$ counts once, since just one of the two input parities is toggled.

In either count, subtract a common offset and divide the vertical coordinate by $2^A$. This gives a cap on the $2^A$ by $H$ grid. Turning it sideways gives the [double-count inequality](../../proofs/Factors/TorusFiveFlipTwice.lean)
$$
3(H-4)\le 2|S|+|T|\le 2\tau(H,2H).
$$
For $A\ge8$, the [density bound](binary-counting.md) gives $\tau(H,2H)\le H(1+3/A)$, which contradicts this inequality. At $A=7$ the sharper integer recursion gives $\tau(64,128)\le88$, whereas at least $90$ would be required. Both comparisons are [checked in Lean](../../proofs/Factors/TorusFiveFlipUpper.lean).

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
