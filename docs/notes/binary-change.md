# When the binary digits first change

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

## Consequence for periods

Write $N=2^A$, $A\ge4$. Suppose a period at width $3N$ fails to be a multiple of $27N^2$. The [earlier reduction](width-forty-eight.md) then gives a special graph on the $N$ by $N^2/8$ grid. Here is a further [necessary condition in Lean](../../proofs/Factors/TorusFiveSyncPeriod.lean).

There is an integer-valued function $z$ on the columns $0,\ldots,N-1$ preserving congruences modulo powers of two. The points $(x,2z(x))$ on the $N$ by $N^2/2$ torus have no three collinear. All $z(x)$ agree modulo two. Number the bits from zero, starting with the least significant bit. Let $t$ be the first bit of $z$ that varies with $x$.

* We have $1\le t\le A-2$.
* For **at least one** residue class of $x$ modulo $2^t$, bit $t$ of $z$ is constant throughout that class.
* If $t=1$, the two bit values occur in a **three-to-one ratio**. The minority consists of one class of columns modulo four.

For example, at $t=1$ the four classes of columns modulo four cannot give a pair of zeros and a pair of ones, in any order. The results are necessary conditions. It remains open here whether such a graph can exist at arbitrary larger $A$.

## Passing to the critical binary height

The [reduction](../../proofs/Factors/TorusFiveBinaryCompress.lean) gives $(x,W(x))$ with $2W$ preserving congruences. Set $z=2W$, extending the values periodically in $x$ modulo $N$. The [new argument](../../proofs/Factors/TorusFiveSyncFlat.lean) checks that multiplying the vertical coordinate and height by four preserves the cap property. To pull a line back through one doubling, either its vertical step is even, or both parameters giving the two displacements are even. In the first case halve the vertical step. In the second halve both parameters and double the horizontal step.

If all $z(x)$ agreed modulo $2^{A-1}$, subtract the common offset in the vertical coordinates and divide by $2^A$. This gives $N$ points on an $N$ by $N/2$ grid. Turn the grid sideways. The [full-height lower bound](../../proofs/Factors/TorusFiveSyncLimit.lean) then forces $2(A-1)-1\le A$, impossible at $A\ge4$.

## Counting pairs by slope

For a fixed column $x$, a partner $y\ne x$ has weight $2^j$ with $j=v_2(y-x)$. Each input level $j=0,\ldots,A-1$ contributes $2^{A-1}$. Group the partners instead by
$$
d=\min\{A-1,\ v_2(z(y)-z(x))-j\},
$$
where $v_2(0)=+\infty$. The [direction bound](../../proofs/Factors/TorusFiveSyncBase.lean) allows at most $2^{A-1}$ weight in each group. The last group uses the [shear argument](../../proofs/Factors/TorusFivePeakTilt.lean). Congruence preservation ensures $d\ge0$.

Suppose bit $t$ varies on **every** input class modulo $2^t$. Each of its two subclasses modulo $2^{t+1}$ then has a different constant bit. Put $s=t+1$. The [branch argument](../../proofs/Factors/TorusFiveForestTree.lean) applies on each path to depth $s$. At each step a sibling supplies a partner with the opposite bit. Consequently the restrictions have room in each slope group $0,\ldots,s-1$. The [successive divisions](../../proofs/Factors/TorusFiveGainStrip.lean) show that within one class of columns modulo $2^s$ every pair has $d\ge s$.

Thus for each $x$ the partners within its own class already require $(A-s)2^{A-1}$ weight in groups $s,\ldots,A-1$. This [fills their capacity](../../proofs/Factors/TorusFiveSyncRise.lean). Since $t>0$, there is also a partner of opposite input parity with the same bit $t$ of $z$. Its weight is one and it also belongs to one of these groups, a contradiction. When $s=A-1$ only the last group remains, handled [separately](../../proofs/Factors/TorusFiveSyncEnd.lean).

If $t=1$ and both parity classes were constant, the earlier slope argument for two distinct constant branches would require a height exponent of at least $2(A-1)-1+1+2=2A$. Only $2A-1$ is available. So [exactly one parity class varies](../../proofs/Factors/TorusFiveSyncSplit.lean), giving [the ratio](../../proofs/Factors/TorusFiveSyncRatio.lean) by congruence preservation.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
