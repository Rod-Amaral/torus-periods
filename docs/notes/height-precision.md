# Height digits and missing positions

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $m=rp^a$, where $p$ is prime, $a\ge2$ and $p\nmid r$. Write
$$
D(p,a)=p^{\lfloor a/2\rfloor}+p^{\lceil a/2\rceil}-2,
\qquad B(p,a)=2a-[p=2].
$$
The bracket is 1 at the prime 2 and 0 otherwise. Let $n>0$ be the height. A compatible selection takes points with $X=u(Y)\pmod m$ for a function preserving congruences modulo every divisor of $m$.

### Separation at every depth

Take any genuine cap with **fewer than $D(p,a)$ points missing** from $2m$. If two distinct points can be selected together and their heights agree modulo $p^b$, then
$$
v_p(n)\ \ge\ B(p,a)+b .
$$
This is [digits](../../proofs/Lifts/TorusFiveArborCollapsePrecision.lean). It allows arbitrarily many prime factors in $r$. The result controls pairs even when some compatible selections could take more than two points.

**At the minimum binary exponent $v_2(n)=2a-1$, parity of the height gives a partition into two partial sheets** whenever the deficit is below $D(2,a)$. Each class meets every compatible selection at most once. [The proof](../../proofs/Lifts/TorusFiveArborCollapseParity.lean) works at width $2^a r$ for any odd $r$. For example, at width $1024r$ and exponent 19, up to 61 points may be absent.

### A gap in the possible maxima

If $v_p(n)< B(p,a)$ then
$$
\tau(rp^a,n)\le 2rp^a-rD(p,a).
$$
For $r=1,p=2$ this gives
$$
\tau(2^a,n)>2^{a+1}-D(2,a)
\quad\Longleftrightarrow\quad L(2^a)\mid n
\quad\Longleftrightarrow\quad \tau(2^a,n)=2^{a+1}.
$$
See [binary, binary_sets and product_gap](../../proofs/Lifts/TorusFiveArborCollapsePower.lean). At width 1024 a cap of 1,987 points guarantees existence of one of size 2,048 at the same height. Its points may change. The deficit bound here matches the range used for the structural argument. Other estimates such as [the earlier density bound](../../proofs/Factors/TorusFivePrimeDensity.lean) can give a larger numerical gap in some cases. No sharpness of the numerical gap is claimed.

### The cost of losing one height digit

For $P=p^a$ assume first $n=p^{a+h}$. Above $2P-D$ the [prime-power splitting theorem](genuine-threshold.md) yields a partial sheet of size $K>P-D/2$. Distinct points on the sheet whose columns first differ at order $j$ have height difference divisible by $p^{j+1}$. In the [count of directions](../../graph-work/all-widths.md), such a partner uses at least $p^j$ parameters. At an anchor selected by following the most populated column branches, every integer $s<K$ therefore satisfies
$$
K-1+\sum_{j=1}^a (p-1)p^{j-1}\lfloor s/p^j\rfloor
  \le h(P-P/p)+P/p .
$$
See [toll](../../proofs/Lifts/TorusFiveArborCollapseToll.lean). Write $W(s)$ for $s$ plus the sum in this display. If $s+t=P-1$, addition without carries gives $W(s)+W(t)=a(P-P/p)$. In particular, for $b\le a$,
$$
pW(P-p^b)=a(p-1)P-b(p-1)p^b.
$$
This [identity](../../proofs/Lifts/TorusFiveArborCollapseWeight.lean) accounts for the complete cost of the missing columns.

Take $b=\lceil a/2\rceil$. Then $K-1>P-p^b$. When $a+h<B(p,a)$, the right side of the counting bound is at most $W(P-p^b)$, except possibly at $(p,a)=(3,3)$. This [comparison](../../proofs/Lifts/TorusFiveArborCollapseGrowth.lean) follows from $b(p-1)\le \max(1,p-2)p^{a-b}$. At $(3,3)$, $K\ge23$ and the left side for $s=22$ is at least 48, whereas the budget is at most 45. The [gap theorem](../../proofs/Lifts/TorusFiveArborCollapseGap.lean) follows. Smaller heights use the row bound. At general heights one takes the $p$-part, then the projection bound for the coprime factor $r$.

### Why a pair costs extra digits

Fix a tilted column through the pair on $r$. It exists since the pair passes a compatible selection. The resulting slice is a genuine cap on the remaining width $P$, missing at most as many points as the entire cap. If the two heights agree modulo $p$ but another point in the slice has a different first digit, then the [two-class argument](../../proofs/Lifts/TorusFiveArborCollapseDigit.lean) forces the pair into the same partial sheet. This contradicts their joint selection on $P$.

So all heights on the slice have a common first digit. [Remove the digit](../../proofs/Lifts/TorusFiveArborCollapseDepth.lean) and divide the height by $p$. A line would lift by multiplying its vertical step by $p$, and the pair is still selectable since a tilted column through it transforms to another tilted column. Iterate $b$ times. The gap theorem on the resulting cap forces the claimed exponent.

There is also a [count of exceptional slices](../../proofs/Lifts/TorusFiveArborCollapseCost.lean). For a fixed slope on $r$, let $c$ count the intercepts whose slice has a jointly selectable pair at $P$ with equal first height digit. If $p\mid n$ and the total deficit is at most $d<D(p,a)$, then
$$
c\big(2P-\tau(P,n/p)\big)\le d.
$$

The [height-dependent test for mixed widths](height-pairs.md) combines the separation lemma with an independent count of two-factor conflicts. These results passed targeted Lean checks.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
