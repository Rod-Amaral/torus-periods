# Why a bound on total direction gaps alone cannot decide the ternary case

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $m\ge1$, $N=3^m$, $H=3^{m-1}$, and write $L(3^m)=3^{h_m}$. For $m\ge4$ the known lower bound here is $h_m\ge2m+2$. A [compatible graph](two-digit-threshold.md) at the boundary $n=2m+2$ would have to satisfy
$$W_x\le 5H$$
at every input, where $W_x$ is the [sum of direction gaps](partial-directions.md).

We construct a feasible graph for **every** $m$ on which $W_x<5H$ at every input. It has the stronger property
$$\sum_{d,r}\max_x L_x(d,r)<(2m+5)H.$$
All the first $m-1$ output digits are constant and the next digit varies in every last input group. See [the peak theorem](../../proofs/Depth/TorusFiveArborWeftPeaks.lean), [the gap theorem](../../proofs/Depth/TorusFiveArborWeftResult.lean) and [feasibility](../../proofs/Depth/TorusFiveArborWeftFree.lean).

The height exponent here is $n=m+2m^2$. In particular the construction does **not** show $h_m=2m+2$. Its occupied levels are spread over far more than $m+2$ positions. It disproves a proposed height-independent strengthening that some $W_x$ must reach $5H$ in every sufficiently wide ternary graph. An argument using the actual height or individual positions remains possible.

## Encoding

Write $b_i(x)$ for binary digit $i$ of $x$ starting at zero. Put
$$z(x)=3^{m-1}\sum_{i=0}^{2m-1}b_i(x)\,3^{mi}.$$
The points are $(x,3z(x))$. Extend $z$ periodically in $x$ modulo $N$. The common factor ensures compatibility. All binary digits needed to distinguish the inputs occur because $3^m\le 2^{2m}$. For distinct inputs the [first differing bit](../../proofs/Depth/TorusFiveArborWeftOrder.lean) gives
$$v_3(z(y)-z(x))=m-1+m\,v_2(y-x).$$

At the first bit separating any three inputs, two have the same bit. If the third differs from the first at bit $i$, the vertical difference of the first and third has order $d=m+mi$. The vertical difference of the first two is divisible by $3^{d+m}$. This power fits the height. On a common line the parameter difference for those first two points must then be divisible by $3^m$, so their horizontal coordinates would coincide. The [line calculation](../../proofs/Depth/TorusFiveArborWeftLine.lean) uses integer divisibility directly.

## Counting the largest possible loads

At a fixed anchor $x$, a partner $y$ with $j=v_3(y-x)$ and $g=v_2(y-x)$ contributes $3^j$ at level $d=m-1+mg-j$. For fixed $d,j$ there is at most one possible $g$. Consider two partners at the same $d,j$ and same nonzero leading slope $r$. Both differ from $x$ for the first time at bit $g$, so they agree with each other modulo $2^{g+1}$. Their output differences from $x$ agree through at least $d+j+1$ ternary digits. The leading slope test then makes them agree modulo $3^{j+1}$ too.

Put $k=m-1-j$. All those partners lie in a [single residue class](../../proofs/Depth/TorusFiveArborWeftPeriods.lean) modulo $3^{j+1}2^{g+1}$. There are at most $\lceil3^k/2^{g+1}\rceil$ of them. Also $3^j2^g<3^m$, so $g<2(k+1)$. The final zero direction contributes nothing. There are two nonzero slopes, hence [summing the bounds](../../proofs/Depth/TorusFiveArborWeftFullCost.lean) gives
$$\sum_{d,r}\max_x L_x(d,r)\le
F_a=\sum_{j=0}^a 2\cdot 3^j Q_{a-j},\qquad a=m-1,\qquad
Q_k=\sum_{g=0}^{2k+1}\left\lceil\frac{3^k}{2^{g+1}}\right\rceil.$$

Repeated halving gives $Q_k\le 3^k+2k+1$. The [recurrence](../../proofs/Depth/TorusFiveArborWeftTail.lean) $F_{a+1}=2Q_{a+1}+3F_a$ then yields $F_a+2a+4\le(2(a+1)+5)3^a$ for $a\ge3$. The smaller cases satisfy the strict bound directly. Since each input uses exactly $2mH$ units of load, the asserted bound on gaps follows.

## Verification

The 13 new proof modules were checked incrementally in Lean 4.37.0 with warnings treated as errors. The [declaration list](../../checks/targeted/TorusFiveArborWeftCheck.lean.txt) and [axiom output](../../checks/targeted/weft-axioms.txt) cover 47 named theorems with only the standard axioms.
