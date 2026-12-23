# Two bits at a time

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

A [later construction](denser-packing.md) rounds the block length up and proves stronger bounds.

Write $N=2^a$ with $a\ge1$ and $H=N^2/2$. Let $r$ be any positive integer coprime to six and let $t$ satisfy $r\le 2^t$. Write $\tau(m,n)$ for the largest number of distinct points on the $m$ by $n$ torus with no three on the image of an integer line.

**Theorem.** For every positive multiple $n$ of $r^t$,
$$
\tau(Nr,n)=2Nr \quad\Longleftrightarrow\quad H\mid n.
$$
Thus the indicator of full size, sampled at $n=r^t,2r^t,\ldots$, has least period exactly $H$ in the sample index. See [the theorem for sets and the period](../../proofs/Growth/TorusFiveQuadFull.lean). Two cases are $r=5$ at every multiple of 125, and $r=7$ at every multiple of 343, independently of $a$. The exponent $t$ in this theorem is sufficient. Minimality at the first binary height is open in general.

## The construction

As in [the earlier construction](interleaving.md), work on two relatively prime grids and join the answers by the Chinese remainder theorem. The projection and product method comes from [Henriksson, Lemma 3 and Theorem 4](https://zenodo.org/records/24969680/files/Torus-Periods.pdf).

Use one point for each $e=0,1$, $0\le x<N$, $0\le j<r$. Put $E(x)=\sum_{b\ge0}x_b4^b$ for the binary digits $x_b$ of $x$, with the units digit first. Define
$$
Y=e+6E(x)+12E(j), \qquad
C_k=\lfloor Y/4^k\rfloor\bmod 4.
$$
Use the points
$$
(x,Y) \ \text{on } N\times H,\qquad
(j,\sum_{k=0}^{t-1} C_k r^k) \ \text{on } r\times r^t.
$$
In particular, take the base-four digits of the integer $Y$ **before** reducing it modulo $H$. This includes every carry. At $r>1$ all four symbols are available. At $r=1$ the second grid is trivial.

## Why an entire base-four digit is forced

Suppose three distinct indices are collinear on both grids. Suppose the three $Y$ agree modulo $2^{2k}$. This implies their $x$ agree modulo $2^k$ by [undoing the interleaving](../../proofs/Growth/TorusFiveQuadBits.lean). We claim two of the three $Y$ must agree modulo $2^{2k+2}$.

If all three agree through one further bit, use the pigeonhole principle. Otherwise choose the pair that agrees modulo $2^{2k+1}$. In the two difference vectors from one point of this pair write $X,Y'$ for the horizontal and vertical differences within the pair and $Z,W$ for those to the third. For $k<a$, take exact integer lifts on the line. The determinant gives $XW=Y'Z$ with
$$
v_2(W)=2k,\qquad 2^{2k+1}\mid Y',\qquad 2^k\mid Z.
$$
Hence $2^{k+1}\mid X$. This conclusion about the original columns holds for $k\ge a$ too, since the columns were already equal. As the next bit of the interleaving comes from $x$, this gives the [extra bit](../../proofs/Growth/TorusFiveQuadPair.lean) of agreement in the pair.

After removing the common $k$ odd-grid digits, the three points $(j,C_k)$ have determinant zero modulo $r$. If the third digit differs, the difference between it and the matching value is one of $\pm1,\pm2,\pm3$. Each is a unit modulo $r$, so the matching pair has the same $j$. Their $e$ agree and their columns agree modulo $2^{k+1}$. The [earlier height estimate](../../proofs/Factors/TorusFiveInterleaveHeight.lean), using the initial $2^k$ agreement with the third column, forces the third $Y$ to agree through $2k+2$ bits too. This contradicts the differing digit. See [the determinant step](../../proofs/Growth/TorusFiveQuadLink.lean) and [the iteration](../../proofs/Growth/TorusFiveQuadGain.lean).

After $t$ steps, all three $Y$ agree modulo $2^{2t}$. Two agree modulo $2^{2t+1}$, so have the same $j$ and agree on $e$ and the first $t$ bits of $x$. This violates the [binary restriction](../../proofs/Factors/TorusFiveInterleaveLock.lean). See [quad_cap](../../proofs/Growth/TorusFiveQuadCap.lean). The necessity of $H$ follows by slicing on the odd column, as in the earlier construction.

## Combining with larger blocks

Use $b\ge1$ digits of this construction and then $l$ digits of [the variable block construction](packing.md). Starting at $h_0=2b-1$, put
$$
h_{i+1}=h_i+\max(1,\lfloor h_i/2\rfloor).
$$
If $2t\le1+h_l$, the theorem and sampled period above also hold with $r^{b+l}$ in place of $r^t$. Indeed the first $b$ digits force agreement on $e$ and $2b-1$ bits of $3(E(x)+2E(j))$. The earlier argument can start there. See [the two stages](../../proofs/Growth/TorusFiveQuadHybrid.lean) and [the resulting bound](../../proofs/Growth/TorusFiveQuadRange.lean).

At $b=4$, the values are $7,10,15,22,33,49,73$. Thus for $r\le 2^{37}$ coprime to six, $r^{10}$ suffices at every $a$.

## Shorter periods of the whole maximum

For primes $p\ge5$ and $a\ge3$, suppose either construction gives full size at $Hp^{2+k}$, and $2a\,2^a\le(a+1)p^{k+1}$. The [earlier density and amplification argument](shorter-periods.md) now gives the period $2^{2a-2+\lceil\log_2(p+1)\rceil}p^{2+k}$ for the whole maximum, starting at height one. In particular [Lean checks both shifts](../../proofs/Growth/TorusFiveQuadPeriod.lean).

| Width | Working period | Odd exponent from the direct label bound |
| --- | --- | --- |
| $2^{16}\cdot19$ | $2^{35}19^5$ | 6 |
| $2^{37}\cdot193$ | $2^{80}193^6$ | 7 |

The least period divides the displayed period. Equality in the odd exponent is open here.

Lean code is licensed under MIT. Notes are licensed under CC BY 4.0.
