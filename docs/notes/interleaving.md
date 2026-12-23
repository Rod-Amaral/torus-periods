# Reaching full size at every even width by interleaving digits

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the maximum number of distinct points with no three on an integer line reduced to the torus of width $m$ and height $n$. Every column holds at most two, so full size means $2m$ points. Let $m=2^a r$ where $a\ge1$ and $r\ge1$ is odd. Put
$$
H=2^{2a-1},\qquad t=\lceil\log_2 r\rceil,\qquad
D=r^{2t+1}.
$$
If $r$ is prime we can instead take the smaller $D=r^{t+2}$.

**Theorem.** For every positive integer $n$ divisible by $D$,
$$
\boxed{\quad\tau(2^a r,n)=2^{a+1}r\quad\Longleftrightarrow\quad H\mid n.\quad}
$$
In particular, for fixed $r$, one fixed odd multiplier $D$ works simultaneously at all powers of two. The [Lean statements](../../proofs/Factors/TorusFiveInterleaveMax.lean) use actual sets of distinct points. For the yes-or-no sequence asking whether full size is reached at heights $D,2D,3D,\ldots$, [the least period in the sample index](../../proofs/Factors/TorusFiveInterleavePeriod.lean) is exactly $H$. This describes a sampled indicator. Determining the least period of the entire maximum function still requires the other heights and the other possible values of the maximum.

**Example.** Take $r=3$ and $D=81$. At every width $3\cdot 2^a$ the maximum at height $81k$ is $6\cdot2^a$ exactly when $2^{2a-1}$ divides $k$. At $a=10$, this gives 6,144 points at width 3,072 and height 42,467,328. Removing even one factor of two from that height prevents full size, however many odd factors are supplied.

For comparison, when $r=p$ is an odd prime the direct product with a full binary cap assigns $2^{a+1}$ distinct labels to the prime component and uses exponent $1+\lceil\log_p (2^{a+1})\rceil$. At the same binary height $H$, interleaving uses exponent $\lceil\log_2 p\rceil+2$. For fixed $p$ the difference can be arbitrarily large, by [the prime theorem](../../proofs/Factors/TorusFiveInterleaveFull.lean). Neither exponent is asserted to be minimal for that height.

## 1. Coordinates

The projection and labeled product method comes from [Henriksson, Lemma 3 and Theorem 4](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=3). We use the project's binary version of the digit graph from that construction and let the binary heights also depend on the column in the odd grid.

Write $x_i$ for bit $i$ of a natural number $x$, beginning at zero. Put $E(x)=\sum_{i\ge0}x_i4^i$. For every
$$
e\in\{0,1\},\qquad 0\le x<2^a,\qquad 0\le j<r
$$
take a point with the following projections, joined by the Chinese remainder theorem.

* On the binary rectangle $2^a$ by $H$ its coordinates are
$$
(x,\ e+6E(x)+12E(j)).
$$
* On the odd rectangle $r$ by $D$ its column is $j$. For $r>1$ the first $t+1$ base-$r$ digits of its height are the bits $e,x_0,\ldots,x_{t-1}$. In the general construction the remaining $t$ digits are the bits $j_0,\ldots,j_{t-1}$. In the prime construction the single remaining digit is $j^2\bmod r$. For $r=1$ the odd component is a single point.

Thus the binary height after the first bit contains interleaved bits of $x$ and $j$, multiplied by the odd unit 3. On the odd grid the first $t+1$ digits record a prefix of $2x+e$. All statements about prefixes below start with the least significant digit.

## 2. A restriction from the binary rectangle

Suppose three distinct indices are collinear on the binary rectangle. If two have the same $j$ and agree on the first $h$ bits of $2x+e$, where $1\le h\le t+1$, then **the third agrees on these bits as well**. Moreover, such a pair cannot agree for $h=t+1$.

Here are details of the [height estimate](../../proofs/Factors/TorusFiveInterleaveHeight.lean). For the selected pair let $x,x'$ be their distinct binary columns and $Y,Y'$ their binary heights. Their $e$ and $j$ agree. Whenever $x'-x$ is divisible by $2^i$, their height difference is divisible by $2^{2i+1}$. Write $l<a$ for the exact order of $x'-x$ at two. Let the third point have coordinates $(x'',Y'')$. For any $k\le l$ with $x''\equiv x\bmod 2^k$, a line forces
$$
2^{l+k+1}\mid Y''-Y.
$$
Indeed, take integer lifts of both difference vectors along the given line, so their determinant is zero. The first horizontal difference still has order $l$. The second is divisible by $2^k$. The first vertical difference is divisible by $2^{2l+1}$, since $2l+1\le 2a-1$. The determinant identity proves the assertion, including after reduction of the second vertical difference.

First take $k=0$ to recover $e$ for the third point. Given agreement on $k<l$ column bits, agreement of heights through modulus $2^{2k+2}$ recovers one more column bit by [decoding the interleaving](../../proofs/Factors/TorusFiveInterleaveBits.lean). This proves the prefix assertion. If $l\ge t$, agreement modulo $2^{2t+1}$ also recovers all $t$ bits of $j$. Then all three indices have the same $e,j$. In this case the binary points are a translate of the original binary digit graph. Its cap property gives a contradiction. See [the decoding argument](../../proofs/Factors/TorusFiveInterleaveRead.lean) and [the final restriction](../../proofs/Factors/TorusFiveInterleaveLock.lean).

## 3. The odd rectangle

Assume a triple were collinear in both components. Inspect the first $t+1$ base-$r$ digits on the odd rectangle. If there is a first disagreement, divide out the common prefix. Two digits agree and the third differs by $1$ or $-1$. A line would have zero determinant modulo $r$, which forces the two matching columns $j$ to be equal. This contradicts the prefix assertion. The argument works even for composite $r$ because the digit difference is a unit. See [the word calculation](../../proofs/Factors/TorusFiveInterleaveWord.lean).

Consequently all $t+1$ digits agree and all three $j$ values are distinct. After the common prefix is removed, their heights must still give collinear points. In the general construction the first differing bit of the three $j$ values again forces two of the columns to coincide. This proves [the arbitrary odd construction](../../proofs/Factors/TorusFiveInterleaveGeneric.lean). In the prime case the three points lie on the parabola $(j,j^2)$ and cannot be collinear, proving [the shorter construction](../../proofs/Factors/TorusFiveInterleaveProof.lean).

## 4. Necessity

Partition any full configuration into $r$ parts according to the column modulo $r$. Division of horizontal differences by $r$ gives at most $2\cdot 2^a$ points in each part, by [the slicing inequality](../../proofs/Factors/TorusFiveStretchWidth.lean). Equality forces full size on the width-$2^a$ torus at height $n$. By the [binary prime-power result](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusTransfer.lean) and $L(2^a)=H$, this requires $H\mid n$. Conversely, when both $H$ and $D$ divide $n$, their product divides $n$. A cap at height $HD$ remains a cap at every multiple of that height.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
