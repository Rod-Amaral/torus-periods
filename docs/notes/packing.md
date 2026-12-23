# Packing binary information into the odd height

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

A [later construction](denser-packing.md) rounds the block length up and proves stronger bounds.

Let $\tau(m,n)$ be the largest size of a set of distinct points with no three on the image of one integer line on the $m$-by-$n$ torus. Two points per column is the upper bound. Let $m=2^a r$ with $a\ge1$ and $r\ge1$ odd. Put
$$
H=2^{2a-1},\qquad t=\lceil\log_2 r\rceil,\qquad
h_0=0,\qquad h_{i+1}=h_i+\max(1,\lfloor h_i/2\rfloor).
$$
The first values are $0,1,2,3,4,6,9,13,19,28,42,63,94$.

## An exact test at many more heights

Take any $k$ with $h_k\ge2t$ and put $D=r^{k+1}$. Then, at **every positive multiple $n$ of $D$**,
$$
\boxed{\tau(2^a r,n)=2^{a+1}r\quad\Longleftrightarrow\quad H\mid n.}
$$
In the sample index $j\ge1$, the yes-or-no sequence asking whether full size is reached at $Dj$ has least period exactly $H$. This is independent of the odd factor. Minimality of $D$ is open. The result concerns the full-size indicator on this progression of heights. It does not determine the least period of the full maximum function.

As $h_{i+2}\ge 2h_i$ and $h_2=2$, one may always take
$$D=r^{2\lceil\log_2 t\rceil+3}$$
for $r>1$. Thus the exponent of $r$ needed in this construction is $O(\log\log r)$, uniform in $a$. The [earlier construction](interleaving.md) used $2t+1$ for arbitrary odd $r$, or $t+2$ at a prime. For every odd $r\le2^{31}$ the new recurrence works with $D=r^{12}$ instead of up to $r^{63}$. See the [Lean proof](../../proofs/Factors/TorusFivePackRange.lean) and [examples](../../proofs/Factors/TorusFivePackPeriod.lean).

Full size at height $HD$ suffices by monotonicity under divisibility, and $H$ is required by slicing into $r$ binary rectangles. The latter uses the earlier binary least-period result. The basic product and finite period arguments are due to [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf).

## How to put down the points

Use $e\in\{0,1\}$, $0\le x<2^a$, and $0\le j<r$ as indices. For a nonnegative integer $x=\sum x_i 2^i$, let $E(x)=\sum x_i 4^i$. Define the integer
$$U(x,j)=3(E(x)+2E(j)).$$
Take the two projections
$$
(x,\ e+2U(x,j)),\qquad
\left(j,\ e+\sum_{i=0}^{k-1}r^{i+1}c_i(x,j)\right),
$$
on the $2^a$ by $H$ and $r$ by $D$ grids respectively. Here $c_i$ is the block of bits of $U$ at positions $h_i$ through $h_{i+1}-1$, interpreted as an integer, with the first bit the least significant. Combine the two points by the Chinese remainder theorem. The factor three in $U$ is odd, so it leaves difference orders unchanged. The proof uses the actual bits of $U$ including all carries. The case $r=1$ takes $k=0$.

## Why the blocks work

Suppose three distinct indices are collinear in both projections. They must have a common $e$. Indeed, if two bits agree and the third differs, the odd projection forces the two matching columns $j$ to be equal, by reducing a determinant modulo $r$. In the binary projection, two distinct inputs at the same $j,e$ force the third to have that $e$ by the [binary height estimate](../../proofs/Factors/TorusFiveInterleaveRead.lean).

Assume all three $U$ agree in their first $h=h_i$ bits. Then all $j$ agree modulo $2^{\lfloor h/2\rfloor}$. This follows by [decoding the interleaving](../../proofs/Factors/TorusFivePackRead.lean). Write $b=h_{i+1}-h_i$. The determinant of the three integer pairs $(j,c_i)$ is divisible by $r$ after dividing out the previous common digits of the odd heights. It is also divisible by $2^{\lfloor h/2\rfloor}$. The horizontal range is less than $r$ and the vertical range is at most $2^b-1\le 2^{\lfloor h/2\rfloor}$. The absolute determinant is bounded by the product of those ranges. Hence
$$
\det\begin{pmatrix}1&j_1&c_i(x_1,j_1)\\1&j_2&c_i(x_2,j_2)\\1&j_3&c_i(x_3,j_3)\end{pmatrix}=0
$$
as an integer. This [size argument](../../proofs/Factors/TorusFivePackArea.lean) is the reason the blocks can grow. It needs only that $r$ is odd.

Suppose the three blocks are not equal. At the first bit of disagreement in this block let the matching pair have difference of order $d+g$ in $U$, and let the other two differences have order $d$. Here $g>0$ and $h\le d<h+b$. The order of the matching difference is finite since $U$ and $e$ determine the index. Relative to one member of the pair, use subscripts $c$ and $f$ for the closer and farther differences.

* The integer equation just proved gives $v_2(\Delta j_c)\ge\lfloor d/2\rfloor+g$. Indeed the far block difference has order $d-h$ and the close block difference is divisible by $2^{d-h+g}$, including when it is zero. Cancel the odd part in the determinant. See the [ratio argument](../../proofs/Factors/TorusFivePackRatio.lean).
* The first $\lfloor(d+g+1)/2\rfloor$ bits of $x$ agree in the close pair. Since the $j$ bits already agree beyond the position of the first close discrepancy, position $d+g$ must come from $x$. It is even and at most $2a-2$. This checks the precision needed for the binary height, even when $a$ is small.
* Exact line lifts in the binary projection now give $v_2(\Delta x_c)\ge\lceil d/2\rceil+g$. More precisely the close vertical difference is divisible by $2^{d+g+1}$ and the far one has order $d+1$. The far horizontal difference is divisible by $2^{\lceil d/2\rceil}$. The determinant identity transfers the extra $g$ powers to the close horizontal difference, up to the horizontal precision $a$. The contradiction requires only $\lceil(d+g+1)/2\rceil$ powers, which is within that precision.

These divisibilities force agreement of $U$ at position $d+g$ too, a contradiction. See the [two order estimates](../../proofs/Factors/TorusFivePackGap.lean), [block argument](../../proofs/Factors/TorusFivePackSame.lean) and [iteration](../../proofs/Factors/TorusFivePackRun.lean). Thus all $2t$ bits agree. All three $j$ coincide and the three $x$ agree through at least $t$ bits. This is impossible by the [earlier binary restriction](../../proofs/Factors/TorusFiveInterleaveLock.lean). The [construction theorem](../../proofs/Factors/TorusFivePackCap.lean) follows.

## A consequence for periods of the whole sequence

In the [earlier test for prime $p$](shorter-periods.md), the condition $k\ge\lceil\log_2 p\rceil$ may be replaced by $h_{k+1}\ge 2\lceil\log_2 p\rceil$. Use the construction above at the last height in that argument. In particular if $a\ge3$, $p\ge5$ is prime, and
$$h_{k+1}\ge 2\lceil\log_2 p\rceil,\qquad 2a\,2^a\le(a+1)p^{k+1},$$
then $2^{2a-2+\lceil\log_2(p+1)\rceil}p^{2+k}$ is a period. At $a=59,p=181,k=7$, this gives **$2^{124}181^9$**. The ordinary label bound would have used $181^{10}$, since $181^8<2^{60}\le181^9$. See the [formal statements](../../proofs/Factors/TorusFivePackPeriod.lean). This is an upper bound on the least period.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
