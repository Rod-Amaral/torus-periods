# Reversing bits to separate intervals

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $m>1$ and let $\tau(m,h)$ be the largest size of a set of points of the $m$ by $h$ torus with no three on the image of an integer line. The upper bound $2m$ comes from the columns. For how periods and full size are related, see [first height](first-height.md) and [full heights](full-heights.md).

## Uniform bound

Write $\ell=\lceil\log_2\lceil\log_2 m\rceil\rceil$. For every width $m>1$, the first full height $F(m)$ is at most $m^K$ with

$$K\le \ell+O(\sqrt{\ell}).$$

The previous [interval argument](box.md) gives $\tfrac32\ell+O(1)$. Both statements are upper bounds. The exact integer version here actually gives $2m$ points at every positive multiple of $m^K$. The full sequence's least period remains a separate problem.

Define
$$k=\max(6,\lfloor(\ell+4)/2\rfloor),\qquad
s=1+\lfloor\sqrt{4k+3}\rfloor,\qquad
n=\max(0,\ell-\lfloor\log_2(2(k-2))\rfloor).$$
Use
$$\boxed{K=\min\{k+\max(3,\ell),\ n+s+\lceil\log_2 s\rceil+1\}.}$$

The [set theorem, first-height theorem and examples](../../proofs/Growth/TorusFiveWarpHeight.lean) include the quantitative estimate $dK\le(d+1)\ell$ whenever $d\ge1$ and $\ell\ge100d^2$. The new term first improves the bound at $\ell=12$. The following comparisons refer to each value of $\ell$, so even the first improvement concerns large widths.

| $\ell$ | Previous exponent | Exponent here |
|---:|---:|---:|
| 6 | 12 | 12 |
| 12 | 20 | 19 |
| 16 | 26 | 23 |
| 32 | 50 | 41 |
| 64 | 98 | 75 |
| 100 | 152 | 114 |
| 1000 | 1502 | 1043 |

## 1. One digit can distinguish many intervals

Divide the unit interval into $b$ equal parts. Consider three distinct integer columns $x$ with $x/m$ in the same part. If the next base-$m$ height digit lies in $[0,b]$, the [area calculation](../../proofs/Growth/TorusFiveBoxArea.lean) forces the three points in the plane of columns and digits to be collinear over the integers whenever their torus lifts are collinear. Here the earlier height digits agree.

Within this part cut $R=2^r$ equal subintervals, numbered in increasing order from 0. We assign a digit to each subinterval. Our goal is that integer collinearity forces all three subinterval numbers to agree. Start with $R=4$ and digits $1,3,0,2$ as [before](../../proofs/Growth/TorusFiveBoxQuarter.lean).

Suppose we have a rule with $R/2$ subintervals and maximum digit $M$. Give subinterval $i$ the digit
$$g(i)=g_{\rm old}(\lfloor i/2\rfloor)+(i\bmod 2)(R+1)M.$$
Each new least significant bit of the interval number has the greatest weight in the digit. The new maximum is at most $(R+2)M$.

If the parities agree, subtract the common added term and use the old rule. If exactly two agree, let their columns be $x,y$ and the remaining one $z$. Their digits differ by at most $M$, while the digit at $z$ differs from either by at least $RM$. Equal subinterval numbers for $x,y$ are impossible since their line would be horizontal. Distinct indices of the same parity differ by at least two, so
$$bR|y-x|>m,\qquad b|z-x|<m.$$
The corresponding ratios of height and horizontal differences cannot agree. This proves the rule. See the [distance estimates](../../proofs/Growth/TorusFiveWarpJump.lean), [digit construction](../../proofs/Growth/TorusFiveWarpCode.lean) and [induction](../../proofs/Growth/TorusFiveWarpMore.lean).

## 2. Scheduling the splits

Write $T(r)=r(r+1)/2$. The digit maximum is at most $(2^r-2)2^{T(r-1)}\le2^{T(r)}$. The bound starts at $3\le4$, and the induction uses $(2x+2)(x-2)\le(2x-2)x$. Thus whenever $b\ge2^{T(r)}$ a single height digit [multiplies the interval count](../../proofs/Growth/TorusFiveWarpDesign.lean) by $2^r$.

For $r\ge2$, take $r+\lceil\log_2 r\rceil$ digits to reach $b=2^{J(r)}$, with
$$J(r)=T(r-1)+2^{\lceil\log_2 r\rceil}\ge T(r).$$
At $r=2$, three halvings suffice. When increasing $r$ by one, the required increase in $J$ is $r$ unless $r$ is a power of two, when it is $2r$. One or two successive splits give exactly the required factor. This is the [schedule](../../proofs/Growth/TorusFiveWarpBatch.lean).

At $r=s$ we have $J(s)\ge T(s)\ge 2(k+1)$. Hence $b\ge4^{k+1}$, the condition needed to use the earlier [prime sieve and parabola construction](../../proofs/Growth/TorusFiveBoxCascade.lean). Its $n$ further digits suffice since $2^\ell\le2((k-2)2^n+3)$. Finally a single digit gives two points per column. See [the complete construction](../../proofs/Growth/TorusFiveWarpRange.lean) and [combined checks](../../proofs/Growth/TorusResearchWarp.lean).

Lean proofs are under the [MIT license](../../LICENSE). Notes are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
