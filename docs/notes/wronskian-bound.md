# A polynomial bound for weighted incidences over a prime field

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

This note supplies the prime-field step in [sharp reconstruction at all widths](missing-positions.md). The argument uses a polynomial associated to a blocking multiset, followed by a determinant of derivatives. The sparse polynomial method for multiple blocking sets has substantial precedent, in particular [Simeon Ball, *Blocking sets and arcs*, Section 4](https://web.mat.upc.edu/simeon.michael.ball/blocking.pdf#page=8). We give the argument in the form needed here, allowing repeated points and controlling one exceptional direction.

## Statement and application

Take $p$ prime. Let $B$ be an indexed multiset of $p\ell+d$ points $(x_i,y_i)$ of $\mathbb F_p^2$. Suppose every line $x=ty+c$ meets $B$ at least $\ell$ times, and every row $y=z$ has at most $d$ entries. Then
$$
2d<p\quad\Longrightarrow\quad\ell=0.
$$
This is [blocking](../../proofs/Lifts/TorusFiveArborWBlocking.lean).

To see why this matters, let $w(y,x)$ count observations, with at most $k$ observations on each $x=ty+c$ and $pk-d$ in total. Put $v_y=\max_x w(y,x)$. These row maxima sum to at least $k$ if $d<p$. Write their sum as $k+\ell$. Use the missing counts $b(y,x)=v_y-w(y,x)$ as multiplicities for $B$. Each tilted line then has $\ell+g(t,c)$ entries of $B$, where $g(t,c)$ is the shortfall from $k$ on that line of the original data. At fixed $t$ the shortfalls sum to $d$.

The total mass in $B$ is $p\ell+d$. Adding the counts on the $p$ tilted lines through $(x,y)$ gives
$$
\sum_t g(t,x-ty)+\sum_s b(y,s)=d+p b(y,x).
$$
Each row has a cell with $b(y,x)=0$. Thus the row total is at most $d$. Applying the theorem gives $\sum_y v_y=k$. See [the conversion from counts](../../proofs/Lifts/TorusFiveArborWMarks.lean) and [the extension to all prime powers](../../proofs/Lifts/TorusFiveArborWPower.lean).

## Step 1. Gaps in a polynomial

Write $N=p\ell+d$ and
$$
P(X)=\prod_{i\in B}(X-y_i).
$$
**Only powers $X^{pi+j}$ with $0\le j\le d$ can have nonzero coefficient.** We prove this with a one-variable calculation in each of two directions.

Fix $0\le n\le N$ with $n\bmod p>d$, and put $a=\lfloor n/p\rfloor$. On polynomials in $S$, define $\lambda$ by taking the coefficient of $S^n$ after reduction modulo
$$
\prod_{c\in\mathbb F_p}(S-c)^{a+1}.
$$
This polynomial has degree $p(a+1)>n$. Consequently $\lambda$ vanishes on smaller powers and takes value one on $S^n$. It also vanishes on every multiple of the modulus. See [the remainder functional](../../proofs/Lifts/TorusFiveArborWRead.lean).

Apply $\lambda$ coefficientwise in $S$ to
$$
\prod_{i\in B}(S+x_i-y_iT),
$$
giving a polynomial $H(T)$. Its degree is at most $N-n$ because a surviving term must supply at least $n$ copies of $S$. Its coefficient of $T^{N-n}$ equals the coefficient of $X^n$ in $P$. Indeed exactly $n$ copies of $S$ and $N-n$ copies of $-y_iT$ are needed. See [main_coeff](../../proofs/Lifts/TorusFiveArborWScan.lean).

For $t\in\mathbb F_p$, set $T=t+U$. In the coefficient of $U^j$ with $j<\ell-a$, at most $j$ factors have been removed from the product at $t$. For each $c$, at least $\ell$ factors there were $S-c$, by applying the incidence hypothesis to $x=ty-c$. Hence every remaining product is divisible by $(S-c)^{a+1}$ for every $c$. The functional kills that whole coefficient. [Lean proves this by induction on the factors](../../proofs/Lifts/TorusFiveArborWGridOrder.lean).

So $H$ has each of the $p$ elements as a root of multiplicity at least $\ell-a$. The strict inequality $N-n<p(\ell-a)$ forces $H=0$, proving the gap claim. Grouping coefficients now gives
$$
P(X)=\sum_{i=0}^{\ell}X^{pi}G_i(X),\qquad \deg G_i\le d.
$$
See [recombine](../../proofs/Lifts/TorusFiveArborWSlice.lean).

## Step 2. Simultaneous high-order roots

Let $e_z$ be the number of entries of height $z$ and let $s$ count the occupied rows. Replacing $X^{pi}$ by $X^i$ gives a polynomial of degree exactly $\ell+d$, since $P$ is monic of degree $p\ell+d$. This replacement preserves all values in $\mathbb F_p$. Therefore $s\le\ell+d$.

Fix an occupied row $z$. The polynomial
$$
G_z^*(X)=\sum_{i=0}^{\ell} z^i G_i(X)
$$
agrees with $P$ modulo $(X-z)^p$ because $X^p-z=(X-z)^p$. As $e_z\le d<p$, the polynomial $G_z^*$ is nonzero and has a root of multiplicity $e_z$ at $z$. This step is [formalized here](../../proofs/Lifts/TorusFiveArborWBands.lean).

## Step 3. The Wronskian

Put $r=\ell+1$. The row bound gives $p\ell+d\le pd$, hence $r\le d+1$. Take $r$ nonzero polynomials $f_1,\ldots,f_r$ of distinct degrees at most $d$ whose span contains all the $G_i$. [Eliminate equal leading degrees](../../proofs/Lifts/TorusFiveArborWReduce.lean), then [fill empty slots](../../proofs/Lifts/TorusFiveArborWPad.lean) with monomials of unused degrees. Define
$$
W(X)=\det(f_i^{(j)}(X))_{1\le i\le r,\;0\le j<r}.
$$

Let $n_i=\deg f_i$. After multiplying column $j$ by $X^j$, the coefficient of degree $\sum n_i$ in the determinant is the product of the leading coefficients times the determinant of the falling factorials $n_i(n_i-1)\cdots(n_i-j+1)$. The latter equals a Vandermonde determinant because the falling factorials are monic polynomials of consecutive degrees. It is nonzero since the $n_i$ are distinct and below $p$. This verifies the characteristic issue for the derivatives. See [frame_top](../../proofs/Lifts/TorusFiveArborWLead.lean).

The largest possible sum of $r$ distinct degrees at most $d$ is $rd-r(r-1)/2$. Removing the column multipliers subtracts another $r(r-1)/2$, yielding
$$
W\ne0,\qquad \deg W\le rd-r(r-1).
$$
See [the degree estimate](../../proofs/Lifts/TorusFiveArborWBound.lean).

For each occupied $z$ replace a row by the linear combination giving $G_z^*$. Choose a row with nonzero coefficient in that combination. The determinant changes only by a nonzero scalar. All entries in the new row vanish to order at least $e_z-(r-1)$ whenever that quantity is positive. Thus $e_z\le\operatorname{ord}_z W+r-1$. [Summing these multiplicities](../../proofs/Lifts/TorusFiveArborWOrder.lean) gives
$$
p\ell+d
\le \deg W+s\ell
\le (\ell+1)d-(\ell+1)\ell+(\ell+d)\ell
= d+(2d-1)\ell .
$$
For $2d<p$ this forces $\ell=0$. See [rigidity](../../proofs/Lifts/TorusFiveArborWCount.lean).

The proof and its application passed [incremental Lean checks](../../proofs/Lifts/TorusFiveArborFillReview.lean). The obstruction at $d=(p+1)/2$ for odd primes is given in [the reconstruction note](missing-positions.md).

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
