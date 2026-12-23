# Reaching full size without factoring the width

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $m>1$ and let $\tau(m,h)$ be the largest size of a set of points of the $m$ by $h$ torus with no three on the image of an integer line. The upper bound $2m$ comes from the columns. For how periods and full size are related, see [first height](first-height.md) and [full heights](full-heights.md).

**Theorem.** For
$$
l=\lceil\log_2\lceil\log_2 m\rceil\rceil,\qquad
k=\max(6,\lceil(l+3)/2\rceil),\qquad K=k+\max(3,l)
$$
we have $\tau(m,h)=2m$ at every positive multiple $h$ of $m^K$. The construction uses products, divisions with remainder, comparisons, and auxiliary primes chosen by coprimality tests. It needs no list of prime factors of $m$.

| Upper cutoff for $m$ | Previous uniform exponent at cutoff | New uniform exponent at cutoff |
|---|---:|---:|
| $2^{32}$ | 38 | 11 |
| $2^{64}$ | 42 | 12 |
| $2^{1024}$ | 58 | 17 |

Both bounds are sufficient. Many individual widths admit much smaller heights. This theorem gives an upper bound on the **first full height**. The least period of the sequence of all maxima can behave quite differently.

See [the Lean theorem for sets and the three examples](../../proofs/Growth/TorusFiveBoxPower.lean) and [the former bound](../../proofs/Factors/TorusFiveGlobalAll.lean).

## A coordinate calculation

We want a graph with one point per column. Build its vertical coordinate one base-$m$ digit at a time, beginning at the bottom. A node has parameters $b,d>0$ with $d$ coprime to $m$. We only have to separate triples in one of the classes
$$
\left(\left\lfloor bx/m\right\rfloor,\quad x\bmod d\right).
$$
Initially $b=d=1$. If $bd\ge m$ every class has at most one element, since distinct members differ by at least $d$ and by less than $m/b$.

Let the next digit $g(x)$ be between 0 and $bd$. Suppose a triple with columns $x,y,z$ inside a class lies on one wraparound line. Its signed doubled area in the plane of columns and digits
$$
D=(y-x)(g(z)-g(x))-(z-x)(g(y)-g(x))
$$
is divisible by $m$ from the line equations modulo $m$. It is also divisible by $d$ from the column differences. Replacing the horizontal coordinates by $bx\bmod m$ and the corresponding expressions at $y,z$ multiplies the area by $b$ because the three quotients coincide. The new triangle lies in a rectangle of width at most $m-1$ and height at most $bd$. Its doubled area is at most $(m-1)bd$. Thus $bD$ is a multiple of $mbd$ strictly smaller in absolute value, forcing $D=0$ over the integers. This is [exact_area](../../proofs/Growth/TorusFiveBoxArea.lean).

We choose each digit so that $D=0$ requires three equal digits and membership in the same class at the next node. We can then subtract the common digit and divide the vertical differences and height modulus by $m$. For rigor use integer lifts of the two differences with zero determinant. They remain parallel after this division. See [grow](../../proofs/Growth/TorusFiveBoxGrow.lean) and [the digit operations](../../proofs/Factors/TorusFivePackTake.lean).

## Two choices of digit

1. **Order.** Split each interval in half and use the half index. Among three points two have the same index, so ordinary collinearity forces all three onto one horizontal line. Do this twice. From $b=4$ on, use four consecutive subintervals with digits $1,3,0,2$ in that order. No three of these are increasing or decreasing. Three different subintervals therefore preclude collinearity. Equal digits identify equal subintervals. After two halves and $k$ four-way splits we have $b=4^{k+1}$ and $d=1$. See [repeated](../../proofs/Growth/TorusFiveBoxQuarter.lean).
2. **A finite-field parabola.** Take a prime $q$ coprime to $m$ with $2q\le bd$. For $s=\lfloor x/d\rfloor\bmod q$ assign
$$
g(x)=(s^2\bmod q)+q\,{\bf1}_{2s\ge q}.
$$
The extra bit distinguishes opposite roots of the same square, so the digit determines $s$. We may replace all three columns by their quotients on division by $d$ because the remainders agree. Reducing the zero area modulo $q$ then gives, up to sign, the product of the three pairwise differences of the residues $s$. Two residues agree, hence two digits agree, so all three digits agree. We have refined the residue modulus from $d$ to $dq$. The argument even allows $q$ to divide $d$. See [the parabola](../../proofs/Growth/TorusFiveBoxPaint.lean) and [progress](../../proofs/Growth/TorusFiveBoxProgress.lean).

## Cost and termination

For $j\ge6$ and $0<m\le 2^{2^{2j-3}}$, there is a prime $4^{j-2}<q\le4^j$ with $\gcd(q,m)=1$. This [elementary sieve](../../proofs/Growth/TorusFiveBoxPrime.lean) uses $2u=4^j$ and $\binom{2u}u>2^u$. If every larger prime dividing the coefficient divides $m$, the prime powers up to the square-root cutoff for their bases cost at most $(2u)^{2^j}$. The larger primes occur at most once. Their product is at most $4^{4^{j-2}}m$ by the [primorial estimate](../../proofs/Factors/TorusFiveRecordDyadic.lean) and [factor accounting](../../proofs/Growth/TorusFiveBoxSieve.lean). The combined bound is at most $2^u$, a contradiction.

Start at $j=k$ with $bd\ge4^{j+1}$. A parabola step lets us replace $j$ by $2j-2$ while maintaining the inequality. The available lower bound on $bd$ after $n$ such steps is
$$
4^{(k-2)2^n+3}.
$$
Consequently any $k\ge6$ and $n\ge0$ with $m\le2^{2^{2k-3}}$ and $m\le4^{(k-2)2^n+3}$ suffice at exponent $n+k+3$. The choice in the theorem takes $n=\max(0,l-3)$. See [cascade](../../proofs/Growth/TorusFiveBoxCascade.lean).

The final extra digit puts two points over every column, using heights $e+m f(x)$ for $e=0,1$ with $f$ the graph just built. The same area calculation forces three collinear points to have equal $e$ since two agree and those two have distinct columns. Dividing by $m$ would give a forbidden triple on the graph. [The resulting cap](../../proofs/Growth/TorusFiveBoxCap.lean) reaches the upper bound. Monotonicity under divisibility of the height gives the statement on all positive multiples.

Lean code is licensed under MIT. Notes are licensed under CC BY 4.0.
