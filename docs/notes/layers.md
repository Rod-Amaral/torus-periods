# Widths with a fixed number of distinct prime factors

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $\tau(m,n)$ be the largest size of a set of distinct points on an $m$ by $n$ torus with no three on the image of one integer line. The first full height $F(m)$ is the least positive $n$ such that $\tau(m,n)=2m$. The least period $L(m)$ is the shortest positive shift that preserves $\tau(m,n)$ at every height $n\ge1$.

## 1. An exact first height and an exact rounded exponent

Fix an integer $k\ge2$ and let $\mathcal M_k(N)$ consist of all positive integers $m\le N$ with **exactly $k$ distinct prime divisors**. Prime powers count once, so $12$ and $35$ both belong to the group for $k=2$. Choose a width uniformly from $\mathcal M_k(N)$.

For every fixed integer $d\ge1$, the following statements hold together with probability tending to one as $N\to\infty$.

$$
\boxed{F(m)=m^2,\qquad
\tau(m,n)=2m\iff m^2\mid n\quad(n\ge1)}
$$

$$
\boxed{\left\lceil \log_m L(m)\right\rceil=k+1,\qquad
m^{k+1-1/d}<L(m)<m^{k+1}/d.}
$$

For example, among widths with exactly three distinct prime factors, the first height is almost always the square. For any fixed $d$, the least period almost always lies strictly between $m^{4-1/d}$ and $m^4/d$. In particular the logarithmic exponent $\log_m L(m)$ tends to $4$ in probability, even though $L(m)/m^4$ tends to zero in probability. No single width is required to pass every choice of $d$.

The [Lean prediction](../../proofs/Growth/TorusFiveRankForecast.lean) clears the fractional power and the division by $d$. The [frequency theorem and verification in terms of actual periods](../../proofs/Growth/TorusFiveRankTypical.lean) include the two limits via integer tolerances. The rounded exponent is the smallest integer $j$ such that some period is at most $m^j$, by [exponent_iff](../../proofs/Factors/TorusFiveScaleIndex.lean).

## 2. Sharp order of the exceptions

Write $M=|\mathcal M_k(N)|$. Let $B$ count the widths in this group with $\tau(m,m^2)<2m$. Let $E$ count those failing at least one of the assertions in Section 1. For all sufficiently large $N$,

$$
\boxed{\frac{1}{C H(N)}\le \frac{B}{M}\le\frac{E}{M}\le \frac{C}{H(N)},\qquad
H(N)=\left\lfloor\log_{32}\lfloor\log_2 N\rfloor\right\rfloor}
$$

for a constant $C$ depending only on $k,d$. In particular the fraction failing the square-height test has order $1/\log\log N$. The same order holds for the fraction with $F(m)\ne m^2$, which lies between $B/M$ and $E/M$. See [sharp](../../proofs/Growth/TorusFiveRankSharp.lean). The argument gives no matching lower estimate for failures of the period inequalities alone. The thresholds and constants used here can be enormous.

This contrasts with [all widths taken together](near-square.md), where the fraction with $F(m)=m^2$ tends to zero. Conditioning on a fixed number of prime factors changes the answer.

## 3. Geometric consequences of prime spacing

Fix an integer $s$ large compared with $k$ and $d$. Consider a product of $k$ distinct primes, each greater than $43+s$, with
$$
q^s<q'\quad\text{for every two factors }q<q'.
$$
Write $m=rp$ with $p$ the largest factor. If $(k-1)D\le s$ then $r^D<p$. This follows by multiplying $q^s<p$ over the $k-1$ factors in $r$. The [same estimate on every initial segment](../../proofs/Growth/TorusFiveRankGap.lean) gives each new prime at least twice the product of those preceding it when $s\ge2k$. The [spacing theorem](spaced-primes.md) now gives [the claimed full heights](../../proofs/Growth/TorusFiveRankHeights.lean).

Take $p\ge12r+4$, which follows from $r^2<p$ and $r>43$. The [large-prime bounds](adding-a-prime.md) simplify here to
$$
p^2r(p+1)^{k-1}\le L(m)\le p^2r\big(r(p+1)\big)^{k-1}.
$$
Indeed, the exponent at each old prime $q$ before extension is two by the odd-prime case of [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2). In the lower product each such factor contributes at least $q(p+1)$. In the upper product it contributes at most $q^2(r/q)(p+1)$. The [product calculation](../../proofs/Growth/TorusFiveRankBracket.lean) uses $qx\le q^{1+\lceil\log_q x\rceil}\le q^2x$ for $x>1$.

Since $2(k-1)\le p+1$, one has $(p+1)^{k-1}\le 2p^{k-1}$. This follows by induction from $(p+1-j)(p+1)^j\le(p+1)p^j$ for $0\le j\le p+1$. Consequently

$$
\frac r2\le\frac{m^{k+1}}{L(m)}\le r^k.
$$

This [relative estimate](../../proofs/Growth/TorusFiveRankRelative.lean) shows how the cofactor controls the gap. Take $s$ large enough that $r^{kd}<p$ and $r>2d$. Then $r^k<m^{1/d}$ and the displayed inequalities in Section 1 follow.

## 4. Counting without a distribution theorem for prime factors

Here is the arithmetic argument for $k\ge2$. For a fixed integer $u$ sufficiently large in terms of $k,s$, choose $t$ with
$$
Y^{32^u}\le N\le Y^{32^{u+1}},\qquad Y=2^{32^t}.
$$
We can take $t=H(N)-u$. Constants in the next estimates may depend on $u,k,s$.

* **How many widths are available?** The [supply argument](../../proofs/Growth/TorusFiveRankCount.lean) gives $M\gg t^{k-1}N/32^t$. It chooses $k-1$ distinct small primes and one last, larger prime. It uses the [ordered count with its multiplicity correction](../../proofs/Growth/TorusFiveSurgeCount.lean).
* **How do the weights combine?** For a finite set $S$ of possible divisors, bound $\sum_{a\in S}\lfloor X/a\rfloor$ by $bX$ for every $X$. Taking products of two sets multiplies their bounds, by summing first at $\lfloor X/a\rfloor$. The second set can depend on $a$ if its bound holds uniformly. See [the product rules](../../proofs/Growth/TorusFiveRankCost.lean). Primes through $N$ have bound $O(t)$ and [powers with exponent at least two](../../proofs/Growth/TorusFiveRankPowers.lean) have bound $2$ by geometric summation and a telescoping square estimate.
* **How expensive is a violation of the spacing rule?** Primes through $43+s$, and primes between $Y$ and $N$, each have bound $O(1)$. For any given prime $q$, the possible next primes in $(q,q^s]$ also have bound $O(1)$ by [the factorial estimate](../../proofs/Growth/TorusFiveRankBand.lean). Thus a close pair costs $O(t)$ instead of the $O(t^2)$ for two unrestricted choices.
* **Separate the largest factor.** Put $P=Y^s$. Widths $\le P^{3k}$ and those divisible by a square $a^2$ with $a>P$ cost $O(N/32^t)$ in total, by the choice of $u$ and [square summation](../../proofs/Factors/TorusFiveDensitySquare.lean). Every remaining width has a prime $p>P$ occurring exactly once. Otherwise each maximal prime power $q^a$ has $q\le P$ and $q^{\lfloor a/2\rfloor}\le P$, forcing $q^a\le P^3$. For fixed $r=m/p$, the number of such primes is at most $4\lfloor N/r\rfloor/32^t$ by [the prime product bound](../../proofs/Growth/TorusFiveRankPrime.lean).
* **Count the remaining failures.** If the cofactor $r$ has a repeated prime, a prime outside $(43+s,Y]$ or a pair with $q<q'\le q^s$, then its divisor sum has bound $O(t^{k-2})$ by the preceding rules. Otherwise the entire width has the required spacing since $p>Y^s$. This is the [factorization proof](../../proofs/Growth/TorusFiveRankClean.lean) and [separation step](../../proofs/Growth/TorusFiveRankSplit.lean). Thus the number of exceptions is $O(t^{k-2}N/32^t)$, giving the [relative upper estimate](../../proofs/Growth/TorusFiveRankRatio.lean).
* **Why the loss is unavoidable.** Construct widths as nine times a product of $k-1$ distinct primes greater than three. The factor nine forces failure at the square height by [the odd prime power obstruction](../../proofs/Factors/TorusFiveCoreFloor.lean). There are at least a constant times $t^{k-2}N/32^t$ such widths, including $k=2$ where one chooses just one further prime. See [the obstruction](../../proofs/Growth/TorusFiveRankNine.lean) and [its count](../../proofs/Growth/TorusFiveRankLower.lean). The [matching upper bound on the whole group](../../proofs/Growth/TorusFiveRankUpper.lean) follows by counting the separated products and absorbing the exceptional fraction. This proves the claimed order.

[Combined Lean checks](../../proofs/Growth/TorusResearchLayers.lean) are included. Lean proofs are under the [MIT license](../../LICENSE). Notes are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
