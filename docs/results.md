# What the proofs establish

See the [v1.6 results](changes.md) for two binary tests, new mixed-width theorems and restrictions on the remaining cases at width 729. The earlier theorems below remain in force.

[Read the paper](../output/pdf/Torus-periods.pdf) · [Review the claims](review.md) · [Compare earlier publications](literature.md) · [Browse the proofs](../TorusReview.lean) · [All notes](index.md)

Let $\tau(m,n)$ be the largest size of a set of distinct points of $\mathbb Z/m\times\mathbb Z/n$ meeting every image of an integer lattice line in at most two points. Such a set is a **cap**. Throughout, $m>1$ and $n\ge1$. Write $L(m)$ for the smallest positive shift of $n$ that preserves $\tau(m,n)$ at every height. Write $F(m)$ for the first height attaining $2m$ points. A column can hold at most two.

## How to read an exact result

A construction at one height usually gives only part of the proof. To establish $L(m)=M$, the formal statements give periodicity at $M$ and show that every positive period is a multiple of $M$. The distinction is important even when it is easy to recognize the heights admitting a full cap.

For example, take $m=3N$ with $N=2^a$, $a\ge1$. By the [full height theorem](notes/three-heights.md), $2m$ points fit exactly at the multiples of $9N^2$ or of $27N^2/2$. The indicator of that event has least period $27N^2$. The maximum itself can vary on the other heights. Separate arguments are required to establish the four equalities in the last column.

| Width | First full height | Another full height | Least period of the maximum |
| ---: | ---: | ---: | ---: |
| 6 | 36 | 54 | [108](../graph-work/twice-prime.md) |
| 12 | 144 | 216 | [432](notes/width-twelve.md) |
| 24 | 576 | 864 | [1,728](notes/width-twenty-four.md) |
| 48 | 2,304 | 3,456 | [6,912](notes/chain-grid.md) |

At width six [Skotnica, p. 4](https://arxiv.org/pdf/1901.09012#page=4) proposed 108 and [Henriksson, Theorem 8](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=8) provided the full table. For powers of a single prime, [Skotnica, Theorem 4](https://arxiv.org/pdf/1901.09012#page=2) and the definition of first attainment give $F=L$. Indeed a smaller period would carry the first maximum back to an earlier positive height.

## Powers of three

Write $L(3^a)=3^{h_a}$. The first five exponents are $2,5,7,10,12$. The [general lower bound](../proofs/Geometry/TorusFiveArborNineTimes.lean) and [two-digit construction](../proofs/Factors/TorusFiveWeaveSteps.lean) give

$$
2a+2\le h_a\le\lfloor5a/2\rfloor\qquad (a\ge4).
$$

| Width | Result | What to inspect |
| ---: | --- | --- |
| 81 | $L(81)=3^{10}=59\,049$ | The [exclusion of height exponent 9](notes/ternary-four.md) uses counts of available line directions. [Lean statement](../proofs/Growth/TorusFiveWingExact.lean) |
| 243 | $L(243)=3^{12}=531\,441$ | At exponent 11, eight of nine groups are forced to share three output digits. The [exceptional group argument](notes/ternary-five.md) rules out the ninth. [Lean statement](../proofs/Geometry/TorusFiveArborLoneCount.lean) |
| 729 | $L(729)\in\{3^{14},3^{15}\}$ | [Both branches](../proofs/Lifts/TorusFiveArborOrbitPeriod.lean) are characterized by the existence or absence of a compatible prefix. The [test](notes/ternary-extension.md) leaves that existence question open. |

For a mixed width $3^a p$ with $a\in\{4,5\}$ and $p>2\cdot3^a$ prime, the [period theorem](../proofs/Geometry/TorusFiveArborPairTimes.lean) gives

$$
L(3^a p)=3^{2a+1+\lceil\log_3(p+1)\rceil}p^2.
$$

The [earlier guide](earlier-results.md) covers every prime square and cube, including $L(125)=5^8$. For an odd prime $p$, $L(p)=p^2$ follows directly from [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2).

## Products of two primes

Let $q\le p$ be primes and $c(q,p)$ be the least integer $j$ with $q^j\ge p+1$. If $qp\ge6\,400\,000\,000$, the [product theorem](../proofs/Factors/TorusFiveOrbitAll.lean) gives

$$
L(qp)=
\begin{cases}
q^5 & q=p,\\
2^{c(2,p)}p^2 & q=2,\\
(qp)^3 & 2<q<p<2q,\\
q^{1+c(q,p)}p^2 & 2<q,\ p>2q.
\end{cases}
$$

The cutoff is sufficient. The [proof guide](notes/products.md) explains how several ranges fit together. At smaller widths there are independent theorems for [twice every prime](../graph-work/twice-prime.md), [nearby odd primes](notes/twin-primes.md) and [primes farther apart](notes/wide-primes.md). The formulas cannot be applied without checking the hypotheses. For example $L(26)=1\,352$, whereas the displayed binary branch would give 2,704.

## Repeated factors and three primes

For $N=2^a$, $a\ge1$, and prime $p\ge17$, the [exponent of two](notes/binary-prime.md) in $L(Np)$ is exactly $2a-2+c(2,p)$. For $p\ge19$ and $2N\le p^2$ the [transition theorem](../proofs/Factors/TorusFiveResetPeriod.lean) also determines the odd part.

$$
L(Np)=2^{2a-2+c(2,p)}
\begin{cases}
p^2 & 2N<p,\\
p^3 & p<2N\le p^2.
\end{cases}
$$

For example, [width 496](notes/width-496.md) has period $61\,011\,968$. At $p=31$, $2N=32$ falls just above $p$. See the [proof of the change in exponent](notes/transition.md).

For $p\ge41$ prime, let $A,B$ be the smallest powers of 2 and 3 respectively at least $p+1$. If $2A+5B<9(p+1)$ and $3(p+1)\le2A$, then [the three-prime theorem](notes/balanced-six.md) gives $L(6p)=18ABp^2$. For example $L(438)=994\,519\,296$. This is one range within the broader [problem of adding a prime](notes/adding-a-prime.md).

## The size of the least period

Fix any constants $C,K\ge1$. Then

$$
\lim_{N\to\infty}\frac{\#\{2\le m\le N:L(m)\le Cm^K\}}{N}=0.
$$

The [Lean statement](../proofs/Factors/TorusFiveDensityPeriod.lean) uses integer tolerances. The mechanism is that a large prime factor can simultaneously force a large power of each of several smaller primes into every period. See the [counting argument](notes/typical-widths.md). The exceptional set can be infinite. For example all odd primes have period equal to their square.

The [first full height theorem](notes/first-height.md) gives the same density-zero conclusion with $F(m)^K$ in place of $Cm^K$. The [two-sided estimates](notes/typical-growth.md), [record bounds](notes/record-periods.md) and [tail asymptotic](notes/surge.md) quantify different aspects of the distribution. None predicts the exact value at an individual arbitrary width.

## Decomposition and its limits

* **Full caps.** A sheet meets every tilted column $X=tY+c\bmod m$ once. [Every full cap at every height splits into two sheets](../proofs/Lifts/TorusFiveArborDoubleLaw.lean) exactly for widths with at most two distinct prime divisors. For three or more distinct prime divisors, a counterexample exists at some height. [The width-30 example](notes/two-axes.md) has 60 points.
* **Missing counts.** Fix $k\ge2$ and a list of at most $mk$ points, allowing repetitions. Suppose every test $X=u(Y)\bmod m$ with $u$ respecting congruences modulo every divisor of $m$ selects at most $k$ entries. All such lists with deficit at most $d$ can be completed to equality in every test precisely when $d+2<p+q$ for all distinct primes $p,q$ dividing $m$. See the [sharp criterion](notes/repair-criterion.md). Added entries need not preserve the cap property. The [actual cap results](notes/genuine-threshold.md) have additional hypotheses.
* **Exceptions within groups.** [Selecting representatives](notes/independent-groups.md) permits any number of exceptional groups when the pair tests hold. [Variable precision](notes/variable-repair.md) and [bundle means](notes/bundle-means.md) relax other conditions. A successful decomposition at width 729 could settle the smaller period. Its failure alone would leave other constructions possible.
* **Fixed lifts.** The [graph construction](notes/graph-lifts.md) encodes arbitrary finite graph coloring in the choices of one additional height digit for a prescribed list. This does not imply a complexity bound for the least period, which optimizes over lists.

## What remains open

1. Decide whether an acceptable twelve-digit prefix exists at width 729. Then determine the growth rule for higher odd prime powers. The next ternary test is width 2,187.
2. Determine how prime factors interact at heights below full size. The example $L(58)=26\,912$ versus $L(2)L(29)=1\,682$ shows that multiplication alone fails.
3. Replace the [exhaustive finite test](../graph-work/all-widths.md) with a rule depending simply on the factorization of $m$, and prove both periodicity and minimality for every $m>1$.

The [detailed progress record](notes/full-proof-status.md) gives finer restrictions and candidate constructions. The [review guide](review.md) lists the claims most in need of independent scrutiny.
