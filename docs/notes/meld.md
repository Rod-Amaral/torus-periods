# Opposite colors make an arc

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

## A larger range for the exact period

The two-color theorem of [the derivative argument](duo.md) holds at **every prime $q\ge23$**. The earlier threshold was 89. In particular the least-period formula and prime-frequency estimate in [the interval note](ridge.md) and [frequency note](frequency.md) extend to this range.

Let $L(m)$ be the least period from height one of the no-three-in-line maximum on tori of width $m$. Let $q\ge23$ and $p\ge12q+4$ be primes and put
$$
t=p+1,\qquad K=2^{\lceil\log_2(qt)\rceil},\qquad B=q^{\lceil\log_q t\rceil}.
$$
Then
$$
\boxed{K/2+(q+8)(B-t)<qt\quad\Longrightarrow\quad L(2qp)=Kq^2Bp^2.}
$$
[The least period and divisibility statement](../../proofs/Growth/TorusFiveMeldFormula.lean) is sufficient to determine the answer whenever the inequality holds. The other cases remain open under this test. For each fixed prime $q\ge23$, at least $1/(64q)$ of all primes up to $X$ satisfy both requirements on $p$ for all sufficiently large $X$. [The frequency theorem](../../proofs/Growth/TorusFiveMeldDensity.lean) includes the case $q=3$ under its separate test as before.

For example, $L(46p)=2^{14}23^4p^2$ for every prime $455\le p\le528$. Two [Lean examples](../../proofs/Growth/TorusFiveMeldExamples.lean) are
$$
L(21\,022)=957\,554\,901\,139\,456,\qquad
L(24\,058)=1\,254\,107\,199\,717\,376.
$$

## A geometric proof of the coloring theorem

Take two distinct graphs $F,G$ of functions on the prime field of order $q$. Each is an arc, meaning that no three points on it are collinear. Call the points away from their intersections regular. There are $s\ge q-2$ regular points on each graph by the [quadratic description](../../proofs/Growth/TorusFiveSpinChart.lean) and [size lemma](../../proofs/Growth/TorusFiveSpinLinked.lean).

Color the regular points red or blue. Require that a line joining two regular points of the same color on one graph gives that same color to every regular point of the other graph on it. The rule applies in both directions. We claim all regular points have the same color.

Take the red points on $F$ together with the blue points on $G$. The [resulting set](../../proofs/Growth/TorusFiveMeldPair.lean) is an arc. A collinear triple would have two points on one graph and one on the other, violating the rule. Swapping the colors gives another arc. Their cardinalities sum to $2s$.

Suppose the claim fails. Neither graph has all its regular points the same color. Indeed $4s>3q$ so every regular point on the other graph lies on a secant of those regular points by [the secant covering lemma](../../proofs/Growth/TorusFiveSpinLinked.lean). Thus [each new arc](../../proofs/Growth/TorusFiveMeldMissing.lean) contains points outside either original graph and misses points on each of them.

Take the larger new arc of size $n\ge s$. The project's [tangent interpolation bound](../../proofs/Factors/TorusFiveParabolaOverlap.lean) shows that its intersection with each original graph has size at most $2(q+2-n)+2$. Summing gives
$$
n\le4(q+2-n)+4,\qquad 5s\le5n\le4q+12 .
$$
But $5(q-2)>4q+12$ for $q\ge23$. This proves [the two-color theorem](../../proofs/Growth/TorusFiveMeldBound.lean). More precisely it suffices to have $q>8$ and $5s>4q+12$.

## Returning to the period

In the [prefix argument](ridge.md), the coloring theorem forces the two final-digit graphs at a matched prefix to agree. Consequently each row uses all $q$ binary values required by the [count](../../proofs/Growth/TorusFiveMeldColor.lean). The [remaining estimate](../../proofs/Growth/TorusFiveMeldLimit.lean) uses $4(2q-1)\le9(q-2)$, which still holds at 23. The two successful heights, the smaller unsuccessful height and the upper period bound work as before.

For the frequency result take $b\ge2$ and let $P$ be the largest power of two at most $q^{b+1}$. If $20P\le17q^{b+1}$ use the band $97q^b<100p\le99q^b$. Otherwise use $82q^b<100p\le84q^b$. The [band estimates](../../proofs/Growth/TorusFiveMeldSpan.lean) and [rounding argument](../../proofs/Growth/TorusFiveMeldRange.lean) ensure the same numerical test holds, and each band has relative width $2/100$. This keeps the earlier lower bound on the share of primes.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
