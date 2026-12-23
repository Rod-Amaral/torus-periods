# How many distinct positions survive projection?

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $\tau(m,n)$ be the largest size of a set of points on the $m$ by $n$ torus with no three on one wraparound line. We call such a set a cap. A full cap has $2m$ points. Projection here simply reduces the coordinates modulo a smaller width and height. The support is the set of distinct positions after reduction.

## Three possibilities at twice a prime

Let $p\ge23$ be prime. Project a full cap of $4p$ points from width $2p$ and height $2^b p^2$ onto the $p$ by $p^2$ torus. The [complete list](../../proofs/Lifts/TorusFiveArborCopiesSpectrum.lean) for $b>0$ is

| Support size | Exactly when attainable |
| ---: | :--- |
| $4p$ | always |
| $3p$ | $2^b>p$ |
| $2p$ | $2^b\ge 2p$ |

For $b=0$ no full cap exists. At width 58 and height $26\,912=32\cdot29^2$, precisely **87 or 116** distinct positions can remain. At $64\cdot29^2$ the third possibility, 58 positions, first becomes available. The [period at width 58](../../TorusExact.lean) was already known in the project.

### Why there are no intermediate counts

Split the points by the parity of the first coordinate. [Each side](../../proofs/Lifts/TorusFiveArborCopiesLower.lean) projects to a cap of $2p$ points. On either side there are exactly two residues $z$ of the second coordinate modulo $p$. Each occupied residue gives a [quadratic graph](../../proofs/Lifts/TorusFiveArborCopiesCurve.lean) in the plane over the field of $p$ elements. Its coordinates are $X\bmod p$ and $(Y-z)/p\bmod p$.

**When a residue is used on both sides, the two entire graphs coincide.** Here is the short argument behind the improved prime cutoff in the [two-color lemma](../../proofs/Lifts/TorusFiveArborCopiesColor.lean).

Suppose the two graphs differ. Remove their common points, at most two on each graph. Use two colors on the remaining points with the secant rule from [the earlier argument](duo.md). Whenever two points of one color on a graph determine a line meeting the other graph at a remaining point, the latter must have that color. Apply this in both directions.

1. Exchange one color between the graphs. The red points of the first and blue points of the second [form an arc](../../proofs/Lifts/TorusFiveArborCopiesMix.lean), a set with no collinear triple. So do the other two parts. A forbidden triple would have two points from one graph and an opposite-color point from the other.
2. The larger arc has at least $p-2$ points. If it uses both graphs, take exactly $p-2$ of its points retaining both origins. By the [intersection bound](../../proofs/Factors/TorusFiveParabolaOverlap.lean), this arc shares at most $2(p+2-(p-2))+2=10$ points with each graph. This [contradicts](../../proofs/Lifts/TorusFiveArborCopiesShort.lean) $p-2>20$.
3. The larger arc consists entirely of one part, which accounts for all its graph's remaining points. The empty part on the opposite graph shows that both original graphs have a single common color on the remaining points.

Apply the rule to successive binary digits of $Y$. The [digit argument](../../proofs/Growth/TorusFiveDuoPrefix.lean) and [transfer to the two columns](../../proofs/Lifts/TorusFiveArborCopiesCoincide.lean) force the two graphs to coincide. This proves the two-color implication for $p\ge23$, improving the previous sufficient threshold of 89. We make no claim of optimality for 23.

The sides therefore [share](../../proofs/Lifts/TorusFiveArborCopiesCount.lean) zero, $p$, or $2p$ projected points. Each shared point [reserves](../../proofs/Lifts/TorusFiveArborCopiesScene.lean) a different height modulo $2^b$ in the first side. Otherwise those two points and the copy on the opposite side would lie on a line in both factors. This proves the [necessary bounds](../../proofs/Lifts/TorusFiveArborCopiesRestrict.lean).

### Why all listed counts occur

The two [extreme cases](../../proofs/Lifts/TorusFiveArborCopiesEnds.lean) use the [product construction](../../proofs/Lifts/TorusFiveArborCopiesTensor.lean) below, with the roles of the grids interchanged. For [the middle case](../../proofs/Lifts/TorusFiveArborCopiesMiddle.lean), use three disjoint groups of $p$ points on the $p$ by $p^2$ torus such that the union of any two is a cap. Use group zero on both binary sides, assigning its copies height residues $1,\ldots,p$ in the same order. Put groups one and two on opposite sides at height residue zero. A triple using all three groups cannot be collinear in the binary factor. The two points at zero are in opposite columns, so the third height would have to be zero too. A triple using both copies of a point in group zero fails for the same reason at its assigned height. [Lean checks the cases](../../proofs/Lifts/TorusFiveArborCopiesApart.lean).

## Exact cost of repeating an entire smaller cap

Take any prime $q$, $a>0$, $m=q^a$, and $h_a=v_q(L(q^a))$, where $L$ is the least period. The project already proved that $h_a$ is the first exponent giving a full cap at height $q^{h_a}$. The following results do not require a separate formula for $h_a$.

On an $m$ by $q^b$ torus, ask for $t\ge2$ disjoint groups of $m$ points each such that the union of any two groups is a cap. The [exact criterion](../../proofs/Lifts/TorusFiveArborCopiesLaw.lean) is

$$ h_a+\lceil\log_q t\rceil\le b+1. $$

The upper construction is the project's [local version](../../TorusTransferProduct.lean) of Henriksson's product construction. For necessity, any two groups give $b\ge h_a$. With three or more groups, every tilted column meets each group once, since the counts of any two groups add to two. [Each group](../../proofs/Lifts/TorusFiveArborCopiesSheet.lean) has a single height residue modulo $q$. Group the groups by that residue and [strip one digit](../../proofs/Lifts/TorusFiveArborCopiesDown.lean). Each resulting family still has the pairwise property. [Induction](../../proofs/Lifts/TorusFiveArborCopiesBound.lean) gives $t\le q^{b+1-h_a}$, using natural subtraction.

For $r,s>0$ with $q\nmid rs$, set $t=\tau(r,s)>2$. A cap of $mt$ points on width $rm$ and height $s q^b$ projecting onto at most $t$ positions modulo $(r,s)$ exists **if and only if** the same inequality holds. This is the [compression theorem](../../proofs/Lifts/TorusFiveArborCopiesCompressed.lean). It gives the exact threshold for this type of projection. Other configurations can reach $mt$ with larger support at a smaller height, as the example at 58 illustrates.

More generally, let $N$ be the cap size and $S$ the support size, with $N\ge mt-d$ and $2+d<t$. [Each position](../../proofs/Lifts/TorusFiveArborCopiesLimit.lean) occurs at most $m$ times. Indeed, each tilted column in the $m$ component contains at least $t-d$ points. Two points there with the same projection would make a line with a third. The positions occurring exactly $m$ times yield a family as above. Counting them gives the [bound](../../proofs/Lifts/TorusFiveArborCopiesSpread.lean)

$$N\le (m-1)S+q^{\max(0,b+1-h_a)}.$$

The [24 main statements](../../proofs/Lifts/TorusFiveArborCopiesReview.lean) passed incremental Lean checks. This leaves open the simple arithmetic formula for the least period at general widths.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
