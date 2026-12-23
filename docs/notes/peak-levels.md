# How many direction levels must reach half capacity?

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

For a prime $p$, consider a feasible graph on $p^m$ inputs at height $p^n$, with $m\ge1$. Write $L(p^j)=p^{h_j}$. Use the [direction loads](every-direction.md) for the points $(x,pz(x))$. At a given level $d$, a partner $y$ with $j=v_p(y-x)$ contributes weight $p^j$ to $L_x(d,r)$ if
$$
z(y)-z(x)\equiv p^d r(y-x)\pmod {p^{j+d+1}}.
$$
The capacity of a nonzero direction is $H=p^{m-1}$.

## A count across all levels

Call a level **strong** if for each $r\ne0$ there is some $x$ with $2L_x(d,r)\ge H$. Otherwise call the level **weak**. The inputs witnessing different directions may differ.

**Among all the levels $0\le d<n-m$, at least $m$ are strong at an odd prime. At $p=2$, at least $m-1$ are strong.** The [Lean theorem](../../proofs/Geometry/TorusFiveArborPeaksAll.lean) applies at arbitrary heights. At two, $n=2m-1$ already leaves only $m-1$ levels, so the binary bound is sharp there. The earlier [bound at a specified level](every-direction.md) remains useful because it locates individual strong levels.

There is an additional rule at odd primes. Mark any weak level. After each mark, we may mark the next level whenever some nonzero direction there never attains full capacity. We can start again at any weak level, and we may use the rule repeatedly. Write $C=n-2m$. Then

* at most $C$ levels can be marked in total,
* if $m\ge2$, at most $C-1$ can be marked before the final two levels.

These are [price and inner_price](../../proofs/Geometry/TorusFiveArborPeaksMarked.lean). At two and $m\ge2$ the [corresponding total bound](../../proofs/Geometry/TorusFiveArborPeaksAll.lean) is $C+1$.

## The exact reduction

Take a nonempty set $S$ of marked levels. Put $D=\max S$ and $k=D+1-|S|$. Thus $k$ counts the unmarked levels through $D$. Suppose $k<m$.

A whole class of inputs $u\bmod p^k$ contains a feasible graph $w$ on $p^{m-k}$ inputs with height exponent $n-(D+1+k)$. More precisely
$$
z(u+p^k y)-z(u+p^k x)=p^{D+1+k}(w(y)-w(x)).
$$
The conclusion at odd primes is
$$
\boxed{h_{m-k}+D+1+k\le n.}
$$
This strengthens the count whenever one knows a better lower bound for $h_{m-k}$. See [atEnd](../../proofs/Geometry/TorusFiveArborPeaksAll.lean) for the reduction at all primes, [restart_cost](../../proofs/Geometry/TorusFiveArborPeaksRestart.lean) for the inequality and [group](../../proofs/Geometry/TorusFiveArborPeaksGroup.lean) for the version with just weak levels.

Indeed, for odd primes $h_j\ge2j$, with an additional unit if $j\ge2$. For $k<m$ these give $2m+|S|\le n$, strictly if $k\le m-2$. For $k\ge m$, the count follows from $D+1\le n-m$. The strict claim before the last two levels also follows by counting whenever $k\ge m-1$. At two one uses $h_j=2j-1$ for $j\ge2$ and direct counting when $k\ge m-1$.

## Why the reduction works

First mark only weak levels. Read the digits of $z$ starting at zero. Stop at the first marked level or at the first varying digit, whichever comes first. Say this is position $t$.

1. If $t$ is marked then $z$ has a common prefix of length $t$. By [the dichotomy](../../proofs/Factors/TorusFivePeakGap.lean), a direction there staying below half capacity is absent. [Removing output digits](../../proofs/Geometry/TorusFiveArborLevelSplit.lean) gives $t+1$ extra digits of agreement on all pairs. We can fix $t$ input digits and remove $2t+1$ output digits.
2. Otherwise digit $t$ varies. The [first variation lemma](../../proofs/Geometry/TorusFiveArborLevelFirstPocket.lean) gives a class with $t+1$ extra digits of agreement after $t+1$ input digits are fixed. Here we remove $2t+2$ output digits. This step works also at two by [counting one additional point](../../proofs/Geometry/TorusFiveArborLevelTie.lean). If a color occurs inside a branch and every other branch has only that color, it occupies strictly more than half the parent even with just two branches.

Losing one input digit divides the inside contribution and the capacity by $p$. Removing an extra output digit shifts each later level down one. Thus weak levels remain weak at the corresponding positions in the reduced graph. Repeat until the last marked level. The [induction](../../proofs/Geometry/TorusFiveArborPeaksCombined.lean) removes one input digit for each unmarked position and one extra output digit for every position.

For the additional marking rule, first reduce up to a weak level. The next level is now at position zero. If any nonzero direction had stayed below full capacity, [the same holds in the reduced graph](../../proofs/Geometry/TorusFiveArborPeaksPass.lean). At position zero this forces all nonzero directions to be absent by the [slope argument](../../TorusPencilTree.lean). That level is now weak, so the reduction can continue.

## Consequences at 729

Suppose the smaller candidate $L(729)=3^{14}$ works. For a graph witnessing this, $m=6$, $n=14$ and the levels run from 0 to 7. The [formal conclusions](../../proofs/Geometry/TorusFiveArborPeaks729.lean) include the following.

* At least six of the eight levels are strong. At most one of levels 0 through 5 can be weak. The [individual theorem](every-direction.md) already guarantees levels 0, 1 and 2.
* If level 3 or 4 is weak, the very next level reaches **full** capacity in both nonzero directions. Otherwise the two consecutive marks are impossible.
* If level 3 is weak, there is a class of 27 inputs modulo 27 whose output differences divide down by $3^7$ to give an optimal graph at width 27. In this class each of the three directions at level 7, including zero, reaches at least 27 at some input by the [repetition obstruction](repeat-directions.md).
* If level 6 and an earlier level are both weak, there is a single group of three inputs agreeing modulo 243 whose outputs agree modulo $3^{12}$. Within this group, each direction at level 7, including zero, has a witness reaching the full capacity of 243. This is the [one-digit endpoint of the reduction](../../proofs/Geometry/TorusFiveArborPeaksEnd.lean).

All these statements are necessary conditions. The choice between the two [remaining candidates](ternary-six.md) stays open.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
