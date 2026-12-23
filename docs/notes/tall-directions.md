# Frequencies below the final direction level

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $z$ be a compatible graph at width $p^m$ and height $p^{m+d+h+1}$, with torus points $(x,pz(x))$. Take any subset $S$ of the inputs on which $z$ is constant modulo $p^d$. For distinct $x,y$ put $j=v_p(y-x)$. A direction $r$ in the prime field occurs at level $d$ if

$$z(y)-z(x)\equiv p^d r(y-x)\pmod {p^{d+j+1}}.$$

In particular $r=0$ counts a gain strictly larger than $d$. For positive $m$, put

$$B=p^m+h(p^m-p^{m-1}),\qquad C(b)=b+\sum_{j=1}^m(p-1)p^{j-1}\lfloor b/p^j\rfloor.$$

If $C(b)>B$, then in **each** direction there are at least $\max(0,\lceil(|S|-b)/2\rceil)$ mutually disjoint pairs. The matchings for different directions may share endpoints. This extends the [last-level bound](direction-frequency.md) to all earlier levels.

## Why this holds

After [removing the common digits](../../proofs/Lifts/TorusFiveArborTallPatch.lean), we have a partial cap in a $p^m$ by $p^{m+h}$ rectangle. In the absence of a particular nonzero direction $r$, the [change of coordinates](../../proofs/Lifts/TorusFiveArborTallTurn.lean) $(X,Y)\mapsto(Y-rX,Y)$ makes $X'$ distinct and $Y'$ congruence-preserving in $X'$. For zero, the earlier no-excess bound applies directly.

For such a [partial graph](../../proofs/Lifts/TorusFiveArborTallToll.lean), count partners at an anchor with weight $p^j$ for an input difference of order $j$. For equal orders of the two differences, count lines $X'=tY'+c$ with $t$ a unit. The [unit bound](../../proofs/Lifts/TorusFiveArborTallUnit.lean) is $p^m-p^{m-1}$. For a higher order in the second coordinate the available directions have total capacity $h(p^m-p^{m-1})+p^{m-1}$. On more than $b$ points, following the most populated input branches gives an anchor with cost at least $C(b)$. Thus every subset with more than $b$ points contains a pair, and [successive deletion](../../proofs/Lifts/TorusFiveArborTallLevels.lean) gives the result.

## Concrete tests

The [following bounds](../../proofs/Lifts/TorusFiveArborTallCases.lean) apply when the indicated number of low digits of $z$ is fixed. Each entry gives the largest size still allowed by this inequality for a set avoiding a given direction.

| Width | Height | 3 digits | 4 digits | 5 digits | 6 digits | 7 digits |
|---|---|---:|---:|---:|---:|---:|
| 729 | $3^{14}$ | 648 | 514 | 432 | 298 | 216 |
| 243 | $3^{12}$ | 216 | 162 | 122 | 81 | — |

For example, on all 729 inputs with five common digits, the bound is 149 disjoint pairs per direction at level five. The common digits are a hypothesis.

[Lean checks for these results](../../proofs/Lifts/TorusFiveArborTallReview.lean) were run incrementally.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
