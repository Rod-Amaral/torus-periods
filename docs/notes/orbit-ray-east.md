# Values just below a peak

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

This note continues [the linear separation theorem](orbit-ray-step.md). The formulas below address specific parts of the period problem. I make no claim of priority.

Let $p$ be prime, $t=p+1$, and $m,n>0$ with $p\nmid mn$. Write $\mathrm{Separated}(m,p,d)$ for the primary-factor size condition in the preceding note. Under this condition,
$$
\tau(mp,np)\ge mt-d
\quad\Longleftrightarrow\quad
\text{there is a colored packing of size at least }mt-d\text{ with }t\text{ colors on }m\times n.
$$
The [forward implication](../../proofs/Orbit/TorusFiveArborOrbitRayDirectRainbow.lean) keeps every point and uses one common conic to assign colors. The reverse implication uses the existing product construction. A colored packing may place multiple indices at a cell, and every collinear triple of distinct indices must have three distinct colors. The forward implication also uses each color at most once in each column.

## Binary and ternary values

Set $U=2^a$. For $U<t$ and $129(t-U)+257\le p$,
$$
\tau(2p,Up)=p+U.
$$
To [achieve the lower bound](../../proofs/Orbit/TorusFiveArborOrbitRayTwin.lean), pair the two points in each of $U-1$ rows and assign a distinct color to each pair. The remaining $t-U+1$ colors each appear once, all in the last row. A line containing a pair can use only its row.

For [the upper bound](../../proofs/Orbit/TorusFiveArborOrbitRayDirectShort.lean), more generally suppose $n<t$, $m\ge2$ and $\tau(mp,np)=N\ge mt-d$ under the same separation hypothesis. Then
$$N<t+(m-1)n.$$
Indeed, each occurrence of a repeated color [occupies its cell alone](../../proofs/Orbit/TorusFiveArborOrbitRayVacancy.lean). If $N\ge t+(m-1)n>mn$, some cell must be free of repeated colors. Let $H$ count these repeated colors and $C$ their total occurrences. Then $N+H\le t+C$, $C\le mn-1$ and $C\le mH$. These [force](../../proofs/Orbit/TorusFiveArborOrbitRayReserve.lean) $H<n$ and then $N\le t+(m-1)H<t+(m-1)n$. In the binary case any larger value than $p+U$ puts us in this range with $d=t-U$. For example Lean verifies $\tau(32\,822,268\,877\,824)=32\,795$.

For $R=3^b$, let $F=\min(3t,\lfloor(11t+10R)/7\rfloor)$ and $d=\max(0,3t-F-1)$. If $129d+257\le p$, [the ternary value](../../proofs/Orbit/TorusFiveArborOrbitRayDirectTrit.lean) is
$$
\tau(3p,3Rp)=F.
$$
This uses the [colored packing formula](orbit-ray-all.md) and applies the upper bound only to a hypothetical improvement over $F$.

## An extra factor of three at width $6p$

Set $A=2^{\lceil\log_2t\rceil}$, $B=3^{\lceil\log_3t\rceil}$, $D=3AB$, and choose $U=2^a\le t$. Let $d=3(t+1-U)$. Suppose $129d+257\le p$, $3t\le2A$, and at least one of
$$U+2B<4(t-d),\qquad 9U+13B<30(t-d)$$
holds. Then [the ternary exponent is determined](../../proofs/Orbit/TorusFiveArborOrbitRayEastChoices.lean),
$$v_3(L(6p))=\lceil\log_3t\rceil+2,\qquad
L(6p)\in\{3Dp^2,6Dp^2\}.$$

A smaller exponent [would force](../../proofs/Orbit/TorusFiveArborOrbitRayThreeEdge.lean)
$$\tau(6p,U\cdot3B\cdot p)=3\tau(2p,Up)\ge6t-d.$$
The common-label bound for six columns violates one of the displayed inequalities. The [divisibility bounds](../../proofs/Orbit/TorusFiveArborOrbitRayEast.lean) leave the two stated possibilities.

For [the checked example](../../proofs/Orbit/TorusFiveArborOrbitRayEastExample.lean) $p=16\,411$, take $U=16\,384$, $A=32\,768$, $B=19\,683$ and $d=87$. At width $98\,466$ the indicator of the value $6(p+1)$ on the subsequence of heights $p+p^2k$ has least period $D=1\,934\,917\,632$ in $k$. The full period has ternary exponent 11 and is either $1\,563\,341\,396\,128\,137\,216$ or $3\,126\,682\,792\,256\,274\,432$. This leaves the binary exponent unresolved for that width.

The [targeted axiom audit](../../checks/targeted/orbit-ray-east-axioms.txt) covers 30 named theorems across ten incrementally compiled Lean modules. It reports only standard Lean axioms.
