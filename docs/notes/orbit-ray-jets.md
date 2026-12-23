# An elementary Frobenius point bound for plane curves

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

This local work follows v1.5.0.

This proof adapts the Frobenius and osculating-conic idea behind Stöhr–Voloch point bounds to the prime plane. The classical comparison is [Voloch's linear estimate as reported by Ball and Lavrauw, p. 4](https://web.mat.upc.edu/simeon.michael.ball/planararcs.pdf#page=4). The point of the elementary argument here is to carry out the needed intersection and derivative estimates in Lean.

## Statement

Let $F$ be an irreducible polynomial in two variables over $\mathbb F_p$ with total degree $h>2$, $2h<p$. Let $S$ be any set of its rational affine zeros. Lean proves
$$
 |S|\le h(64+32h)
 \qquad\text{or}\qquad
 5|S|\le h(62+31h+2p).
$$
In particular, if $2|S|\ge hn$, $128+64h<n$ and $124+62h+4p<5n$, then $h\le2$. See [the final estimates](../../proofs/Orbit/TorusFiveArborOrbitRayJetSmooth.lean). This is the numerical step needed to control the components of a dual envelope for a large arc. It is not by itself the conic theorem.

## Intersection by linear algebra

Set $D=F_Y\partial_X-F_X\partial_Y$, so $D F=0$. If $G$ is a polynomial of degree $e$ with $F\nmid G$ and $D^jG$ vanishes for $0\le j<r$ at each of $N$ smooth rational points of $F=0$, then
$$
rN\le he\qquad (r\le p).
$$
Indeed, the space $V_t$ of bivariate polynomials of total degree at most $t$ has [dimension](../../proofs/Orbit/TorusFiveArborOrbitRayJetRank.lean) $(t+1)(t+2)/2$. The map
$$
 V_{t+e}\oplus V_{t+h}\longrightarrow V_{t+h+e},
 \qquad (A,B)\longmapsto FA+GB
$$
has kernel contained in the image of $V_t$ under $U\mapsto(UG,-UF)$, by primality of $F$ and [degree additivity](../../proofs/Orbit/TorusFiveArborOrbitRayJetDegree.lean). Thus its cokernel has dimension [at most $he$](../../proofs/Orbit/TorusFiveArborOrbitRayJetBound.lean).

All $rN$ derivative evaluations annihilate that image. They are independent on sufficiently large polynomial spaces. At a smooth point choose $T$ vanishing there with $DT\ne0$. Then $T^j$ has all derivatives of order below $j$ zero there and derivative of order $j$ equal to $j!(DT)^j$. This [triangular system](../../proofs/Orbit/TorusFiveArborOrbitRayJetPower.lean) permits prescribing all $r$ values. Multiply by a polynomial indicator of that point raised to the $p$th power to preserve these derivatives and kill the derivatives at the other selected points. See [the interpolation](../../proofs/Orbit/TorusFiveArborOrbitRayJetSelect.lean) and [the intersection bound](../../proofs/Orbit/TorusFiveArborOrbitRayJetBezout.lean). For order one smoothness is unnecessary.

## The Frobenius step

Write $g$ for a vector of the six monomials of degree at most two and $R_j=D^j g$. On the smooth locus no nonzero linear combination of those monomials over $\mathbb F_p$ can have all its first $p$ derivatives zero, including order zero. The order-$p$ intersection bound would give $p\le2h$, a contradiction.

Suppose there are more than $h(64+31h)$ smooth rational points. Use [polynomial elimination](../../proofs/Orbit/TorusFiveArborOrbitRayJetEliminate.lean) to construct a vector $a$ of degree at most $62+26h$ with
$$
 a\cdot R_j=0\quad(0\le j<5),\qquad a\cdot R_5\ne0
$$
where the last inequality holds at some smooth rational point. Here is why the elimination succeeds.

Start with the six coordinate vectors. For step $j$ choose a pivot $u$ satisfying $F\nmid u\cdot R_j$. Replace each surviving $v$ by $(u\cdot R_j)v-(v\cdot R_j)u$. A surviving coordinate coefficient stays nonzero modulo $F$. The vector degrees have bounds $c_0=0$ and $c_{j+1}=2c_j+2+jh$, giving $c_5=62+26h$. The [pivot invariant](../../proofs/Orbit/TorusFiveArborOrbitRayJetPivot.lean) states that any row perpendicular to all surviving vectors modulo $F$ is perpendicular to every polynomial vector annihilating the earlier rows modulo $F$.

If the procedure stalls, annihilating the first $j$ rows modulo $F$ implies annihilating $R_j$ too. This property is preserved by differentiation, since $DF=0$. Differentiating the pairings repeatedly gives [annihilation of all rows](../../proofs/Orbit/TorusFiveArborOrbitRayJetStatic.lean). Evaluating a surviving vector at any smooth point therefore gives the zero vector, by the order-$p$ bound above. This contradicts ordinary intersection applied to its surviving coefficient of degree at most $62+26h$. The same argument supplies a pivot at step five. Its pairing with $R_5$ has degree at most $64+31h$, so ordinary intersection gives the [required point](../../proofs/Orbit/TorusFiveArborOrbitRayJetMany.lean).

Finally let $W=\sum_i a_i g_i^p$. It has degree at most $62+26h+2p$. At rational points, for each $0\le j\le5$,
$$
 D^jW=(-1)^j a\cdot R_j.
$$
This follows by differentiating the vanishing pairings, using $D(g_i^p)=0$ and $g_i^p=g_i$ on rational points. Thus $F\nmid W$ by the fifth derivative, and the first five derivatives starting at zero vanish on every smooth rational point. The [order-five intersection bound](../../proofs/Orbit/TorusFiveArborOrbitRayJetFrob.lean) gives $5N\le h(62+26h+2p)$. There are at most $h(h-1)$ singular points by ordinary intersection with a nonzero partial derivative. This proves the claimed alternatives.

The [targeted axiom audit](../../checks/targeted/orbit-ray-jets-axioms.txt) covers 71 named results across 17 incrementally checked Lean modules.
