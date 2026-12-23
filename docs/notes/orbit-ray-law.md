# Pair counts on products of uncolored tori

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

This local work follows v1.5.0.

Let $X$ have dimensions $m,n>0$. Let $S$ be any finite set of primes coprime to $mn$, put $P=\prod_{p\in S}p$, $D=\prod_{p\in S}(p+1)$ and fix $h\ge\tau(m,n)$. On the product grid of dimensions $mP,nP$, take any cap with $N$ points. For every position $x$ on $X$ let $K_x$ be its number of preimages in that cap. Then
$$
N+(h-2)K_x\le (D+1)(h-1),\qquad
(mn+h-2)\tau(mP,nP)\le mn(D+1)(h-1).
$$
For distinct primes $q,p$ with $q>2$, this gives
$$
(q^2+q-1)\tau(qp,qp)\le q^3(p+2).
$$
For example $11\tau(3p,3p)\le27(p+2)$. This gives a linear deficit from $3(p+1)$ at every prime $p\ge5$. There is no common label or near-maximality assumption.

## The stronger inequality for pairs

Fix any nonnegative integer function $g$ on pairs of integer points. Suppose that on every cap on $X$, for each fixed point $i$ the sum of $g(i,j)$ over all other indices $j$ is at most $c$. On the product every cap satisfies
$$
\sum_{j\ne i}g(i,j)\prod_{\substack{p\in S\\i\equiv j\bmod p}}(p+1)\le Dc.
$$
Here congruence applies to both coordinates. For one additional plane, intersect the cap with each of the $p+1$ lines through the image of $i$. On each such line, projection to the other factors satisfies the cap condition by the Chinese remainder theorem. Sum the original inequality over these lines. Every index is counted at least once, and those congruent to $i$ in the new plane are counted $p+1$ times. The [pair inequality](../../proofs/Orbit/TorusFiveArborOrbitRayLaw.lean) can be iterated one prime at a time. [Dropping the factors](../../proofs/Orbit/TorusFiveArborOrbitRayCharge.lean) also gives an iteration with the original function $g$.

Apply this to $g(i,j)=1+(h-2)\mathbf1_{i=j\text{ on }X}$. On a cap in $X$, the sum is at most $h-1$. Indeed, if some other index shares the same position, the cap has at most two indices. Otherwise the sum is just the size minus one. Applying the iteration and adding back the weight $h-1$ of $i$ gives the cell inequality at every occupied position, hence at all positions. Summing over the $mn$ positions gives the [volume bound](../../proofs/Orbit/TorusFiveArborOrbitRayVolume.lean). See the [squarefree theorem](../../proofs/Orbit/TorusFiveArborOrbitRayProduct.lean) and [two-prime application](../../proofs/Orbit/TorusFiveArborOrbitRaySquare.lean).

The [targeted axiom audit](../../checks/targeted/orbit-ray-law-axioms.txt) covers 20 named results across five incrementally checked Lean modules. These are inequalities on the maxima. The transfer to an exact period remains open.
