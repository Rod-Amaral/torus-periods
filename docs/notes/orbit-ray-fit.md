# A smaller arc threshold and the exact period at width 3,189,282

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

> **Scope.** One implication uses a large-arc hypothesis. For the later Lean proof in its own quantitative range see [the conic argument](orbit-ray-env.md).

This local work follows v1.5.0.

## A checked period outside the previous range

Lean proved that
$$
\boxed{L(3\,189\,282)=2\,834\,071\,598\,074\,508\,127\,240\,192.}
$$
Every period is divisible by this number. Use $p=531547$, $R=3^{12}=531441$, $A=2^{20}=1048576$, $t=p+1$ and the formulas in the [mixed-width proof](orbit-ray-mixed.md). The deficit allowance for six columns is $d=306$. The period of the peak indicator on $p+p^2k$, measured in units of $k$, is $5\,015\,306\,502\,144$. The maximum itself needs twice this value times $p^2$. The [example file](../../proofs/Orbit/TorusFiveArborOrbitRayThreshold.lean) checks primality, failure of the old sufficient arc threshold, and the two periods. Neither period theorem requires a mathematical hypothesis from outside the Lean development.

## The smaller threshold

For a plane arc $S$ of size $p+2-j$, replace the old conic criterion $|S|>2B(j)+4j+6$ by
$$
|S|>(2j+19)j^2+4j+6.
$$
This roughly halves the leading term. In the example the large projected column can be guaranteed size $531497$ with $j=52$. The old cutoff was $671848$ and the new one is $332806$.

The [Cauchy moment proof](orbit-ray-arcs.md) uses two degree reductions. For a curve of degree $n\le2j$ and maximal chart power $s$, the univariate moment constraints and row constraints cost at most
$$
(n+j)(s+j)+sj^2\le 9j^2+sj^2.
$$
The [first reduction](../../proofs/Orbit/TorusFiveArborOrbitRayTicket.lean) produces a curve of degree $n-s+1$. The [second reduction](../../proofs/Orbit/TorusFiveArborOrbitRayCompact.lean) uses at most $9j^2+(n-s+1)j^2$ constraints. The two chart powers therefore cost at most $(n+1)j^2$ together. We previously bounded each of them by $2j$ separately. The [conic and maximal-arc result](../../proofs/Orbit/TorusFiveArborOrbitRayRoom.lean) and [transfer](../../proofs/Orbit/TorusFiveArborOrbitRayFits.lean) use this tighter estimate.

## A linear bound from the literature

[Ball and Lavrauw, *Planar arcs*, p. 4](https://web.mat.upc.edu/simeon.michael.ball/planararcs.pdf#page=4) report the theorem of J. F. Voloch, *Arcs in projective planes over prime fields*, J. Geom. 38 (1990), 198–200. For odd prime $p$, the second largest size of a complete projective arc is at most $44p/45+8/9$. This gives a **linear** criterion. An affine arc of size at least $p+1-e$ with $45e<p+5$ extends in the projective plane to a full oval. By Segre's theorem it lies on a conic. The affine part of the conic supplies a containing arc with the requisite conic charts, and it is maximal when $p\ge7$ since a point outside the conic lies on at most two tangents. Indeed each line through an outside point contains at most two conic points, and at least $(p-1)/2$ lines contain two. At most two such pairs meet the line at infinity.

The [period reduction](../../proofs/Orbit/TorusFiveArborOrbitRayEdgeFit.lean) includes a separate theorem called `linear_edge`. Its explicit hypothesis `LinearArcs p` is the affine enclosure consequence of Voloch's theorem. Under this hypothesis $273d+414\le p$ already makes the conic test automatic, even for values outside the smaller cubic threshold. The linear result from the literature has **not** been rederived in Lean. The unconditional example above uses only the elementary cubic threshold.

The [targeted axiom audit](../../checks/targeted/orbit-ray-fit-axioms.txt) covers 23 named results across seven incrementally checked Lean modules.
