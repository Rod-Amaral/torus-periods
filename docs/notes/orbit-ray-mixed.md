# Arbitrary deficits at sufficiently large prime factors

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## A common arc for general small widths

Take $m,n\ge1$, $p\ge7$ prime, $p\nmid mn$, $t=p+1$, $d+3\le t$. Assume [the earlier size condition](ahead.md) for all prime powers of $m$, denoted by $\operatorname{Space}(m,p,d)$ in Lean. Define
$$
B(j)=(4j+1)^2+2j(j+1)^2,\quad C(j)=2B(j)+4j+6,\quad e=\lfloor d/m\rfloor.
$$
Assume either $d<2m$ as before or
$$
C(e+1)+e\le p.
$$
The second condition permits **every fixed deficit** for sufficiently large $p$. The height $n$ has no additional size restriction.

For any cap of at least $mt-d$ points on the $mp$ by $np$ torus, all projections into the $p$ plane belong to one arc of size at most $t$. At least $t-d$ projected points occur in all $m$ columns. In particular all these earlier consequences now hold with the relaxed hypothesis.

* [The common labels and common arc](../../proofs/Orbit/TorusFiveArborOrbitRayAll.lean) for arbitrary $m$.
* [The prime-power threshold and mixed-period test](../../proofs/Orbit/TorusFiveArborOrbitRayMix.lean).
* [The equivalences with the labeled packing problem and uniform transfer](../../proofs/Orbit/TorusFiveArborOrbitRayRainbow.lean).

To see why, average over the columns. Some projected column has size at least $t-e$ and is an arc. If it has size $p+2-j$, then $j\le e+1$. The [conic theorem](orbit-ray-arcs.md) applies, including after any enlargement to a maximal arc. A maximal affine arc on a conic may have fewer than $p$ points. We use only maximality, the upper bound $p+1$, and the existence of conic charts at every point. The [overlap argument](../../proofs/Orbit/TorusFiveArborOrbitRayOverlap.lean) holds in this generality. For an arc $D$ of size at least three extending outside this maximal arc $A$, it gives
$$
|D\cap A|\le 2(p+2-|D|)+2.
$$
The propagation proof from [the earlier work](ahead.md) now goes through with the same estimates. The local files from [Cover](../../proofs/Orbit/TorusFiveArborOrbitRayCover.lean) to [Spread](../../proofs/Orbit/TorusFiveArborOrbitRaySpread.lean) adapt the original proof to the weaker assumptions on $A$.

## Exact heights at width $3p$

Put $R=3^b$ and
$$
M=\min(3t,\lfloor(11t+10R)/7\rfloor),\qquad h=3t-M.
$$
Here $h=\lceil 10\max(t-R,0)/7\rceil$. For $m=3$ take $d=\max(h-1,0)$. If $273d+414\le p$ and either $d<6$ or $C(\lfloor d/3\rfloor+1)+\lfloor d/3\rfloor\le p$, then
$$
\boxed{\tau(3p,3Rp)=M.}
$$
The [proof](../../proofs/Orbit/TorusFiveArborOrbitRayTrit.lean) uses the [sharp three-column packing](orbit-ray.md). The inequalities imply $3t\le10R$, so the lower bound is available. If $\tau>M$, the common arc theorem applies with deficit at most $d$. Use the projected plane points as colors on the three by $3R$ torus. Points with the same color have distinct horizontal coordinates, by injectivity of each projected column. Any line containing two equal colors and another index would give a collinear triple in the original torus. The packing inequality gives at most $M$ entries.

## Exact periods at width $6p$

Set $A=2^{\lceil\log_2t\rceil}$, and continue to write $R=3^b$. Assume
$$
R<t,\quad 2t\le 3R,\quad 3t\le2A.
$$
For $m=6$ take $d=2h$. Require $273d+414\le p$ and either $d<12$ or $C(\lfloor d/6\rfloor+1)+\lfloor d/6\rfloor\le p$. If
$$
A+2R<4(t-d)\qquad\text{or}\qquad 9A+13R<30(t-d),
$$
then the [formula verified in Lean](../../proofs/Orbit/TorusFiveArborOrbitRayEdge.lean) is
$$
\boxed{L(6p)=18ARp^2.}
$$

The [six-column upper bound](../../proofs/Orbit/TorusFiveArborOrbitRaySix.lean) applies the two existing label inequalities [mosaic](mosaic.md) and [lock](lock.md) to a cap within $d$ of $6t$. The displayed strict inequalities imply that such a cap is impossible at height $3ARp$. Any period with binary part at most $A$ would force
$$
\tau(6p,3ARp)=2\tau(3p,3Rp)\ge 2M=6t-d
$$
by amplification. Thus the binary part is at least $2A$. The remaining lower and upper divisibility arguments are the earlier ones from [the peak comparison](plus.md), with $3R=3^{\lceil\log_3t\rceil}$. The formula applies without requiring $p=3^b+2$.

### A checked example

Take $p=19699$, $R=19683$, $A=32768$. Here $h=25$, and $d=50$ in the six-column argument, beyond the previous range $d<12$. [The example file](../../proofs/Orbit/TorusFiveArborOrbitRayExample.lean) proves primality and

$$
\tau(59097,1163206251)=59075,\qquad
L(118194)=4\,505\,075\,699\,898\,580\,992.
$$

It also proves that the indicator of the peak $6t$ on heights $p+p^2k$ has least period $5\,804\,752\,896$ in $k$. The true period of the maximum in height units is twice this quantity times $p^2$.

The [targeted axiom audit](../../checks/targeted/orbit-ray-mixed-axioms.txt) covers 41 named theorems across 12 incrementally checked modules, in addition to the earlier arc and board audits. The estimates here leave open arbitrary prime ratios and the complete arithmetic period formula.
