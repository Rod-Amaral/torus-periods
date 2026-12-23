# When projection always gives whole parabolas

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Fix $m>1$. Let $p$ be a prime and $n>0$ with $p\nmid mn$. Consider full caps on the $mp$ by $np^2$ torus, meaning $2mp$ points with no three on a wraparound line. Reduce both coordinates to the $p$ by $p^2$ torus and count distinct positions. At $m=2$, the [exact list](copy-cost.md) consists of whole multiples of $p$ for $p\ge23$.

## Classification as the height varies

For $p\ge (16m^2+4)^4$, the following are [equivalent](../../proofs/Lifts/TorusFiveArborAntiClass.lean).

1. At every allowed height, every full cap projects onto a multiple of $p$ positions.
2. At every allowed height, every such projection is a union of whole quadratic graphs, one per occupied residue of $Y\bmod p$. More precisely, for each such residue $z$, all the projected points there have $\lfloor Y/p\rfloor=A_z(X)$ modulo $p$ for a single quadratic function with nonzero leading coefficient. All $p$ inputs occur.
3. $m$ is a prime power.

The prime cutoff is sufficient. The [stronger version](../../proofs/Lifts/TorusFiveArborAntiLaw.lean) works given any $k\ge2$ with $p>8$, $p\le k^4$ and $2 C(k,2m)\le p$, where
$$C(k,d)=(2k^3+9+4d)d^2+2.$$
Taking $k=\lceil p^{1/4}\rceil$ yields the [stated cutoff](../../proofs/Lifts/TorusFiveArborAntiExplicit.lean).

For $m$ with at least two distinct prime factors, the counterexample works already at every prime $p\ge2m$. At $n=m^{m+2p}$ its support has **exactly $2mp-1$ positions**. For example $m=6$, $p=13$ gives [156 points at width 78](../../proofs/Lifts/TorusFiveArborAntiClass.lean) with 155 projected positions. No assertion is made that this height is minimal.

## A secant estimate allowing exceptions

On one of two distinct quadratic graphs over the prime field take any set $S$ of at least $p/d$ points. A secant is a line through two different points of $S$. At most $C(k,d)$ points of the second graph can escape all the secants. This [estimate](../../proofs/Lifts/TorusFiveArborMixEnough.lean) assumes $p>8$, $k\ge2$ and $p\le k^4$. It counts up to two common points among the possible exceptions. The statement also works for graphs with no three collinear points, by the [quadratic characterization](../../proofs/Factors/TorusFiveParabolaQuadratic.lean).

### Counting maps

As in the [reflection argument](parabola-reflections.md), normalize the two graphs to $x^2$ and $B(x)=ax^2+bx+c$. Write $\delta(v)=v^2-B(v)$. The involution
$$H_v(x)=v+\frac{\delta(v)}{x-v},\qquad H_v(v)=v$$
exchanges ends of chords through $(v,B(v))$ when $\delta(v)\ne0$. Let $T$ be a set of parameters on the second graph with $\delta(v)\ne0$, $t=|T|$.

For a fixed $y$ with $\delta(y)\ne0$, group pairs of reflections by $w=H_v(y)$, $v\ne y$, $v,w\in T$. The [composition](../../proofs/Growth/TorusFiveSpinPair.lean) agrees outside $\{v,y\}$ with $L_v((x-y)^{-1})$ for affine maps $L_v(x)=R_v x+M_v$. We need the multiplicity of the map $L_w L_v^{-1}$ as $v,w$ range independently over this group of first indices.

Fix a scale $\alpha\ne0,1$ and shift $\beta$. There are [at most twelve ordered pairs](../../proofs/Lifts/TorusFiveArborMixTwelve.lean) with that change of coordinates. Here are details of the elimination giving the bound.

* Use $t_0=v-y$. After an invertible affine change of the offset coordinate the [coefficients](../../proofs/Lifts/TorusFiveArborMixModel.lean) become $R(t_0)=rt_0^2+st_0+d_0$ and $Z(t_0)=(eR(t_0)+h)/t_0$ with $r\ne0$, $ed_0+h\ne0$ and at least one of $d_0,e$ nonzero. The offset equation is now $Z(w-y)=\alpha Z(t_0)+\beta'$ for a fixed $\beta'$.
* Set $t_0=X/Y$, $P=rX^2+sXY+d_0Y^2$, $U=e\alpha P+hY^2$ and $V=\alpha(eP+hY^2)+\beta' XY$. Eliminating $w-y$ gives the [equation](../../proofs/Lifts/TorusFiveArborMixRoot.lean)
$$ (\alpha P-d_0Y^2)V^2-XU(sVY+rXU)=0.$$
* This is homogeneous of degree six. When $d_0\ne0$ it is nonzero at $(0,1)$. Otherwise it is nonzero at $(1,0)$. Thus it allows [at most six first parameters](../../proofs/Lifts/TorusFiveArborMixDegree.lean). The second parameter has at most two choices by the slope equation. For scale one there are at most twice as many pairs as indices, summed over all shifts.

### Averaging over lines

For any integer function $u$ on the field with sum zero, put $N=\sum_x u(x)^2$. The [second moment](../../proofs/Lifts/TorusFiveArborMixSecond.lean) over the affine maps is
$$\sum_{\alpha,\beta}\left(\sum_x u(x)u(\alpha x+\beta)\right)^2=pN^2.$$
For $x\ne y$ the pair of images ranges once over the whole plane. Only the diagonal contributes. The multiplicity bound and Cauchy–Schwarz give
$$\sum_x\left(\sum_{v\in V_y}u(L_v(x))\right)^2\le4k^2 |V_y|N$$
for the [group](../../proofs/Lifts/TorusFiveArborMixAffine.lean) $V_y$ above. Sum over $y$ using $\sum_y |V_y|\le t^2$. There are at most three omitted partners per first index and at most two exceptional inputs per retained pair. For $|u|\le p$ this gives
$$\sum_x\left(\sum_{v\in T}u(H_v(x))\right)^2\le(2k^3+3)tN+4p^2t^2.$$
See the [bound for reflections](../../proofs/Lifts/TorusFiveArborMixMain.lean).

Use $u=p\,\mathbf 1_S-|S|$ and take $T$ to consist of missed points with $\delta\ne0$. For each $v\in T$, at most three inputs of $S$ land back in $S$, since only $v$ and up to two tangencies can do so. Apply [Cauchy–Schwarz on $S$](../../proofs/Lifts/TorusFiveArborMixMeasure.lean). The [resulting inequality](../../proofs/Lifts/TorusFiveArborMixMissed.lean) is $t\le(2k^3+9+4d)d^2$. This proves the claimed bound upon restoring the common points.

## Alternating between two graphs

Write $n=q^b s$ where $q$ is a prime divisor of $m$. In a full cap, each fixed column modulo $m$ projects to a cap of $2p$ points. Fix two such columns and an occupied residue $z$ common to both. On each side this gives a whole quadratic graph. Suppose they differ.

Start with at least half the points on one side agreeing in $Y$ modulo $q^j$, initially $j=0$. Refine their heights modulo $q^jms$. One class has at least $p/(2ms)$ points. Whenever a secant of this class meets the second graph at a point outside the two graphs' intersection, the other height must agree with the first heights modulo $q^{j+1}$. Indeed, otherwise the two endpoints and the third point would [lie on a line](../../proofs/Lifts/TorusFiveArborMixForce.lean) also in the $m$ by $q^b s$ component. One can take the third point at time one and the second endpoint at a multiple of $ms$.

If $2C(k,2ms)\le p$, this gives at least half the points on the opposite side agreeing through $j+1$ digits. [Alternate sides](../../proofs/Lifts/TorusFiveArborMixRigid.lean) until $j=b$. One more refinement gives two identical projections on the complementary grid and a secant, which is impossible. The error bound is renewed at each step. The [partial version](../../proofs/Lifts/TorusFiveArborMixAlign.lean) even allows $\ell$ missing points per graph and up to $c$ different ordinary columns per side if $2(C(k,2cms)+\ell)\le p$. The two graphs must be arcs before deletions.

This proves [global agreement](../../proofs/Lifts/TorusFiveArborMixUniform.lean). When $m=q^a$, choose $b=v_q(n)$ and [discard the coprime height factor](../../proofs/Lifts/TorusFiveArborAntiPower.lean) before applying the argument. For arbitrary $m$, a failure forces $p<(16(ms)^2+4)^4$ for every such choice of $q$ and $b$.

## Two coprime factors can enforce opposite orders

Write $m=qr$ with $q,r>1$ coprime, possibly composite. Use slots $(i,j)$, $i=0,1$, $0\le j<m$, each with parameters $0\le x<p$. Put $z_{ij}=im+j$ except that $z_{01}=0$. On the $p$ by $p^2$ grid use
$$ (x, z_{ij}+p(x^2+jx)). $$
The slots $(0,0)$ and $(0,1)$ share their low residue and their graphs meet at exactly $x=0$. [This is the only coincidence](../../proofs/Lifts/TorusFiveArborAntiSize.lean).

On the $m$ by $m^{m+2p}$ component give a point column $j$ and height
$$ i+\mathbf 1_{j\ge2}\,m^j +m^m q^t r^{\max(0,2p-t)},\qquad t=2x+j.$$
If three distinct slots occur, the low digits already forbid a line. With both bits present the two slots sharing a bit would need the same column. With just one bit, the smallest exponent among the columns $j\ge2$ occurs only once, forcing the other two columns to agree. See the [three-slot proof](../../proofs/Lifts/TorusFiveArborAntiTriple.lean).

For a repeated slot, the prime grid requires the third slot to have the same low residue. Three in one slot fail by the parabola determinant. This leaves only the two special slots. In them $0\le t<2p$ and the exponents are different at different points. In increasing order of $t$, the last two columns must agree modulo $q$ and the first two must agree modulo $r$. Since these columns are 0 and 1, all three must agree. This is the [opposite-order argument](../../proofs/Lifts/TorusFiveArborAntiSide.lean). The [Chinese remainder construction](../../proofs/Lifts/TorusFiveArborAntiCap.lean) now gives the counterexample.

The [28 principal results](../../proofs/Lifts/TorusFiveArborAntiReview.lean) passed incremental Lean checks. This classification concerns projections of full caps. It does not determine the least period of the whole sequence.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
