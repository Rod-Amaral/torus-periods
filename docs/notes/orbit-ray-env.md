# Removing the conic test from the transfer argument

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Local research. The Lean files in this series extend the [rational point estimate](orbit-ray-jets.md). The arithmetic least-period problem for general widths remains open.

## Application to all cofactor widths

Suppose $m\ge2$, $n\ge1$, the prime $p$ is coprime to $mn$, and
$$m(p+1)\le \tau(mp,np)+d.$$
Under the previous [space inequalities](../../proofs/Depth/TorusFiveArborAheadDense.lean) for each primary part of $m$, the [transfer theorem](../../proofs/Orbit/TorusFiveArborOrbitRaySpaceFit.lean) gives at least $p+1-d$ common labels in all $m$ columns. **No further restriction on the deficit is needed.** In particular one may drop the previous cutoff of order $(d/m)^3$.

The reason is that the very first space inequality with any prime power $q^a\mid m$ occurring as a primary part already gives $p\ge126d+196$. If $d\ge2m$ this implies $p\ge129\lfloor d/m\rfloor+257$. The case $d<2m$ was previously verified. We prove that every arc of size $p+1-e$ for $p\ge129e+257$ lies on a conic. This suffices at the average deficit $\lfloor d/m\rfloor$ of the columns.

## Least periods

Write $t=p+1$, $R=3^b$, $A=2^{\lceil\log_2(t)\rceil}$. Set $d=2\lceil10(t-R)/7\rceil$ in the following range. If
$$
R<t,\quad 2t\le3R,\quad 3t\le2A,\quad 273d+414\le p
$$
and either $A+2R<4(t-d)$ or $9A+13R<30(t-d)$, then
$$L(6p)=18ARp^2.$$
The [unconditional Lean proof](../../proofs/Orbit/TorusFiveArborOrbitRayLinearEdge.lean) removes the external hypothesis from the earlier [conditional result](orbit-ray-fit.md) for all these widths. The estimate on arcs used in the proof is weaker than Voloch's published estimate as quoted in [Ball and Lavrauw, *Planar arcs*, p. 4](https://web.mat.upc.edu/simeon.michael.ball/planararcs.pdf#page=4). No priority claim is intended.

For example [Lean verifies](../../proofs/Orbit/TorusFiveArborOrbitRayLarge.lean) $p=4\,783\,279$, $b=14$, $A=2^{23}$, $d=890$, outside the previous compact cutoff. It gives
$L(28\,699\,674)=16\,523\,855\,859\,450\,429\,417\,745\,022\,976.$

## Proof of the conic criterion

Put $j=e+1$, so $p\ge129j+128$. Choose an arc point and a tangent there to send that point to infinity. In the [resulting chart](../../proofs/Orbit/TorusFiveArborOrbitRayGraphCloud.lean) there are $n=p+1-j$ graph points $(t_i,z_i)$ with distinct $t_i$. The secants $s_{ik}=(z_i-z_k)/(t_i-t_k)$ for fixed $i$ and $k\ne i$ are distinct. Write $w_i=\prod_{k\ne i}(t_i-t_k)$ and
$$P_i(X)=w_i^{-1}\prod_{u\in\mathbb F_p\setminus\{s_{ik}\mid k\ne i\}}(X-u).$$
Each has degree $j$. For any pair $i,k$,
$$P_i(s_{ik})=-P_k(s_{ik})\ne0.$$
For the [product identity](../../proofs/Orbit/TorusFiveArborOrbitRayFence.lean), multiply the identity
$$(s_{ik}-s_{iu})(t_i-t_u)=(s_{ik}-s_{ku})(t_k-t_u)$$
over the other indices $u$. The missing factors $t_i-t_k$ and $t_k-t_i$ have opposite signs. At each end of the pair, multiplying the secant product by its complementary product gives the same product of all nonzero field elements.

The dual lines $Y=z_i-t_iX$ meet pairwise at $X=s_{ik}$. The [squares interpolate](../../proofs/Orbit/TorusFiveArborOrbitRayPatch.lean) to a polynomial $F(X,Y)$ of degree at most $2j$ with restrictions $P_i^2$. To add a line, the residual on it vanishes at all earlier intersections. Divide that residual by the restriction of the product of earlier line equations. Lift the quotient in the variable $X$ and multiply by that product of line equations to correct $F$. This preserves the degree bound.

There is no representation $F=cR^2$ with constant $c$. Indeed the restrictions $R_i$ would satisfy $P_iR_k=\pm P_kR_i$. At the common point the sign must be negative. The [negative signs on a triple](../../proofs/Orbit/TorusFiveArborOrbitRaySign.lean) contradict odd characteristic. After removing a square of maximal degree, choose any prime factor $G$ of the rest. Thus $F=GHR^2$ with $G\nmid H$.

Write $h=\deg G$. On each dual line the restriction of $G$ has degree $h$, because the degree bound $2j$ for $F$ is attained on every line. Every such restriction splits with multiplicities at most two, and two different lines have disjoint sets of roots on $G$. Hence [at least $hn/2$ rational points](../../proofs/Orbit/TorusFiveArborOrbitRayPiece.lean) lie on $G$. The rational point estimate forces $h\le2$. At most $h\deg H\le4j$ lines contain a common root of $G,H$, by [finite Bézout](../../proofs/Orbit/TorusFiveArborOrbitRayException.lean). On each remaining line the restriction of $G$ must have [a double root](../../proofs/Orbit/TorusFiveArborOrbitRayPerfect.lean), since the restrictions of $F$ and $R^2$ are squares.

The discriminant of the restricted quadratic is quadratic in the original coordinates. It [cannot vanish identically](../../proofs/Orbit/TorusFiveArborOrbitRayNonzeroDisc.lean), since this would force $G$ to divide a nonzero constant after completing the square. Pulling back gives a [nonzero quadratic](../../proofs/Orbit/TorusFiveArborOrbitRayPullQuad.lean) on at least $n-4j$ original points. Use a [full conic chart](../../proofs/Orbit/TorusFiveArborOrbitRayFullChart.lean) centered at one such point and omit the center from the original arc. An outsider would give an [overlap bound](../../proofs/Orbit/TorusFiveArborOrbitRayChartOverlap.lean) of $2(j+1)+2$, less than $n-4j-1$. Thus [the whole arc is on a conic](../../proofs/Orbit/TorusFiveArborOrbitRayLinearConic.lean).

The [targeted axiom audit](../../checks/targeted/orbit-ray-env-axioms.txt) covers 72 named results in 24 incrementally checked Lean modules. It reports only standard Lean axioms.
