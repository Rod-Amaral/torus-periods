# A common arc with up to twice as many missing points

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Write $t=p+1$ for a prime $p\ge7$. Let $m>0$ be squarefree, $n>0$ and $\gcd(mn,p)=1$. Take $0\le d<2m$ with $d+3\le t$. For every prime $q\mid m$ require $q<p$ and

$$
(4q^2+1)(7d+10)+8q < t.
$$

Suppose a cap on the $mp$ by $np$ torus has at least $mt-d$ points. Project each point to the $p$ by $p$ plane and group the points by horizontal residue modulo $m$. All the projections lie on one arc of size $p$ or $p+1$. At least $t-d$ plane points occur in **every** column. Thus the remaining $m$ by $n$ torus accommodates $t-d$ full labels, each appearing $m$ times, with any collinear triple of distinct indices having three different labels.

The [squarefree theorem](../../proofs/Depth/TorusFiveArborPlusAll.lean) gives this for arbitrary heights $np$ in the stated range. For $m=q$ and $n=q^k$, [the earlier theorem](https://github.com/Rod-Amaral/torus-periods/blob/v1.5.0/docs/notes/almost-full.md) required $d<q$. The extra cases include the loss of five points with three columns. The conclusion allows a maximal affine arc of size $p$, since an extension point could be at infinity.

## The geometry of an almost full column

A column projects to an arc of size at most $t$. This uses the plane bound of Misiak et al. and the projection argument credited in the [earlier note](https://github.com/Rod-Amaral/torus-periods/blob/v1.5.0/docs/notes/almost-full.md) to Henriksson's unrefereed AI-generated preprint. The total deficit is less than $2m$, so some column contains at least $p$ points. Arcs of size $p+1$ have the required conic charts by the existing oval argument. For size $p$ we use the known finite geometry of large arcs. See [Ball and Lavrauw, *Planar arcs*](https://arxiv.org/abs/1705.10940). Here is a self-contained Lean route for the case we need.

* Choose a base point $O$. Take the two unused line forms $W,X$ at $O$. On the other $p-1$ points put $x=X/W$ and $y=1/W$. The values of $x$ run through the nonzero field elements exactly once. The graph still has no collinear triple. See [the coordinate change](../../proofs/Depth/TorusFiveArborGapAxis.lean).
* Segre's tangent identity makes the matrix of normalized products of the two unused forms skew-symmetric. After [rescaling](../../proofs/Depth/TorusFiveArborGapScale.lean) the coefficient of $y_j^2$ in row $i$ is $x_i$. Subtract $x_i y_j^2-x_j y_i^2$. The remaining skew matrix has rows $A_i+B_i x_j+C_i x_j^2+D_i y_j+E_i x_j y_j$. The two original factors vanish at $i$, giving $D_i+x_iE_i=-2x_i y_i$. See [the expansion](../../proofs/Depth/TorusFiveArborGapLift.lean).
* If $y,xy$ are independent modulo $1,x,x^2$, choose linear functionals dual to them that kill those three polynomials. Project skew-symmetry onto the two functionals. The coefficients $D,E$ reduce modulo quadratics to $\lambda xy,-\lambda y$ for the same scalar $\lambda$. The preceding identity now makes $xy$ cubic. See [the skew argument](../../proofs/Depth/TorusFiveArborGapSkew.lean). Dependence gives $(d+ex)y=Q(x)$ with $Q$ quadratic. If $de\ne0$, substituting $-d/e$ forces the linear factor to divide $Q$, making too many points collinear. In either other case $xy$ is again cubic. See [the dependence argument](../../proofs/Depth/TorusFiveArborGapGraph.lean).
* Write $y=ax^2+bx+c+d/x$. If $ad\ne0$, choose three distinct nonzero arguments of product $-d/a$. The corresponding points are collinear by the determinant identity. The choice is possible by taking $1,s,(-d/a)/s$ and avoiding at most five forbidden values of $s$. Thus, interchanging $W,X$ if necessary, $y$ is quadratic with nonzero leading term. See [the product argument](../../proofs/Depth/TorusFiveArborGapProduct.lean) and [the conic equation](../../proofs/Depth/TorusFiveArborGapQuad.lean).

Complete the arc in the affine plane if possible. In the maximal case the conic equation supplies charts at all base points, since its zero set is itself an arc. The [overlap bound](../../proofs/Depth/TorusFiveArborGapOverlap.lean) now applies to this enclosing arc and any arc of size at least $t-d$ with a point outside it. Their intersection has size at most $2d+4$.

## From one column to all columns

For the factor $q$ and height $q^k$, the [support theorem](../../proofs/Depth/TorusFiveArborGapAnchor.lean) needs only one column inside the enclosing arc. An offending column has at least $t-3d-4$ points outside it. Fix one of them. At most $3d+5$ lines through it miss all the others. Removing the enclosing arc's labels on those lines leaves at least $t-(7d+10)$ indices per column. The successive height-digit argument from the earlier proof then forces all those indices onto one horizontal line in the small torus, contradicting the plane bound. The [gap and tail theorems](../../proofs/Depth/TorusFiveArborGapJump.lean) follow with their additional size and rounding assumptions.

For composite $m$, fix $q\mid m$ and put $r=m/q$, $n=s q^k$ with $q\nmid s$. Restrict to one residue modulo $r$. The vertical line in the $r$ by $s$ component and the Chinese remainder theorem give a cap on the $qp$ by $q^kp$ torus. Each of the $r$ slices has size at most $qt$, so **each** is within $d$ of that bound. The [slice argument](../../proofs/Depth/TorusFiveArborPlusSlice.lean) uses no new loss at each factor.

Containment in the enclosing arc therefore propagates between columns congruent modulo $m/q$. The moduli along which containment propagates are closed under gcd by [the Chinese remainder theorem](../../proofs/Depth/TorusFiveArborPlusTravel.lean). Their gcd is one by squarefreeness. Finally, the union of missing labels costs at most the total deficit. See [propagation](../../proofs/Depth/TorusFiveArborPlusSquare.lean) and [the common labels](../../proofs/Depth/TorusFiveArborPlusAll.lean).

## Verification

The 19 geometry and gap modules were checked incrementally in Lean 4.37.0. The [axiom report](../../checks/targeted/gap-axioms.txt) covers 52 named public theorems. The six squarefree transfer modules are checked together with [the application](plus.md). These are local results with a targeted check. They are outside the clean release build.
