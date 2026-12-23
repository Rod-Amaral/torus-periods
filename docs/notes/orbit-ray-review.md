# Reading guide for the mixed-width proofs

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

This guide separates Lean theorems from the research arguments that motivated them. Earlier notes describe the incremental checks made when each result was obtained.

## Period results

* [The all-width test](orbit-ray-signal.md) retains one bit at each positive height. It records whether multiplying the height separately by every prime factor of the width strictly increases the maximum each time. This bit sequence has exactly the same periods as the original sequence. Computing the bits can require solving difficult finite packing problems.
* [The two-factor test](orbit-ray-cut.md) gives an explicit cutoff at each height for widths $q^a p$ with primes $q<p$ and either $a=1$ or $p>2q^a$. The cutoff still requires testing whether a configuration of the indicated size exists. [The unbounded gap example](orbit-ray-west.md) concerns a different test, the peak indicator on the progression $p+p^2k$ only.
* [Simultaneous savings](orbit-ray-orbit.md) treats every fixed cofactor $r\ge2$. For all but finitely many primes $q>r$, there are prime intervals giving a one-step saving in the exponent of $q$ across any fixed range of powers in $rq^a p$. This result leaves the other exponents open. [The full transition](orbit-ray-seam.md) and its refinements give exact least periods on particular families of widths $2qp$.

## The remaining transition at width $2qp$

For primes $p,q$ and integers $a,b\ge0$, put $t=p+1,\ K=2^{a+1},\ B=q^b,\ X=qt-K,\ g=B-t,\ C=p^2Kq^{b+2}$. In this paragraph assume the [SeamData hypotheses](orbit-ray-seam.md), namely
$$
 q\ge17,\qquad X>0,\quad g\ge0,\quad 10B\le11t,\quad p\ge129(X+8q)+257.
$$
There are two possible least periods, $C$ and $2C$.

* For prime $q\ge2^{100}$ let $\gamma=2(\lfloor(\log_2 q)/20\rfloor-1)$. [Dusk.least](../../proofs/Orbit/TorusFiveArborOrbitRayEmberLimit.lean) gives $L(2qp)=C$ if
$$
 X\le(q-1)g+\gamma\lfloor g/(q-1)\rfloor .
$$
[The construction](orbit-ray-fill.md) also gives the test with $\gamma=8$ for every prime $q\equiv-1\bmod60$. [Dusk.unbounded](../../proofs/Orbit/TorusFiveArborOrbitRayEmberUnbounded.lean) proves that no fixed nonnegative integer coefficient makes this type of inequality necessary for $C$. For any such coefficient and any $N$, some prime $q>N$ admits $N$ distinct primes $p>N$ on common powers $K,B$ exceeding that cutoff by more than $N$, all with least period $C$.
* For a positive integer $r$ and $q\ge6(43200000r)^{1200000}$, [Cairn.least](orbit-ray-cairn.md) gives $L(2qp)=2C$ if
$$
 X>(q-1)g+\frac{\lfloor q/r\rfloor-2}{q-1}g.
$$
The necessary estimate uses the [elementary incidence proof](orbit-ray-elementary.md). Its large size requirement limits direct use.

These sufficient tests leave a region where they do not decide the least period. The simple arithmetic formula for every width remains open.

## What the last modules verify

[Sky](orbit-ray-sky.md) proves the placement and period implications under explicit finite arrangement and coloring hypotheses. [Forest](orbit-ray-forest.md) includes a verified coloring theorem for graphs of involutions satisfying a local condition on their paths. In [Forest.Ready.color](../../proofs/Orbit/TorusFiveArborOrbitRayForestBlock.lean), $N=4(r+17)m$, the number of labels is $rN$, the number of colors is $2N$ and the graph has fewer than $2^{17N}$ vertices. See the statement for the required depth and lower bound on $m$.

[Glade](../../proofs/Orbit/TorusFiveArborOrbitRayGladeLift.lean) and [Dell](../../proofs/Orbit/TorusFiveArborOrbitRayDellPath.lean) connect the graph condition to bounded-length words of projective transformations. The [seed calculation](../../proofs/Orbit/TorusFiveArborOrbitRayDellSeed.lean) specializes the matrices to points on a parabola. The specialization makes those matrices singular. It only witnesses polynomial nonvanishing. The final [degree bound](../../proofs/Orbit/TorusFiveArborOrbitRayDellDegree.lean) controls entries and discriminants of polynomial products.

The missing step is a formal construction of off-parabola centers satisfying all the geometric and graph hypotheses simultaneously at the claimed larger scale. The superlogarithmic period correction discussed in Sky and Forest is a **handwritten proposal**. The verified unconditional result above has a logarithmic correction.

## Scope of informal arguments and references

* [Symmetry](orbit-ray-symmetry.md), [Mixing](orbit-ray-mixing.md) and [Both](orbit-ray-both.md) contain handwritten upper estimates relying on external group-theoretic results. Their use of that literature lies outside the Lean proofs. Symmetry concerns a restricted construction.
* The handwritten argument in [Sky](orbit-ray-sky.md) invokes a published graph coloring theorem. The handwritten alternative in [Forest](orbit-ray-forest.md) aims to remove that input. Its full application to periods remains open in Lean.
* [Fit](orbit-ray-fit.md) includes a separate implication under an explicit arc hypothesis from the literature. [The later conic proof](orbit-ray-env.md) supplies an unconditional alternative within its own quantitative range. [Parity](orbit-ray-parity.md) proves statements under explicit packing hypotheses. Check those hypotheses before applying an implication to an arbitrary configuration.

For the full series there are 847 substantive Lean sources with filename prefix `TorusFiveArborOrbitRay`. The terminal modules are `BandMany` and `DellDegree`. The first 804 sources through `EmberUnbounded` and `BandMany` contain the period results above. The remaining 43 sources contain the additional finite reductions described in Sky, Forest, Glade and Dell.
