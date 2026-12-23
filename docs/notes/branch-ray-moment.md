# Partial projection by polynomial moments

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

This argument works over every prime field. It replaces a requirement of full exterior coverage by a comparison between the number of exterior classes and the number of internal input labels on one projected line. It proves divisibility of counts. The argument does not in general determine how the finer output digits are distributed inside each label.

## The finite-field calculation

Let $Y$ be a finite index set and let $F,D:Y\to\mathbf F_p$. Assume that for each of $k$ distinct shifts $s$ the multiset of $F(y)-sD(y)$ for $y\in Y$ contains every field element equally often. Then for each $0\le j<k$,

$$
\sum_{y\in Y} D(y)^j = 0\quad\text{in }\mathbf F_p.
$$

For $j=0$ this says $p$ divides $|Y|$, which follows from any one shift. For positive $j$ the polynomial $\sum_y(F(y)+X D(y))^j$ takes the same value at the $k$ points $X=-s$. Its degree is at most $j<k$, so it is constant. Its coefficient of $X^j$ gives the [stated identity](../../proofs/Branch/TorusFiveArborBranchRayMomentPolynomial.lean).

If $D$ takes at most $k$ values, each value occurs a multiple of $p$ times. Indeed, for any value $u$ sum the polynomial $\prod_{v\ne u}(D(y)-v)$ over $y$, with the product over all the other values taken by $D$. The moment identities make this sum zero and the only nonzero summands are the equal terms for $D(y)=u$. This proves [Moment.separate](../../proofs/Branch/TorusFiveArborBranchRayMomentSeparate.lean). Even if every value of $D$ is present, two shifts give the first moment. In particular for $p=3$, two shifts imply that the counts for the three possible values are congruent to each other modulo three.

## Supplying the shifts from a torus graph

Use a graph on $p^{b+1}$ inputs with $b\ge2$ and no collinear triples. Let $V$ be a full row of $p^b$ inputs with the same residue modulo $p$. Fix a nonzero sign $r$ at direction level $d$. Every exterior input $w$ in a set $U$ is required to see every point of $V$ with this sign and level, with the input difference a unit. The number of distinct residues of $U$ modulo $p^2$ supplies at least that many shifts.

Fix $x\in V$. Let $Y$ consist of those $y\in V$ with

$$
z(y)-z(x)\equiv p^d r(y-x)\pmod{p^{d+2}}.
$$

On this set define $D(y)=(y-x)/p\bmod p$ and $F(y)=(z(y)-z(x)-p^d r(y-x))/p^{d+2}\bmod p$, using the least nonnegative representative of $r$. Replacing $r$ by $q=r+ps$ gives [the affine digit](../../proofs/Branch/TorusFiveArborBranchRayMomentSlope.lean) $F(y)-sD(y)$.

The [reciprocal projection](reciprocal.md) supplies at least as many distinct $q\bmod p^2$ from $x$ as there are exterior input residues. For each such $q$, fix an exterior point $w$ giving this slope. Every $y\in Y$ has the same slope to $w$ modulo $p^2$. Two points of $Y$ have equal affine digits exactly when their slopes to $w$ agree modulo $p^3$. The full row fills the available slopes to $w$ once each. Hence each affine digit occurs $p^{b-2}$ times, as proved in [Moment.uniform](../../proofs/Branch/TorusFiveArborBranchRayMomentUniform.lean). The finite-field calculation now applies. See [Moment.shifts, Moment.many and Moment.first](../../proofs/Branch/TorusFiveArborBranchRayMomentConnect.lean).

## Verification

The six Moment files passed targeted Lean checks. All 17 declarations in the [axiom report](../../checks/targeted/branch-ray-moment-axioms.txt) depend only on standard Lean axioms.
