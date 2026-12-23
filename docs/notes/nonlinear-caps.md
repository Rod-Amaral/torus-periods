# When nonlinear projections preserve the cap itself

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $p\ge5$ be prime, $m,n$ positive and $p\nmid mn$. Suppose $2mp$ points on the $mp$ by $np^2$ torus form a cap. A cap has no three distinct points on one wraparound line. Write the integer coordinates as $X,Y$. Let $u$ be any integer function respecting congruences modulo every divisor of $m$.

**Theorem.** Select the points with $X\equiv u(Y)\bmod m$ and reduce their coordinates to the $p$ by $p^2$ torus. These points form a cap of size $2p$. This is [nonlinear_cap](../../proofs/Geometry/TorusFiveArborTiltInheritCap.lean). The modulus $m$ can have arbitrarily many prime factors. The [earlier count theorem](nonlinear-projections.md) gives the size but by itself gives no prohibition on collinear triples.

**A pairwise test.** Consider any subfamily with
$$
\gcd(m,Y_i-Y_j)\mid X_i-X_j
$$
for every pair. Its reduction to $p$ by $p^2$ is a cap. In particular three points collinear in the prime rectangle require a pair violating this divisibility. It is enough that each pair can be selected by some affine rule on the other factor. Different pairs can use different rules. If the subfamily has a single height residue modulo $p$, its entire reduction is found in a **single ordinary column** $X\equiv c\bmod m$. See [clique_cap and clique_column](../../proofs/Geometry/TorusFiveArborTiltClique.lean).

To deduce this, extend the partial rule $Y_i\mapsto X_i$ to a compatible function. At a prime power, assign the next digit by the prescribed values in an occupied class and use a lift of the previous choice in any empty class. The divisibility condition makes the assignment consistent. Combine the results by the Chinese remainder theorem. See [Together.realize](../../proofs/Geometry/TorusFiveArborTiltTogether.lean).

## 1. Linear equations survive a change of selection

Let $w_i$ be weights in an additive abelian group $G$. Set
$$
R_d(u)=\sum_{X_i\equiv u(Y_i)\bmod d} w_i .
$$
Let $S$ be a subgroup such that $mg\in S$ implies $g\in S$. If every affine choice $v(y)=ty+c$ satisfies $R_m(v)\in S$, then **every compatible choice satisfies it**. See [linear_law_iff](../../proofs/Geometry/TorusFiveArborTiltLinear.lean). In particular $S$ can be any linear code over a field whose characteristic does not divide $m$.

The proof is induction on $m$. Every affine test modulo a divisor follows by [adding its lifts](../../proofs/Geometry/TorusFiveArborTiltLaw.lean). Through each $(u(b),b)$, sum the affine tests $v(y)=u(b)+t(y-b)$ over all slopes $t\bmod m$. For index $i$ the number of slopes is $g=\gcd(m,Y_i-b)$ if $g\mid X_i-u(b)$ and zero otherwise. Compatibility lets us replace $u(b)$ by $u(Y_i)$. Sum over $b$ and reindex by $z=Y_i-b$ separately for each $i$. We obtain
$$
\sum_{z\bmod m}\gcd(m,z)\,R_{\gcd(m,z)}(u)\in S.
$$
This is the [double count](../../proofs/Geometry/TorusFiveArborTiltTrace.lean). All terms with $z\ne0$ belong to $S$ by induction. The remaining term gives $mR_m(u)\in S$, as required.

## 2. A code with large minimum distance

Give each index a position in a finite set of coordinates and a value at that position. Assume each affine selection is empty or has exactly one entry at each position. This persists for compatible selections.

* Two indices selected together by a compatible choice can be [selected together by an affine choice](../../proofs/Geometry/TorusFiveArborTiltShared.lean), by solving the linear congruence for the slope. This preserves uniqueness at each position.
* Differences between counts at two positions are integer linear equations. Section 1 shows they still vanish. This proves [complete coverage](../../proofs/Geometry/TorusFiveArborTiltFrame.lean) whenever the selection is nonempty.

Record the values as a vector. Suppose every affine vector belongs to a code $S$ as in Section 1, with any two different codewords differing on **more than half** the positions. Each index contributes its value in just its own position. Section 1 puts the compatible vector in the code. Changing the selection while retaining at least half the selected indices therefore preserves the whole vector.

In fact each nonempty compatible vector is realized by a constant choice. To see this first work modulo a prime power. At the first varying digit of the selector, partition the arguments into two parts by putting one digit value on one side and all the others on the other. Keep the side containing at least half of the selected indices. Replace the function on the other side by any value taken on the kept side. Congruences survive because across this split the arguments can agree only up to the common digits. The number of output residues strictly decreases. Repeat to reach a constant. For a product, freeze one prime-power choice at a time by the Chinese remainder theorem. See [the reduction for one prime](../../proofs/Geometry/TorusFiveArborTiltFold.lean), [the product argument](../../proofs/Geometry/TorusFiveArborTiltRigid.lean) and [Complete.decode](../../proofs/Geometry/TorusFiveArborTiltCode.lean).

## 3. Application to the prime rectangle

An affine selection modulo $m$ lies on one line in the first component. Its projection to $p$ by $p^2$ must be a cap, so it has at most $2p$ entries. Each partition into $m$ parallel selections attains the total bound and hence every selection has $2p$.

Write the prime coordinates as $(r,z+ph)$, with $r,z,h$ field digits. In any affine selection, there are exactly two occupied values of $z$, with one point for each $r$ at each of them. Indeed every tilt $r-tz=c$ has two entries. There must be different $z$ values, since removing a common $z$ and dividing by $p$ would give $2p$ points in a plane with cap bound $p+1$. The [earlier incidence count](../../proofs/Factors/TorusFivePairedCount.lean) now gives the assertion. See [safe.regular and safe.mixed](../../proofs/Geometry/TorusFiveArborTiltSafe.lean).

Fix $z$. The values $h$ as a function of $r$ form a nondegenerate quadratic by the [project's tangent proof](../../proofs/Factors/TorusFiveParabolaQuadratic.lean) applied to [this graph](../../proofs/Geometry/TorusFiveArborTiltSafeCurve.lean). Polynomials of degree at most two form a linear evaluation code in which different words agree in at most two places. Since $p\ge5$ and $p\nmid m$, Section 2 applies. The selected values at each occupied $z$ agree with those of a single constant selection, so the quadratic coefficient remains nonzero. See [Curves.every](../../proofs/Geometry/TorusFiveArborTiltCurves.lean) and [Pattern.matches](../../proofs/Geometry/TorusFiveArborTiltLabels.lean).

There are still exactly two occupied $z$ values, since each has $p$ entries. A collinear triple using both values would have two points with the same $z$ and the same $r$ by the determinant modulo $p$. This is impossible. A triple in one $z$ would occur in a constant selection. [This proves the claim](../../proofs/Geometry/TorusFiveArborTiltInherit.lean).

## 4. A restriction shared by a whole class of columns

For a fixed $z$ and a full curve, compare any other point of that $z$ to the curve. If it passes the pairwise test against at least three points of the curve, its high digit is forced by the curve at its own position. Indeed, extend this family to a compatible selection and interpolate at the three common positions. See [Curves.three](../../proofs/Geometry/TorusFiveArborTiltThree.lean).

At $m=q^a$, fix a column class modulo $q^d$, $0\le d\le a$. Take any occupied column in it to give a reference quadratic $g$. Either all the points of this $z$ in the class have $h=g(r)$, or there is a **single** set of at most two exceptional values of $r$ such that

* outside those sections all these points agree in height modulo $q^{d+1}$,
* on the exceptional sections all have $h=g(r)$.

A disagreement with $g$ can meet at most two points of the reference column by the pairwise test. Thus it must agree in height with at least $p-2$ of them through $d+1$ digits, by [Curves.misses](../../proofs/Geometry/TorusFiveArborTiltMisses.lean). Two different such majorities cannot be disjoint. At a fixed $r$, the height residue is shared throughout the column class by uniqueness in a compatible selection. This proves [Curves.lock](../../proofs/Geometry/TorusFiveArborTiltLock.lean) applied to the fixed-$z$ subfamily.

These are restrictions on attaining full size at prime exponent two. They do not decide existence in general. The proofs passed targeted Lean checks. The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
