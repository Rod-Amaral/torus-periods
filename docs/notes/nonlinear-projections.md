# From straight lines to nonlinear choices of columns

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

This is a structural result for all widths. It concerns projections attaining their counting bound, including those at which the whole torus has fewer than two points per column. It builds on the [finite period reduction and product construction](../../graph-work/all-widths.md) of Henriksson and the project's [earlier shear argument](../../TorusShear.lean).

## A counting identity

Take a finite indexed list of integer points $(X_i,Y_i)$. Fix any $m\ge1$. Suppose every choice of integers $t,c$ selects exactly $k$ indices by the rule
$$X_i\equiv tY_i+c\pmod m.$$
Now let $u$ be **any** integer function respecting congruences modulo every divisor of $m$. That means $y\equiv z\bmod d$ implies $u(y)\equiv u(z)\bmod d$ for each $d\mid m$. Then
$$\boxed{\#\{i:X_i\equiv u(Y_i)\pmod m\}=k.}$$
See [all_choices](../../proofs/Geometry/TorusFiveArborTiltEvery.lean). Integer polynomials are examples. The count holds for lists with repetitions.

## Application to torus periods

Write $\tau(r,s)$ for the maximum cap size with the project's auxiliary convention $\tau(1,1)=2$. A cap has no three distinct indices on one wraparound line. With $\gcd(rs,mn)=1$, every cap in the $rm$ by $sn$ torus has size at most $m\tau(r,s)$. Indeed, fixing $t$ partitions the points into $m$ parts according to $X_i-tY_i\bmod m$. Each part lies on a line in the factor of width $m$, so its projection onto the $r$ by $s$ factor is a cap. Equality forces all these parts to have size $\tau(r,s)$ for each $t$.

Thus at equality **every** permitted choice $u$ selects exactly $\tau(r,s)$ indices. See [saturatedRule](../../proofs/Geometry/TorusFiveArborTiltSaturated.lean). This is a count. A nonlinear choice need not itself describe a line. The proof of the cap property for an affine choice uses collinearity in the discarded factor.

When $m=p^a$, the list at equality can always be rearranged in a table of $\tau(r,s)$ rows and $p^a$ columns. In each row, put one entry at each column residue $x$ modulo $p^a$. For each $0\le j<a$, whenever two columns agree modulo $p^j$, their heights in that row must agree modulo $p^{j+1}$. In particular, the number of occurrences of each height residue modulo $p^{j+1}$ is the same in these two columns. See [saturatedPartition](../../proofs/Geometry/TorusFiveArborTiltSaturated.lean), [the reindexing](../../proofs/Geometry/TorusFiveArborTiltTable.lean) and [the direct counting identity](../../proofs/Geometry/TorusFiveArborTiltSwap.lean).

For instance, take any such saturated projection with factor $3^4$. Two columns separated by nine have identical counts of **each** of the 27 height residues modulo 27. The conclusion works whether the complementary optimum is two or much larger.

For $p\nmid r$, $a\ge1$, the [period_table theorem](../../proofs/Geometry/TorusFiveArborTiltPeriod.lean) now says
$$
v_p(L(rp^a))\le b\quad\Longleftrightarrow\quad
\text{for each }s\mid P(r)\text{ there exists such a table at height }sp^b
$$
where $P(r)$ is the known upper period and the **whole table** must be a cap in the $rp^a$ by $sp^b$ torus. This uses the [amplification criterion](../../TorusAmplify.lean). Deciding whether those tables exist is still a geometric problem. A row is required to obey the digit condition, and its projection onto the prime-power factor alone may have collinear triples.

A [further result](near-parity.md) handles lists one point short of a projection bound. All affine positions missing a point are explained by a single virtual entry. This gives an exact count for every compatible column choice on that list.

## Proof of the counting identity

For a prime power, put $M=p^a$ and fix a target $(x,y)$. Count all incidences
$$
X_i-x\equiv t(Y_i-y)\pmod M,\qquad 0\le t<M.
$$
The sum is $Mk$. An index contributes $g_i=\gcd(M,Y_i-y)$ if $g_i\mid X_i-x$, and zero otherwise.

Choose one index as the center. Change its target column by a multiple of $p^j$, with $j<a$, keeping the target height fixed. Contributions with $g_i\le p^j$ stay unchanged. For the other contributions, if there were no index matching the new column and the center height modulo $p^{j+1}$, the sum would lose at least the center's positive contribution and gain nothing. This proves [the extension step](../../proofs/Geometry/TorusFiveArborTiltMatch.lean).

Starting from a center for the whole list, choose a representative in each successive column class using that step. The representatives at depth $a$ form one [layer](../../proofs/Geometry/TorusFiveArborTiltLayer.lean) with height function $Y(x)$ satisfying the digit condition. For any compatible $u$, the map $x\mapsto u(Y(x))$ gains a digit of agreement at each step. Iterating from any starting value gives a fixed point modulo $p^a$ after at most $a$ steps. Any two fixed points agree through all $a$ digits. Hence the layer contains [exactly one selected index](../../proofs/Geometry/TorusFiveArborTiltFixed.lean).

Removing this layer reduces every affine count by one. Repeating gives [a partition into $k$ layers](../../proofs/Geometry/TorusFiveArborTiltPartition.lean) and proves the conclusion for a prime power.

For general $m$, fix affine choices on all prime-power factors except one. On the remaining list every affine choice at the last factor still selects $k$ indices, since the local affine coefficients combine by the [Chinese remainder theorem](../../proofs/Geometry/TorusFiveArborTiltCRT.lean). Replace this last choice by the prescribed compatible function. The count stays $k$ for every setting of the other affine choices. Repeat one factor at a time. This proves the identity without requiring a simultaneous decomposition into layers for different primes.

The Lean modules passed targeted checks using only the standard axioms in the final statements. The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
