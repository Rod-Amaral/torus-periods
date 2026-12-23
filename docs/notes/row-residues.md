# Repeated row residues in a full torus

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Suppose a width-$m$ torus, $m>1$, contains $2m$ points with no three on a line. Reduce both coordinates of the point representatives modulo $m$. Let $F_y(x)$ count how many of the chosen points reduce to $(x,y)$.

**Every occupied row residue contains points in at least the smallest prime factor of $m$ distinct columns.** For example, at width 35 every occupied residue contains at least five distinct columns. The conclusion counts different columns even when the height is a multiple of the width and several points can reduce to a single grid cell.

## Proof

Fix $y$. For each slope $t$ the shear $x_i-t(y_i-y)$ takes each value modulo $m$ exactly twice, since three hits would be on a line. For the $i$th point let $H_i(x)$ count the slopes giving value $x$ and let $I_i(x)$ indicate membership in cell $(x,y)$. Summing over the slopes gives

$$
mF_y(x)=\sum_i \bigl(1+mI_i(x)-H_i(x)\bigr).
$$

If $y_i=y$ modulo $m$, the summand is constant. Otherwise $H_i(x)$ has period $g=\gcd(m,y_i-y)<m$, and the indicator vanishes. A prime $q$ dividing $m/g$ therefore gives a period $m/q$ of that summand. In particular every summand has at least one such prime.

Choose a shift $u_q$ divisible by $m/q$ for every prime $q\mid m$. The successive differences in these shifts annihilate the sum because they annihilate every summand. At any occupied cell, at least one nonempty subset of the shifts must lead to another nonzero value, allowing the same cell if the total shift is zero. The [Lean induction](../../proofs/Factors/TorusFiveEscape.lean) proves this directly by taking one difference at a time. [The application](../../proofs/Factors/TorusFiveResidues.lean) gives the result for row counts.

Let $l$ be the smallest prime divisor of $m$. For each $k$ from $0$ through $l-1$ choose $u_q=km/q$ and pick one witnessing subset. Distinct indices give distinct columns. Indeed, for $i>j$, select a prime $q$ in the subset for $i$. Multiply a hypothetical congruence by the product of the other prime divisors. Only the $q$ term can survive, forcing $q$ to divide either $i$ or $i-j$, which lies between $1$ and $l-1$. See [the separation lemma](../../proofs/Factors/TorusFiveIndependent.lean) and [the final bound](../../proofs/Factors/TorusFiveResCard.lean).

## More structure

* When $m=p^a q^b$ for primes $p,q$, each array $F_y(x+i m/p+j m/q)$ is a sum $A(i)+B(j)$ of two nonnegative integer functions. The [rectangle identity](../../proofs/Factors/TorusFiveRectangle.lean) shows the mixed difference vanishes. [Subtracting a minimum](../../proofs/Factors/TorusFiveSplitCount.lean) gives nonnegative summands. Thus each occupied position lies on a complete row or column of this array.
* At any width, fix a prime divisor $r$. If the columns occupied at residue $y$ use fewer classes modulo $m/r$ than every other prime divisor of $m$, their multiplicities are constant under translation by $m/r$. Apply the argument to a difference in the $r$ direction, which removes the summands that use $r$. This time the resulting columns are distinct even modulo $m/r$. See [the difference lemma](../../proofs/Factors/TorusFiveLowRows.lean) and [the uniformity theorem](../../proofs/Factors/TorusFiveSparseFibres.lean).

These are necessary conditions for reaching $2m$. They leave open the precise height at which that size becomes attainable.

[Text license](../../paper/LICENSE.md) · [Code license](../../LICENSE)
