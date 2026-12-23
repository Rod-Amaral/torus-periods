# A height-dependent test for three-way conflicts

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $m,n>0$. A cap on this torus has no three points on one wraparound line. Let $d$ bound its deficit from $2m$. For each maximal prime power $p^a$ in $m$ other than the single factor 2, put

$$
\begin{aligned}
D(p,j)&=p^{\lfloor j/2\rfloor}+p^{\lceil j/2\rceil}-2,\\
e_p&=\max(0,v_p(n)+[p=2]-2a),\\
R_p&=\max(2,p-1,D(p,\max(0,a-e_p))).
\end{aligned}
$$

**Every compatible selection takes at most two points** provided both of the following hold.

* For each listed factor, $d<D(p,a)$.
* For every two distinct listed primes, $d<R_p+R_q$.

The [Lean statement](../../proofs/Lifts/TorusFiveArborCollapseAll.lean) works at any number of prime factors. A compatible selection is a rule $X=u(Y)\pmod m$ respecting congruences at all divisors. This strengthens the [earlier two-factor estimate](crossing-cost.md), especially when a repeated prime has relatively few extra height digits. A partition into sheets and a common counting completion are stronger conclusions.

The [stronger partition theorem](partial-sheets.md) also gives two partial sheets and a count completion in both width-91,125 examples.

## Example

At width $91\,125=3^6 5^3$, the former height-independent pair test allowed five missing points. Now the guaranteed deficit is **13** if $v_3(n)\le15$, or **19** if $v_3(n)\le14$. The first range contains the height $3^{15}5^{12}$ where all 182,250 points can be placed. [The Lean examples](../../proofs/Lifts/TorusFiveArborCollapseExamples.lean) include that existence proof using the [product construction](copy-cost.md). The second range is conditional on the existence of sufficiently large caps. The question at $3^6$ and height $3^{14}$ is still open.

## Why the power left after removing $e_p$ digits matters

Consider an indexed list at width $p^{k+b}$ passing the affine tests with bound two, missing fewer than $D(p,k)$ entries, with $k\ge2$. Suppose a compatible selection takes at least three. **All selected heights agree through $b+1$ digits.**

Indeed, if the first height digit varies anywhere in the list, the [splitting estimate](../../proofs/Lifts/TorusFiveArborRealEdge.lean) rules out this violation. Thus every height has the same first digit. The selected columns have a common first digit too. Keep this column class and remove one digit from each coordinate. The reduced list still passes all affine tests and has at most the initial deficit, since all other column classes have at most their full sizes. The selected entries [remain jointly selectable](../../proofs/Lifts/TorusFiveArborCollapseShared.lean). Repeat, including the first digit test at width $p^k$.

On a genuine cap, after fixing a compatible selection on the complementary factors, the same argument applies whenever the remaining affine tests pass. Setting $b=e_p$ would force two jointly selected points to agree in more digits than [the height permits](height-precision.md). Thus any violation must cost at least $D(p,a-e_p)$ entries when $a-e_p\ge2$. [The bound for arbitrary lists](missing-positions.md) contributes the other terms in $R_p$. A single power 2 has no compatible violation under the affine bound.

The [count across two factors](../../proofs/Lifts/TorusFiveArborCollapseCross.lean) adds these two lower bounds. The row and column selections can be changed during the proof, and the [height estimate](../../proofs/Lifts/TorusFiveArborCollapseGuard.lean) remains valid for every new joint pair. [Induction on width](../../proofs/Lifts/TorusFiveArborCollapseProduct.lean) keeps the original height while reducing the number of factors.

[63 statements](../../proofs/Lifts/TorusFiveArborCollapseReview.lean) in the two height notes passed targeted Lean checks and axiom inspection.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
