# Completing partial sheets and using height separation

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $m>0$. Work with an indexed list of integer points, allowing repetitions. A selection takes the entries with $X=u(Y)\pmod m$ where $u$ preserves congruences at every divisor of $m$. A partial sheet meets each selection at most once. A completion to $k$ adds virtual points until **every** selection meets the list exactly $k$ times.

## An equivalence with no deficit bound

**At widths with at most two distinct prime divisors, a list splits into $k$ partial sheets if and only if it has a completion to $k$.** In particular every partial sheet can be filled to a whole sheet. This is [iff_layers and iff_pair](../../proofs/Lifts/TorusFiveArborLayersIff.lean). The earlier [full-list theorem](two-axes.md) gives the implication from right to left by restricting the resulting sheets to the original entries.

For the converse it suffices to complete one partial sheet. Write $m=p^a q^b$ with coprime factors, allowing exponents zero. With both exponents positive, two points whose first height digits differ at both primes can be chosen together. Indeed one can prescribe independent values on different first digits. Thus for every pair of points one of their first height digits agrees. This forces [one common digit for the entire sheet](../../proofs/Lifts/TorusFiveArborLayersAxis.lean). If two entries differ in the first component, they share the second, and every other entry must also share that second digit.

Say the common height digit is on the $p$ side. Branch on the first output digit of the selection at that input. For each of the $p$ possible outputs, keep the corresponding column class and remove one digit from both coordinates on that side. The partial sheet property remains. [Complete each branch separately](../../proofs/Lifts/TorusFiveArborLayersOne.lean) and restore the removed digits. Only one branch is active in each selection. On reaching a single prime power the one-factor representation theorem applies. [The proof](../../proofs/Lifts/TorusFiveArborLayersComplete.lean) also works directly for lists of pairs of local points.

### Sharp universal theorem

For a fixed $k\ge2$ and $\omega(m)\le2$, all lists of at least $mk-d$ entries that pass the compatible upper bound $k$ split into $k$ partial sheets precisely when $d+2<p+q$ for all distinct primes $p,q\mid m$. The [obstruction at equality](bell-positions.md) now forbids a partition as well.

At **any** width, the following are equivalent.

* Under these hypotheses a partition is always possible for $k=2$.
* It is always possible for every $k$.
* The width has at most two distinct prime divisors, and $d+2<p+q$ for each distinct pair.

This is [always_two and every](../../proofs/Lifts/TorusFiveArborLayersLaw.lean). When there are at least three primes, genuine full caps already give counterexamples for two sheets.

## A different route using the heights of pairs

At width $p^a q^b$ with distinct primes, suppose a list with deficit $d$ passes the compatible bound $k$. Assume any two entries selected together have different heights modulo $p^{h+1}$. Then a completion and partition exist whenever
$$
0\le h<a,\qquad d<p^{a-h}.
$$
See [spaced_repair](../../proofs/Lifts/TorusFiveArborLayersReal.lean). This allows more exceptions than the universal guarantee when many column digits remain.

Write $u,v$ for the two local rules and let $F(u,v)$ be the count still missing. Its mass, summed over all pairs of constant choices, is the deficit. When the current first modulus is $P>d$, [some choice $u_0$ fills every column on the other side](../../proofs/Lifts/TorusFiveArborLayersPivot.lean). Indeed each of the $P$ translates has nonnegative integer row mass and the masses sum to at most $d$. A row with mass zero vanishes throughout by the one-factor theorem.

Adjust $u_0$ on only one first height digit $i$. The new deficit is precisely the difference between the old and new counts contributed by that digit. All these differences are nonnegative and sum to $F$ when all digits are changed. Branch on output digit and remove one digit as above. Each subproblem has mass at most $d$ and [separation requires one fewer digit](../../proofs/Lifts/TorusFiveArborLayersDigits.lean). Repeat $h$ times.

At the last stage, within one first height digit the old count is at most one for every $v$. It may depend on $v$. Fill its complement to one on the second factor and repeat that complement across the first. The resulting list is a partial sheet. Its completion gives exactly the desired difference. [Recombining the branches](../../proofs/Lifts/TorusFiveArborLayersSolve.lean) proves the claim without any uniqueness assumption.

## Application to genuine caps

Keep $D(p,a)$ and $e_p$ from the [height-dependent test](height-pairs.md). If its hypotheses hold, $a\ge2$, and $d<p^{\max(0,a-e_p)}$, then a split and counting completion both follow. Either factor may play the role of $p$. Moreover, if there are integers $2\le s\le a-e_p$ and $2\le t\le b-e_q$, it suffices to check
$$
d<\min\{D(p,a),D(q,b),D(p,s)+D(q,t)\}.
$$
Indeed $2D(p,s)\le p^s$ and likewise for $q$. Use the side with the larger term. See [protected_split and clean_powers](../../proofs/Lifts/TorusFiveArborLayersHeight.lean).

At width **91,125**, any cap of at least **182,237** points splits when $v_3(n)\le15$. The guarantee increases to 19 missing points, or 182,231 remaining, if $v_3(n)\le14$. The first case has a [verified full-size construction](../../proofs/Lifts/TorusFiveArborCollapseExamples.lean) at $n=3^{15}5^{12}$. The [two partition statements](../../proofs/Lifts/TorusFiveArborLayersExamples.lean) do not assume any lower bound on $v_5(n)$.

All [42 statements](../../proofs/Lifts/TorusFiveArborLayersReview.lean) passed targeted Lean checks and axiom inspection. Completion restores counts and can introduce a collinear triple. The remaining period problem requires genuine caps.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
