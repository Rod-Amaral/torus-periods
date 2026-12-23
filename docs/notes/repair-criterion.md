# When one list restores every count

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Fix a width $m>0$ and target count $k$. A list of $N$ integer points, possibly with repetitions, passes the compatible tests if at most $k$ entries satisfy $X=u(Y)\pmod m$ for each congruence-preserving $u$. This means that agreement modulo any divisor of $m$ is preserved. A completion adds a single list of $mk-N$ virtual points so every such count becomes exactly $k$. It suffices to attain equality for ordinary tilted columns by [the nonlinear counting theorem](nonlinear-projections.md).

**For $k\ge2$ every passing list with at most $d$ missing entries has a completion if and only if**
$$
d+2<p+q\quad\text{for all distinct prime divisors }p,q\mid m.
$$
Only the smallest two distinct primes need to be tested. For a prime power, there is no restriction on the deficit. The forward construction also works for $k=0,1$. See [sufficiency](../../proofs/Lifts/TorusFiveArborRectAll.lean) and [the sharpness theorem](../../proofs/Lifts/TorusFiveArborBellFinal.lean). A [four-test obstruction](bell-positions.md) proves necessity for $k\ge2$.

This criterion starts with **every compatible test**. Starting with just affine tests is a [different problem](missing-positions.md) with a smaller guaranteed range.

An [extension to partitions](partial-sheets.md) proves the exact same threshold for $k$ partial sheets at widths with at most two prime factors.

## Application to actual caps

Assume a cap of at least $2m-d$ points at any positive height. Impose the displayed pair condition, and also $d<p^{\lfloor a/2\rfloor}+p^{\lceil a/2\rceil}-2$ for every maximal prime power $p^a$ in $m$ except $2$. By the [two-factor counting argument](crossing-cost.md), the compatible tests pass for $k=2$. Hence one list restores every count. A split into two partial sheets is guaranteed for **all** such caps exactly when $m$ has at most two distinct prime factors. A partial sheet meets each tilted column at most once. This follows from the [full-list classification](two-axes.md) after completion, together with the counterexample at full size for three or more primes. See [all_widths](../../proofs/Lifts/TorusFiveArborRectGenuine.lean).

| Width | Permitted deficit | Minimum size | Guaranteed conclusions |
|---:|---:|---:|---|
| $675=3^3 5^2$ | 5 | 1,345 | Completion and split |
| $4\,725=3^3 5^2 7$ | 5 | 9,445 | Completion |
| $3\,628\,411=19^3 23^2$ | 39 | 7,256,783 | Completion and split |

The [two-factor examples](../../proofs/Lifts/TorusFiveArborRectPowers.lean) improve the previous guaranteed deficits of 4 and 22. Sharpness for arbitrary lists leaves the corresponding question for mixed-width caps open. A virtual point can introduce a collinear triple.

## A stronger statement for integer combinations

For a point $A$ let $h_A(u)$ be the indicator that the selection $u$ takes $A$. Consider a signed integer combination $F$ of these indicators. Define its mass as the sum of its values on the $m$ constant selections. A single indicator has mass one.

We prove that if $F$ is everywhere nonnegative with mass at most $d$ in the stated pair range, it is a sum of point indicators with **nonnegative integer coefficients**. To obtain the completion, use $F=k-\sum h_A$ for the original list. Its mass is exactly the deficit. The constant one is a full row of indicators.

### Separating a prime power

Take the largest prime $p$ of $m$ and write $m=Pn$ with $P=p^a$ its maximal power. By [Chinese remaindering](../../proofs/Lifts/TorusFiveArborRectCRT.lean), an indicator becomes a product of an indicator in a selection $u$ on $P$ and an indicator in a selection $v$ on $n$. The choices are independent. If $n>1$, let $q$ be its smallest prime divisor.

Choose $u_0$ minimizing the row mass $R(u)=\sum_{b<n}F(u,\text{constant }b)$. For any $u$, the $P$ translates of $u$ have row masses summing to the mass of $F$. Thus every slice $F(u,\cdot)$ has mass at most $d$ and admits a nonnegative representation by induction on $n$. Also $R(u_0)\le1$, since $d+2<p+q$ and $q\le p$.

We may modify $u_0$ independently on each height digit $Y\bmod p$. The changes in $F$ add, because each point reads just one such digit. **At most one digit can have a change that decreases the value somewhere.** To see this, the case $R(u_0)=0$ is immediate. Otherwise $F(u_0,v)=h_B(v)$ for one point $B$. Two changes on different digits give slices $G,H$, with
$$
G+H=h_B+F(u_{\rm both},\cdot)\ge h_B.
$$
The other $P-1$ translates of the combined change cost at least one each. Consequently the sum of the masses of $G,H$ is at most $d-P+2<q$. Among slopes $0,\ldots,q-1$ through $B$, each point incongruent to $B$ in at least one coordinate can block at most one slope. Differences of these slopes are units modulo $n$. One slope therefore isolates $B$. A nonnegative representation of $G$ or $H$ must include $B$ up to congruence, so that slice dominates $h_B$ everywhere. See [isolation](../../proofs/Lifts/TorusFiveArborRectToken.lean) and [the mass estimate](../../proofs/Lifts/TorusFiveArborRectBest.lean).

### Removing a digit

Give the whole baseline $F(u_0,\cdot)$ to the possibly decreasing digit, choosing any digit if none can decrease. Each other digit contributes just its change. These pieces are all nonnegative and [sum to the original function](../../proofs/Lifts/TorusFiveArborRectAnchor.lean). If $n=1$, the values are scalars and the minimizing choice works without any mass bound.

Within a height digit $i$ and a fixed first output digit $c$, the remaining rule is an arbitrary compatible selection on $P/p$. Each piece still has a signed representation. [Its mass is at most the initial mass](../../proofs/Lifts/TorusFiveArborRectBranch.lean), by comparison with the distinct constant columns $c+px$. Apply induction at $P/p$, then [restore the first digits](../../proofs/Lifts/TorusFiveArborRectRaise.lean). The [iteration](../../proofs/Lifts/TorusFiveArborRectExtend.lean) and [outer induction](../../proofs/Lifts/TorusFiveArborRectAll.lean) work for any number of factors.

[105 declarations](../../proofs/Lifts/TorusFiveArborRectReview.lean) passed targeted Lean checks and axiom inspection.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
