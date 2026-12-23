# Sharp limits for missing positions at every width

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $m>0$ be the width. Take a finite list of integer points $(X_i,Y_i)$, with repetitions allowed. A tilted column is a test
$$
X_i\equiv tY_i+c\pmod m.
$$
Assume at most $k$ entries pass any such test. Hence at most $mk$ entries are present. Suppose the actual deficit $e=mk-N$ is between zero and a specified allowance $d$.

A function $u$ is compatible if $Y\equiv Y'\pmod b$ implies $u(Y)\equiv u(Y')\pmod b$ for **every** divisor $b$ of $m$. It selects the entries with $X_i\equiv u(Y_i)\pmod m$. These selections include every tilted column.

## The exact answers

**Completion** means one list of $e$ virtual entries restores the count to exactly $k$ in every compatible selection simultaneously. **Safety** means no compatible selection takes more than $k$ of the original entries. A **partial sheet** is a set of indices meeting every such selection at most once.

The following conditions are necessary and sufficient for the indicated guarantees, for **every** list with deficit at most $d$. Test every applicable column of the table.

| Guarantee | For every odd prime $p\mid m$ | If $4\mid m$ | Further condition |
|---|---|---|---|
| Completion for every $k$ | $2d<p$ | $d\le1$ | none |
| Safety for every $k$ | $2d<p$ | $d\le1$ | none |
| Completion for $k=2$ | $d\le p-2$ | $d\le1$ | none |
| Safety for $k=2$ | $d\le p-2$ | $d\le1$ | none |
| Partition into $k$ partial sheets for every $k$ | $2d<p$ | $d\le1$ | $\omega(m)\le2$ |
| Partition into two partial sheets for $k=2$ | $d\le p-2$ | $d\le1$ | $\omega(m)\le2$ |

Here $\omega(m)$ is the number of distinct prime divisors. A single factor of two adds no restriction in the table. In particular widths one and two have no restriction on the deficit. The guarantee for every $k$ can fail at a particular $k$. We do not classify each fixed $k>2$ separately.

**Uniqueness** is separate. If two completions have at most $d$ entries each, must they have the same multiplicities modulo $m$? This holds for every list exactly when $d<p$ for **all** primes dividing $m$, including two.

| Width | Largest guaranteed allowance for every $k$ | For $k=2$ | Largest allowance guaranteeing uniqueness |
|---|---:|---:|---:|
| $4$ | 1 | 1 | 1 |
| $10$ | 2 | 3 | 1 |
| $35$ | 2 | 3 | 4 |
| $101$ | 50 | 99 | 100 |
| $729$ | 1 | 1 | 2 |

The proofs are [completion](../../proofs/Lifts/TorusFiveArborFillLaw.lean), [safety](../../proofs/Lifts/TorusFiveArborFillCeiling.lean), [partial sheets](../../proofs/Lifts/TorusFiveArborFillExact.lean) and [uniqueness](../../proofs/Lifts/TorusFiveArborFillDetermine.lean). The initial [incidence bound](near-projections.md) required $d^2<p$ and did not give these classifications.

## Consequences for real caps

Every cap at width $m$ meets the tilted-column bound with $k=2$. In the two-point range of the table any such cap admits a counting completion. At widths with at most two prime factors it breaks into two partial sheets, for any height. For an exact deficit $e$ in that range leaving at least five points, this last universal splitting guarantee holds **if and only if** $\omega(m)\le2$. At larger prime counts the [five conflicting points](two-axes.md) can be retained when deleting $e$ points from an actual full cap.

More generally a cap on an $rm$ by $sn$ torus with $\gcd(rs,mn)=1$ meets the bound with $k=\tau(r,s)$ by the projection inequality. If it has $m\tau(r,s)-e$ points with $e$ in the first range, the same $e$ virtual entries explain the deficits for **all** compatible projections at once. See [the cap statements](../../proofs/Lifts/TorusFiveArborFillCaps.lean).

A virtual entry need not be a valid extra point of the cap. The sharp failures for general lists outside the table do not automatically apply to genuine caps. These results do not settle the least period at 729.

## The constructive part of the proof

### One prime at a time

For $k=2$ at width $p^a$ the [near-full splitting argument](near-parity.md) gives two partial layers whenever $d\le p-2$. In each layer two entries whose columns agree modulo $p^j$ agree in height modulo $p^{j+1}$ for $j<a$, and their columns differ modulo $p^a$. Take a vacant column in one layer and assign it the height of an entry agreeing for the largest number of column digits. If the layer is empty any height works. This maintains the required agreements. The added entry cannot share a tilted column with another member of that layer. See [nearest](../../proofs/Lifts/TorusFiveArborFillNearest.lean) and [power_two](../../proofs/Lifts/TorusFiveArborFillTwo.lean).

For an arbitrary $k$ the main new step is the [polynomial incidence bound](wronskian-bound.md). At prime width, the maxima of the cell counts in the different height rows sum to exactly $k$ when $2d<p$. For powers of the prime, repeat the [row argument](../../proofs/Lifts/TorusFiveArborWPower.lean). A first height digit $y$ receives a quota $v_y$ for all tilted columns, with $\sum v_y=k$. Some row has a deficit relative to $p^a v_y$. Choose an ordinary column digit $x$ with a deficit in this row. Subtract the fixed digits $(x,y)$ and divide both coordinates by $p$. The same bound with quota $v_y$ holds at the smaller width, still missing at most $d$ entries. [Lift one solution](../../proofs/Lifts/TorusFiveArborFillZoom.lean) and repeat.

### Combining coprime factors

Say a position is available if every tilted column through it has count strictly below its quota. Finding one available position at each deficit suffices, by [adding one and repeating](../../proofs/Lifts/TorusFiveArborFillFixed.lean).

Suppose the theorem holds at widths $r$ and $n$, with $\gcd(r,n)=1$ and $d$ below every prime dividing $n$. Keep the **same** $k$ throughout.

* Fix one tilt modulo $r$, say the ordinary columns. Within each of the $r$ slices, solve the problem modulo $n$. The total number of virtual entries across all the slices equals the original deficit. Their projections modulo $n$ account for every deficient tilted column there under the pooled quota $rk$. See [Works.marked](../../proofs/Lifts/TorusFiveArborFillMarked.lean).
* Every available position modulo $n$ under this pooled quota must occur in that list, up to congruence. Indeed for any position $P$ choose a tilt through $P$ avoiding all different positions in the list. Of the $d+1$ slopes $0,\ldots,d$, a different position rules out at most one, since any nonzero difference of those slopes is invertible modulo $n$. See [isolate](../../proofs/Lifts/TorusFiveArborFillIsolate.lean).
* Take such a position $P$ available in a deficient slice, hence available for the pooled quota. Fix an isolating tilted column through it modulo $n$. Inside that selection, solve the problem modulo $r$ to find an available position $Q$.
* For **any** tilted column modulo $r$ through $Q$, the count on our fixed isolating column is deficient. In this new slice some available position modulo $n$ belongs to that column, by completing the slice. It is also available for the pooled quota. Isolation forces it to equal $P$ modulo $n$. Thus every combination of tilted columns through $Q$ and $P$ is deficient.

The Chinese remainder theorem now supplies a single available position modulo $rn$. See [Works.product](../../proofs/Lifts/TorusFiveArborFillAssemble.lean). At width two the two possible tilts are independent. Choose one deficient position for each and solve for the point giving them. This is why a lone factor of two is harmless. It can be taken as $r$ in the preceding proof.

### From exact counts to partial sheets

At full size the [two-axis theorem](two-axes.md) splits every list with all tilted counts equal to $k$ into $k$ sheets exactly when $\omega(m)\le2$. Complete the counts, split, then delete the virtual entries. At least $k-e$ sheets lose no entry. The converse uses the earlier five-cycle obstruction at full size. The [interpolation lemma](../../proofs/Lifts/TorusFiveArborFillInterp.lean) also shows that pairwise consistency is sufficient for a common compatible selection. At each prime power use a nearest height, with a fixed tie-breaking choice on the whole set of equally close entries, then combine the local rules.

## Why the bounds stop here

* At width four use $(0,0),(1,0),(2,0),(0,1),(2,1),(1,2)$. No tilted column contains three of them. The compatible choice $X=1-Y^2$ takes three. This [kernel-checked example](../../proofs/Lifts/TorusFiveArborFillBinary.lean) has deficit two.
* At odd prime width $p\ge5$, a cap of $p+1$ points on the $p$ by $p$ plane uses more than two height rows. Select one occupied column in each row. This is compatible and breaks the limit two at deficit $p-1$. See [oval](../../proofs/Lifts/TorusFiveArborFillRows.lean). The next construction includes $p=3$ with $k=2$.
* For $p=2h+1$ take $k=h+1$. Choose $h+2$ height rows $S$ containing $1,-1$ such that $(z-1)^h=(z+1)^h$ off $S$. One obtains the omitted rows from $z=(1+w)/(1-w)$ for $w^h=1$, $w\ne1$. [The sign argument](../../proofs/Lifts/TorusFiveArborFillChoice.lean) uses $x^h=\pm1$ for nonzero $x$. Keep $(x,y)$ exactly when $x\ne0$, $y\in S$, and $y\ne x^h$. This is a quadratic-residue construction related to the [projective triangle in finite geometry](https://cage.ugent.be/~ls/max2000finalprocfilejames.pdf#page=24). It has $k(p-1)$ entries, giving deficit $k$. Every chosen row is occupied, so a compatible selection takes $k+1$. An affine choice $x=ty+c$ must skip at least one of the chosen rows. Otherwise $c+t$ and $c-t$ are nonzero and have opposite signs under the power $h$. If $t=0$ they are equal. If $t\ne0$, the row $z=-c/t$ must be outside $S$, forcing equal signs again. See [the count](../../proofs/Lifts/TorusFiveArborFillKeep.lean) and [the obstruction](../../proofs/Lifts/TorusFiveArborFillTriangle.lean).
* To pass from any failing width $m$ to $rm$, multiply both coordinates by $r$ and fill every column outside the multiples of $r$ with $k$ copies at height zero. The same number of entries is missing. [Every possible completion would induce one at the smaller width](../../proofs/Lifts/TorusFiveArborFillStrip.lean). The [failure of safety also transfers](../../proofs/Lifts/TorusFiveArborFillSafe.lean) by interpolation.
* Below every prime factor, isolating a single candidate position recovers its exact multiplicity in a completion. In the other direction, at width $rp$ the $p$ entries $(ri,0)$ and the alternative list $(ri,r)$ for $0\le i<p$ give identical tilted counts. Fill all remaining columns with one point at height zero. Either list supplies a completion, with different multiplicities.

The [first](../../proofs/Lifts/TorusFiveArborFillReview.lean) and [second](../../proofs/Lifts/TorusFiveArborFillAllReview.lean) combined checks of the named Lean results reported only the standard axioms. The work was checked incrementally.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
