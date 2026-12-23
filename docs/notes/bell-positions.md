# Four selections certify the first failure of completion

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

At distinct primes $p,q$, there is a list of $kpq-(p+q-2)$ entries passing every compatible test with bound $k\ge2$ that admits **no** common count completion. This remains true, with the same deficit, at every multiple of $pq$. Together with [the construction below the threshold](repair-criterion.md), this gives the exact answer for compatible lists at all widths.

The idea of comparing several jointly prescribed outcomes was inspired by [Clauser, Horne, Shimony and Holt on Bell inequalities](https://doi.org/10.1103/PhysRevLett.23.880). The inequality below follows directly by covering point events. It uses no physical assumptions.

At two prime powers the [completion equivalence](partial-sheets.md) shows that the examples also forbid a partition into $k$ partial sheets.

## The missing counts

Use independent selections $u$ on $p$ and $v$ on $q$. Write $x,y$ for the indicators of $u(0)=0,u(1)=0$ modulo $p$ and $i,s$ for those of $v(0)=0,v(1)=0$ modulo $q$. Put
$$
D=i+xs-xi+y-ys-yi.
$$
For $(x,y)=(0,0),(1,0),(0,1),(1,1)$ its values are respectively $i,s,1-s,1-i$. It is always zero or one. Over the $pq$ pairs of constant selections it sums to $p+q-2$, as checked in [the score calculation](../../proofs/Lifts/TorusFiveArborBellScore.lean).

A list can have exactly $k-D$ hits on every selection. Indeed,
$$
2-D=(1-i)+xi+yi+(1-x)s+(1-y)(1-s).
$$
A complement such as $1-x$ is the list of all nonzero columns at height zero. A product of terms on different factors is a list of pairs joined by the Chinese remainder theorem. Add $k-2$ full rows. This gives [the representation](../../proofs/Lifts/TorusFiveArborBellReal.lean) and [the list](../../proofs/Lifts/TorusFiveArborBellBoard.lean).

## Why the holes cannot be filled

Write $ab$ for the selection returning $a$ on height zero modulo the prime and $b$ everywhere else. Here $a,b$ are the outputs themselves. For any hit count $G$ of a list with nonnegative multiplicities,
$$
G(11,00)\le G(11,10)+G(01,01)+G(10,00).
$$
Every point counted on the left survives the first choice on the right if its $q$-height is nonzero. Otherwise it survives the second choice if its $p$-height is nonzero, and the third if both heights vanish. Yet $D$ gives $1\le0$. Thus the holes cannot be represented by one list of additional positions. See [the four evaluations](../../proofs/Lifts/TorusFiveArborBellCover.lean).

## Repeated prime factors and extra primes

For any positive integer $r$ multiply both coordinates by $r$ and work at width $rpq$. Fill each column not divisible by $r$ with $k$ entries at height zero. [Compatibility is preserved](../../proofs/Lifts/TorusFiveArborBellUp.lean). A choice taking a filler can take no scaled point. For a choice taking scaled points, the selected collection scales back to a jointly selectable collection on $pq$.

In any completion the intercept $X-tY$ of a new point must be divisible by $r$ for every slope $t$, since all other intercepts are already full. The slopes zero and one force $r$ to divide both coordinates. [Dividing out $r$](../../proofs/Lifts/TorusFiveArborBellDown.lean) therefore yields a completion at width $pq$, a contradiction.

[The final equivalence](../../proofs/Lifts/TorusFiveArborBellFinal.lean) and [27 axiom checks](../../proofs/Lifts/TorusFiveArborBellReview.lean) passed locally. This example allows repetitions. It gives sharpness for lists, leaving the optimal bound for genuine mixed-width caps as a separate problem.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
