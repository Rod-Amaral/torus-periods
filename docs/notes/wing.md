# A stationary bound for the ternary digits at width 81

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> Research history. The [complete proof at 81](ternary-four.md) supersedes the earlier open cases. The [next two powers](full-proof-status.md) have separate results.

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

A decision about one digit can force a cost several digits later. We use a single table of lower bounds at every depth, in the spirit of dynamic programming. It gives a test from just four output digits. We then use a shared direction between two groups to rule out a case that survives the test. The [least period at width 81](width-eighty-one.md) remains open at this stage.

## How to read the test

Write the input as $h+3i+9j+27k$ with digits in $\mathbb F_3$. Consider a compatible graph $(x,3z(x))$ at height $3^9$. All results here need only its [direction bounds](fuse.md). Fix $h,i$, a level $1\le d\le4$ and a residue $P$ of $z$ modulo $3^{d+2}$. Among the retained points, write $M(j,u)$ for the number of choices of $k$ with next digit $u$ relative to $P$. The three rows have six possible types. Each is the unordered triple of counts in one row, numbered in the order $000,001,002,011,003,012$. Let $R$ be the multiset of three types. There are 56 such multisets.

Let $E_r$ be the charge from outside the input group $(h,i)$ at level $d$ and slope digit $r$. This is common to all retained points. The charge $E_0$ includes partners deferred to later levels. Write $I$ for the charge deferred from the preceding level. Set $x=\lfloor(27-E_1)/9\rfloor$ and $y=\lfloor(27-E_2)/9\rfloor$ at a nonempty group. [The bounds](../../proofs/Growth/TorusFiveWingBudget.lean) are
$$
 I+9F(R)\le81+54(4-d),\qquad
 E_0+9S(R,x,y)\le81+54(3-d)\quad(d<4)
$$
where the restriction $d<4$ applies to the second inequality only.

Here is how to check the [tables](../../proofs/Growth/TorusFiveWingPrice.lean). The table entries are integers packed five bits at a time. Their validity follows from three inequalities.

* The [terminal test](envelope.md) needs at least $F(R)$ total units of free space.
* $F(R)\le x+y+S(R,x,y)$.
* For every arrangement meeting the two current nonzero slope bounds, some child has cost at least $S(R,x,y)$.

For the third check use $B(j,u,r)=M(j+1,u+r)+M(j-1,u-r)$. At a cell of size $n$ count the nonzero directions with three free units and $B=0$. A pair in the cell can separate on the next digit only if at least one such direction is available. A triple can split only if both are available. Thus take the unsplit type of $n$ and allow the split type whenever this condition permits it. The resulting bounds on $F,S$ stay valid if a permissible split does not occur. See [the local proof](../../proofs/Growth/TorusFiveWingFree.lean), [monotonicity](../../proofs/Growth/TorusFiveWingMono.lean) and [the finite check](../../proofs/Growth/TorusFiveWingTable.lean). Each choice of the next digit defines a child consisting of one column of $M$.

The proof uses induction from level four. Taking a child gives the bound on $E_0$ since that charge passes to the child. At most 54 units can leave the deferred pool in the two current directions, and retaining $x+y$ units costs $9(x+y)$ of that allowance. This proves the bound on $I$. At level two, [the four-digit version](../../proofs/Growth/TorusFiveWingSummary.lean) uses the allowed splits of the preceding array to avoid reading the fifth digit.

## When two groups compete

Suppose two different input groups $(h,i)$ and $(h,v)$ both have all nine outputs equal to $P$ modulo 81. Suppose both have deferred outside charge at least 81 after level two. Finally suppose all 54 inputs outside $h$ agree with $P$ modulo 27. [These hypotheses are inconsistent](../../proofs/Growth/TorusFiveWingCrash.lean).

1. All three next digits occur in each group and some digit occurs at least four times. This follows by [applying the bound to the children](../../proofs/Growth/TorusFiveWingCrowd.lean). Each nonzero direction at level three can receive at most 15 units from outside $h$, because an anchor sees the four points of the other group at a cost of 12. Thus at least 24 units from outside $h$ remain in direction zero.
2. In the first group [some child](../../proofs/Growth/TorusFiveWingJam.lean) has row types $1,1,2$ and outside charges $27,27,27$. At most one point of the neighboring groups at the same $h$ shares this child's output prefix. At least one such point exists because the second group uses every digit.
3. With no room left in either current direction, [the four points stay together](../../proofs/Growth/TorusFiveWingLock.lean) for one more digit with types $1,1,2$. The terminal list requires sorted free capacities at least $(0,3,3)$ or $(2,2,3)$. The deferred 27 leaves at most six units. Hence the first option holds with equality and [every positive outside charge is 27](../../proofs/Growth/TorusFiveWingConcentrate.lean).
4. Consider the direction joining the four points to the single neighboring point at the final level. The single point contributes three units, so 24 come from outside $h$. This last part is common to both groups by [the digit calculation](../../proofs/Growth/TorusFiveWingSight.lean). The single point now sees at least $24+3\cdot4=36$ units, exceeding its capacity of 27.

[Text license](../../paper/LICENSE.md) · [Code license](../../LICENSE)
