# Three groups on a projected line

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

[The earlier projection test](majority-lines.md) could rule out a projected line if two of its groups had more than $p^k$ matching members between them. Here $k$ counts the input digits discarded by projection. A new test uses all three groups. It permits triangles in the graph of pairs that fail the earlier test.

## Exact local result

Let $p$ be an odd prime, $k\ge1$ and $N=p^k$. Use integer coordinates $(u,v)$ modulo $N$. Put points in three nonempty groups of sizes $A,B,C$. Within each group, $u\bmod p$ is fixed. The three residues must be distinct. Require every graph
$$
v=tu+c\bmod N
$$
to meet the list at most twice. This restriction counts indices. Only graphs of this form are tested.

**The three sizes are possible exactly when some $0\le e<k$ satisfies**
$$
\boxed{\left\lceil A/p^e\right\rceil+
       \left\lceil B/p^e\right\rceil+
       \left\lceil C/p^e\right\rceil\le p^{k-e}+1.}
$$
This is [exact_sizes](../../proofs/Geometry/TorusFiveArborWordExact.lean). Higher digits of $u$ may vary even within a group. For sufficiency one can keep $u$ constant within each group. The statement concerns feasibility of the sizes and leaves the placement free. It does not assert that a specified placement works.

The weaker bound $A+B+C\le p^k+p^{k-1}$ follows immediately. It also has a [separate proof](../../proofs/Geometry/TorusFiveArborSumReduce.lean) using weighted counts. For $p^k=9$, the rounded test distinguishes the following [examples checked by Lean](../../proofs/Geometry/TorusFiveArborWordMaximum.lean).

| Sizes | Sum | Rounded sum after division by 3 | Possible |
|---|---:|---:|---|
| 3, 3, 3 | 9 | 3 | yes |
| 6, 3, 3 | 12 | 4 | yes |
| 5, 4, 3 | 12 | 5 | no |
| 4, 4, 4 | 12 | 6 | no |

For three equal sizes, the largest possible size per group is
$$
\begin{cases}
3^{k-1}&p=3,\\
(p^k-1)/3&p\equiv1\bmod3,\\
(p+1)p^{k-1}/3&p\equiv2\bmod3 .
\end{cases}
$$
See [Build.equal](../../proofs/Geometry/TorusFiveArborWordMaximum.lean), whose index is one less than the exponent here.

## How the geometry reduces to addition

The additive comparison is with [Eliahou, Kervaire and Plagne on optimally small sumsets in finite abelian groups](https://doi.org/10.1016/S0022-314X%2803%2900060-X). They determine the minimum size of a sum of two sets from the group order and the two sizes. When $u$ is fixed in each of the three groups, avoiding a common affine graph is a sumset problem after scaling the three vertical coordinates by units. For varying $u$, the coefficients can change from point to point. We use a digit reduction and prove the additive part in Lean starting from Mathlib's Cauchy–Davenport theorem.

First work with vectors of $k$ digits in $\mathbb F_p$, with addition coordinate by coordinate. Write $T=(-1,\ldots,-1)$. Order the vectors as base-$p$ integers, most significant digit first. If three sets avoid $x+y+z=T$, then their **initial segments of the same sizes** avoid it too.

To see this, compress all three sets on parallel affine lines in the vector space. Normalize the direction to have first nonzero coordinate one at position $i$. On each line move the occupied positions to the lowest positions, indexed by the digit at $i$. The move preserves size. Suppose a new triple sums to $T$. Its three digits at $i$ sum as ordinary integers to at least $p-1$. Thus the three lines had at least $p+2$ entries between them. Cauchy–Davenport makes it possible to choose original entries whose digits sum to $-1$ modulo $p$. Their vector sum is still $T$ because all moves are along the same normalized direction. If there is a gap below an occupied vector, compress along the line through those two positions. This strictly decreases the sum of all the numerical values. Repetition proves the claim. See [the weight argument](../../proofs/Geometry/TorusFiveArborWordMass.lean), [preservation](../../proofs/Geometry/TorusFiveArborWordAvoid.lean) and [the final reduction](../../proofs/Geometry/TorusFiveArborWordInitial.lean).

Now take the three groups of actual points. Write $\alpha,\beta,\gamma$ for their distinct residues of $u$. In the first group sort points by $(\beta-\gamma)v\bmod p$, and use the cyclic choices of coefficient in the other two. Three nonempty classes with tags summing to zero lie on a common affine graph **modulo $p$**. For representatives $t,c$ of its slope and intercept, replace $v$ by $(v-tu-c)/p$ on these classes. Any violation at the remaining $k-1$ digits would lift to a violation in the original groups. Each class contains at most $p^{k-1}$ points, since the slopes joining it to a fixed point of a different group all have the same first digit and have to be distinct. See [the slope count](../../proofs/Geometry/TorusFiveArborSumLimit.lean) and [the digit calculation](../../proofs/Geometry/TorusFiveArborSumAlign.lean).

Inductively replace each tag class by an initial segment of the remaining digit strings. Prepend the tag as the leading digit, subtracting one from the third group's tag. These three sets avoid $T$. Indeed the first digit of a violating triple would select three tags summing to zero, and its tails would contradict the induction hypothesis. Compress these three sets to initial segments again. The base case has no digits and cannot contain three points on one affine graph. See [merge](../../proofs/Geometry/TorusFiveArborWordJoin.lean) and [fit](../../proofs/Geometry/TorusFiveArborWordFit.lean).

Finally, initial segments of lengths $A,B,C$ avoid $T$ exactly when the displayed rounding inequality holds. For a triple summing to $T$, the sums of the three numerical prefixes obtained by dropping $e$ trailing digits must be at least $p^{k-e}-1$. The maximum prefixes are the floors of $(A-1)/p^e$, $(B-1)/p^e$ and $(C-1)/p^e$. Conversely, if those three maxima sum to at least $p^{k-e}-1$ at every scale, choose leading digits summing to $p-1$ within their respective limits. Subtract their contributions from the three available maxima. The same lower bounds hold on every shorter prefix, so induction constructs the desired triple. See [the arithmetic step](../../proofs/Geometry/TorusFiveArborWordQuota.lean), [construction](../../proofs/Geometry/TorusFiveArborWordWitness.lean) and [equivalence](../../proofs/Geometry/TorusFiveArborWordArithmetic.lean).

## Sharpness

Given a working exponent $e$, encode the index $i$ starting at zero by
$$
q(i)=\lfloor i/p^e\rfloor + (i\bmod p^e)p^{k-e}.
$$
This permutes the $k$ digits. Put the groups at horizontal coordinates $-1,0,1$. Use $v=q(i)$ in the outside groups and $v=(-1-q(i))/2$ modulo $p^k$ in the middle one. A common affine graph would require three codes summing to $-1$. Reducing modulo $p^{k-e}$ contradicts the rounded inequality. Within any one group the labels are distinct, so a graph cannot take two from the same group. See [the code](../../proofs/Geometry/TorusFiveArborWordCode.lean) and [the construction](../../proofs/Geometry/TorusFiveArborWordBand.lean).

## Returning to the torus

Use the [mixed decomposition setting](mixed-decomposition.md). Suppose three selected representatives $A,B,C$ are collinear after projection to width $p^a$ and height $p^{a+d}$ and in the complementary factors. Assume the three height differences have the same finite $p$-adic order and that the pair $A,B$ satisfies the gap condition at $d$. Take all copies of each representative matching its column modulo $p^a$ and its actual height modulo $p^{a+d}$. Within each group let the complementary projection be constant.

For a copy $P$ choose coordinates $u,v$ with
$$
Y_P-Y_A\equiv u(Y_B-Y_A)\pmod {p^n},\qquad
X_P-X_A=u(X_B-X_A)+p^a v,
$$
where $p^n$ is the original local height. The gap condition lets one solve the first equation without losing the horizontal congruence. The three groups have mutually different values of $u\bmod p$ by the equal orders of the height differences. A common affine graph for any three copies modulo $p^k$ would now give a line in the original torus with direction
$$
(X_B-X_A+p^a t,\ Y_B-Y_A).
$$
Hence their counts must pass the rounded test. See [coordinates](../../proofs/Geometry/TorusFiveArborSumPlace.lean), [line lifting](../../proofs/Geometry/TorusFiveArborSumCombine.lean) and [the rounded bound for actual copies](../../proofs/Geometry/TorusFiveArborWordLine.lean).

In the [prime-power test](majority-lines.md), retain the separation condition and require failing pairs to cross first input digits. Allow a triangle of failing pairs if the three matching counts at the relevant gain fail the rounding inequality **at every scale**. More precisely, for each ordered triple $x,y,z$ with all pairs failing, one may use any $h$ between the gain of $x,y$ and the cutoff $D-1$ and test $m_x(h),m_y(h),m_z(h)$. The [local projection theorem](../../proofs/Geometry/TorusFiveArborWordApply.lean) and [mixed-width theorem](../../proofs/Geometry/TorusFiveArborWordPeriod.lean) then apply. At three, if every group has strictly more than a third matching through the cutoff, only the pairs within one first-digit class still need checking. [The 21-point example](../../proofs/Geometry/TorusFiveArborSumStrict.lean) on the $49$ by $16\,807$ torus passes the new projection rule and fails the earlier pair rule for the same representatives. It uses three groups of seven with three matches each. It is an example of projection, without a claim of optimality for that torus.

For the smaller candidate at width 729, group the inputs as $x+81t$ with $0\le t<9$. Suppose the selected $w(x)$ have pair gains less than five and at least four values in each group match $w(x)$ modulo $3^8$. Then **two groups with the same first input digit have at most nine matches between them**, so their counts are four and four or four and five. Otherwise projection would give a forbidden block of width 81 and height $3^9$. This [necessary condition](../../proofs/Geometry/TorusFiveArborWord729.lean) does not determine the period at 729.

The local formula is exact for the three sizes in the affine graph problem. Simultaneous realizability of many overlapping triples, with a prescribed earlier torus and all its line conditions, remains open. The [combined review](../../proofs/Geometry/TorusFiveArborWordReview.lean) covers 35 statements after targeted Lean checks.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
