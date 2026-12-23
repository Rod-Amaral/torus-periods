# How often can a graph separate into groups?

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> For the later criterion without a decomposition assumption, see [Choosing the last digit](ternary-extension.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $p$ be any odd prime, $A\ge1$ and $c\ge0$. Use the [compatible graph criterion](two-digit-threshold.md) at width $p^A$ and height $p^{2A+c}$. The torus points are $(x,pz(x))$. For each input $x$ and $0\le j<A$, consider all pairs of distinct inputs $u,v$ in the same class as $x$ modulo $p^j$. Let
$$g_j(x)=\min_{u,v}\big(v_p(z(v)-z(u))-v_p(v-u)\big),$$
where zero has infinite valuation. The numbers are nondecreasing as the class shrinks. Let $J(x)$ count the indices $0\le j<A-1$ with $g_{j+1}(x)>g_j(x)$. Large jumps count once.

## Bounds at every odd prime

Select an input uniformly from the $p^A$ inputs. For every integer $k\ge0$,
$$
\Pr(J\ge k)\le p^{-k}\sum_{i=0}^{(p-1)c}\binom ki (p-1)^i,
\qquad \mathbb{E}J\le pc.
$$
This is the chance of at most $(p-1)c$ successes in $k$ independent trials of success probability $(p-1)/p$. The inequalities hold even though the jumps themselves need not be independent. The [binomial bound](../../proofs/Lifts/TorusFiveArborJumpFormula.lean), [mean](../../proofs/Lifts/TorusFiveArborJumpAverage.lean) and [simpler estimate](../../proofs/Lifts/TorusFiveArborJumpBound.lean) $\Pr(J\ge k)\le 2^{2(p-1)c-k}$ require no common output digits.

For example, at width 729 and height $3^{14}$, at most 633 inputs have a jump at all five steps. At least 96 inputs must keep the same minimum somewhere. This is a necessary condition at the smaller candidate height. Neither height has been excluded by this count.

## Multiple cuts with different exceptions

Take $r$ disjoint intervals $[a,b)$ of input digit indices with $0\le a<b<A$. An interval works at input $x$ if $g_b(x)>g_a(x)$. Thus some threshold $d$ works inside the class modulo $p^b$ but fails in the larger class modulo $p^a$. Both the threshold and the two points witnessing failure can depend on the input. Count the inputs where an interval fails as its exceptions.

* If the exception counts are $e_1,\ldots,e_r$, the [sum of their sizes](../../proofs/Lifts/TorusFiveArborJumpWindow.lean) is at least $(r-pc)p^A$. The sets can overlap arbitrarily.
* The binomial bound applies to the fraction of inputs passing at least $k$ intervals. If every input passes at least $k$, then $k\le(p-1)c$. For $k>(p-1)c$, the [fraction failing to reach $k$](../../proofs/Lifts/TorusFiveArborJumpMissing.lean) is at least $((p-1)/p)^k$.
* This applies to attempted [decompositions](independent-groups.md). At depth $b$, suppose every pair of the representatives $0,\ldots,p^b-1$ has gain below $d$ and the entire class of $x$ has internal gain at least $d$. Then $[b-1,b)$ works at $x$. The [formal argument](../../proofs/Lifts/TorusFiveArborJumpCuts.lean) also permits a separate threshold per successful input and cut. The estimate concerns simultaneous splits in the same graph.

## Proof

Use the [direction gaps](partial-directions.md) $W_x$ normalized by the capacity $H=p^{A-1}$. They are bounded by $q=(p-1)c+1$ at every input. Some input costs at least one unit on every nontrivial subgraph, leaving at most $(p-1)c$ units for the argument below.

When every pair gains a digit, divide one common digit out of the output. This preserves the [jump count](../../proofs/Lifts/TorusFiveArborJumpCut.lean) and cannot increase the gap budget. Repeat until the minimum gain is zero. At that point a jump occurs exactly when the selected child gains a digit on every pair. These characterizations use divisibility inequalities throughout. [The equivalence](../../proofs/Lifts/TorusFiveArborJumpEvent.lean) with counts on the original input classes avoids division by zero.

Now inspect the leading output digit.

* If it is constant, each child where a jump occurs loses at least one unit of budget. That child has no internal load at level zero and receives none from its siblings. A full direction elsewhere supplies the gap.
* If it varies, every child has a jump. A child whose digit repeats loses at least one unit. By the [finite field tangent argument](../../proofs/Factors/TorusFiveRowTangent.lean) at most one of the $p$ children has a digit that occurs just once. Hence all but at most one lose a unit.

[The local accounting](../../proofs/Lifts/TorusFiveArborJumpFunds.lean) preserves every earlier charge. For a budget of $q$ and $k$ required jumps, start with one possible outcome for $k=0$ if $q>0$, and none for $q=0$. The worst case for a jump gives the [recurrence](../../proofs/Lifts/TorusFiveArborJumpTrials.lean)
$$T(q,k+1)=T(q,k)+(p-1)T(q-1,k).$$
For a constant digit a jumping child always pays, and a nonjumping child keeps the original bound. For a varying digit sum over the at most one free and at least $p-1$ charged children. This proves the probability bound $T(q,k)/p^k$ by [induction](../../proofs/Lifts/TorusFiveArborJumpSplit.lean). Pascal's identity evaluates it. For the mean, the number of charged children at any split is at least $(p-1)/p$ times the number of jumping children. [Adding over the tree](../../proofs/Lifts/TorusFiveArborJumpMean.lean) proves the stated inequality.

[All 59 targeted axiom checks](../../proofs/Lifts/TorusFiveArborJumpReview.lean) reported only Lean's standard axioms.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
