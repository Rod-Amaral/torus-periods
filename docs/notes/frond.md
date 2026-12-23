# Concentration when only one digit value has witnesses

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Statement

Let $z$ be a feasible graph of width $3^m$ at height $3^{2m+2}$, and assume all outputs agree modulo $3^t$. Color each input by the next output digit $f$, and put $D=t+1$, $v=m-D$. Use the same witnesses as in [the split count](fringe.md). An input $x$ is a witness when for some $k\ge0$, for each nonzero direction at level $D$ there is an input congruent to $x$ modulo $3^k$ with output congruent to $z(x)$ modulo $3^{D+k}$ at which that direction reaches full capacity. At this initial node taking $k=0$ suffices whenever any $k$ works.

Suppose **at most one color has a witness**. Then at most two colors occur and there is a color $A$ with
$$
  \frac{\#\{x:f(x)=A\}}{3^m}\ \ge\
  \begin{cases}
  5/6 & v\ge4,\\
  8/9 & v\ge2\,324\,522\,933 .
  \end{cases}
$$
Every exception has the same color $B$ and is itself a witness even with $k=D$. In particular a nonconstant digit with no witnesses is impossible under the smaller threshold.

Both bounds are conditional on the witness restriction. They give no unconditional period improvement at width 729. For a general height exponent $2m+c$ the first bound needs $v\ge2$ and $h_j\ge2j+c$ at $j=v,v+1$. The second also needs the [large suffix hypothesis](../../proofs/Depth/TorusFiveArborFringeLimit.lean) with $a=v-1$. The notation $h_j$ denotes the least-period exponent at width $3^j$.

## The first estimate

Carry the conditions in [Stage](../../proofs/Depth/TorusFiveArborFringeStage.lean) down the input tree. A witness in any child lifts to its parent. At the final digit, a split there with all intermediate levels open gives witnesses at every point. It cannot occur under the assumption.

If two or more children have varying colors, every child inherits the open levels. Apply induction. Any two children with colors exceeding three quarters agree on their dominant color by [the density comparison](../../proofs/Depth/TorusFiveArborFringeUnique.lean). Combine the counts and lift the witnesses.

Otherwise two solid siblings must have the same color $A$. Every other color is confined to the remaining child. The [stronger condition](barrier.md) then persists along each exceptional path. It forbids an entirely solid node, and at the final digit yields a silent child. Minimality at width exponent $v$ makes that child supply a full direction for each sign. Lifting back gives a witness at every exception with the full depth $k=D$. This last argument works for arbitrary primes under the corresponding hypotheses. All exceptions therefore have the same color $B$. Using the two-row estimate with one solid row gives at most half a row of exceptions. The other two rows have none.

## Improving the fraction

For a point of color $B$ in a first-level row, both nonzero directions at level $D-1$ already use at least five sixths of capacity outside that row. Indeed the row varies, so each other row inherits the first estimate and has at least five sixths of color $A$. Each sign selects one of those rows. This leaves an internal budget of at most one sixth per sign, which persists under restriction.

As long as $B$ occurs in two rows, every such row varies and inherits the first estimate. Every $B$ point in it is a witness. Comparing to a point of the same color in a sibling gains one digit of agreement, compensating for the digit lost upon restriction. Follow a row maximizing the proportion of $B$. Eventually $B$ is confined to one row, since the terminal split would have witnesses of both colors. It remains to show that $B$ occupies at most one third of this unique row. Its points agree through $D-1$ digits and retain the one-sixth budget for both signs.

Here is the counting step. Partition the row into three subrows of size $U$, recording the digit at $D-1$ on the points of color $B$. The stronger condition implies every subrow has at most $2U/3$ such points by counting at the final digit. Suppose their total exceeds $U$. In any subrow with more than $U/3$ of them, some recorded value occurs more than $U/6$ times. Otherwise all three values occur, and adding the three bounds for one fixed sign gives at most $U/2$ points in the other subrows and at most $U/2$ inside. A value occurring more than $U/6$ times forces every exterior point of color $B$ to record that same value. Any dissenting point in the chosen subrow would then use both signs together to see more than $U/3$ points, which is impossible. Hence agreement survives in that subrow. Descend again.

At the final digit an excess forces two solid subrows of color $B$. They agree through $D$ digits and are both silent on the first $D$ levels. This contradicts the [deep matching estimate](concord.md). The one-third bound in the unique row gives one ninth overall.

## Verification

The 24 Lean modules from [Fix](../../proofs/Depth/TorusFiveArborFrondFix.lean) through [Width](../../proofs/Depth/TorusFiveArborFrondWidth.lean) passed incremental compilation. The [49 theorem checks](../../checks/targeted/TorusFiveArborFrondCheck.lean.txt) report [only the standard axioms](../../checks/targeted/frond-axioms.txt).
