# The first changing digit at the lower bound

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $L(p^A)=p^{h_A}$ be the least period of the maximum in the no-three-in-line problem on the torus. Fix an odd prime $p$ and $A\ge2$. The [compatible graph criterion](two-digit-threshold.md) and the [lower bound](digit-delay.md) say $h_A\ge2A+1$, with equality exactly when there is a feasible graph $(x,pz(x))$ at height $p^{2A+1}$. In the graph the inputs are $0\le x<p^A$ and congruences between inputs pass to $z$. A feasible graph has no collinear triple.

## Consequences of equality

Take any such graph. Number the digits of $z$ starting at zero from the units place, before multiplying by $p$. Let $D$ be the first digit that varies. Then

* $D<A$, and there are two inputs $x,y$ with
  $$v_p(x-y)=v_p(z(x)-z(y))=D.$$
  Thus we can change output digit $D$ by changing input digit $D$ while keeping the lower digits fixed. See [first_change](../../proofs/Growth/TorusFiveRiseJoint.lean) and [full_delay](../../proofs/Growth/TorusFiveRiseTail.lean).
* If $b=A-D-1\ge2$ then $h_b=2b+1$. This [tail theorem](../../proofs/Growth/TorusFiveRiseTail.lean) removes the restriction $D\le3$ from the earlier result. For instance, $h_3=8$ at $p=5$, so $D=A-4$ is impossible for every $A\ge4$ there.
* At $p=3$, $A\ge3$ and $D=0$, two of the three input classes modulo three have a **common** output modulo $3^{A-1}$, by [ternary_pair](../../proofs/Growth/TorusFiveRiseThird.lean). This covers $2\cdot3^{A-1}$ inputs.

These necessary conditions leave the unrestricted minimum open at larger exponents.

## How the first change is located

Call a branch quiet if every pair of its inputs gains a digit of agreement. A nonquiet branch is live. When fixing a first input digit we remove one input and output digit. At the lower bound, a live graph with constant lowest output digit has only live children. This is the [no-exit theorem](metric-rigidity.md), valid also in descendants.

Consider one live child whose outputs share $d>0$ digits. In any nonzero direction at level $d$, there is an input in that child using at least half the direction capacity. Indeed the [dichotomy](../../proofs/Factors/TorusFivePeakGap.lean) says a smaller maximum would make the direction absent. By [prefix_quiet](../../proofs/Factors/TorusFiveFallCompress.lean), absence would make the child quiet. Consequently contributions from other children must use at most half the capacity in that direction, since they are the same at every anchor within this child. See [live_half](../../proofs/Growth/TorusFiveRiseMatch.lean).

If two such children each have a fixed digit through the position being compared, they must agree on it, provided they agree on the earlier digits. A difference would send an entire child into one direction as seen from the other. It would take the full capacity. Repeating the argument shows that common prefixes in all live children join into a common prefix one digit longer in the parent when the lowest output digit is fixed.

Find the shallowest node with varying lowest digit after restrictions. Its depth $t$ is less than $A$ because the graph is live. Applying the [joining argument](../../proofs/Growth/TorusFiveRisePrefix.lean) back to the root, all outputs agree through the first $t$ digits. A pair in the chosen node differs at digit $t$ on both sides. Thus $t=D$.

More generally, on any input residue class of size at least two the **same pair** can realize both the largest output distance and the largest ratio of output distance to input distance for the $p$-adic distance. This is [Below.joint](../../proofs/Growth/TorusFiveRiseJoint.lean). Divide out the extra digits while quiet, use the result for a live graph, and restore the divisions. An arbitrary initial restriction rescales both distances uniformly.

## Why the shorter width reaches its bound

Use the [earlier propagation of color choices](digit-delay.md) on the first changing digit. A step requiring a bound on the height of a smaller graph was responsible for the restriction on $D$. It compared a constant child to a strict majority in another child. At every level above the first variation the children are live. The preceding half-capacity bound shows directly that the majority must match the constant value. A different majority would use more than half the capacity with external contributions. See [same_live](../../proofs/Growth/TorusFiveRiseVote.lean).

The [induction](../../proofs/Growth/TorusFiveRisePoll.lean) therefore works to arbitrary depth. It gives [live_price](../../proofs/Growth/TorusFiveRiseTail.lean), namely $h_b+2(D+1)\le2A+1$. The opposite inequality follows from $h_b\ge2b+1$.

## The ternary case

Use the normalized sum of gaps $W_x/H$ in [partially filled directions](partial-directions.md). If this sum is strictly less than $2+1/p$ at every input in a feasible graph of width $p^m$, $m\ge2$, then all its outputs agree modulo $p^{m-2}$. Indeed at $m\ge3$ a varying first digit or a live graph with a quiet child would cost one full direction and at least $1+1/p$ more in a child. Otherwise restrict and join the live children, or remove a digit if the whole graph is quiet. In the latter case the original outputs agree modulo $p^{m-1}$. See [Shortfall.prefix and Shortfall.plus](../../proofs/Growth/TorusFiveRiseLight.lean).

At $p=3$ a varying lowest digit repeats in two branches. Each loses one full direction out of a budget of three. Both children are quiet, so their outputs agree internally modulo $3^{A-2}$ after the restriction. Their shared lowest digit and the [critical matching rule](../../proofs/Growth/TorusFiveRiseThird.lean) join these into a single residue modulo $3^{A-1}$ in the original coordinates.

Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
