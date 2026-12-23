# A stronger direction bound at every power of three from 27 onward

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $A\ge3$, $N=A+b+1$, $b\ge0$. Consider any compatible graph $(x,3z(x))$ with no collinear triple at width $3^A$ and height $3^N$. Put $H=3^{A-1}$.

**Theorem.** Some input $x$ has
$$
W_x\ge \frac{16}{9}H .
$$
Here $W_x$ is the [sum of direction gaps](partial-directions.md). The [Lean proof](../../proofs/Geometry/TorusFiveArborGainUniform.lean) improves the [previous bound](ternary-gaps.md) of $5H/3$ by $H/9$. This gives a necessary condition on compatible graphs. The period at 729 remains open.

## Why an equality case matters

At level $d$, direction $r$ at $x$ counts a partner $y$ with weight $3^j$ for $j=v_3(y-x)$ when
$$
z(y)-z(x)\equiv 3^dr(y-x)\pmod{3^{j+d+1}}.
$$
Write $L_x(d,r)$ for this load. Use both nonzero residues at each level $0\le d\le b$ and also zero at $d=b$. The gap is the largest load of another or the same input in the same output class modulo $3^d$, less the load at $x$. Sum the gaps to obtain $W_x$.

Restrict to a row with one fixed first input digit and remove the first input and output digits. Each direction gap in that row contributes at least three times as much to the original gap at the corresponding point. The reason is that contributions from outside the row cancel in a comparison of loads, while all internal weights get multiplied by three. Dividing out an extra common digit from a quiet graph preserves the lower bound after shifting levels. See [the comparison lemmas](../../proofs/Growth/TorusFiveSlackStep.lean).

It therefore suffices to treat 27 inputs, where the proposed bound is 16. Divide while quiet. This terminates because each division reduces the height exponent and the least possible exponent here is seven. Assume for contradiction that $W_x\le15$ everywhere in the resulting graph.

* If the first output digit varies, pick a repeated value. Its row loses an entire direction, on top of the gap inherited from that row.
* If the first digit is constant but any row is quiet, the same lower bound follows in the quiet row.

The [existing strict bound](../../proofs/Growth/TorusFiveSlackAll.lean) inside nine inputs makes both alternatives impossible. Hence each row is live, meaning some pair of inputs has the same order of difference as the outputs. The normalized gap in each row is at most $5/3$, so the same argument there forces the lowest output digit to be constant and each subrow of three to vary. See [the reductions](../../proofs/Geometry/TorusFiveArborGainBase.lean). By [the live-row comparison](../../proofs/Growth/TorusFiveRiseMatch.lean), all 27 original outputs agree modulo nine.

Now each row of nine attains gap sum at least five somewhere by the earlier theorem. At every such input the global gap sum is exactly fifteen. **Every individual gap comparison must be an equality there**, since they are all inequalities in the same direction. Denote the two global maximum loads at level two by $X,Y$. They are common across all 27 inputs by agreement modulo nine. At one of these equality inputs a global maximum equals the outside contribution plus three times the local maximum in the appropriate class. This is [Narrow.tie](../../proofs/Geometry/TorusFiveArborGainTie.lean).

## What one row can demand

Within one row write the two input digits as $j,k$. Call the second digit of this row's reduced output the color, so this is digit 2 of the original $z$, with the units digit numbered 0. For each fixed $j$, the colors over $k$ consist of a repeated color and a singleton.

The [first finite comparison](../../proofs/Geometry/TorusFiveArborGainCatalog.lean) uses these three repeated colors and three singletons. An overfull direction fails immediately. At a repeated entry there is a gap of three at level zero. If both directions at level one have a positive outside contribution from the other subrows, no contribution from its own subrow fits in either of those directions. A combined gap larger than two at level one is then impossible. The [gap estimates](../../proofs/Geometry/TorusFiveArborGainTop.lean) give an equality input at a distinguished color $c$ with one of these distributions.

| Count at $c$ | Counts at the other colors, unordered | Counts at $c$ in the three subrows, unordered |
| --- | --- | --- |
| 6 | 3, 0 | 2, 2, 2 |
| 4 | 4, 1 | 2, 1, 1 |
| 5 | 4, 0 | 2, 2, 1 |

In the last case the [earlier five-point comparison](../../proofs/Growth/TorusFiveTrioBreak.lean) supplies a gap at a later level and hence an equality input. In the first two cases every entry in a pair of the distinguished color already pays five units at levels zero and one.

Let $P,Q$ be the row's maximum loads in the two directions at level two among entries of color $c$. They are at most three. The two entries of each distinguished pair have the same next digit, since both directions in the preceding level already have an outside contribution. See [closePair](../../proofs/Geometry/TorusFiveArborGainPile.lean). Thus the counts in the last column are also the weights of the three positions when testing the next digit. A contribution from within a position is a multiple of three.

For counts six and four, the pair entries must attain the maximum in both directions. The three possible next digits in each of the three positions give [the short checks](../../proofs/Geometry/TorusFiveArborGainSeat.lean), which force $P,Q$ to be divisible by three. For count five, if both maxima were one the three positions would have to share their next digit. Then every contribution would be a multiple of three, a contradiction. See [the proof](../../proofs/Geometry/TorusFiveArborGainLimit.lean) and [the summary for a row](../../proofs/Geometry/TorusFiveArborGainSelect.lean).

## Why the three rows cannot coexist

Write $n_i(t)$ for the number of entries of color $t$ in row $i$. The contribution from outside the row at slope $r$ for an entry of color $t$ is
$$
B_i(t,r)=n_{i+1}(t+r)+n_{i-1}(t-r)
$$
using indices modulo three. Each occupied color needs $B_i(t,1)\le X$ and $B_i(t,2)\le Y$. For the distinguished color $c_i$ use the equality input to get
$$
X-B_i(c_i,1)=3P_i,\qquad Y-B_i(c_i,2)=3Q_i.
$$
These are [the exact equalities](../../proofs/Geometry/TorusFiveArborGainCross.lean). The two differences must be divisible by nine for counts six or four. For count five both are divisible by three, and they cannot both equal three.

Each row has 18 choices of counts and distinguished color. Both global maxima are between zero and nine. [The finite test](../../proofs/Geometry/TorusFiveArborGainTest.lean) and [its application](../../proofs/Geometry/TorusFiveArborGainBlock.lean) exclude every combination. This finishes the proof by integrality and restriction to 27 inputs.

An [independent JavaScript check](../../experiments/gap27.cjs) tests the local patterns and all $18^3\cdot10^2=583\,200$ final choices. Lean checks the finite comparisons internally and does not rely on that program. The new modules passed targeted checks. The final theorem reports only the three standard Lean axioms.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
