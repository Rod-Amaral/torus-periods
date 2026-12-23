# Vanishing variation at the first changed digit

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Let $p$ be any odd prime, $m=t+1+k$ with $k\ge1$, and $c\ge0$. Use the [compatible graph criterion](https://github.com/Rod-Amaral/torus-periods/blob/v1.5.0/docs/notes/two-digit-threshold.md) at width $p^m$ and height $p^{2m+c}$. Write the graph points as $(x,pz(x))$. Suppose $z$ is constant modulo $p^t$.

Call a class of inputs modulo $p^t$ split if digit $t$ of $z$ takes more than one value inside the class. Digits are numbered from zero. Let $B$ be the number of split classes. The estimates below only count changes *within* classes. A digit can differ between two classes that are both constant internally.

## A bound independent of the number of remaining digits

Define
$$M=p+(t+1)(p-1),\qquad E_p(c)=\sum_{j=0}^c p^j\left(p+2+(c-j)(p-1)\right).$$

Then [moving_share](../../proofs/Depth/TorusFiveArborBarrierRate.lean) gives
$$\frac{B}{p^t}\le\frac{p^2 E_p(c)}{M}.$$
This removes the additive $1/p^2$ in the [previous estimate](energy.md). At fixed $p,c$ the fraction tends to zero as $t$ grows, uniformly in $k$. In particular if at least one class in $b$ splits on average, with $b$ any positive integer, then
$$(p-1)M<b p^2(p+3)p^{c+1}.$$
Thus any fixed positive proportion forces at least logarithmic growth of $c$.

Write $L(p^v)=p^{h_v}$. When $h_k\ge 2k+c$ we have the sharper bound
$$\frac{B}{p^t}\le\frac{p^2(p+2+c(p-1))}{M}.$$
At $p=3$, $c=2$ and $k\ge4$ this is $81/(2t+5)$. For instance it is below one percent for $t\ge4048$. The estimates leave the two possibilities at 729 open.

## Why the additive term disappears

Put $D=t+1$. A class modulo $p^D$ is eligible when on every internal pair the output gains $D$ digits over the input. In symbols, for $j\ge D$, input agreement modulo $p^j$ implies output agreement modulo $p^{j+D}$. The previous energy count bounds the number of eligible classes. The new [charging theorem](../../proofs/Depth/TorusFiveArborBarrierCount.lean) says there are at least $B$ of them. This comparison holds at **every feasible height**.

There is also a local statement. At height exponent $n\le h_{k+1}+2t$, take any two inputs in a split class with different output digits at $t$. At least one of the two inputs belongs to an eligible class. This is [price_pair](../../proofs/Depth/TorusFiveArborBarrierMove.lean). Here it matters that all outputs agree through the preceding $t$ digits. In general the charging theorem need not use a class underneath the split it pays for.

## Proof of the comparison

Follow the input digits shared by two inputs of different colors, where color means the digit of $z$ at $t$. After $j$ shared digits are fixed remove $j$ input and output digits. The color is now at position $s=t-j$. Use [direction loads](https://github.com/Rod-Amaral/torus-periods/blob/v1.5.0/docs/notes/every-direction.md), normalized so capacity equals one.

For a color, track the following properties in the current node.

* For each level $s<d<D$ some nonzero direction at $d$ is below capacity throughout this color. Call these levels open for the color.
* In the stronger condition they are open and, at some such $d$, all points of that color have outputs equal modulo $p^d$ and receive zero load in **every** nonzero direction at $d$.

At the root both chosen colors have the open property. If some sibling has a different color from the one being tracked, it contributes a positive load in one fixed direction at level $s$ for every point of the tracked color. Thus $s$ becomes open on restriction. Earlier open levels persist. If no sibling contains this color at all, the siblings together contribute $p-1$ units in $p-1$ directions. They use the full capacity of every direction. This gives the [stronger condition](../../proofs/Depth/TorusFiveArborBarrierShut.lean) in the child. In particular, if either of the two original colors would fail to pass, all sibling points have that color and the other color passes in the stronger condition.

To [maintain the stronger condition](../../proofs/Depth/TorusFiveArborBarrierPass.lean), suppose the color occurs in another child. Comparing each of its points in the chosen child to a single such outside point forces agreement through one more digit. A difference at the next digit would use one of the absent directions. This argument uses all nonzero directions, so a single outside point suffices. If the color occurs nowhere outside, we obtain the stronger condition afresh at $s$.

There is one apparent obstacle. Every sibling could be solid in the color that already has the stronger condition. Transfer the zero loads and the agreement to a solid sibling, using a point of the chosen child for comparison. An absent direction with a common prefix forces silence through that level. Openness at each higher level then gives silence all the way through $D-1$ by successive divisions. Thus a sibling already gains $D$ digits on every pair. See [Locked.out](../../proofs/Depth/TorusFiveArborBarrierStep.lean). When this is impossible, the argument reaches the last shared input digit and [one color gives an eligible class](../../proofs/Depth/TorusFiveArborBarrierPair.lean).

To count without a height condition, stop at a node if even one child gains $D$ digits internally. At depth $j<t$ there are $p^{t-j}$ possible splits below the node and that child supplies $p^{D-j-1}=p^{t-j}$ eligible classes. Otherwise descend in every branch and add the counts. No class is counted twice. For the local statement, such an early stop is impossible by the height bound after fixing $t$ input digits and dividing out $D$ more output digits.

The [check file](../../checks/targeted/TorusFiveArborBarrierCheck.lean.txt) lists 23 theorems. Their [incremental axiom checks](../../checks/targeted/barrier-axioms.txt) report only Lean's standard axioms.
