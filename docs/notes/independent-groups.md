# Decomposing a graph with many exceptional groups

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> For the later criterion without a decomposition assumption, see [Choosing the last digit](ternary-extension.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

A feasible graph on $p^m$ by $p^n$ consists of points $(x,pz(x))$ with no three collinear, where $0\le x<p^m$ and $z$ respects agreement modulo every power of $p$. As in [the earlier splitting theorem](reverse-blocks.md), the gain of a pair is
$$
v_p(z(v)-z(u))-v_p(v-u),
$$
with infinite gain allowed for equal outputs. Fix $m=a+k$ with $a,k>0$. Group $x$ is the class of inputs equal to $x$ modulo $p^a$, for $0\le x<p^a$. Let $c_x$ be the minimum gain of any two different members of that group. For odd primes each $c_x$ is finite and
$$
a+c_x+h_k\le n,\qquad L(p^k)=p^{h_k}
$$
by the [single-group lower bound](../../proofs/Geometry/TorusFiveArborLocalTail.lean).

The [simultaneous count](jump-distribution.md) bounds how many cuts can work in the same graph while allowing different exceptional groups at each cut.

## Main result

Previously we needed almost every group to reach the same threshold. Now **each group may use its own threshold and choose its own representative**. Here is the test at an odd prime.

* For each group $x$, look for one input $u$ in that group.
* For every other group $y$ with $c_y\ge c_x$, set $j=v_p(y-x)$. Require
$$
z(u)\not\equiv z(y)\pmod {p^{j+c_y}}.
$$
* The same $u$ must work against all these $y$. Each group makes this choice independently.

If every group succeeds, the selected points give a repeatable prefix. More precisely, with $D=n-a-h_k$, the representatives' outputs define a feasible graph on $p^a$ by $p^{a+D}$ with every pair gaining strictly less than $D$. There exists a feasible graph at the original width and height in which all gains within groups are at least $D$ and all gains across groups are below $D$. The new graph can differ from the original one.

Conversely, an ordinary split at any threshold passes the independent test. Thus for fixed $p,a,k,n$, [existence with the new condition is equivalent to existence with a clean split](../../proofs/Geometry/TorusFiveArborChoiceLaw.lean). This does not classify graphs that fail the test. The projection part [works at any prime](../../proofs/Geometry/TorusFiveArborChoiceProject.lean) with any positive bound $D$ on the thresholds used for comparisons.

## Proof

First take the original representatives $0,\ldots,p^a-1$. The [pairwise criterion](../../proofs/Geometry/TorusFiveArborPairCut.lean) just requires the gain between representatives $x,y$ to be less than $\max(c_x,c_y)$. Suppose their projection contains a collinear triple. Keep a member with smallest $c_x$ as the anchor. The other two members can each move far enough to lift the projected line, [using their respective thresholds independently](../../proofs/Geometry/TorusFiveArborPairProject.lean). A triple in the original graph would follow. Taking the largest necessary threshold yields the [cost bound](../../proofs/Geometry/TorusFiveArborPairPrice.lean) and allows a [clean reconstruction](../../proofs/Geometry/TorusFiveArborPairLaw.lean).

Now change the representatives. If $v$ is chosen in group $y$, then $z(v)\equiv z(y)\bmod p^{a+c_y}$. Since $j<a$, the test against the more stable group is unchanged. This is the [independence step](../../proofs/Geometry/TorusFiveArborChoiceMove.lean). The chosen outputs still respect agreement modulo powers of $p$, as shown in [Choices.pick](../../proofs/Geometry/TorusFiveArborChoicePick.lean). Hold the chosen anchor fixed in the original graph. The lifting argument again corrects the other two points independently. The [resulting projection](../../proofs/Geometry/TorusFiveArborChoiceProject.lean) has no collinear triple. The height bound follows from the cost of the tail in each group. Conversely an ordinary split passes by taking $u=x$.

## What this says at width 729

Consider a feasible graph at $p=3,m=6,n=14$. For [every cut after one through four digits](../../proofs/Geometry/TorusFiveArborChoice729.lean) at least one group must fail for every possible choice of its representative.

At the remaining cut, there are 243 triples $x,x+243,x+486$. Each has $0\le c_x\le7$. By the [last-digit direction law](../../proofs/Geometry/TorusFiveArborPairClear.lean), an outside pair cannot gain exactly $c_y$ when comparing to group $y$. A group with $c_y=7$ cannot obstruct any choice. Thus a candidate $u$ in group $x$ is rejected exactly when there is a $y\ne x$ with
$$
c_x\le c_y<7,\qquad z(u)\equiv z(y)\pmod {3^{j+c_y+1}},\quad j=v_3(y-x).
$$
This is [reject_iff](../../proofs/Geometry/TorusFiveArborChoiceReject.lean). The test takes at most $3\cdot243$ candidate checks, each against at most 242 other groups. It applies to a given graph. Finding a feasible graph is still open.

[The existence of a graph passing this test](../../proofs/Geometry/TorusFiveArborChoice729.lean) is equivalent to the existence of a feasible width-243 graph at exponent 12 with a final direction missing. This would give $L(729)=4\,782\,969$ and $h_{5t+k}\le12t+h_k$ for every $k\ge1,t\ge0$. Proving that every graph fails the test would leave the possibility of a feasible graph with no such decomposition.

There is also a [simple sufficient test](../../proofs/Geometry/TorusFiveArborPairLast.lean) for a one-digit tail at odd primes. If the gains among the original representatives are below $D$ and all but one group have $c_x\ge D-1$, the pairwise test passes. In particular at 729 this allows any number of groups with $c_x=6$, provided no representative pair gains seven or more and at most one group has $c_x<6$.

## A family that needs the freedom to choose

For **every odd prime** there is a [Lean-verified example](../../proofs/Geometry/TorusFiveArborExampleAll.lean) at width $p^2$ and exponent seven. All $p$ groups are exceptional relative to the final threshold four. No threshold passes the earlier one-exception test, and even the pairwise condition with the original representatives fails.

Take a nonsquare $\delta$ modulo $p$ and write $s(i)$ for the least nonnegative residue of $i^2$. With $0\le i,t<p$ set
$$
z(i+pt)=s(i)+
\begin{cases}
p^2 s(t)&2i\le p,\\
p^4(s(t)-\delta)&2i>p.
\end{cases}
$$
All three points in one group, or in three different groups, reduce to a parabola over the field. For a triple in exactly two groups, [the gain across groups is even](../../proofs/Geometry/TorusFiveArborExampleOrder.lean), one of $0,2,4$. A [collinear triple would force that same gain inside a group](../../proofs/Geometry/TorusFiveArborExampleMixed.lean). Inside it is one, three or infinite. This proves [feasibility](../../proofs/Geometry/TorusFiveArborExampleValid.lean).

The two groups $1,p-1$ have internal minima one and three. Their original representatives agree in output through four digits. Choosing $t=1$ throughout [passes the independent test](../../proofs/Geometry/TorusFiveArborExampleChoose.lean). The example demonstrates a strict improvement in which graphs the test can decompose. The least period for prime squares was already known.

The [conflict graph theorem](conflict-pairs.md) allows even some pairs that fail this test. The [mixed-width theorem](mixed-decomposition.md) incorporates other prime factors.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
