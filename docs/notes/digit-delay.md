# A bound for the first varying digit at any depth

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $p$ be an odd prime. Write the least period in height of the no-three-in-line maximum at width $p^a$ as $p^{h_a}$. Use the [compatible graphs](two-digit-threshold.md) $(x,pz(x))$ on the $p^{a+s}$ by $p^n$ torus. All output digits here are digits of $z$, with the units digit numbered zero.

Suppose $a\ge2$, $s\ge1$ and the first varying output digit has index $D\ge s-1$. Suppose that digit is determined by the first $s$ input digits. The [new bound](../../proofs/Factors/TorusFiveVoteBound.lean) is
$$
\boxed{n\ \ge\ D+\min(h_a+s+1,\ h_{a+2}+2).}
$$

This implies the [previous estimate](majority.md) since $h_{a+2}\ge h_a+2$. It gives the first entry in the minimum for every $s\le h_{a+2}-h_a+1$. The argument uses the earlier results from the project, including the [finite period reduction of Henriksson](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=7).

## A consequence for all odd primes

At width $p^M$ with $M\ge2$ the lower bound is $h_M\ge2M+1$. The [consequences](../../proofs/Factors/TorusFiveVoteDelay.lean) of substituting the lower bounds for $h_a$ and $h_{a+2}$ are
$$
n\ \ge\ 2(a+s)+1+(D+1-s)-\max(s-5,0).
$$
In particular at $n=2M+1$, if $1\le D\le5$ and $M\ge D+2$, the first varying digit **cannot** be determined by the first $D$ input digits. Compatibility ensures that the first $D+1$ do determine it. Also if $0\le D\le3$ and $M\ge D+3$ at this height, then $h_{M-D-1}=2(M-D-1)+1$.

For example, consider $M=7$, and a proposed graph at height $p^{15}$. Suppose the first five digits are fixed and digit five depends only on the first five input digits. Taking $a=2,s=5,D=5$ shows that this requires $n\ge16$. The previous three-digit estimate only gave $n\ge14$ under the same prefix condition. This rules out that pattern at height $p^{15}$. The unrestricted minimum at width $p^7$ is still open here.

## 1. Two large groups cannot demand the same direction

Regard the first varying digit as a coloring of the tree of input prefixes. In a node with $p^{b+1}$ inputs left, each first-digit branch has $H=p^b$ entries. Call a color a majority in a branch if it occurs strictly more than $H/2$ times.

Suppose a color $A$ occurs in **every** branch. Any two majorities different from $A$ must be the same color. Indeed suppose branch $j$ has majority $B$ and branch $l$ has majority $C$ with $A,B,C$ distinct. Take the line joining $(j,B)$ and $(l,C)$ in the prime plane. It has nonzero slope $r$ and meets height $A$ at an index $i$ different from both. Take an input of color $A$ in branch $i$. Each majority supplies more than $H/2$ partners of weight one in the same class $(D,r)$, using the local digit index at this node. This violates the direction capacity $H$. See the [common-color lemma](../../proofs/Factors/TorusFiveVoteRay.lean).

A second rule applies if one branch is constant $C$ and another has majority $B\ne C$. The earlier [majority argument](../../proofs/Factors/TorusFivePeakCohort.lean) gives $n'\ge h_b+D'+2$ at that node, where $n'$ and $D'$ are the local height exponent and digit index. After $j$ restrictions these are $n-j$ and $D-j$. When at least three input digits of the original $s$ remain, $b\ge a+2$. Thus the second entry $n\ge h_{a+2}+D+2$ already holds. In the rest of the proof assume that entry fails.

## 2. Carrying a choice of color up the tree

At a node where the digit varies but each child is constant, either of two different child colors can start a path. Continuing a path of color $A$ from one child up to the parent is allowed if some other child has an entry different from $A$. Such an entry supplies a direction that has room inside the chosen child. The [path calculation](../../proofs/Factors/TorusFiveVoteEarn.lean) shows that a path reaching the root gives the first entry $n\ge h_a+D+s+1$. A path may start before all $s$ digits have been read. The inequality $h_{b+1}\ge h_b+1$ compensates for that. The Lean proof records the numerical implication of a path, including any additional directions supplied by its ancestors.

The key is to prove simultaneously at every varying node that at least one choice is available and that **if only $A$ is available, a different color has a majority**. At a node with only constant children the two initial choices suffice. Otherwise consider any varying child. At most one color can be blocked on the way up, since blocking $A$ means every entry of every other child has color $A$. If the child offered only that blocked color, it would have a different majority. This contradicts the second rule of Section 1. If just two input digits remain, a varying child has two initial choices anyway. Consequently each varying child passes at least one choice upward.

Suppose only $A$ is available at the parent.

* If a varying child offers another color $B$, it must be blocked. All other children are constant $B$, so $B$ has a majority since $p>2$.
* Otherwise every varying child offers only $A$, contains $A$ and has a different majority. If there is a constant child, all the majorities and all constant children agree by the second rule. If there is no constant child, apply the common-color lemma of Section 1 with $A$. Again the majorities agree.

In the last case the same color has a strict majority in every child, hence in the whole node. This proves the induction. See the [choices](../../proofs/Factors/TorusFiveVoteOffer.lean), [combination argument](../../proofs/Factors/TorusFiveVoteCombine.lean) and [recursion](../../proofs/Factors/TorusFiveVoteDepth.lean).

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
