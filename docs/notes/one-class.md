# One exceptional class at the first changing bit

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

## The rule

Suppose an integer-valued function $z$ preserves congruences modulo powers of two. At width $2^A$ and height $2^{2A-1}$, suppose $(x,2z(x))$, $0\le x<2^A$, has no three points on one toroidal line. Let $t$ be the first bit of $z$ that varies on these inputs, counting from bit zero, and assume $0\le t\le A-2$. Let $s=t+1$ and $B=A-s$.

**One of the two bit values occurs on precisely one residue class modulo $2^s$.** In particular its count is $2^B$ and the other count is $(2^s-1)2^B$. See [the theorem in Lean](../../proofs/Factors/TorusFiveSingleMain.lean). The ratio is $1:1$, $3:1$, $7:1$, $15:1$, and so on. The whole class has a second property. For an appropriate $0\le r<2^s$, there is an integer-valued congruence-preserving $w$ with
$$
z(r+2^s x)-z(r)=2^{2s}\big(w(x)-w(0)\big)
\qquad (0\le x<2^B).
$$
The points $(x,2w(x))$ have no three collinear on the $2^B$ by $2^{2B-1}$ grid. This [smaller graph theorem](../../proofs/Factors/TorusFiveSinglePeriod.lean) gives exactly the same relation between width and height.

If a period at width $3\cdot 2^A$, $A\ge4$, fails to be a multiple of $27\cdot 2^{2A}$, the [earlier reduction](binary-change.md) forces such a graph for some $1\le t\le A-2$. See [period_single](../../proofs/Factors/TorusFiveSinglePeriod.lean). These restrictions leave the existence of such graphs unresolved in general.

## Saturation passes down the tree

Use the weighted groups from [the first argument](binary-change.md). A pair has weight $2^j$ with $j=v_2(y-x)$, and belongs to group $d$ when $v_2(z(y)-z(x))=j+d$, with differences of order at least $j+A-1$ grouped together. The weight over all partners for each fixed point is $A2^{A-1}$. Each of the $A$ groups has capacity $2^{A-1}$. Hence each group fills its capacity [at every point](../../proofs/Factors/TorusFiveSingleFill.lean).

A branch fixes the input parity $i$. Use $x\mapsto 2x+i$ and divide differences of $z$ by two inside the branch. This halves the weight of each internal pair and does not change $d$. Normalize loads by the capacity at the current width. We now prove the one-class result assuming only the groups $0,\ldots,t$ have load one everywhere. At $t>0$, any partner in the opposite branch has group at least $t$. So groups $0,\ldots,t-1$ remain full inside either branch. The bit under consideration has moved to position $t-1$.

## Why the first split must be uneven

The following three observations give the induction.

1. At $t=0$, the first bit depends only on input parity, so variation gives the conclusion immediately. At $t>0$, the two parity branches cannot both be constant in bit $t$. For if their values differed, group $t$ would be filled across the branches. Inside each branch the first $t$ bits would be constant and group $t$ empty. The [prefix lemma](../../proofs/Factors/TorusFiveFallCompress.lean) would then make group zero empty, a contradiction. See [binary_needed](../../proofs/Factors/TorusFiveSingleForce.lean).

2. If one branch varies, apply induction inside it. A bit value occurs there on just one class modulo $2^t$ in the new coordinates. For the points of that class, group $t$ cannot have load strictly between zero and one everywhere within the branch. To see this, follow the class down the next $t$ levels. The opposite branch at each level has the other bit. Pairs to it therefore fill one earlier group and contribute nothing to group $t$. At the bottom all groups below $t$ are empty internally. If group $t$ is below capacity everywhere, one can [remove these levels](../../proofs/Factors/TorusFiveSinglePath.lean) successively and group $t$ is empty too. See [the descent](../../proofs/Factors/TorusFiveSingleJump.lean). If both original parity branches varied, the [contribution from the opposite branch](../../proofs/Factors/TorusFiveSingleRay.lean) in group $t$ would be strictly between zero and one at each point of the exceptional class. Since the total is one, this is impossible.

3. The other branch is therefore constant in this bit. Its value must appear at least half the time in the varying branch. Indeed, the internal load of group $t$ on the constant branch equals the fraction of that value in the varying branch, which is positive. For a common prefix of length $t$, an everywhere strictly sub-half load must vanish by [the gap lemma](../../proofs/Factors/TorusFivePeakGap.lean). Thus the less frequent value in the varying branch occurs nowhere else. In a tie, take the value opposite the constant one. See [the half bound and choice of class](../../proofs/Factors/TorusFiveSingleHalf.lean).

This proves the induction. Following the exceptional class down $s$ levels now permits removing $s$ common group levels as well as dividing out $s$ input digits. Each operation removes one output digit per level. This gives the factor $2^{2s}$ and [the smaller critical graph](../../proofs/Factors/TorusFiveSingleScale.lean).

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
