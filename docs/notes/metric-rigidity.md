# Every point attains the largest slope on its ball

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Consider an odd prime $p$, width $p^A$ and height $p^N$, with $N\le 2A+1$. The [compatible graph criterion](two-digit-threshold.md) relates the least period to the existence of graphs $(x,pz(x))$ with no three points on a line, where $0\le x<p^A$ and inputs agreeing modulo any power of $p$ have outputs $z$ agreeing modulo that power. At $A\ge2$ the smallest possible exponent is at least $2A+1$. We give a necessary property of any graph fitting this bound. The [earlier period reduction](https://github.com/Rod-Amaral/torus-periods/tree/v1.4.0) builds on [Henriksson's work](https://zenodo.org/records/24969680/files/Torus-Periods.pdf).

## The result

Take any input ball $B$, meaning the inputs in one residue class modulo $p^t$ for $0\le t<A$. Write $v_p(0)=+\infty$. There is an integer $d_B\ge0$ such that
$$
\boxed{\displaystyle
\min_{y\in B,\ y\ne x}\big(v_p(z(y)-z(x))-v_p(y-x)\big)=d_B
\quad\text{for every }x\in B.}
$$
In the $p$-adic distance $|u|_p=p^{-v_p(u)}$, every point of the ball participates in a pair achieving the largest ratio of output distance to input distance on that ball.

In particular, on the whole domain for $A\ge2$ the common value is **zero**. Every input has a partner where the first differing digits of the input and output occur at exactly the same position. For instance, a proposed graph for width 81 and height 19,683 fails if even one of its 81 inputs lacks such a partner. This criterion alone does not decide existence. The [later proof](ternary-four.md) excludes every such graph.

[The formal statement](../../proofs/Factors/TorusFiveLossMetric.lean) gives $h_{A-t}+d_B\le N-t$, where $L(p^a)=p^{h_a}$. It works on every descendant, including after any allowed divisions of the outputs. A ball is obtained by $t$ restrictions fixing successive input digits. Each restriction subtracts one from both difference orders, preserving their difference.

## 1. Strict loss

Use the [direction count](missing-directions.md) with $H=p^{A-1}$, the capacity of a direction class at an anchor. A partner at input order $j$ contributes weight $p^j$. A nonzero direction $(d,r)$ records output order $j+d$ and leading ratio $r$ in the prime field. At height exponent $2A+1$ the available classes consist of the nonzero directions at levels 0 through $A$ and one last zero class. The total unused capacity at an anchor is at most $pH$.

A deficit can be detected even when no class is empty. Suppose the load at $x$ is **strictly below** that at $y$ in a nonzero direction $(d,r)$, and $z(y)\equiv z(x)\pmod {p^d}$. Then the load at $x$ is strictly below capacity. Moreover this comparison [survives](../../proofs/Factors/TorusFiveLoss.lean) both operations for restoring a larger graph.

* Restoring a divided output digit simply shifts $d$ up one.
* Restoring the other first-digit classes multiplies internal loads by $p$. External contributions are identical, since the two inputs agree modulo $p$ and their outputs now agree modulo $p^{d+1}$.

One may combine $k$ certified empty classes and a strict loss in a distinct class at the same anchor. Even if these are found in a descendant, the [resulting inequality](../../proofs/Factors/TorusFiveLossTree.lean) is
$$
2A(p-1)+k < N(p-1)+1.
$$
Thus $k=p$ is impossible.

## 2. A two-column comparison

A graph is quiet when every pair gains a digit of agreement. A nonquiet graph has a full load somewhere in every unit direction by the [slope argument](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusPencilTree.lean). A varying first output digit makes every child quiet. At a repeated value of that digit some unit class stays empty, with a full witness elsewhere.

Suppose two input digits remain and the units digit of $z$ is constant. Plot $(i,f_i(j))$, where $i,j$ are the two input digits in order and $f_i(j)$ is the next output digit. This plot keeps multiplicities. Take points in distinct columns, of different heights and multiplicities $m>m'$. Their line has nonzero slope $r$. If the total multiplicity on the line is $W$, their loads in $(1,r)$ are
$$
W-m\qquad\text{and}\qquad W-m'.
$$
Indeed, the contributions from other columns are exactly these numbers. Each is positive. No partner in the same column can contribute, since it alone would take the whole capacity $p$. So the first point has a [strict loss](../../proofs/Factors/TorusFiveLossPair.lean). Both outputs agree modulo $p$ as required.

If every column varies, such a pair exists. Within one column the multiplicities cannot all agree, since a common multiplicity would divide $p$, while the digit varies and has a repeat. Take two points of unequal multiplicity there. Choose points in two further columns, each avoiding the height of its corresponding original point. If their heights differ they give a three-edge path between the original points. If they agree, one suffices as an intermediate point. Some edge joins unequal multiplicities. See the [finite argument](../../proofs/Factors/TorusFiveLossRows.lean). The larger multiplicity also certifies an empty unit class.

This gives a [general bound](../../proofs/Factors/TorusFiveLossStrong.lean) for any feasible graph with at least two input digits. Some anchor has one certified empty class and a strict loss in another. Divide while quiet. At a varying first digit choose a repeated row, collect one empty class and use the earlier descent for another in the child. At a constant first digit with a quiet child, use one empty unit class there and descend again. If all children are nonquiet, continue within one child until only two digits remain, where the comparison applies.

## 3. Excluding a quiet child

Suppose a nonquiet node has constant first output digit and a quiet child. All $p-1$ unit classes are empty throughout that child, since the other children contribute nothing at level zero. Each has a full witness in the parent. If at least two digits remain inside the child, Section 2 adds an empty class and a strict loss, both at positive levels. This is impossible by Section 1.

If only one digit remains inside the child, its column in the plot is constant. At least one other column varies. From any point of the constant column choose a point at a different height in a varying column. Their multiplicities are $p$ and strictly less than $p$. The comparison supplies a positive but deficient class at level one. We can make this choice at an anchor with a certified empty class in the quiet child, giving distinct classes because the deficient load is positive. This [last case](../../proofs/Factors/TorusFiveLossFlat.lean) again exceeds the available capacity.

Consequently, whenever a nonquiet graph has constant first digit, **every child is nonquiet**. Start in any input ball and divide quiet outputs until the first nonquiet graph. Each division reduces the height exponent, so this stops. For any chosen anchor, keep restricting along its digits until a varying first digit occurs. The conclusion just proved guarantees success. A different first output value then provides the required partner. Restoring the divisions gives the same minimum order difference at every anchor.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
