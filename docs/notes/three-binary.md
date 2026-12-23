# The exact power of two for three times a power of two

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the maximum size of a set with no three on an integer line reduced to the torus of width $m$ and height $n$. Let $L(m)$ be its least positive period in $n$. Write $v_p$ for the exponent of $p$ in a nonzero integer.

## Result

Let $N=2^A$, $A\ge1$. The [period theorem](../../proofs/Factors/TorusFiveAxlePeriod.lean) gives
$$
\boxed{v_2(L(3N))=2A,\qquad 27N^2\mid L(3N).}
$$
In fact every period is divisible by $27N^2$. The new geometric obstruction is
$$
\tau(3N,9N^2/2)<6N.
$$
At width 96 the least period is thus an odd multiple of 27,648. This leaves the exponent of three to determine. Widths 6, 12, 24 and 48 had already been settled as far as the two-adic exponent is concerned. For the width-six period see Henriksson, [Theorem 8](https://zenodo.org/records/24969680/files/Torus-Periods.pdf).

The finite period method uses Henriksson's Lemma 3, Theorem 4 and Corollary 6. Our [earlier construction](../../proofs/Factors/TorusFiveBinaryFamily.lean) supplies the upper bound $2A$ on the exponent of two. By [the reduction to a binary graph](binary-change.md) and [the period argument](../../proofs/Factors/TorusFiveBinaryLower.lean), for $A\ge4$ it suffices to prove the following statement.

## A rigidity theorem for binary graphs

Let $z$ be an integer function on the columns $0,\ldots,N-1$ that preserves congruences modulo every power of two. Suppose the points $(x,2z(x))$ on the $N$ by $N^2/2$ torus contain no collinear triple. For $A\ge4$, **the parity of $z(x)$ distinguishes the two parities of $x$**. See [first_changes](../../proofs/Factors/TorusFiveAxleForce.lean).

Here is the proof. At an anchor $x$, a partner $y$ with $v_2(y-x)=j$ contributes weight $2^j$ to group $d$ if $v_2(z(y)-z(x))=j+d$. For $b$ input bits let $L_d(x)$ denote this weight sum, with capacity $2^{b-1}$. These weights count possible odd slopes in
$$
z(y)-z(x)\equiv 2^d T(y-x)\pmod {2^{b+d}},\qquad 0\le T<2^b.
$$
For each fixed $d,T$ at most one partner is possible by the line test. The [capacity argument](../../proofs/Factors/TorusFiveSingleFill.lean) gives equality for every $d\le A-2$ at the original height. Restricting to either parity and dividing both coordinate differences by two gives a child graph. The original load is the sum of the contribution from the opposite parity and twice the child load.

Suppose $z$ has constant parity. By the [shear argument](binary-shear.md), its first varying bit $t$ satisfies $1\le t\le A-3$. By the [one-class theorem](one-class.md), one value of that bit occupies just one class modulo $2^{t+1}$. Follow that class down $t-1$ child steps. At each step and at each anchor outside this class in the retained child, the other child agrees with the anchor through the first varying bit. Hence there are no contributions from across that split at $d=0,1,2$. These three loads stay full for all such anchors. The [descent](../../proofs/Factors/TorusFiveAxleForce.lean) needs only these anchors.

There are now $a+3$ input bits, where $a=A-t-2$. The first varying bit is bit 1. Its exceptional value occupies one quarter $D$ of the columns, a single class modulo four. Denote the other quarter of the same parity by $S$, and the whole opposite parity by $O$. On each of $D,S$ the output is fixed modulo eight. Indeed on their common parent the output parity varies after rescaling, and the next digit must be constant within each child by the no-three constraint. See [the two quarters](../../proofs/Factors/TorusFiveAxleSource.lean).

## What the opposite half must do

Use child coordinates on $O$, with output $w$ defined by dividing height differences in $z$ by two. Its capacity is $C=2^{a+1}$. Write $X$ for the original column of an anchor $x$ in $O$ and $D_0$ for one representative of $D$. Define the odd residue
$$
u(x)=\frac{z(D_0)-z(X)}2(D_0-X)\pmod4.
$$

1. The output $w$ is constant modulo two. The load $L_1(x)$ is $C/2$ everywhere because the $C$ partners in $D$ contribute to group 1 across the split and those in $S$ do not.
2. **No partner in group 1 can use a slope $T\equiv u(x)\pmod4$.** All $C$ partners in $D$ give exactly this residue, since every odd number is its own inverse modulo four. They have distinct slopes, and this exhausts the residue class among the $4C$ slopes of the parent. See [the residue calculation](../../proofs/Factors/TorusFiveAxleTarget.lean) and [exhaustion](../../proofs/Factors/TorusFiveAxleJoined.lean).
3. For $x,y$ of the same parity, $u(x)=u(y)$ modulo four exactly when $w(x)=w(y)$ modulo four. At group 2 only $S$ can contribute across the split. Its contribution is zero or $C$ according as its output does or does not agree with $z(X)$ modulo eight. Thus [the two counts](../../proofs/Factors/TorusFiveAxleBalance.lean) imply
$$
L_2(x)\equiv L_2(y)\pmod C\quad\Longleftrightarrow\quad u(x)\equiv u(y)\pmod4.
$$

## The contradiction

The following argument needs only the conditions in [Lock](../../proofs/Factors/TorusFiveAxleConflict.lean). If $w$ is constant modulo four, pass to either child. There are no group-1 contributions across the split. For group 2, the opposite side either has constant output modulo eight, or is evenly split between the two possible residues modulo eight. In the latter case the [half-load argument](../../proofs/Factors/TorusFiveAxleDelay.lean) forces both its children to vary at the first opportunity. Thus the across-split count is constant modulo the capacity. The forbidden residue is constant on the retained side. All the required properties [pass to the child](../../proofs/Factors/TorusFiveAxleDown.lean). This cannot continue through a graph with just two input bits, where the group-1 load would have to be both one and even.

Otherwise $w$ varies modulo four. Both parity children must vary at that bit, and each class modulo four has fixed output modulo eight. For $x=0,2$ put
$$
c(x)=\#\{y\in\{1,3\}:w(y)-w(x)\equiv4\pmod8\}.
$$
Each count is zero or one. Contributions to group 2 from the anchor's own quarter are multiples of the capacity by [the internal count](../../proofs/Factors/TorusFiveAxleInside.lean). The other quarter of the same parity contributes zero. The opposite parity contributes $C c(x)/2$. Hence $c(0)=c(2)$ exactly when $u(0)=u(2)$ modulo four.

But for every $x=0,2$ and $y=1,3$, the forbidden slope gives
$$
w(y)-w(x)\not\equiv2u(x)(y-x)\pmod8.
$$
One can now check just four columns. Subtract $w(0)$ and divide the differences by two. Each of the remaining three outputs and the two forbidden residues lies in $\mathbb Z/4$. For all $4^5$ choices the [finite implication checked by the Lean kernel](../../proofs/Factors/TorusFiveAxleConflict.lean) gives the opposite rule, $c(0)=c(2)$ exactly when $u(0)\ne u(2)$ modulo four. This contradiction proves the result.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
