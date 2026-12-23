# How many directions must stay empty?

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Use the [compatible graphs](two-digit-threshold.md) $(x,pz(x))$ on the $p^A$ by $p^n$ torus, where $p$ is an odd prime, $A>0$ and $0\le x<p^A$. All digits below refer to $z$ and begin with digit zero at the units place. The height exponent $n$ must be at least $h_A$, where $L(p^A)=p^{h_A}$ is the least period. The converse holds for existence of such a graph at $n\ge A$. The reduction uses the [earlier period results](https://github.com/Rod-Amaral/torus-periods/tree/v1.4.0), which build on [Henriksson's work](https://zenodo.org/records/24969680/files/Torus-Periods.pdf).

## The bound

Consider this descent through a graph.

1. If all differences gain a digit of agreement, divide out one common output digit and repeat. More precisely, for every $j$ and all inputs congruent modulo $p^j$, the outputs must agree modulo $p^{j+1}$. Call this situation quiet.
2. Otherwise, if the units digit of $z$ is constant, restrict to a first input digit for which the child is still not quiet. A child fixes the first input digit and removes one input and one output digit.
3. Otherwise the units digit varies. Count one step. Choose a first input digit whose output digit is repeated at another first input digit and restrict to that child. When only one input digit remains, count this last step and finish.

[Such a descent always exists](../../proofs/Factors/TorusFiveHoleCost.lean). Write $k$ for the number of counted steps. Every such descent satisfies
$$
\boxed{2A(p-1)+k\le n(p-1)+1.}
$$

In particular, at $n=2A+1$ one has $k\le p$ regardless of $A$. At $p=3$ we have $n\ge2A+\lfloor k/2\rfloor$. These bounds apply to individual graphs. The number of counted steps can depend on choices.

## A necessary delay

For an integer $L\ge0$, suppose that in the graph and in every graph obtainable by any sequence of restrictions and quiet divisions, whenever the graph is not quiet there is a pair witnessing that fact with first differing input digit $j<L$. Then
$$
2A(p-1)L+A\le(n(p-1)+1)L .
$$
Indeed, the [choice of descent](../../proofs/Factors/TorusFiveHolePrompt.lean) can reach a varying digit within $L$ input digits after each round of quiet divisions. Therefore $A\le kL$. This follows by choosing a child containing a witness as early as possible.

At $n=2A+1$ and $pL<A$, **some descendant graph must be nonquiet while every pair differing before digit $L$ gains a digit of agreement**. The descendant can include the original graph. For example, with $p=3,A=10,n=21$ we can take $L=3$. The conclusion holds simultaneously for all the early pairs in that descendant. At $p=3,L=1$ the corresponding assumption on every descendant gives $n\ge\lfloor5A/2\rfloor$. See the [formal results](../../proofs/Factors/TorusFiveHoleFinal.lean) and [congruence interpretation](../../proofs/Factors/TorusFiveHoleLag.lean).

## Why a missing direction persists

Write $H=p^{A-1}$. At an anchor $x$, a partner $y$ with first differing input digit $j$ has weight $p^j$. It contributes to $(d,r)$ when
$$
z(y)-z(x)\equiv p^d r(y-x)\pmod {p^{j+d+1}}.
$$
Every nonzero $r$ gives a class of capacity $H$ at each $d$. For $b=n-A-1\ge0$, use the nonzero classes at levels $0$ through $b$ and also $(b,0)$, which has the same capacity by the [shear argument](../../proofs/Factors/TorusFivePeakTilt.lean). The partners have total weight $A(p-1)H$. Thus if $k$ distinct classes at $x$ are empty, then
$$
A(p-1)+k\le (b+1)(p-1)+1 .
$$
See the [capacity calculation](../../proofs/Factors/TorusFiveHoleBudget.lean).

An empty class $(d,r)$ with $r\ne0$ has a useful certificate when another anchor $v$ fills this class completely and $z(v)\equiv z(x)\pmod {p^d}$. Two operations preserve this certificate.

* Undo a quiet division. The level becomes $d+1$ and both loads are unchanged.
* Undo a restriction to one first digit. Both internal loads scale by $p$, as does the capacity. The contributions from all other first digits are identical at $x$ and $v$ because their outputs in the parent now agree modulo $p^{d+1}$. Since the internal load at $v$ already fills the class, both external contributions vanish.

The second point lets us conclude that the class at $x$ stays empty even when restoring the rest of the graph. See the [proof of preservation](../../proofs/Factors/TorusFiveHoleShield.lean).

At a counted step the varying digit defines a graph in the prime plane. On a repeated row, at most $p-2$ other first digits can give a nonzero direction. One direction is absent, and the child is quiet by the [earlier digit theorem](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusPencilHeight.lean). The [slope argument](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/graph-work/digit-slopes.md) supplies a full load in this direction elsewhere. Thus the empty class has a certificate at level zero. Every certificate already present in the quiet child has positive level. These certificates are therefore distinct. [Inductively collecting them](../../proofs/Factors/TorusFiveHoleSet.lean) along the [descent](../../proofs/Factors/TorusFiveHoleRoute.lean) proves the stated inequality.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
