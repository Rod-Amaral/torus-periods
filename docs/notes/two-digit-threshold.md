# The exact cost of a two-digit prefix

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $L(m)$ be the least positive period of the maximum number of points with no three on an integer line reduced to the $m$-by-$n$ torus, as $n$ varies from one onward. Write $L(p^a)=p^{h_a}$ for a prime $p$. At odd primes $h_1=2$ follows from [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2). We use [Henriksson's construction and finite test](https://zenodo.org/records/24969680/files/Torus-Periods.pdf) through the earlier period results.

**Unconditional upper bound.** For every odd prime $p\ne5$ and every $a\ge1$,
$$
h_{a+2}\le h_a+5,\qquad L(p^{a+2})\mid p^5L(p^a).
$$
In particular, a saving of one digit over the bound $\lfloor 5a/2\rfloor$ at any exponent would persist at every larger exponent of the same parity.

**Exact bound for a class of constructions.** At width $p^{a+2}$, fix any one first input digit $i$. Suppose the first four output digits of a compatible graph at that digit are determined by the second input digit, with different outputs for its $p$ choices. For $a\ge2$ and odd $p\ne5$, the minimum height exponent of such a graph is **exactly $h_a+5$**. We allow arbitrary behavior over the other first digits. The lower bound also holds at five.

The [formal statements](../../proofs/Factors/TorusFiveWeaveSteps.lean) include the equivalence for every candidate height. The second theorem does not determine $h_{a+2}$ without the prefix condition. For example $h_2=5$ at every odd prime, so attaining $h_4=9$ would require breaking the condition at **each** first digit. This rules out simply optimizing the table in the earlier two-digit construction to save a digit.

## 1. Compatible graphs and directions

A function $z$ is compatible if congruence of inputs modulo any power of $p$ implies congruence of outputs modulo the same power. Read the digits starting at the units place. At width $p^A$ and height $p^n$ we use the graph
$$
(x,pz(x)),\qquad 0\le x<p^A.
$$
Output digits refer to $z$ before the factor $p$. A graph is feasible when it is compatible and has no collinear triple. For $n\ge A$, existence is equivalent to $n\ge h_A$ by the [graph criterion in v1.4.0](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusFiveHeights.lean).

Fix $x$ and let $j$ be the exact order of $y-x$ at $p$ for a partner $y\ne x$. Give this partner weight $p^j$. It contributes to class $(d,r)$ if
$$
z(y)-z(x)\equiv p^d r(y-x)\pmod {p^{j+d+1}}.
$$
For each $d\ge0,r\in\mathbb F_p^\times$, the total weight in this class at $x$ is at most $H=p^{A-1}$ by the [direction bound](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusPencilHeight.lean). Call a subgraph quiet if all its classes $(0,r)$ with $r\ne0$ are empty. This means the output gains at least one digit of agreement over the input. Dividing out one output digit then preserves compatibility. At the minimum height for $A\ge2$, each nonzero unit class has weight $H$ somewhere by the [minimum-height lemma](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusFiveMinimum.lean).

## 2. A simultaneous bound at every cut

For at least $(p-1)p^{A-1}$ choices of $x$, **all** $1\le b\le A$ have this property. There are at least $p^{A-b}$ different $y$ with
$$
j=v_p(y-x)<b,\qquad p^{j+b}\mid z(y)-z(x).
$$
In fact the total weight of such $y$ is at least $H$. See [the theorem](../../proofs/Factors/TorusFiveFallCuts.lean).

To prove it, let $U(x)$ be the weight used by unit classes. For all but at most $H$ inputs it is at most $(p-2)H$. Indeed, if the first digit varies, all children are quiet by the [slope theorem and descent](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/graph-work/digit-slopes.md). A first digit with a repeat thus uses at most $p-2$ unit classes. By the [row graph calculation](row-graph.md) there is at most one singleton. If the first digit is constant, restrict to each child and use induction. See [the count](../../proofs/Factors/TorusFiveFallAnchor.lean) and [the recurrence](../../proofs/Factors/TorusFiveFallMany.lean).

For each such $x$, the weight from orders $j<b$ is $b(p-1)H$. Partners failing the displayed divisibility condition are [accounted for](../../proofs/Factors/TorusFiveFallCharge.lean) by classes $d<b$ with nonzero $r$. Their combined capacity is at most $U(x)+(b-1)(p-1)H$. The [difference](../../proofs/Factors/TorusFiveFallAccount.lean) is at least $H$, as claimed. Each partner has weight at most $p^{b-1}$.

## 3. Missing a direction permits compression

If $z$ is constant modulo $p^d$ on the domain and a fixed class $(d,r)$ is absent everywhere, one can remove **all $d$ digits**. To see the first step, write $v(x)=(z(x)-z(0))/p^d$. For distinct residues $i,l$ the sets of $v(x)-rx$ modulo $p$ over inputs starting with $i$ and $l$ are disjoint by the missing-class assumption. There are $p$ nonempty sets in a field of $p$ elements, so each is a singleton. This gives another digit of agreement inside each first-digit branch. Restricting to that branch and dividing out one input and output digit preserves the hypothesis. Induction proves quietness for $d>0$. Now divide the output of the original graph by $p$ after removing its fixed low digit. This shifts $d$ down by one. Repeating gives the claim, with the original missing class shifted to $(0,r)$. See [one step](../../proofs/Factors/TorusFiveFallPrefix.lean), [compression](../../proofs/Factors/TorusFiveFallCompress.lean) and [preservation of the missing class](../../proofs/Factors/TorusFiveFallSharp.lean).

A useful consequence applies to a graph of width $p^{a+1}$, $a\ge2$. Suppose two first-digit branches have output differences always congruent to $p^d c$ modulo $p^{d+1}$ with $p\nmid c$. At every input in the first branch, the other supplies the full weight $p^a$ in a single nonzero class at level $d$. Thus this class is absent inside the first branch. After restricting, its outputs also have $d$ common digits. Compression gives a graph of width $p^a$ with a missing unit class. Such a graph cannot even attain the minimum height, so
$$
n\ge h_a+d+2.
$$
See [the branch calculation](../../proofs/Factors/TorusFiveFallSeparate.lean) and [the sharp inequality](../../proofs/Factors/TorusFiveFallSharp.lean).

## 4. Why the prefix condition costs five digits

Suppose we could use height exponent $h_a+4$ or less. We may raise it to $h_a+4$. Fix a first digit $i$ as in the theorem. Let $w$ be the child graph obtained by restricting to $i$ and removing one input and output digit. It has width $p^{a+1}$ and height exponent $h_a+3$. For each of its first digits $j$, the output of $w$ is constant modulo $p^3$, with different residues at different $j$.

* Those residues are already [distinct modulo $p^2$](../../proofs/Factors/TorusFiveWeaveSlice.lean). A first difference at level two would require height exponent at least $h_a+4$ for $w$ by Section 3.
* The first digit of $w$ must [vary](../../proofs/Factors/TorusFiveWeaveActive.lean). Otherwise any two different branches separate at level one. This excludes a level-one class within each branch, which has a fixed first output digit after restriction. By Section 3 each is quiet, hence $w$ is quiet. Cutting one output digit from $w$ gives a graph with an injective first digit, impossible by the odd-prime [row graph bound](row-graph.md).
* Choose different $j,k$ with the same first output digit of $w$, again possible by the row graph bound. Inside each branch a level-one class is missing. Compressing once produces a graph missing a nonzero unit class. Such a graph is quiet by the slope theorem, so we can compress once more. This leaves height exponent $h_a$ at width $p^a$. Thus every nonzero level-two class in each of the two branches [attains full weight somewhere](../../proofs/Factors/TorusFiveWeaveFull.lean), using partners from that branch alone.

Consider the original input $x$ with first digits $i,j$ and all higher digits zero. An input starting with a digit other than $i$ cannot agree with $x$ in the first two output digits. Indeed, it would agree in these digits with both branches $i,j$ and $i,k$. If it differed at the third digit from either, it would add a fixed nonzero level-two contribution at every anchor of that branch, contradicting full weight somewhere. This [forces agreement](../../proofs/Factors/TorusFiveWeaveForced.lean) with both third digits, which are different. An input starting with $i$ and a second digit different from $j$ cannot agree through three output digits either, by the first bullet. See [both exclusions](../../proofs/Factors/TorusFiveWeaveAway.lean).

But $x$ is [one of the inputs in Section 2](../../proofs/Factors/TorusFiveWeaveGood.lean). The original first digit is constant since its child $w$ varies at its first digit. In $w$ the digit $j$ has a repeat. Hence $U(x)\le(p-2)H$. Applying Section 2 with $b=2$ demands partners of precisely the two kinds just excluded. This is the [contradiction](../../proofs/Factors/TorusFiveWeaveLimit.lean).

## 5. Attaining the bound

Take a minimum-height compatible graph $w$ at width $p^a$. Use the [ternary table](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/graph-work/ternary.md) for $p=3$ or the [conic construction](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/graph-work/prime-cubes.md) for $p\ge7$. If $E$ denotes this two-digit table, put
$$
z(x)=E(x\bmod p^2)+p^5 w(\lfloor x/p^2\rfloor).
$$
The [table properties](../../proofs/Factors/TorusFiveWeavePad.lean) separate pairs and exclude collinear lifts of three different two-digit inputs. When two initial blocks agree, the [comparison of orders](../../proofs/Factors/TorusFiveWeaveJoin.lean) excludes a triple with another block. When all three agree, division by $p^2$ horizontally and $p^5$ vertically gives a forbidden triple for $w$. This [extends any feasible tail](../../proofs/Factors/TorusFiveWeaveExtend.lean) and [has the required prefix](../../proofs/Factors/TorusFiveWeaveShape.lean) at every $i$. It proves both the upper bound and the sharpness assertion.

These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean proofs are under the [MIT license](../../LICENSE).
