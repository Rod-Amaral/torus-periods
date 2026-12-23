# How often can the first varying digit change within an input class?

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Consider an odd prime $p$, width $p^m$ and height $p^{2m+c}$ with $c\ge0$. Assume the graph $(x,pz(x))$ on all inputs $0\le x<p^m$ is feasible. This means no three of these points lie on one wraparound line and the output $z$ preserves congruences modulo powers of $p$.

Suppose all $z(x)$ agree modulo $p^t$, where $t+1<m$. For each of the $p^t$ input classes modulo $p^t$, ask whether the output digit in position $t$ takes two or more values. We number digits from zero. Let $B$ be the number of classes answering yes. Define

$$
M=p+(t+1)(p-1),\qquad
E_p(c)=\sum_{i=0}^c p^i \big(p+2+(c-i)(p-1)\big).
$$

Then the following [inequality](../../proofs/Depth/TorusFiveArborEnergyBreadth.lean) holds.

$$
\frac{B}{p^t}\ \le\ \frac{1}{p^2}+\frac{p^2 E_p(c)}{M}.
$$

In fact $(p-1)(E_p(c)+c+1)=(p+3)(p^{c+1}-1)$ by [expense_eq](../../proofs/Depth/TorusFiveArborEnergyShare.lean). If the fraction exceeds $1/p^2$ by a fixed positive amount, $c$ must grow at least logarithmically in $t$ for fixed $p$. This applies to every suffix length $m-t-1\ge1$. There is no assumption of a split into independent pieces of the graph.

For $p=3$, $c=2$ and $m-t-1\ge4$, [ternary](../../proofs/Depth/TorusFiveArborEnergyTight.lean) gives

$$
(2t+5)\,9B\ \le\ (2t+734)3^t .
$$

For example, fewer than one quarter can answer yes once $t\ge290$. This last numerical illustration concerns very large exponents. The bounds above leave both candidates at width 729 open. An unrestricted lower bound on $c$ would need to handle graphs with very sparse variation as well.

## Counting agreements twice

Fix an input depth $D$ with $1\le D<m$. Put $k=m-D$ and choose a set $U$ of classes modulo $p^D$. Include all $p^k$ inputs of each class in $S$. Write $b=|U|$ and $N=|S|=bp^k$. For a value $g$ assume the following.

1. All selected outputs agree modulo $p^g$.
2. Within each class a pair of input order $j\ge D$ has output order at least $j+g$. Order means the exponent of $p$ in a nonzero difference, with infinity allowed at zero.
3. For pairs from different classes, the slope with leading digit one at level $g$ is absent. Thus $z(y)-z(x)\not\equiv p^g(y-x)\pmod{p^{g+j+1}}$ for input order $j<D$.

Write $X=x$, $Y=\lfloor z(x)/p^g\rfloor$. The selected graph in these coordinates is a cap on a rectangle of side lengths $p^m,p^{m+h}$ with $h=m+c-g-1\ge0$. For an ordered pair, including equal points, use the weight

$$
p^{\min(m,v_p(\Delta X),v_p(\Delta Y))}
=1+\sum_{j=1}^m(p-1)p^{j-1}
  \mathbf 1_{p^j\mid\Delta X,\ p^j\mid\Delta Y}.
$$

The [upper bound](../../proofs/Depth/TorusFiveArborEnergyScore.lean) on the sum per anchor is $[2p+1+h(p-1)]p^{m-1}$. Each distinct partner uses at least its weight in the usual direction count on a rectangle. The diagonal adds $p^m$.

For $1\le j\le D$, equality of $Y-X$ modulo $p^j$ implies agreement of both $X,Y$ modulo $p^j$ by condition 3. Thus there are at most $p^j$ possible labels. Cauchy–Schwarz gives at least $N^2/p^j$ agreeing ordered pairs. For $D<j\le m$, label by the class and the next $j-D$ input digits. Condition 2 now gives at most $bp^{j-D}$ labels and hence at least $N^2/(bp^{j-D})$ agreements. The [sum](../../proofs/Depth/TorusFiveArborEnergyMass.lean) over these last $k$ levels uses $k(p-1)p^{m-1}$ of the budget per anchor on average. Subtracting it leaves the [bound](../../proofs/Depth/TorusFiveArborEnergyBetween.lean)

$$
[p+D(p-1)]b\ \le\ [p+2+(c+D-g)(p-1)]p^D .
$$

The absence of a common direction is needed only for pairs in different classes. This is what allows us to keep the full contribution from the $p^k$ inputs per class.

## Finding classes with a common forbidden direction

Let $g(u)$ be the minimum of $v_p(z(y)-z(x))-v_p(y-x)$ over distinct inputs in class $u$ at depth $D$. It is finite. Restrict to that class and remove $D$ input digits and $D+g(u)$ output digits. The smaller graph is feasible, and its minimum gain is zero. Its required height gives $g(u)\le D+c$. Every nonzero direction at level zero fills its capacity somewhere in that smaller graph. Otherwise the spare direction argument would allow another common digit to be removed.

On the original graph these full loads exclude **every** outside pair of gain $g(u)$ with one end in $u$. This follows because an outside partner's direction at that level agrees at all anchors in $u$. See [extremal](../../proofs/Depth/TorusFiveArborEnergyWitness.lean) and [exclusion](../../proofs/Depth/TorusFiveArborEnergyWall.lean).

Take $D=t+1$ and call a class eligible when $g(u)\ge D$. Fix $g=D+i$ and group these classes by the shared output modulo $p^g$. There are at most $p^{i+1}$ groups. The preceding estimate applies in each group. Summing over $0\le i\le c$ bounds the number $A$ of eligible classes by $MA\le p^2E_p(c)p^t$. More generally [proportion](../../proofs/Depth/TorusFiveArborEnergyShare.lean) allows $t\le D$ and agreement on the representatives alone. If the smaller width $p^k$ already requires height exponent $2k+c$, then $i=0$ is forced. This is the [sharper estimate](../../proofs/Depth/TorusFiveArborEnergyTight.lean) used in the example with $p=3$.

## Why the first term is one over the square

Let $U_0$ be the $B$ classes where digit $t$ varies. For $x\in U_0$ call $j<t$ missing when no other element of $U_0$ differs from $x$ at order $j$. For any set of classes, at most $p^t/p^\ell$ members can have at least $\ell$ missing orders. The [tree proof](../../proofs/Depth/TorusFiveArborEnergyMissing.lean) descends one digit at a time. At a branching node the first order occurs everywhere. A node with one occupied child uses up one missing order and one digit of depth.

Take two children of $x$ with different output digits at $t$. If such a child has $g<D$, put $j=t-g$. Every input at order $j$ from the child has to share its output digit. Otherwise that pair would have forbidden gain $g$. Here $j=t$ is impossible since the digit varies within the class. Thus $j<t$ is missing. Two children of different colors cannot use the same missing order, since their sets of outside inputs at that order would be identical and nonempty. See [low_block](../../proofs/Depth/TorusFiveArborEnergyBlock.lean).

Consequently every class with fewer than two missing orders supplies an eligible child. Different classes supply different children. This proves [the count](../../proofs/Depth/TorusFiveArborEnergyChild.lean) $B\le p^t/p^2+A$, giving the stated result.

The [local entry point](../../checks/targeted/TorusFiveArborEnergyCheck.lean.txt) prints the axiom lists. These are incremental Lean checks. They use compiled dependencies and are separate from the release build.
