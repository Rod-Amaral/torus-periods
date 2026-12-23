# How soon does a direction occur?

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Take a prime $p$, width $N=p^{m+1}$ and height $p^{2(m+1)+c}$ with $c\ge0$. Use a feasible graph of points $(x,pz(x))$ on all $0\le x<N$ as in the graph criterion. Suppose $z$ is constant modulo $p^t$, where $0\le t\le m$. Fix **any** $d\le t$ and nonzero $r\in\mathbb F_p$. A contact from $x$ to $y$ at order $i$ means
$$
v_p(y-x)=i,\qquad z(y)-z(x)\equiv p^d r(y-x)\pmod {p^{i+d+1}}.
$$

Put $k=t-d$. No contact is possible at order below $k$. At $x$ let $w_x$ be the first contact order minus $k$, using $m-k$ if no contact occurs. Then
$$
\frac1N\sum_x w_x\le m-t+c+\frac2{p-1}.
$$
The [proof](../../proofs/Depth/TorusFiveArborPrismLate.lean) counts waiting inputs at every cutoff. At $t=m$ the right side is independent of the width exponent. This controls every direction separately. An input may still miss a direction entirely.

## A stronger statement about the whole load

Write $F_j$ for the sum of $p^i$ over all ordered contacts with $i<j$. At each input the directional load is at most $N/p$. The [stronger inequality](../../proofs/Depth/TorusFiveArborPrismDelay.lean) is
$$
\sum_{j=1}^{m-k} (1-pF_{k+j}/N^2)
\le m-t+c+\frac2{p-1}.
$$
At cutoff $k+j$ an input still waiting contributes its whole allowance to the deficit. [Summation](../../proofs/Depth/TorusFiveArborPrismWait.lean) proves the stated mean. A contact at order $m$ uses an entire direction, so the [fraction of inputs with such a contact](../../proofs/Depth/TorusFiveArborPrismLate.lean) is at most $(m-t+c+2/(p-1))/(m-k)$ for $k<m$.

## Partial sets and earlier orders

Now allow a subset $S$ of size $b$. Assume only that its outputs coincide modulo $p^d$, and write the height exponent as $m+1+(d+h)+1$. Count contacts within $S$ only, with the same weights. Include $r=0$ if desired. For every $0\le a\le m$ the [partial estimate](../../proofs/Depth/TorusFiveArborPrismTrim.lean) is
$$
p b^2+(p-1)\sum_{j=1}^a (b^2-pF_j)_+
\le ((p+1+h(p-1))N+p^{a+1})b .
$$
Here $u_+=\max(u,0)$. A set with no contact of order below $a$ therefore has at most
$$
B=\left\lfloor\frac{(p+1+h(p-1))N+p^{a+1}}{p+a(p-1)}\right\rfloor
$$
points. Repeatedly remove a contacting pair while the size exceeds $B$. This gives at least $\lceil (b-B)/2\rceil$ disjoint pairs when $b>B$.

At width $729$ and height $3^{14}$, if all outputs agree through five digits, [Lean verifies](../../proofs/Depth/TorusFiveArborPrismMatch.lean) that **each** residue $r$ at level five has at least 89 disjoint pairs of order below four, and at least 113 of order below five. The matchings may be different. Even if only 648 inputs have that agreement, the 89 becomes 48. The common digits are hypotheses. The earlier unconstrained matching count allowed pairs of order five, too. Neither candidate period at width 729 is excluded here.

## Proof by successive projections

Write $Y=\lfloor z/p^d\rfloor$. At depth $j$ group inputs of $S$ by $(X,Y)\bmod p^j$, where $X=x$. Let $P_j$ count ordered pairs, including equal points, in the same group. Within each group split once more by digit $j$ of $Y-rX$. By [Cauchy–Schwarz](../../proofs/Depth/TorusFiveArborPrismSplit.lean) the number of ordered pairs retained is at least $P_j/p$. Every retained pair either agrees in both coordinates through $j+1$ digits or makes a contact of order exactly $j$. Thus if $C_j$ is the number of such contacts, then
$$
P_j\le p(P_{j+1}+C_j),\qquad b^2\le p^j P_j+pF_j .
$$
The second inequality telescopes from $P_0=b^2$. The [projection argument](../../proofs/Depth/TorusFiveArborPrismCell.lean) itself needs no cap assumption. [The contact identity](../../proofs/Depth/TorusFiveArborPrismChart.lean) uses the common output digits.

After removing the common digits we have a cap in a $p^{m+1}$ by $p^{m+1+h}$ rectangle. In the [weighted direction count](../../proofs/Depth/TorusFiveArborEnergyScore.lean), each ordered pair contributes $p^{\min(m+1,v_p(\Delta X),v_p(\Delta Y))}$. The total is
$$
b^2+\sum_{j=1}^{m+1}(p-1)p^{j-1} P_j
\le b\big(2N+h(N-N/p)+N/p\big).
$$
Keep only the $b$ equal pairs at each depth $j>a$ and use $p^jP_j\ge(b^2-pF_j)_+$ earlier. This proves the partial estimate. With $b=N$, $a=m$ and $h=m-d+c$, the first $k$ terms of the deficit sum are exactly $N^2$ each. Cancel them to obtain the stronger statement.

The [local entry point](../../checks/targeted/TorusFiveArborPrismCheck.lean.txt) reports the axioms of the 40 named results. These are incremental checks with compiled dependencies, separate from the public release.
