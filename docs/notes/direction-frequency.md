# How many disjoint pairs must point in each direction?

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $p$ be prime, $m\ge1$ and $N=p^m$. A cap has no three points on one wraparound line. For two distinct points on the $N$ by $N$ square, remove all common factors of $p$ from their two differences, then read the resulting direction modulo $p$. There are $p+1$ possible directions, including the vertical one. A matching is a collection of pairs with no point used twice.

## A direction bound on square grids

Define
$$
B_p(m,t)=\sum_{j=1}^m(p-1)p^{j-1}\left\lfloor t/p^j\right\rfloor.
$$
This takes $m$ divisions to compute. Take any $b\ge0$ with $b+B_p(m,b)>N$. In **every** $s$-point cap on the square, **each** of the $p+1$ directions has a matching of at least $\lceil(s-b)/2\rceil$ pairs. The matchings for different directions may share points. See [square](../../proofs/Lifts/TorusFiveArborTrailSquare.lean).

A convenient estimate for a subset of size $u$ missing a particular direction is
$$
(p+h(p-1))u\le p(N+p^h),\qquad 0\le h\le m.
$$
Taking $h=m$ gives $u\le 2pN/(p+m(p-1))$. For fixed $p$, every direction therefore has a matching leaving only $O(N/m)$ points uncovered. The conclusions apply whenever a cap of the stated size exists.

## The same calculation for projected lines

Use integer coordinates $F,G$ on an indexed set. Assume no three entries satisfy $G=tF+c\bmod N$ for the same $t,c$. This is precisely the [condition on lifted groups](three-groups.md). For example, it holds on a square with $F=Y-rX$, $G=X$ or with $F=X$, $G=Y$. The [general embedding](../../proofs/Lifts/TorusFiveArborTrailFrame.lean) works in any torus when the points take the form $A+FU+GV$ modulo its two sides with $NV=0$ on the torus. Indeed the equation would give a single line of direction $U+tV$.

Missing the chosen direction means the following for all pairs and $0\le j\le m$.
$$
p^j\mid\Delta F\quad\Longrightarrow\quad p^j\mid\Delta G.
$$
If the implication fails, take the exact order $k<j$ of $\Delta G$. Then $p^{k+1}\mid\Delta F$, giving the direction in question.

For a fixed anchor, each partner with $F$ difference of order $j<m$ uses exactly $p^j$ slopes $t\bmod N$, by solving $t\Delta F=\Delta G\bmod N$. At order at least $m$ it uses all $N$. Partner lists of slopes are disjoint by hypothesis. This is the [capacity calculation](../../proofs/Lifts/TorusFiveArborTrailWeight.lean).

Follow a most frequent next digit of $F$, starting at the units place, until $m$ digits are fixed. Choose a remaining point as anchor. Write $u_j$ for the number of entries retained after $j$ digits, so $u_0=u$ and $u_j\ge\lceil u/p^j\rceil$. Counting the slopes used when a partner leaves the group gives
$$
N\ge\sum_{j=0}^{m-1}p^j(u_j-u_{j+1})+p^m(u_m-1)
=u-1+\sum_{j=1}^m(p-1)p^{j-1}(u_j-1).
$$
Hence $u-1+B_p(m,t)\le N$ for every $0\le t<u$. This is [Clear.toll](../../proofs/Lifts/TorusFiveArborTrailFin.lean). Keeping only the first $h$ terms and substituting $u_j\ge u/p^j$ yields the [convenient estimate](../../proofs/Lifts/TorusFiveArborTrailRate.lean). Greedily take pairs in the target direction until none remains. The final set has at most $b$ points, which proves the [matching claim](../../proofs/Lifts/TorusFiveArborTrailMatch.lean).

## Reusable graphs and the period question

For a compatible graph $(x,pz(x))$ on the $p^m$ by $p^n$ torus, take a subset of inputs with $z(x)$ constant modulo $p^d$. Put $F=\lfloor z(x)/p^d\rfloor$, $G=x$. A line $G=tF+c\bmod p^m$ lifts by using the difference of $F$ as parameter and direction $(t,p^{d+1})$. Thus the bound applies if every pair in the subset has gain $v_p(\Delta z)-v_p(\Delta x)\le d$. See [the reduction](../../proofs/Lifts/TorusFiveArborTrailGraph.lean).

* At arbitrary levels the bound forces pairs of gain greater than $d$ whenever the subset is too large.
* At the final level $n=m+d+1$, replacing $z$ by $z-p^drx$ is a shear of the grid. The same bound then forces pairs in **each** direction $r\bmod p$ at level $d$, where $\Delta z\equiv p^dr\Delta x\bmod p^{d+1+v_p(\Delta x)}$. The zero direction is included.
* In a [reusable graph](repeat-directions.md) with all gains at most $d$, suppose the first $t\le d$ output digits are constant. If $l=d-t\le m$, then $(m-l)(p-1)\le p^{l+1}$. Indeed some class modulo $p^d$ has at least $p^{m-l}$ members. For $k=m-l$, the cost of $p^k$ members is $p^k-1+B_p(m,p^k-1)=k(p-1)p^{k-1}$ when $k>0$. See [powerBill](../../proofs/Lifts/TorusFiveArborTrailPower.lean) and [prefixLimit](../../proofs/Lifts/TorusFiveArborTrailBlocks.lean).

At width 729 and proposed height $3^{14}$, take any $s$ inputs whose outputs agree modulo $3^7$. [Each final direction](../../proofs/Lifts/TorusFiveArborTrailStrong.lean) has at least $\lceil(s-216)/2\rceil$ disjoint pairs among them. For instance, $s=243$ would require 14 pairs per direction. With agreement only modulo $3^6$, the same result holds with 648 replacing 216. At width 243 and height $3^{12}$ with agreement modulo $3^6$ the bound is 81. These claims are conditional on the specified groups. We do not know that a candidate graph must contain such large groups.

## An independent count and the two-digit case

Write $H=p^{m-1}$. For a subset of size $u$ with constant output modulo $p^d$ and gain at most $d$ internally, the [second bound](../../proofs/Lifts/TorusFiveArborCanopySum.lean) is
$$
\sum_{j=0}^{m-1}p^j\lceil u/p^j\rceil \le (p-1+m)H,\qquad
(m-1)u\le(p-2+m-1)H.
$$
On the same path of output digits, all members retained at depth $j$ agree with the anchor on $j$ input digits. At most $H/p^j$ of them agree on the next input digit. All others contribute $p^j$ each in nonzero directions of level $d$, whose total capacity is $(p-1)H$. The inequalities follow by summing and rounding the final term up to at least $2H$ when $u>H$.

**For every odd prime and $m\ge2$**, if all gains are at most $t+1$ and all $z(x)$ agree modulo $p^t$, digit $t$ of $z(x)$ must take at least three values. For $m\ge3$ the second bound makes each value occur on strictly fewer than half of all inputs, using parity at the boundary. The [combined theorem](../../proofs/Lifts/TorusFiveArborCanopyAll.lean) includes $m=2$, where the counting inequality alone is insufficient.

For $m=2$ write $x=i+pj$ and call the digits of $z$ at positions $t,t+1,t+2$ respectively $A,B,C$. Fixing $i$ gives one row. [Every row varies in $A$](../../proofs/Lifts/TorusFiveArborPanelRows.lean). Otherwise variation in $B$ would require every nonzero slope within the row, so no outside entry could have a different $A$. With $A$ constant everywhere, $B$ must distinguish all rows by the gain bound, so it is fixed within each row. When $A,B$ are fixed in a row, $C$ would be an injective arc on the whole odd field, which is impossible.

Suppose only two values of $A$ occur. Both occur in every row. At either value, $B$ is constant within each row, since the other value is available in every other row, [blocking every nonzero internal slope](../../proofs/Lifts/TorusFiveArborPanelColors.lean) for $B$. Fix the value of $A$ which is a majority in more than half the rows. For an anchor in one such row $i$, the $C$ slopes within the group of size $u_i$ use $u_i-1$ distinct nonzero directions. Slopes to the $B$ values in the other majority rows are distinct and avoid these. One further row, if present, must provide a further slope. Indeed a coincidence would put two majority groups on a line from a third row, exceeding capacity there. This is the [three-row count](../../proofs/Lifts/TorusFiveArborPanelCrowd.lean). There are too few nonzero slopes, proving [the contradiction](../../proofs/Lifts/TorusFiveArborPanelThree.lean).

[Lean declarations used in this note](../../proofs/Lifts/TorusFiveArborTrailReview.lean) were checked incrementally. The least period at 729 and a simple formula for unrestricted widths remain open.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
