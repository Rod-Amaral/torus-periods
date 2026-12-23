# Counting by successive digits on prime-power grids

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the largest number of points with no three on the image of an integer lattice line on the $m$-by-$n$ torus. Let $p$ be any prime, $a\ge1$, $N=p^a$ and $h\ge0$. Put $B=h(N-N/p)+N/p$.

**An upper bound for every height $p^{a+h}$.** The [density theorem](../../proofs/Factors/TorusFivePrimeDensity.lean) gives

$$
\tau(N,p^{a+h})\ \le\ N+\frac{h(p-1)+2}{a(p-1)+1}N .
$$

In particular, for fixed $p$ the ratio $\tau(N,N)/N$ has limit superior at most one as $a$ tends to infinity. This is a one-sided estimate. It does not show that the maximum is asymptotic to $N$. The same conclusion holds when $h/a$ tends to zero. At $p=2$, $a=10$, the square bound gives at most 1,210 points. The integer recurrence below can be sharper.

## A sharper integer test

Define
$$
Q_0(z)=z,\qquad
Q_{n+1}(z)=z-\lfloor z/p\rfloor+pQ_n(\lfloor z/p\rfloor).
$$
If a set of size $k>N$ has no collinear triple, then

$$
\boxed{Q_a(k-N-1)\le B.}
$$

The [recursion](../../proofs/Factors/TorusFivePrimeCost.lean) takes one division per digit. It bounds possible sizes without constructing a table of possible sets. The [same file](../../proofs/Factors/TorusFivePrimeCost.lean) proves by induction that
$$
(n(p-1)+1)(z+1)\le pQ_n(z)+p^n.
$$
This gives the displayed density estimate immediately. In the case $k=2N$ we have $Q_a(N-1)=a(N-N/p)$, recovering the basic lower bound on the height needed for a full set.

## Proof of the integer test

From a chosen point $u$, count directions to each partner $v$. Each direction through $u$ can serve at most one partner. Use two lists of directions, with multiplicities counted by the number of entries that cover the pair.

* The $N$ long directions are $(t,1)$ for $t$ modulo $N$.
* The $B$ other directions are $(t,p^{l+1})$ for $0\le l<h$ and $t$ a unit modulo $N$, together with $(1,p^h t)$ for $t$ a nonunit modulo $N$.

Suppose two points agree in both coordinates modulo $p^j$, $j<a$. If their next vertical digits differ, they use exactly $p^j$ long directions. If their next vertical digits agree but their next horizontal digits differ, they use at least $p^j$ directions in the second list. If the points agree modulo $N$ in both coordinates, all $N$ long directions hit. See [the counts](../../proofs/Factors/TorusFivePrimeBudget.lean) and [the final case](../../proofs/Factors/TorusFivePrimeReserve.lean).

Start with all points $S$, $j=0$ and $z=k-N-1$. Follow a descending chain of sets in which both coordinates agree through digit $j-1$. The crucial inequality, for every $u\in S$, is

$$
\text{long directions from }u\text{ used by other points of }S +p^j z <p^j |S|.
$$

It holds initially since the first term is at most $N$. Take a nonempty class $A\subseteq S$ of equal next vertical digits. For $u\in A$ each partner outside $A$ uses exactly $p^j$ long directions. Removing them preserves the inequality with $A$ in place of $S$. Now choose a [largest class](../../proofs/Factors/TorusFivePrimeDigit.lean) $T\subseteq A$ by the next horizontal digit, so $p|T|\ge |A|$. Move to $T$, increase $j$ by one and replace $z$ by $z'=\lfloor z/p\rfloor$. The left side cannot increase, and the right side cannot decrease. Hence $|T|>z'$. The [argument in Lean](../../proofs/Factors/TorusFivePrimeReserve.lean) also shows that each discarded partner in $S\setminus T$ accounts for at least $p^j$ directions in the two lists combined.

With $n=a-j$ digits to go, there is some $u\in S$ whose combined count $D$ toward the other points of $S$ satisfies

$$
D+p^j(z+1)\ \ge\ p^j(|S|+Q_n(z)).
$$

At the last digit this follows from the count of $N$ long directions per remaining partner. To ascend one level, use the point furnished for $T$ and add $p^j(|S|-|T|)$ for discarded partners. Substitution of the recurrence gives the required inequality with slack at least $p^j(p-1)(|T|-z'-1)\ge0$. See [the arithmetic](../../proofs/Factors/TorusFivePrimeBill.lean) and [the induction](../../proofs/Factors/TorusFivePrimeBranch.lean). At the root $D\le N+B$, which proves the integer test.

## A separate, stronger test near full size in base two

For $p=2$ and $k>3N/2$ one can use the more demanding inequality
$$
Q_a(\lceil k/2\rceil-1)\le (h+1)N/2.
$$
The [binary proof](../../proofs/Factors/TorusFiveBinaryCeiling.lean) uses a separate recurrence $P_n(m)=Q_n(m-1)$ for positive $m$, with $P_0(m)=m-1$ and $P_{n+1}(m)=\lfloor m/2\rfloor+2P_n(\lceil m/2\rceil)$. In Lean the two recurrences are defined independently.

First ensure both height parities occur, by removing common low digits of the heights and then using the resulting representatives at the original height. Each parity class has at most $N$ points by counting long directions from an opposite point. Keep the larger class $S$ of size $m\ge\lceil k/2\rceil$. Write $R$ for the other class. Thus $2|R|+m=2k-m>2N$.

At depth $j$ retain at least $m/2^j$ points with both coordinates fixed modulo $2^j$. A split of the next height digit would make a point in the smaller part use at least $m/2$ long directions toward the larger part, plus $|R|$ toward the opposite parity. This exceeds $N$. Thus we need only [split the horizontal digit](../../proofs/Factors/TorusFiveBinaryAdvance.lean) and keep the larger part. At depth $a$ only one point remains, since two points there would use all long directions despite the presence of $R$.

At each step the rejected partners use at least $2^j$ directions from the second list. A [monotonicity argument](../../proofs/Factors/TorusFiveBinaryMajority.lean) and [induction](../../proofs/Factors/TorusFiveBinaryBranch.lean) give the cost $P_a(m)$. It cannot exceed $B$. Two applications checked in Lean are $\tau(16,64)\le24$ and $\tau(32,256)\le48$. The former is used in the [width 48 reduction](width-forty-eight.md).

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
