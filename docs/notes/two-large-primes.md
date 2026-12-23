# Least periods for products of two large primes

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the maximum size of a set of grid points with no three on the image of an integer lattice line on the $m$-by-$n$ torus. Write $L(m)$ for its least positive period in $n$ from height one onward.

**Theorem.** For every pair of primes $40\,000\le q<p$,
$$
\boxed{L(qp)=q^{1+\lceil\log_q(p+1)\rceil}
\begin{cases}
p^3 & p<2q,\\
p^2 & p>2q .
\end{cases}}
$$
Every period is a positive multiple of this number. In the first range the formula is simply $(qp)^3$. The [formal theorem](../../proofs/Factors/TorusFiveOrbitPeriod.lean) is unconditional in this range. The numerical cutoff is a sufficient condition for the estimates.

**Example.** Take $q=40\,193$ and $p=80\,387=2q+1$. The [calculation in Lean](../../proofs/Factors/TorusFiveOrbitCase.lean) gives
$$
L(3\,230\,994\,691)=419\,587\,857\,782\,608\,565\,037\,833.
$$
This example lies inside the interval left by the [previous proof](two-prime-window.md).

## 1. What must be ruled out

The finite period test and labeled product construction are due to [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf). The odd-prime values are due to [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2). Earlier arguments cover [nearby odd primes](twin-primes.md) and [the range $p\ge4q$](wide-primes.md). For $2q<p<4q$, we have $2p\le q^2$. The [period reduction](../../proofs/Factors/TorusFiveBridgePeriod.lean) shows that it suffices to rule out
$$
\tau(qp,q^2p)=q(p+1).
$$

Suppose such a set exists. Write $N=q(p+1)$ for its size. Use coordinates $(x,u+qY)$ on the first component and call the points in the $p$-plane their labels. A row fixes $u$, a cell fixes $(x,u)$ and a section fixes $x-tu$ for some $t\in\mathbb F_q$. The labels of any section are distinct and form an oval of size $p+1$. A label occurs in only one row. Each cell in row $u$ contains exactly $w_u$ points, where $w_u\le4$ and $\sum_u w_u=p+1$. These facts and the following two moment estimates were proved in [the previous argument](two-prime-window.md).

For a line $L$ of the $p$-plane, let $m_L$ count label occurrences on it and $m_{u,L}$ count those in row $u$. Let $n_z$ be the number of copies of label $z$. Call a nonempty line exclusive to $u$ when its labels all belong to that row. Write $K_u$ for the number of such lines. We have
$$
\sum_u K_u\le38p+6,\qquad
\sum_{u,L}m_{u,L}^2\le4q^2(p+1)+8pq^2.
$$
Also $m_{u,L}\le q+1$, since these points project to an arc in the $(x,Y)$ plane.

## 2. Count the lines a row needs

The [polynomial lemma](horizontal.md) implies that each line with $m_L>q+1$ meets precisely two rows. Let $J_u$ consist of the lines exclusive to $u$ and the lines with $m_L>q+1$ meeting $u$. Write $s_u=|J_u|$. A line of the second kind contributes two to $\sum s_u$. Its two row counts have sum greater than $q$, so the sum of their squares exceeds $q^2/2$. The [first count](../../proofs/Factors/TorusFiveOrbitRare.lean) is therefore
$$
\sum_u s_u\le38p+6+\frac{4}{q^2}\sum_{u,L}m_{u,L}^2
\le86p+22\le345q.
$$

Consider a label $z$ on row $u$. The lines through it count its own copies $p+1$ times and each occurrence of another label once. Their total is $N+pn_z$. As a baseline allow $q+1$ points on each line. An exclusive line has count $m_{u,L}$, so remove the baseline for that line and add $m_{u,L}$. A line with more than $q+1$ occurrences has at most $q+1$ in the other row, so adding $m_{u,L}$ to the baseline suffices there. Every pair of labels in the same cell determines a line exclusive to that row. The lines from $z$ to its cell companions are distinct because the labels lie in one oval. For $c=0$ or $1$, if $w_u\ge2+c$ we have at least $1+c$ exclusive lines through $z$. Thus
$$
\sum_{L\in J_u,\ z\in L} m_{u,L}\ge q n_z+(q+1)c .
\tag{1}
$$
This is the [per-label estimate](../../proofs/Factors/TorusFiveOrbitPress.lean). It uses $p\ge q$ and $n_z\ge1$.

Now choose a line $M$ and sum (1) over the **distinct** labels in row $u$ on $M$. Write $D$ for their number and $b$ for an upper bound on the row count of any line. Two different lines meet in at most one label. The term from $M$ contributes at most $D(q+1)$ and the other terms together contribute at most $s_u b$. This gives the [intersection estimate](../../proofs/Factors/TorusFiveOrbitFocus.lean)
$$
q m_{u,M}+D(q+1)c\le D(q+1)+s_u b.
\tag{2}
$$

* For $w_u\ge3$ take $c=1$ and choose $M$ maximizing the row count. Then $b=m_{u,M}>0$, so $s_u\ge q$.
* For $w_u\ge2$ suppose a line $M$ meeting a different row has $m_{u,M}\ge q/2$. Each distinct label counted in $D$ lies on an exclusive chord, different from $M$. These chords are distinct for different labels on $M$, giving $D\le s_u$. Use $c=0,b=q+1$ in (2) to get $q\le5s_u$.

Call a row exceptional if $w_u<2$ or $q\le5s_u$. There are at most $5\cdot345$ rows of the second kind. Since $\sum w_u>2q$, the number with $w_u<2$ is at most twice the number with $w_u\ge3$, which is at most $345$. This gives [at most 2,415 exceptional rows](../../proofs/Factors/TorusFiveOrbitSparse.lean).

## 3. No label occurs four times

Suppose $n_z\ge4$ for a label in row $u$. For a line $L$ through $z$ write $a_L$ for its occurrences outside $u$, and $e_L$ for those outside $u$ on exceptional rows. We claim
$$
q(a_L+3)\le q^2+8e_L.
$$
This is immediate for $a_L\le q-3$. Otherwise $m_L>q+1$, so the outside points all belong to one other row. They number at least $q/2$, so that row is exceptional by Section 2. Hence $e_L=a_L\le q+1$, which proves the inequality.

Sum over the lines through $z$. Their outside counts sum to $N-qw_u\ge N-4q$, while their exceptional outside counts sum to at most $4q\cdot2415$. Consequently $3(p+1)-4q\le32\cdot2415$, impossible since $p>2q$ and $q\ge40\,000$. See [the direction count](../../proofs/Factors/TorusFiveOrbitFlag.lean).

## 4. A final intersection count

For $d=2$ or $4$, at most $4d$ lines have at least $q/d$ occurrences from a given row. Indeed a selection of $k=4d+1$ such lines would count at least $kq/d$ occurrences. Their union has at most $4q$ occurrences, and each intersection has at most three by Section 3. Even allowing $3k^2$ extra occurrences gives a contradiction for $q\ge40\,000$. See [the union estimate](../../proofs/Factors/TorusFiveOrbitPack.lean).

Fix a row $u$ with $w_u\ge3$, which exists since $\sum w_u>2q$. Form $T$ from the lines with at least $q/4$ occurrences in $u$ together with the lines with at least $q/2$ occurrences in any one exceptional row. Then
$$
|T|\le16+8\cdot2415=19\,336.
$$
Every line through a label in $u$ with $m_L>q+1$ belongs to $T$. If the row contribution is below $q/4$, its other row contributes more than $q/2$ and is exceptional.

Repeat the baseline count for each label $z$ in $u$. On an exclusive line outside $T$, the saving from the baseline is at least $3q/4$. On one in $T$, we may take the same saving and add $m_{u,L}$. Retaining just two such savings gives [the strengthened estimate](../../proofs/Factors/TorusFiveOrbitNotable.lean)
$$
q+2q n_z\le 2\sum_{L\in T,\ z\in L} m_{u,L}+2 .
$$
Choose $M$ maximizing $m_{u,M}=b>0$. Summing over the distinct labels of $u$ on $M$, subtract the contribution of $M$ itself using $b\le q+1$. The remaining lines each meet $M$ at most once. As $n_z\ge1$, this gives $(q-4)b\le 2|T|b$. See [the last count](../../proofs/Factors/TorusFiveOrbitNeed.lean). Thus
$$
q\le 2\cdot19\,336+4=38\,676,
$$
the desired contradiction.

These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
