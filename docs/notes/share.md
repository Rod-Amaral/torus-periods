# Sharing a digit between a square root and an index

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $L(m)$ denote the least period in height of the no-three-in-line maximum on a torus of width $m$. Let $2<q<p$ be primes and $p\ge12q+4$. Write $k=\lceil\log_q(p+1)\rceil$ and $h_a=v_q(L(q^a))$.

**Theorem.** If $p\le q\lfloor q/2\rfloor$ or $p>q^2$, then
$$
v_q(L(q^3p))=h_3+k-1,\qquad h_3=
\begin{cases}
8 & q=5,\\
7 & q\ne5.
\end{cases}
$$
This extends the [two-block argument](blocks.md), which used $p\ge2q^2$. The [proof in Lean](../../proofs/Growth/TorusFiveShareCube.lean) leaves the interval $q\lfloor q/2\rfloor<p<q^2$ open in general. It determines the power of $q$. There is still a separate test for the power of $p$.

| $q$ | $p$ | $m=q^3p$ | $v_q(L(m))$ |
|---:|---:|---:|---:|
| 7 | 89 | 30,527 | 9 |
| 31 | 379 | 11,290,789 | 8 |

When $2q^3\le p^2$ this leaves only $q^{h_3+k-1}p^2$ and $q^{h_3+k-1}p^3$ as possibilities for the least period. See [the two choices and examples](../../proofs/Growth/TorusFiveShareChoices.lean).

## A more general step

Suppose $a\ge1$ and $h_{a+1}=h_a+2$. Then
$$
p\le q\left\lfloor q^{k-1}/2\right\rfloor
\quad\Longrightarrow\quad
v_q(L(q^{a+1}p))=h_{a+1}+k-1.
$$
This is [step](../../proofs/Growth/TorusFiveShareCube.lean). Apply it at $a=2$ for the cube result, since $h_2=5$ and $h_3=7$ off five. For $p>q^2$ and $q\ge5$ we have $k\ge3$ and $q\lfloor q^2/2\rfloor\ge2q^2$. The ranges outside this step are covered by the earlier results.

## The construction

Use [the reduction to one full configuration](../../proofs/Factors/TorusFiveBlockJump.lean). It uses the project’s earlier work on the prime plane and the finite period method of [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf). We need $2q^{a+1}p$ points at height $q^{2+h_a+k-1}p^2$.

Let $\ell=k-1$, $D=\lfloor q^\ell/2\rfloor$. On the first $q$-column grid take $2q$ groups $g=(e,x)$ with $e=0,1$ and $0\le x<q$, at positions
$$
P_g=(x,Y_g),\qquad Y_g=e+q(x^2\bmod q).
$$
They form a cap of height $q^2$ by the [parabola argument](../../proofs/Growth/TorusFiveShareBase.lean). Two different groups with equal heights must have opposite nonzero roots. The bit $\epsilon_x={\bf1}_{2x\ge q}$ distinguishes them.

For $0\le i<p$ put
$$
A(x,i)=\lfloor i/q\rfloor+D\epsilon_x,\qquad
T(x,i)=A(x,i)+q^\ell(i\bmod q).
$$
The bound on $p$ guarantees $A<q^\ell$. The [tag calculation](../../proofs/Growth/TorusFiveShareTag.lean) gives $T<q^k$ and recovers $i$ from $T$ at fixed $x$. Even after dropping the top digit of $T$, the pair $(Y_g,A)$ identifies $g$.

Choose a compatible graph $(u,qz(u))$ at the first full height for $q^a$. For each $(g,i)$ and $0\le u<q^a$ take the coordinates
$$
\left(x+qu,\quad Y_g+q^2\big(T(x,i)+q^k z(u)\big)\right).
$$
On the other component use the [labeled construction](../../proofs/Factors/TorusFiveBlockFull.lean) on $p$ by $p^2$ with $2q$ groups and $p$ indices per group. It has the property that three distinct pairs $(g,i)$ on a line must have three distinct groups. Join the coordinates by the Chinese remainder theorem.

## Two readings of the same digits

A purported collinear triple with three distinct pairs would project to three distinct collinear $P_g$, impossible. Suppose two points instead have the same pair $(g,i)$. Their $u$ values must be different.

* If the third point is also in $g$, divide horizontal differences by $q$ and vertical differences by $q^2$. Now $T$ is an ordinary label in the [one-block construction](../../proofs/Factors/TorusFiveBlockSeparate.lean), so collinearity is impossible.
* If the third group differs, include $A$ in the starting coordinate, using height $Y_g+q^2 A$ modulo $q^{2+\ell}$. The other group has a different starting height by [head_unique](../../proofs/Growth/TorusFiveShareHead.lean). We still have one entire digit $i\bmod q$ before the copy of the graph $z$. This is precisely the separation needed by the earlier divisibility argument.

See [the two cases](../../proofs/Growth/TorusFiveShareCut.lean) and [the assembled cap](../../proofs/Growth/TorusFiveShareFull.lean). This reuses the space in a digit that would otherwise record only which square root was taken.

Lean code is licensed under MIT. Notes are licensed under CC BY 4.0.
