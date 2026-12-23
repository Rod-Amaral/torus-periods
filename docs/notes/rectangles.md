# Two upper bounds for prime-power rectangles

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $\tau(m,n)$ be the largest size of a set of points on the $m$-by-$n$ torus with no three on the image of one integer line. Fix a prime $p$, an exponent $a\ge1$ and $N=p^a$. At height $p^{a+h}$ with $h\ge0$, let $B=h(N-N/p)+N/p$. Use the [two lists of directions](binary-counting.md), containing $N$ long directions and $B$ others. These are bounds on the maximum at specific heights. They do not determine the least period.

## 1. Square grids

$$
\boxed{\tau(N,N)\le N+p^{\lfloor(a-1)/2\rfloor}+1.}
$$

For $N=1024$ this gives 1,041. The sharper test in the proof gives 1,038. The [Lean statements](../../proofs/Factors/TorusFiveHeavyScale.lean) include both. The excess over $N$ in this bound grows at most on the scale of the square root of $N$. The earlier [density estimate](binary-counting.md) gave 1,210 in this example. We make no claim of sharpness. For instance, for $\mathbb Z_{25}$ there is a separate [classification of maximal arcs by Kiermaier, Koch and Kurz](https://arxiv.org/abs/1401.4340).

**Proof.** Take any cap of size $k$. Follow the tree of the two coordinates, reading their digits from the units place. At each step select a most frequent next vertical digit, then a most frequent next horizontal digit among the remaining points. With $S_j$ the surviving set at depth $j$, the [choice rule](../../proofs/Factors/TorusFiveHeavy.lean) gives $|S_j|\ge\lceil k/p^{2j}\rceil$. Pick any survivor at depth $a$ as anchor.

A rejected point at step $j+1$ uses at least $p^j$ directions through the anchor. Any other survivor at the final depth uses all $N$ long directions. A single direction can serve only one partner. Summing these costs by differences of the sizes and collecting the coefficients of $|S_j|-1$ gives, for any integer $0\le m<k$,

$$
k-1+(p-1)\sum_{j=1}^a p^{j-1}\left\lfloor\frac{m}{p^{2j}}\right\rfloor\le N+B .
$$

The [inductive proof](../../proofs/Factors/TorusFiveHeavyToll.lean) computes the sum after $k-1$ recursively by dividing $m$ by $p^2$ at each step. This works at every height in the family. For the square take $m=N$ when $k>N$. The sum with its factor $p-1$ telescopes to $N/p-p^{\lfloor(a-1)/2\rfloor}$. This proves the claimed bound. For the stronger numerical test set $m=1038$ at $p=2,a=10$.

## 2. A threshold for each positive integer

Use the function
$$
Q_0(z)=z,\qquad Q_{a+1}(z)=z-\lfloor z/p\rfloor+pQ_a(\lfloor z/p\rfloor)
$$
from [the earlier recursion](../../proofs/Factors/TorusFivePrimeCost.lean). If a cap of size $k$ exists on $N$ by $p^{a+h}$, then **for every positive integer $c$**

$$
(c+1)N<ck\quad\Longrightarrow\quad
Q_a(\lfloor(k-1)/c\rfloor)\le B.
$$

This extends the earlier binary test at $c=2$ to every prime and every $c$. The [formal test](../../proofs/Factors/TorusFiveLayerLaw.lean) allows any $z$ with $cz<k$ in place of the floor. The cases $c=3$ give $\tau(729,6561)\le972$ and $\tau(1024,8192)\le1365$. These improve the bounds 1,027 and 1,472 from the earlier recursion with argument $k-N-1$.

**Proof.** Since $k>N\ge2$ we may arrange that the heights have at least two residues modulo $p$. When all agree, divide out a common digit, repeat and return to the original height by divisibility. A triple in the reduced grid would lift by restoring the common factor. Reducing to height one would contradict $k>2$. Consequently no two points agree modulo $N$ in both coordinates. Such a pair would consume all long directions and a point of another height residue needs one as well. See [the normalization and leaf case](../../proofs/Factors/TorusFiveLayerLeaf.lean).

At a set $S$ of depth $j$, put $X=p^j|S|$. Keep positive integers $D,c$ and an integer $z\ge0$ such that

* for every point of $S$, the long directions used by partners inside $S$ number at most $X-D$,
* $X<(c+1)D$ and $cz<|S|$.

Initially $D=k-N$ works. Split by the next vertical digit. For each nonempty part $A$, removing the points of $S$ outside $A$ removes exactly $p^j$ long directions per point. Thus the same $D$ works inside $A$. Put $b_A=\lfloor p^j|A|/D\rfloor$. All $b_A$ are positive and their sum is at most $c$. Hence some $A$ has $b_A z<|A|$. This is the [selection step](../../proofs/Factors/TorusFiveLayerSelect.lean).

Take a largest next horizontal class $T$ in that $A$, so $p|T|\ge |A|$. Write $b=b_A$. Increase $D$ by $p^{j+1}|T|-p^j|A|$ and pass to $T$ with $b$ in place of $c$. The first two inequalities persist. The third holds with
$$
z'=\max(\lfloor z/p\rfloor,z-(|A|-|T|)).
$$
The [cost comparison](../../proofs/Factors/TorusFiveLayerCost.lean) gives
$$
Q_{n+1}(z)\le |A|-|T|+pQ_n(z').
$$
Every point in $A$ outside $T$ uses at least $p^j$ directions from the second list. The [induction](../../proofs/Factors/TorusFiveLayerBranch.lean) therefore finds an anchor using at least $p^j Q_{a-j}(z)$ such directions. At the final depth there is just one point and $z=0$. Starting at depth zero gives the stated test.

These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean proofs are under the [MIT license](../../LICENSE).
