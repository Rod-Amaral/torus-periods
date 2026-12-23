# Products of two nearby odd primes

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $\tau(m,n)$ be the largest size of a set of distinct points on the $m$-by-$n$ torus with no three on the image of one integer line. Write $L(m)$ for its least positive period as the height runs from one onward.

**Theorem.** For primes $q,p$ with $q\ge23$ and $q+4\le p<2q$,

$$
\boxed{L(qp)=(qp)^3.}
$$

The [proof](../../proofs/Factors/TorusFiveStripFour.lean) also gives the equivalence for every positive shift. The formal bound $q\ge21$ is equivalent under primality. The argument here leaves twin primes open.

| Width | Factors | Least period |
| ---: | --- | ---: |
| 589 | $19\cdot31$ | 204,336,469 |
| 667 | $23\cdot29$ | 296,740,963 |
| 943 | $23\cdot41$ | 838,561,807 |
| 1,517 | $37\cdot41$ | 3,491,055,413 |
| 4,087 | $61\cdot67$ | 68,267,486,503 |

The first example uses the additional [arithmetic test](../../proofs/Factors/TorusFiveStripObstruction.lean) in Section 4, which has no cutoff at 23.

## 1. Why one rectangle settles both primes

The finite method and labeled product are due to [Henriksson, Lemma 3, Theorem 4 and Corollary 6](https://zenodo.org/records/24969680/files/Torus-Periods.pdf). The odd-prime values $\tau(q,q^2)=2q$ and $L(q)=q^2$ follow from [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2).

The transfer bound at the two primes makes both exponents in $L(qp)$ at most three, since $2p\le q^2$ and $2q\le p^2$. If the exponent at $p$ were at most two, the amplification criterion would give $\tau(qp,q^2p^2)=p\tau(q,q^2)=2qp$. Exchanging the primes gives the same conclusion for $q$. Thus it suffices to show
$$
\tau(qp,q^2p^2)<2qp.
$$
See [the period calculation](../../proofs/Factors/TorusFiveStripPeriod.lean).

## 2. Two points in each column

Assume a full set of $2qp$ points exists. Reduce coordinates in the two components and write a point as
$$
(x,u+qY),\qquad (r,z+pZ).
$$
Here $x,u,Y$ are digits modulo $q$ and $r,z,Z$ are digits modulo $p$. A triple is forbidden when it lies on a line in each component, by the Chinese remainder theorem.

For each $t,c\in\mathbb F_p$, the section $r-tz=c$ lies on one line in the second component. It therefore has at most $2q$ points. For fixed $t$ all $p$ sections partition the points, so each has exactly $2q$.

In any such section, every $x$ occurs twice. At full size the row matching lemma gives a copy of every occupied $u$ at each $x$. If there were just one $u$, removing that digit would give $2q$ points in a plane with maximum $q+1$. Thus there are exactly two values of $u$ and one point of each at each $x$. This [two-digit result](../../proofs/Factors/TorusFiveSheetFibers.lean) holds at the minimum full height for every prime-power width. All these statements have versions with the primes interchanged.

For fixed $(x,u)$ there can be only one $z$ in the entire set. Otherwise two points with different $z$ share a section for a suitable $t$, contrary to uniqueness. Similarly $(r,z)$ determines $u$.

Call $u$ common if it appears for every $r$. Start at a point with digits $u,z$. If some column $x'$ never uses $z$, take the $p$ different sections through this point, one for each $t$. Each has a point with $x',u$. All those points have $z'\ne z$, so none can lie on two of the sections. Their $r$ values are distinct by uniqueness for $t=0$. Hence $u$ is common. This is the [pencil argument](../../proofs/Factors/TorusFiveStripUniversal.lean).

We may now orient the primes to obtain a common $u$ with a repeated value of $z$ across columns. Indeed, if some $z$ appears at every $x$, interchange sides and use $p>q$ for a repetition. Otherwise all occupied $u$ are common. Fix $r$. There are $2q>p$ points and some two have the same $z$. They share $u$ and have different $x$. See [the choice of orientation](../../proofs/Factors/TorusFiveStripChoice.lean).

## 3. Averaging parabolas

In the chosen orientation the common $u$ gives one point at every $(x,r)$, with $z=z(x)$. Take a repeated value $z_0$. For fixed $t,c$ take the section
$$
r=c+t(z(x)-z_0).
$$
The graph of $x\mapsto Y(x,c+t(z(x)-z_0))$ has no three collinear in the $q$-plane. Indeed a collinear triple there lifts after restoring the common digit $u$. By the tangent calculation for a full graph this function is quadratic. Its sum over $t$ is still quadratic.

At $x$ with $z(x)\ne z_0$ the sum runs through all $r$ and is independent of $c$. If there are three such columns, interpolation makes the sum independent of $c$ everywhere. In a column with $z(x)=z_0$ it equals $pY(x,c)$. The characteristic is $q\ne p$, so $Y(x,c)$ itself is independent of $c$ there. Two such columns would put $2p$ points on a common line of the first component, with second component reducible by removing $z_0$ to a plane of maximum $p+1$. This is impossible. See the [sum](../../proofs/Factors/TorusFiveStripCurve.lean), [interpolation](../../proofs/Factors/TorusFiveStripAverage.lean) and [line contradiction](../../proofs/Factors/TorusFiveStripRigid.lean).

At most two columns are outside the repeated value. Returning to the original order $q<p$, we obtain a [family](../../proofs/Factors/TorusFiveStripConcentrate.lean) of $M\ge(q-2)p$ points sharing $u,z$. The other orientation gives $M\ge(p-2)q$, which suffices too.

## 4. Counting sparse lines

After removing the two common digits, look at the projections to the two affine planes, retaining multiplicities. Every nonvertical line in the $p$-plane contains at most $q+1$ points by projection to the $q$-plane.

Choose a representative at each occupied $q$-plane point. Every other point here joins its representative on a nonvertical $p$-line, since $x,u,r$ determine the original point. This line contains exactly two members of the family. A third would be collinear with the pair in both planes because the $q$-plane pair coincides. Each of the $M-q^2$ or more extra points accounts for a different such line.

Let $B_p$ be the number of nonvertical $p$-lines with at most two points. Summing the deficits from $q+1$ over the $p^2$ nonvertical lines gives
$$
(M-q^2)(q-1)\le B_p(q-1)\le p^2(q+1)-pM.
$$
The right side is at most $3p^2$. Hence
$$
\big((q-2)p-q^2\big)(q-1)>3p^2
$$
is sufficient for the obstruction. This proves the formula when $q<p<2q$, $2p\le q^2$ and the strict inequality holds. See the [pair argument](../../proofs/Factors/TorusFiveStripPair.lean), [count](../../proofs/Factors/TorusFiveStripCount.lean) and [examples](../../proofs/Factors/TorusFiveStripCases.lean).

## 5. Counting empty cells as well

Let $H$ count unoccupied $p$-plane cells. Reversing the deficit argument, extra points at occupied $p$-cells are at most $B_q$, where
$$
B_q(p-1)\le q^2(p+1)-qM\le q(q+2p)\le 3p(p-1).
$$
Consequently $H\le p^2-M+3p\le p(p-q+5)$. See [the bound on holes](../../proofs/Factors/TorusFiveStripHoles.lean).

Under the hypotheses of the theorem, $B_p\ge M-q^2\ge p-2$. Each of $p-2$ chosen lines has at least $p-2$ empty cells and two distinct lines meet at most once. Counting their union gives
$$
2H\ge 2(p-2)^2-(p-2)(p-3)=(p-2)(p-1).
$$
Combining bounds forces $2q<p+13$. As $p$ is odd, $2q\le p+11$. For $q\ge21$ this implies the strict inequality in Section 4, a contradiction. See the [union estimate](../../proofs/Factors/TorusFiveStripUnion.lean), [distance bound](../../proofs/Factors/TorusFiveStripDistance.lean) and [final arithmetic](../../proofs/Factors/TorusFiveStripOuter.lean).

These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean proofs are under the [MIT license](../../LICENSE).
