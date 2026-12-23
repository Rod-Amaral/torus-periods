# When the smallest possible height works

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Write $\tau(m,n)$ for the maximum size of a set of points with no three on the image of an integer line on the $m$ by $n$ torus. Two points per column is the upper bound. Let $F(m)$ be the first positive height with $\tau(m,n)=2m$ and $L(m)$ the least period of the whole sequence of maxima.

## A test using products of smaller primes

Suppose
$$
m=2^a p_1\cdots p_s>1,\quad a\ge0,\quad 43\le p_1<\cdots<p_s
$$
with all the $p_i$ prime. The list may be empty. Set $m_0=2^a$ and $m_i=m_{i-1}p_i$. Put $D=m^2/\gcd(m,2)$.

**The first full height is $D$ if and only if $p_i\ge2m_{i-1}$ at every step.** When every comparison passes,
$$
\boxed{\quad\tau(m,n)=2m \quad\Longleftrightarrow\quad D\mid n\quad(n>0).\quad}
$$
In general every successful height is divisible by $D$. A failed comparison rules out $D$ itself. See [the lower bound](../../proofs/Factors/TorusFiveStackHeights.lean) and [the final theorems](../../proofs/Factors/TorusFiveStackUnified.lean). Lean uses a list in decreasing order, so its tail holds the smaller primes.

There is also a result for the **least period of the whole sequence**. Suppose $s\ge1$ and the first $s-1$ comparisons pass. Write $p=p_s$ and $r=m_{s-1}$. Then
$$
v_p(L(rp))=2\quad\Longleftrightarrow\quad 2r\le p.
$$
If $s\ge2$ or $2r\le p^2$, the precise formula is
$$
\boxed{\qquad v_p(L(rp))=2+\mathbf{1}_{p<2r}.\qquad}
$$
Here $v_p$ counts factors of $p$ with multiplicity. For $s\ge2$, the penultimate comparison gives $2r\le p_{s-1}^2<p^2$. The results leave the smaller prime exponents of $L(rp)$ undetermined in general.

## Pairwise checks can miss the obstruction

The three primes 43, 89 and 179 pass every two-prime test. The widths $43\cdot89$, $43\cdot179$ and $89\cdot179$ all reach full size at their squares. But 179 falls short of $2\cdot43\cdot89=7{,}654$.

| Width | Factors | $D$ | Full at $D$ | Exponent of largest odd prime in $L$ |
| ---: | --- | ---: | --- | ---: |
| 685,033 | $43\cdot89\cdot179$ | 469,270,211,089 | No | 3 |
| 29,395,187 | $43\cdot89\cdot7681$ | 864,077,018,764,969 | Yes | 2 |
| 61,232 | $16\cdot43\cdot89$ | 1,874,678,912 | No | 3 |
| 950,128 | $16\cdot43\cdot1381$ | 451,371,608,192 | Yes | 2 |

The [example proofs](../../proofs/Factors/TorusFiveStackExamples.lean) check the pairwise comparison, the failures and corresponding exponents, and both successful first heights. The exponent in each successful case follows from the general rule.

## 1. What happens when we add a prime

Take a smaller rectangle of width $r$, height $h$, and a new prime $p$ coprime to $rh$. Suppose there are $2rp$ points at width $rp$, height $hp^2$. Project to the two rectangles of dimensions $(r,h)$ and $(p,p^2)$. In the second rectangle write the coordinates as $(t,z+pZ)$ with $t,z,Z$ digits modulo $p$.

Consider the following [three properties](../../proofs/Factors/TorusFiveStackRule.lean).

1. For a given point and any choice of $t$, there is a point with that $t$, the original column modulo $r$, and the original $z$.
2. The column modulo $r$ and the digit $z$ determine the entire point of the smaller rectangle.
3. The column modulo $r$, $z$ and $t$ determine the original point uniquely.

Call a rectangle rigid for $p$ when all three hold for every such full set. This includes the case where there is no full set.

**Rigidity forces $2r\le p$.** Fix $t$. There are $2r$ points in this section by the projection bound and equality of the total. If two had the same $z$, lift both through all $p$ choices of $t$ using properties 1 and 3. This gives $2p$ distinct points projecting onto at most two points of the smaller rectangle, by property 2. Hence every triple there lies on a line. Removing the common digit $z$ now gives $2p$ points with no three collinear in the $p$-plane. Its maximum is $p+1$ by [Misiak et al., Theorem 1.2](https://arxiv.org/pdf/1406.6713#page=2). This contradiction makes $z$ injective on the original section. See [the proof](../../proofs/Factors/TorusFiveStackCount.lean).

**Rigidity passes to products of coprime rectangles.** Fix the column in one component. The remaining projection is a full set since each section has its upper bound by [slicing](../../proofs/Factors/TorusFiveStackSlice.lean). Apply the three properties in the other component. This gives the required copy in all columns of the new prime and uniqueness within the fixed slice. Interchanging components also fixes the other height coordinate, and the Chinese remainder theorem combines the two answers. See [the product lemma](../../proofs/Factors/TorusFiveStackProduct.lean).

## 2. Why the prime rectangles are rigid

Let $43\le q<p$ be primes and take $(r,h)=(q,q^2)$. Write the coordinates of the first component as $(x,u+qY)$. We may take $p\ge2q$, since the [nearby-prime proof](twin-primes.md) already excludes a full set otherwise.

Use the [two-prime geometry](nearby-primes.md). Call $u$ common when it occurs at all columns $t$ of the other rectangle, and define common $z$ symmetrically. If a common $u$ has a repeated $z$ across distinct $x$, or the reverse happens with the roles interchanged, the averaging argument gives a family of $M\ge(q-2)p$ points with constant $u,z$. We exclude this family even for arbitrarily large $p/q$.

Let $B$ be the number of nonvertical lines of the $(t,Z)$ plane containing at most two family points. The existing [line budget](../../proofs/Factors/TorusFiveStripBudget.lean) gives $B(q-1)+pM\le p^2(q+1)$. In particular $B(q-1)\le3p^2$. In the $(x,Y)$ plane let $n_c$ be the multiplicity at cell $c$. Any pair over one cell determines a nonvertical line in the other plane. It contains exactly those two family points. Thus counting **every ordered pair** and applying Cauchy–Schwarz gives
$$
M^2\le q^2\sum_c n_c^2\le q^2(2B+M).
$$
See [the moment estimate](../../proofs/Factors/TorusFiveStackMass.lean) and [the pair count](../../proofs/Factors/TorusFiveStackPairs.lean). Since $5M\ge4qp$ and $3M\ge4q^2$, we have $M^2\le8q^2B$ and $16p^2\le200B$. This contradicts $42B\le3p^2$. The [inequalities](../../proofs/Factors/TorusFiveStackWall.lean) explain the sufficient cutoff used here.

A common $z$ would give a repeated $u$ since $p>q$. Consequently no $z$ is common, so every occupied $u$ is common by the earlier pencil argument. For such a $u$, each pair $(x,t)$ supports exactly one point of that row. Its digit $z=z(x)$ is independent of $t$, and the argument above shows that the function is injective. For a fixed $x_0$, every graph obtained by choosing
$$
t=c+v\big(z(x)-z(x_0)\big)
$$
is quadratic in $(x,Y)$. Sum these graphs over $v$. At every $x\ne x_0$ the sum is independent of $c$. Interpolation at three such columns makes the sum independent of $c$ everywhere. At $x_0$ the sum is $pY(x_0,c)$, so $Y(x_0,c)$ itself is independent of $c$. See [the interpolation](../../proofs/Factors/TorusFiveStackPanel.lean) and [its application](../../proofs/Factors/TorusFiveStackRigid.lean). These statements give all three properties.

## 3. Including the binary rectangle

At width $2^a$, $a\ge2$, take height $2^{2a-1}$. The [earlier transition proof](transition.md) gives at most one point of fixed $z$ in each section $t$ and a full set of copies along every occupied short line. Use the horizontal direction to see that all copies have the same binary height. The vertical direction supplies the copies in the original binary column. At width two the binary grid has only two possible heights. In one column, different $z$ values must use different binary heights because two points with different $z$ share a section of the form $t-vz=c$. Both $z$ values in the column therefore fix their binary heights. See [width two](../../proofs/Factors/TorusFiveStackSmall.lean) and [the binary proof](../../proofs/Factors/TorusFiveStackBinary.lean). With no binary component, use [the trivial base](../../proofs/Factors/TorusFiveStackStep.lean).

## 4. Completing the test and reading the period

For a rigid rectangle, the extension at height $hp^2$ reaches full size exactly when the original rectangle is full and $2r\le p$. Necessity was proved above. Sufficiency uses the labeled product construction of [Henriksson, Lemma 3 and Theorem 4](https://zenodo.org/records/24969680/files/Torus-Periods.pdf#page=3), via the [transfer theorem](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusTransferProduct.lean). [Induction](../../proofs/Factors/TorusFiveStackChain.lean) gives rigidity for every successive step and the [resulting test](../../proofs/Factors/TorusFiveStackMain.lean). Slicing to each prime component gives the necessary divisibility by $D$. A full set at $D$ gives full sets at all its multiples by monotonicity.

Finally, when the smaller rectangle is full, an exponent of two at $p$ in the least period would force full size at $hp^2$ by the [amplification criterion](https://github.com/Rod-Amaral/torus-periods/blob/v1.4.0/TorusAmplify.lean). The transfer theorem gives an upper exponent two for $2r\le p$ and three for $2r\le p^2$. The lower bound two follows from the prime plane. See [the period proof](../../proofs/Factors/TorusFiveStackPower.lean). The first height and the least period answer different questions.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
