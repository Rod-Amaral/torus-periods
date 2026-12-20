# Least periods at odd prime-square widths

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

This supplement extends [torus-periods v1.0.2](https://github.com/Rod-Amaral/torus-periods/releases/tag/v1.0.2). These results appear in v1.1.0. It makes no claim of priority. The argument below proves minimality without enumerating configurations.

## Result

Let $\tau(m,n)$ be the largest size of a set of distinct points of $\mathbb Z/m\times\mathbb Z/n$ with no three on one translate of a cyclic subgroup. Let $L(m)$ be its least positive period in $n$ starting at height one. For every odd prime $p$,

$$
L(p^2)=p^5.
$$

At widths $9,25,49$ the least periods are $243,3125,16807$, respectively. In contrast, the single-prime case $L(p)=p^2$ follows directly from [Misiak et al., Theorem 1.2(1) and (3)](https://arxiv.org/pdf/1406.6713#page=2).

In fact $p^5$ divides every period at every width $m$ with $p^2\parallel m$. If $p\ge2m/p^2$, the exponent of $p$ in $L(m)$ is exactly 5 because the existing upper bound has exponent 5. All the improvements combine. Every period $M$ at $m>1$ satisfies

$$
m^2 \prod_{\substack{p^2\parallel m\\ p\ \mathrm{odd\ prime}}}p\ \mid\ 2M.
$$

For instance, at $m=225=3^2\cdot5^2$ the lower divisor for $M$ increases from $50{,}625$ to $759{,}375$. This is a divisibility statement and does not determine $L(225)$.

The existing period construction gives $p^5$ as a period at width $p^2$. The full-component lemma in [TorusFloor.lean](../TorusFloor.lean) implies that a period $M$ for such a width $m$ requires $\tau(p^2,p^{v_p(M)})=2p^2$. A configuration stays admissible when the height is multiplied and the second coordinates are scaled by the same factor. It therefore suffices to prove

$$
\tau(p^2,p^4)<2p^2.
$$

## 1. Select one point at each horizontal coordinate

Suppose there were a configuration of size $2p^2$. Start at one point of vertical coordinate $y_0$. By [the row matching lemma](../TorusShear.lean), we can find one point in each horizontal residue class modulo $p$ with vertical coordinate congruent to $y_0$ modulo $p$. From the chosen point in each class, apply the lemma again to prescribe the full horizontal coordinate while retaining the vertical coordinate modulo $p^2$. Translate by $-y_0$ vertically.

We now have a subset of $p^2$ points $(x,pz_x)$, one per $x$ modulo $p^2$, satisfying

$$
x'\equiv x\pmod p\quad\Longrightarrow\quad z_{x'}\equiv z_x\pmod p.
$$

For a fixed point $A$ write $C,G,H$ for its column, group and cell.

| Block | Values shared with $A$ | Size |
| --- | --- | --- |
| $C$ | $x\bmod p$ | $p$ |
| $G$ | $z\bmod p$ | $g$ |
| $H$ | $x\bmod p$ and $z\bmod p^2$ | $n$ |

Then $H\subseteq C\subseteq G$ and $p\mid g$.

## 2. Count the partners of a point

In each family below, fixing the displayed residue specifies a line on the selected graph. The parameter $t$ runs modulo $p^2$.

| Family | Residue | Parameters | Direction in the original torus |
| --- | --- | --- | --- |
| $U_t$ | $x-tz\bmod p^2$ | $p\nmid t$ | $(t,p)$ |
| $V_t$ | $z-ptx\bmod p^3$ | all $t$ | $(1,p^2t)$ |

For any fixed parameter, each point has at most one other point with the same residue. Two partners would give a forbidden triple. Count the parameters used by other points through $A$.

* Outside $G$, both $\Delta x$ and $\Delta z$ are units. Exactly one unit $t$ solves $\Delta x=t\Delta z\bmod p^2$.
* In $C\setminus H$, both differences have order one at $p$. There are $p$ unit solutions to the same equation.
* In $G\setminus C$, there is one solution of $p t\Delta x=\Delta z\bmod p^3$.
* In $H\setminus\{A\}$, there are $p$ solutions of that last equation.

Consequently

$$
p^2-g+p(p-n)\le p^2-p,\qquad
g-p+p(n-1)\le p^2.
$$

Equivalently $p^2+p\le g+pn\le p^2+2p$. Since $p\mid g$, at least one inequality is an equality. Call $A$ **saturated** if $g+pn=p^2+2p$. Then every $V_t$ through $A$ has a partner. At each point that is not saturated, every $U_t$ has a partner.

There must be a saturated point. Otherwise the classes of $U_1$ would partition the odd number $p^2$ into pairs.

## 3. Project a line one digit down

Write $W_t$ for the residue $z-ptx\bmod p^2$. Let $P$ be the set of points with the same $W_t$ as $A$. Within $C$ this set is exactly $H$. Across the $p$ parameters $s\equiv t\bmod p$, every point of $P$ outside $C$ is a partner exactly once. Indeed $\Delta x$ is a unit, so there is a unique $V_s$ solution, and reduction modulo $p^2$ gives $s\equiv t\bmod p$.

An internal partner in $C$ for one such parameter is a partner for all $p$ of them, because $p\mid\Delta x$. Thus $|P|\le n+p$. If there is an internal partner, $P=H$. If $A$ is saturated and $P$ has an outsider, all $p$ parameters have different outside partners, so $|P|=n+p$.

Take a saturated $A$. For any $D\in G\setminus C$, choose a parameter connecting $A$ and $D$ in the second family. The projected line $P$ is the same at both ends. Hence

$$
n_A+p=|P|\le n_D+p.
$$

The points have the same $g$. The upper bound in Section 2 now forces $n_D=n_A$ and makes $D$ saturated.

## 4. The parity contradiction

For a saturated point, $g\le p^2$ gives $n\ge2$ and $n\le p$ gives $g\ge2p$. Choose another point of its cell and a $V_t$ joining them. The projected line is exactly $H$ by Section 3. All points of $H$ are saturated since they have the same $g,n$. The classes of $V_t$ pair them within $H$. Thus every saturated cell has even size.

There is another entire column in the group because $g\ge2p$. All its points are saturated by Section 3, so that column is a union of even cells. Its size is the odd prime $p$, a contradiction.

## Formal verification

| Lean source | Argument |
| --- | --- |
| [TorusSqGraph.lean](../TorusSqGraph.lean) | Selection, blocks, and the two families of lines |
| [TorusSqCount.lean](../TorusSqCount.lean) | Partner counts and existence of a saturated point |
| [TorusSqLines.lean](../TorusSqLines.lean) | Projected lines, propagation, parity and the strict bound |
| [TorusSquares.lean](../TorusSquares.lean) | Every-period divisibility, least periods and numerical examples |
| [TorusSqFactors.lean](../TorusSqFactors.lean) | Combined lower divisor and exact exponents for large prime-square factors |

The Lean counts include the point itself and then remove its contribution. The final theorem `Torus.odd_square_iff` states that a shift works exactly when it is positive and divisible by $p^5$. Use the following commands at the root of the repository.

```sh
lake exe cache get TorusSupplement
lake build
lake env leanchecker --fresh -v TorusSupplement
```

The Lean proofs are under the [MIT license](../LICENSE). The text is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
