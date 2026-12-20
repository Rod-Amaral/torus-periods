# A stronger lower bound for all widths with repeated odd prime factors

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

**Theorem.** For every odd prime $p$ and $a\ge2$, $\tau(p^a,p^{2a})<2p^a$. Hence every period at any width with $v_p(m)=a$ is divisible by $p^{2a+1}$. The [seven-power construction](seven-powers.md) supplies the matching period at $343=7^3$, giving **$L(343)=7^7=823543$**.

The [general construction](prime-cubes.md) now gives the matching period $p^7$ at width $p^3$ for all primes $p\ge7$.

More generally, every positive period $M$ at $m>1$ satisfies

$$
m^2 \prod_{\substack{p^2\mid m\\p\ \mathrm{odd\ prime}}}p\ \mid\ 2M.
$$

Each repeated odd prime occurs just once in the product. This extends the [odd-square argument](odd-prime-squares.md) to all higher exponents. The formal statements are in [TorusOddPowers.lean](../TorusOddPowers.lean).

## Direction budget

Suppose a full set exists. Repeated row matching makes a transversal $(x,pz_x)$ on the width $p^a$ with $z_x$ a 1-Lipschitz function of $x$ in base $p$. More explicitly, choose the residue of $y$ mod $p$ at an anchor, then prescribe successive digits of $x$ while preserving one more digit of $y$ at every step. Translate the anchor vertically. For $a=2$ this already gives the graph excluded by Torus.Square.impossible.

Write $H=p^{a-1}$. From a fixed point, charge every other point of horizontal difference $X$ of order $j$ the weight $p^j$. The total charge is $a(p-1)H$, since there are $p^{a-j}-p^{a-j-1}$ choices at each order $0\le j<a$.

Consider classes $(d,r)$ where $0\le d<a$ and $r\in\mathbb F_p$ is nonzero, allowing also $r=0$ at $d=a-1$. A point belongs to the class if $\Delta z\equiv p^d rX\bmod p^{j+1+d}$. Every point belongs to some class. Divide $\Delta z$ by $p^j$, remove up to $a-1$ further factors of $p$, then divide its residue by the unit $X/p^j$ modulo $p$.

Each class has capacity $H$. For a point in the class, the congruence $\Delta z\equiv p^d tX\bmod p^{a+d}$ has exactly $p^j$ solutions $t$ modulo $p^a$, all reducing to $r$. No two partners through the fixed point can share such a $t$. If $t$ is a unit the common direction on the original torus is $(t^{-1},p^{d+1})$, using the inverse modulo $p^a$. For a nonunit we have $d=a-1$ and the direction is $(1,p^a t)$. Either way two partners on one direction would violate the cap condition.

There are $a(p-1)+1$ classes. Reserve the $p-1$ unit classes $(0,r)$ and the additional class $V=(1,1)$. Their combined charge must be at least $(p-1)H$ because the other classes can hold only the rest. If only $p-2$ unit classes are occupied, each of these and $V$ must be full.

## The tree of digits

A vertex at depth $j$ consists of points with a fixed horizontal prefix of $j$ digits, read least significant first. Its $p$ children have the next digit $i$ and share the next output digit $f(i)$ by the Lipschitz property. Call the vertex active if $f$ is nonconstant. At an active vertex every pair of children with different outputs consumes a whole unit class through any point of the first child, namely the slope $(f(k)-f(i))/(k-i)$. Indeed the other child has $p^{a-j-1}$ points of weight $p^j$. These slopes are injective in the partner child and disjoint from all unit slopes used above or below along a path. Thus each point has either $p-1$ or $p-2$ such unit classes. In particular every path has an active vertex.

Take a deepest active vertex. The set $S$ of nonzero slopes left over from its ancestors is the same at every point of the vertex. At input $i$, the number of children of different output is either $|S|$ or $|S|-1$. The fiber sizes are therefore $p-|S|$ and $p-|S|+1$. They cannot all be equal and bigger than one since $p$ is prime and $f$ nonconstant. There must be a full input where all of $S$ is used. If a fiber $G$ of such inputs had size at least two, the product of the slopes to children outside $G$ would be the same at every $x\in G$. The numerators are fixed and nonzero. Thus the polynomial $\prod_{y\notin G}(X-y)$ would be constant nonzero on $G$ and zero elsewhere. Its sum over the field would be nonzero, impossible since its degree is below $p-1$. Hence $|S|=p-1$, proving that no ancestor was active. This step is Torus.Tree.terminal.

All active vertices are therefore incomparable. At any active vertex the fibers of $f$ have size 1 or 2. A nonhorizontal line meets the graph at most twice by distinct slopes. Since $p$ is odd, at most $p-1$ points have a partner in each of the $p$ slope directions, horizontal included. Counting the $p(p-1)$ ordered pairs gives equality for each direction. Thus each active vertex has $p-1$ inputs in double fibers and one singleton. This is Torus.Tree.arc_repeats.

## Why an active vertex must be the root

If the deepest active vertex has a parent, that parent is inactive, as are all its ancestors. Each of its children must be active since no deeper activity is possible and every path meets one active vertex. Write $h$ for the depth of the parent. Inside it, group points into $p^2$ equal blocks by their two next horizontal digits $(i,j)$. The output digit at $h$ is constant, and that at $h+1$ is $f_i(j)$. Project the blocks onto the lines $L(i,j)=f_i(j)-i$, and put $K(i,j)=(i,f_i(j))$. For each block let $\ell$ and $k$ be its line and cell sizes.

Count $V$ at any point in this block in units of $p^{a-2}$. Contributions from outside the parent are a fixed number $e$ independent of the block. Indeed $V$ for a pair first differing at $u<h$ depends only on the first $u+1$ horizontal and $u+2$ output digits. Partner subtrees with those digits contribute multiples of $p^{a-2}$. Other children of the parent contribute $\ell-k$ by the projected line condition. Points in the same child contribute a multiple of $p$ in these units. For every split within that child all descendants are inactive, so the next output digit within either partner branch is fixed. Each entire partner branch then contributes either $H$ or zero to $V$. At a double cell only $p-2$ unit classes are occupied, so $V$ is full. Consequently
$$
\ell+e\le p+k,\qquad k=2\ \Longrightarrow\ \ell+e\in\{2,p+2\}.
$$
These are exactly the hypotheses contradicted by Torus.Tree.crowded. To see the contradiction directly, the average projected line size is $p$ and there is a singleton, so $e\le1$. If $e=0$, a line of size $p+2$ would consist of double cells only, violating parity. Each double cell therefore sits alone on a line of size two. There are $p(p-1)/2\ge p$ double cells and nowhere for a singleton. If $e=1$, every double cell is on a line of size $p+1$ made entirely of doubles, which would force $p+1\mid p(p-1)$.

## Descent

Only the root is active. Within one child all pairs have output difference of order strictly greater than the horizontal difference, since every subsequent vertex is inactive. Restrict to a child, translate, divide the horizontal coordinate by $p$ and the vertical one by $p^2$. This gives a Lipschitz transversal for the same problem with exponent $a-1$. Collinear triples would lift to collinear triples via the diagonal group embedding. Descend to exponent 2 and apply the square obstruction.

This proof only needs the direction budget and Lipschitz transversal at each stage. The smaller transversal need not extend to a full configuration.

## Lean sources

- [Selection](../TorusTreeSelect.lean), [digit arithmetic](../TorusTreeDigits.lean) and [weights](../TorusTreeWeight.lean) define the transversal and its recursive structure.
- [Directions](../TorusTreeRays.lean) and [the budget](../TorusTreeBudget.lean) establish the capacity and total charge.
- [Finite fields](../TorusTreeField.lean), [unit slopes](../TorusTreeUnit.lean), [plane counting](../TorusTreePlane.lean) and [the parent step](../TorusTreeParent.lean) force the root to be active.
- [Descent](../TorusTreeDescent.lean) reduces to [the square obstruction](../TorusSqLines.lean), and [the period theorems](../TorusOddPowers.lean) give the divisibility and exact width-343 results.

The text is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proof is under the [MIT license](../LICENSE).
