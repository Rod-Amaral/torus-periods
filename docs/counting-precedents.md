# Earlier splitting arguments from the theory of measurements

[Literature review](literature.md) · [The torus theorem](notes/two-axes.md) · [Completing lists](notes/repair-criterion.md)

**What carries over?** At a width $pq$ with distinct primes, a counting argument in Short and Barrett already gives the splitting of an exact multiple cover into single covers. A construction of Baumeler, Feix and Wolf gives a corresponding obstruction for lists at widths divisible by three distinct primes. Those facts change the attribution of the list problem. The [Lean classification](../proofs/Lifts/TorusFiveArborDoubleLaw.lean) also treats congruences at successive powers of a prime and requires the counterexamples to be full sets with no three points on a torus line.

This page translates earlier results into the notation of this project. The translations and the small enumeration below are supplementary mathematical arguments. The Lean development proves its classification independently.

## The common equation

For squarefree $m$, each point gives one pair of residues $(y_i,x_i)$ at each prime factor. Regard $y_i$ as a question and $x_i$ as the answer. The Chinese remainder theorem identifies a congruence-preserving rule $X=u(Y)$ with a tuple of arbitrary functions $f_i$ on the individual prime fields. Let $T(y,x)$ count points with the specified residues, allowing repeated points. The constant-count condition is

$$
\sum_y T\bigl(y,(f_i(y_i))_i\bigr)=k
\qquad\text{for every tuple of functions }(f_i)_i .
$$

For $k>0$, dividing by $k$ gives the normalization of a classical process against every product of deterministic local operations. Compare [Baumeler and Wolf, equations (10)–(11) and Theorem 5](https://arxiv.org/pdf/1507.01714#page=8) and the [identity representations of Eftaxias, Weilenmann and Colbeck, p. 8](https://eprints.whiterose.ac.uk/id/document/2998883#page=8). A sheet is a nonnegative integer array with constant count one. A constant choice of all the $f_i$ shows that this array has exactly one entry per output tuple. Splitting a list into $k$ sheets requires a sum of $k$ such arrays.

The [tilted-column theorem](notes/nonlinear-projections.md) is the bridge from the geometry. For exact counts, testing all tilted columns is equivalent to testing every congruence-preserving rule. With a prime power $p^a$, the choices of outputs at different inputs must respect agreement modulo $p,p^2,\ldots,p^a$. At $a>1$ this restricts the allowed functions.

## Two factors

The proof of [Short and Barrett, Theorem 2, pp. 5–7](https://arxiv.org/pdf/0909.2601#page=6) repeatedly subtracts a basic measurement supported on positive entries. Here is the integer version for two distinct primes. It uses just the equation above. Write the two questions as $i,j$ and the answers as $a,b$.

Take any $k>0$. If one can fix $i$ and choose $j=j(a)$ so that $T(i,j(a),a,b)>0$ for every $a,b$, subtract one from each such entry. The entries removed form a sheet. Indeed, given the two functions, $i$ determines $a$, then $a$ determines $j$ and $j$ determines $b$. The same argument applies with the two factors exchanged.

Why must one choice work? Suppose both fail. For each $i$ choose $a_i$ so that for every $j$ some $b_{ij}$ gives zero. For each $j$ choose $b_j$ so that for every $i$ some $a_{ij}$ gives zero. Hold $i,j$ fixed. In the constant-count equation change just the answers at $i$ and $j$ and take the alternating sum of the four equations. All other terms cancel, giving

$$
T(i,j,a_i,b_j)+T(i,j,a_{ij},b_{ij})
=T(i,j,a_i,b_{ij})+T(i,j,a_{ij},b_j)=0.
$$

Both summands on the left vanish. The functions $i\mapsto a_i$ and $j\mapsto b_j$ now yield zero hits, a contradiction. Subtraction reduces $k$ by one. Iteration splits the list. The [proof for two arbitrary prime powers](notes/two-axes.md#splitting-with-two-prime-powers) must also handle dependencies between successive digits.

## Three factors

Use the circular identity and circular bit-flip example of [Baumeler, Feix and Wolf, Figure 3](https://arxiv.org/pdf/1403.7333#page=4), also discussed in [Baumeler and Wolf, Figures 6 and 12](https://arxiv.org/pdf/1507.01714#page=12). For each output triple of bits $x$ and each bit $t$, include the entry with

$$
y_i=x_{i-1}\mathbin{\oplus}t \qquad(i\bmod 3),
$$

where $\oplus$ is addition modulo two. This gives 16 entries. For any three binary functions $x_i=f_i(y_i)$ there are exactly two hits.

* If any function is constant, follow the cycle from its fixed output. Each $t$ gives exactly one hit.
* Otherwise every function is the identity or a flip. Going around the three positions gives a net flip for one $t$ and no flip for the other. The first gives zero hits and the second gives two.

A sheet would have to choose one $t(x)$ for each output triple, by the constant tests. If two triples differing in just coordinate $i$ chose different bits, their inputs at $i$ would differ. One function at $i$ could then produce both requested answers, and constant functions work elsewhere. This would give two hits in the sheet. Thus $t(x)$ is constant along all edges of the binary cube and hence constant everywhere. Taking the three identity functions gives either zero or two hits, which rules out the sheet.

To obtain a list at any $m$ with at least three distinct prime factors, use three of its prime-power components. In each, label a column residue by zero when it is zero modulo the underlying prime and one otherwise. Give each column two entries by the displayed rule, using these three labels as $x$ and taking the resulting bits as the actual height residues in the three components. Use height zero in all other components. For any compatible rule, evaluating it on the two allowed heights in each component and taking the output label gives three binary functions. Each binary hit determines a unique column by the actual outputs of the rule. Hence the list has count two. Restricting the rules to outputs zero and one in the chosen components and zero elsewhere would turn any sheet into a sheet of the binary example. Such rules exist because each binary function can be extended by reading the input modulo the underlying prime. This proves an obstruction for lists.

These height assignments need not give a cap. The [torus construction](notes/two-axes.md#an-obstruction-at-three-coprime-factors) uses additional height digits and a separate argument excluding every collinear triple. Its explicit width-30 example also has a five-cycle of pairs that would require opposite colors. The proof of the [sharp deficit threshold](notes/repair-criterion.md) asks a different question about adding entries to an incomplete list.

The [small enumeration](../tools/check_counts.py) checks all 64 choices of three binary functions and the 256 possible selections of one entry per output triple. Run `python tools/check_counts.py` from the repository root.
