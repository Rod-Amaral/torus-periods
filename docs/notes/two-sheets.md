# A unique split into two layers at simultaneous minimum heights

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

Let $m,n$ be positive, with $m>1$. For each prime power $p^a$ exactly dividing $m$, write $L(p^a)=p^{h_a(p)}$. Assume that
$$v_p(n)=h_a(p) \quad\text{for each such }p^a.$$
A cap has no three points on one wraparound line. Suppose there is a cap with $2m$ points on the $m$ by $n$ torus. Then **there is exactly one way, up to exchanging the two layers, to split the cap into two layers of $m$ points with the following property**. For every integer function $u$ respecting congruences modulo every divisor of $m$, the selection
$$X\equiv u(Y)\pmod m$$
picks one point of each layer. In particular every column has one point of each layer, and so does every tilted column $X=tY+c\bmod m$. See [two_sheets](../../proofs/Geometry/TorusFiveArborBoxDouble.lean).

A pair that can be chosen together must be on opposite layers. Conversely, for a subset of $m$ points, meeting each tilted column exactly once amounts to forbidding pairs that can be chosen together. Indeed for any fixed slope the $m$ tilted columns partition the subset. The [pair test](../../proofs/Geometry/TorusFiveArborTiltShared.lean) and [count theorem](nonlinear-projections.md) extend this to all the allowed functions. Thus the theorem supplies a single two-coloring with this property, determined by the color of one point.

The result applies to arbitrarily many prime factors. For example, at an odd squarefree width it applies to any cap of size $2m$ at height $m^2$. Existence of such a cap is an additional condition. The [earlier spacing criterion](spaced-primes.md) decides existence in a range of cases.

## 1. Local labels

The label at $p$ of a point is $Y\bmod p$. The only condition on labels needed for the split is that **at each prime separately**, the labels distinguish all points on any one tilted column. The number of points on each tilted column can be any fixed $k$. Under this condition there is a unique partition into $k$ layers, each meeting every allowed selection once. See [the partition theorem](../../proofs/Geometry/TorusFiveArborBoxLayers.lean) and [uniqueness of the layer containing one point](../../proofs/Geometry/TorusFiveArborBoxUnique.lean).

For a full cap at the specified height, fix the tilted column in every other component. The remaining projection is a full cap on $p^a$ by $p^{h_a(p)}$. In fact it has at most $2p^a$ points and the sum over all choices of the other intercept is the sum of those upper bounds. Shearing the first coordinate in this remaining rectangle preserves the cap because $h_a(p)\ge a$. At the minimum height the two points in each column have different labels by [the prime-power result](../../proofs/Factors/TorusFiveSheetFibers.lean). This proves [separation on tilted columns](../../proofs/Geometry/TorusFiveArborBoxFactor.lean) for [all the primes](../../proofs/Geometry/TorusFiveArborBoxMinimum.lean).

## 2. Matching across one change

By the Chinese remainder theorem the selection can be made by giving a separate compatible rule $u_p$ on each factor $p^a$. Call the list of rules a state. Every state chooses $k$ points by [the counting identity](nonlinear-projections.md). Two points chosen together also lie on an ordinary tilted column, so their labels differ at each prime.

Change the rule just at $p$. Each $p$-label that occurs before the change must occur afterwards. To see this, [apply the new rule only to heights carrying this label](../../proofs/Geometry/TorusFiveArborBoxSwitch.lean). This preserves compatibility because two different labels disagree already modulo $p$. If the label disappeared, this change alone would remove one point and gain none. Thus matching by the $p$-label gives a [bijection](../../proofs/Geometry/TorusFiveArborBoxAtlas.lean).

## 3. The two orders around a rectangle agree

Consider two primes $p,q$. Use the following square of states, with the matched points shown as letters.
$$
\begin{matrix}
 x & \xrightarrow{\ p\ } & y\\
 \big\downarrow q && \big\downarrow q\\
 z & \xrightarrow{\ p\ } & w
\end{matrix}
$$
Initially perform just the top, left and bottom matches. We show that $w$ has the same $q$-label as $y$.

Suppose the $q$-label changes from $x$ to $y$. Apply the vertical rule change in both columns only at the $q$-label of $x$. This leaves $y$ selected on the right, so the $p$-label of $x$ must still be represented on the left. The old point $x$ was the only one with that $p$-label. The vertical change picks $z$ in its place. Thus $z$ has the same $p$-label as $x$. This implication works from any corner.

If the $p$-label changes from $x$ to $z$, applying the implication with the primes interchanged at both left corners gives the desired agreement on the right. Otherwise all four points have the same $p$-label. Match $y$ downwards to $v$. If that move changed the $p$-label, using the implication at $y$ and $v$ would force both horizontal matches from them to preserve their common $q$-label. Their left endpoints would be $x,z$ by uniqueness there, contradicting equality of the $p$-labels at $x,z$. Hence $v=w$. This is [the square identity](../../proofs/Geometry/TorusFiveArborBoxSquare.lean).

## 4. Joining all choices

Start at one point in one state. Extend its choice of point to all states by allowing one more prime to vary at each step. The square identity guarantees that the matchings for previously added primes are preserved. See [the induction](../../proofs/Geometry/TorusFiveArborBoxTransport.lean). If the chosen point at one state also occurs in another, changing the rules one prime at a time between them keeps it selected throughout. Hence the chosen points really form [one layer](../../proofs/Geometry/TorusFiveArborBoxSheet.lean) of the original list. Removing it preserves the label condition and decreases $k$ by one. Two candidate layers sharing one index agree under every single-prime change and must coincide everywhere.

## 5. A direct arithmetic test for the layer

At the simultaneous minima the split has a particularly simple form. Choose any one point $i$. The layer containing it is exactly
$$\{j:\gcd(m,Y_j-Y_i)>1\}.$$
Every point in the other layer has a height difference from $i$ coprime to $m$. In particular **for each prime dividing the width the two layers use disjoint sets of height residues**. Within a layer the shared prime can depend on the pair of points.

Here is a short way to see the mechanism. Start with any allowed selection. At each prime $p$ replace its rule on just the residue $Y_i\bmod p$ by the constant $X_i$. This [forces the selection to contain $i$](../../proofs/Geometry/TorusFiveArborBoxForce.lean). It leaves all choices unchanged at points whose height difference from $i$ is coprime to $m$.

* If the original selection contains another point of the same layer as $i$ with such a difference, the modified selection would contain two from that layer. This proves [the within-layer claim](../../proofs/Geometry/TorusFiveArborBoxJoined.lean).
* If the original selection contains a point $j$ of a different layer, the modified selection still contains one point from that layer. This point must differ from $i$ in label at every prime by the separation condition. It therefore also occurred in the original selection and must be $j$. This proves [the cross-layer claim](../../proofs/Geometry/TorusFiveArborBoxApart.lean).

A triple using both layers cannot be collinear. Indeed $m\mid n$ and the triple has a pair with invertible height difference modulo $m$. A line through that pair lies on a [tilted column](../../proofs/Geometry/TorusFiveArborBoxLine.lean) modulo $m$, which meets each layer only once. Thus to construct a full cap at these heights it suffices to find two caps of size $m$ meeting all tilted columns once and having disjoint label sets at each prime. The converse also holds. This is [side_iff](../../proofs/Geometry/TorusFiveArborBoxSide.lean).

## 6. One prime can have an arbitrary height exponent

Let the width be $p^a r$ with $r>1$ and $p\nmid r$. Assume the minimum-height condition only at the primes dividing $r$. Then **a decomposition into two layers still exists**. Each meets every compatible selection exactly once. See [one_free_prime](../../proofs/Geometry/TorusFiveArborBoxFree.lean). Neither uniqueness nor the arithmetic test of Section 5 is asserted in this extension.

Fix a compatible selection rule on $p^a$. The selected family has [two hits for each tilted column modulo $r$](../../proofs/Geometry/TorusFiveArborBoxExtract.lean) and satisfies the separation condition there. This uses the count for the whole width, the Chinese remainder theorem and the fact that any selected pair fits some tilted column. Thus each family splits over $r$ with its own arithmetic test. We must choose consistent names for its two layers as the rule on $p^a$ varies.

If the height residue modulo $p$ varies, there are two [reference points](../../proofs/Geometry/TorusFiveArborBoxBase.lean) $i,j$ with different residues that are selected together by some rule on $p^a$ and some rule on $r$. To find them take points with different residues, which can be selected together at $p$. In this family choose points from opposite layers at $r$ that still have different residues at $p$. Their height difference is a unit modulo $r$, so some tilted column there contains both.

For each point $l$ use this fixed test to specify the first layer.
$$
\begin{cases}
\gcd(r,Y_l-Y_j)=1 & \text{if } Y_l\equiv Y_i\bmod p,\\
\gcd(r,Y_l-Y_i)>1 & \text{otherwise}.
\end{cases}
$$
Keep the reference rule on $r$. For any new rule on $p^a$, temporarily apply it only on the residue of $i$, keeping the old rule elsewhere. This preserves $j$ and replaces $i$ by a point $x$ with its same residue. Reversing the roles of the new and old rules replaces $j$ by $y$ and preserves $i$. The entirely new rule selects $x$ and $y$. For $l$ in the new family with the residue of $i$, compare with $j$ in the first mixed family. For all other $l$, compare with $i$ in the second mixed family. In each case [the fixed test chooses exactly the layer of $x$](../../proofs/Geometry/TorusFiveArborBoxIdentify.lean). Thus the test works for every rule at once.

Finally, if all heights agree modulo $p$, the height must be divisible by $p$ at full size by [the prime-power bound](../../proofs/Geometry/TorusFiveArborBoxRequired.lean). Subtract the common residue and divide heights and the height modulus by $p$. This preserves the cap and leaves the other height exponents unchanged. [The split lifts back](../../proofs/Geometry/TorusFiveArborBoxShrink.lean) since every original tilted column is a tilted column after changing the slope and intercept. Induction on the positive height finishes the proof.

These results leave open whether the layers can be realized without collinear triples for general widths and heights. The proofs passed targeted Lean checks.

The notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The proofs are under the [MIT license](../../LICENSE).
