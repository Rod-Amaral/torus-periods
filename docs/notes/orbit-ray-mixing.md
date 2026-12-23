# A stronger necessary period inequality from projective mixing

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

> **Scope.** Informal upper estimate, using external group theory. For the Lean route see [the elementary argument](orbit-ray-elementary.md).

**Status.** The argument on this page is informal, using finite-group expansion. The finite transfer from a secant estimate, including the least-period conclusion, is proved in Lean. The source-based asymptotic incidence estimate has no Lean proof here. All statements below use q prime. They do not assume optimality of the two-color constructions in [Symmetry](orbit-ray-symmetry.md).

## Period consequence

For each fixed $\epsilon>0$, for all sufficiently large prime q depending only on $\epsilon$, take
$$
 R=\lfloor q^{1-\epsilon}\rfloor .
$$
For any prime $p\ge12q+4$, write $t=p+1,\ B=q^{\lceil\log_q t\rceil},\ g=B-t$, and let $2K$ be the least binary power at least $qt$. Then
$$
 (q-1)\bigl(K+(q+1)g\bigr)<(q-1)qt+Rg
 \quad\Longrightarrow\quad
 L(2qp)=2Kp^2q^2B.
$$
Compare the previous coefficient 2 in [Shed](orbit-ray-shed.md). This is an improvement by a growing factor in the correction term. It still leaves a gap to the smaller-period construction. The implicit size threshold for q in this source-based argument is a serious limitation for particular examples.

## A finite sufficient hypothesis

Use the following incidence bound with integers $h\ge2,\ n\ge0$. For any graph arc H of at least h points off a full quadratic graph C over $\mathbb F_q$, a subset V of C whose distinct-point secants miss H has size at most n. We require
$$
 6hR\le q,\quad 0<R<q,\quad s\ge1,\quad 2^s\ge q,\quad 3(s+1)n<q.
$$
The transfer to the period inequality uses only this finite incidence hypothesis and elementary arguments. The last part of this note supplies parameters for large q.

## The local obstruction

Take a singleton prefix P as in [Rail](orbit-ray-rail.md). The moving label i uses side x. Its opposite copy is on y in a fixed slot of P. The binary height is $2^a$. On side x assign to P the usual binary heights of [Shed](orbit-ray-shed.md), and additionally any binary residue class modulo $2^d$ that has a point of P on x and no points of other prefixes on x. This includes any unused binary heights in such a class. We claim the assigned set has more than R elements.

Suppose it has at most R. Write $A_u,B_u$ for the heights of i on x and y, and set $D=\max(0,a-s)$. We first have
$$
 A_u\equiv B_u\bmod 2^D \quad\text{for all }u.
$$
Otherwise take the first different bit $e<D$, numbering from zero. The binary line through the two points contains every point of x with height $A_u\bmod2^{e+1}$. In the q projection the two points share a column and the prefix P, so every point outside P lies on a line with them. A third point outside would therefore be a forbidden triple repeating i. The binary class is assigned to P and has size $2^{a-e-1}\ge2^s\ge q$, a contradiction.

By Rail the x row uses two slots. Pick a slot used on at least $q/2$ columns, and write j for its occupant on y. The stationary case has $j=i$, the moved case has $j\ne i$. The j points on y in the final field digit form a full graph arc C, hence a quadratic graph. Use only columns of the chosen slot. Discard all classes of fewer than h columns with equal x binary height. The x values are assigned to P since i is on both sides within P. Thus at most $hR$ columns have been discarded. The surviving set U has size at least $q/3$, partitioned into classes H of at least h points each.

Each such H is an arc in the final field digit. Also its joining lines avoid C, since two x points of the same height and any y point lie on a common binary line. The repeated x label forbids that same line in the q projection. In particular H is off C. Write $Y_v$ for the binary height of label j on y. For fixed H and its common height A, partition C by the largest $0\le e\le a$ such that $Y_v\equiv A\bmod2^e$. Two distinct points of one part have their secant missing H. Indeed if $e<a$, their heights agree modulo $2^{e+1}$ and differ from A at bit e. This puts them and the x point on one binary line. For $e=a$ the heights simply agree. Thus every part has at most n points.

We show that on U all $A_u,Y_u$ agree modulo $2^D$. Induct from the low bits. In the case $j\ne i$ include in this common prefix the x heights $C_u$ of label j. Suppose the prefix is known through the first d bits for $d<D$. The current bits of $A_u,B_u$ agree by the previous reservation argument.

* If $i=j$, then $B_u=Y_u$. If two current bits occur on U, choose a class H of each bit. Each of the two bit classes on U lies in the distance-d part for a class H of the opposite bit. Thus $|U|\le2n$, impossible.
* If $i\ne j$, at each column in U the bits of $C_u,Y_u$ agree. To see it, split points according to their binary side minus current bit modulo 2. Equal tags in the common prefix give collinear points in the binary projection. The i points supply one point to each tag. Putting both j points into either tag would give a vertical q-line and a repeated label. Next, all j bits on U are constant. Select the tag taking j on y at one column. The selected i point there is in P. Taking j on x at any other column is forbidden since that point is outside P, giving another repeated-label triple. Finally if the i bit differs from the j bit at one column, select the tag taking i on x and j on y there. These points share a column and a slot. At every other column in U the selected i point must be on x, because the y point is in the other slot and would make a forbidden triple. Thus the i bits are all opposite the constant j bit. All of U then lies in one distance-d part for any H, which is impossible.

This proves the induction. Now all of U lies in at most $a-D+1\le s+1$ distance parts for one H. This gives $|U|\le(s+1)n<q/3$, the desired contradiction.

## Summation and passage to the period

For a node of the q-adic prefix tree let M be the number of slots under it, W the sum of its row counts on both sides and C the sum of its assigned binary heights on both sides. Use the same assignment rule on the label set of each node as above, including the column-zero heights. Assignments of siblings are disjoint on each side. Indeed two overlapping binary residue classes are nested, so a witness point from the smaller one belongs to the larger one. A column-zero height overlapping an assigned class is itself a witness point. Column-zero heights of distinct labels on the same side are distinct. All assignments pass to their parent.

The inequality at each node is
$$
 (q-1)(2q+1)W + 2RM \ \le\ (q-1)(C+2(q+1)M) + RW .
$$
At $M=q$, a moving singleton with $W=q+1$ needs $C\ge q+1+R$, just proved using the opposite q rows. Fixed rows with $W\ge q$ provide $C\ge W+2(q-1)(W-q)$, sufficient for $R\le q-1$. Two exchanging rows with $W\le q+2$ give $C\ge4q$. If $W\le M$, use $C\ge W$. For $M\ge q^2$, if either side has at most two rows then $W\le M+2$ and again $C\ge W$ suffices for $q\ge17$. Otherwise both sides split into children and their inequalities add. These cases are the same as in Shed.

At the root, $M=B,\ W=2t,\ C\le 2\cdot2^a$, so any successful board requires
$$
  (q-1)qt+R(B-t)\le(q-1)(2^a+(q+1)(B-t)).
$$
As in Shed, failure for $2^a=K$ forces the larger period using the jumps at the next binary and q powers.

## Lean transfer

The 23 local modules with prefix `TorusFiveArborOrbitRayHalo` work in namespace `Torus.Duplex.Ridge.Halo`. The mathematical input is `Gains q R h n s`, which records the displayed numerical inequalities, $q\ge17$, and `Incidence q h n`. In the formal definition a full graph arc can stand in for C, since over an odd prime field of this size it is a quadratic graph. Key statements include `Cheap.paired`, `Cluster.sparse`, `Cluster.lift`, `single_price`, `necessary`, `least_clog` and `many`. The [targeted axiom audit](../../checks/targeted/orbit-ray-halo-axioms.txt) covered 59 theorem statements and listed only standard Lean axioms.

The theorem `many` additionally shows strict improvements for actual primes, assuming the same finite hypotheses. If $R\ge2$, for each N there are N primes p>N sharing one pair of powers K,B and satisfying all of `SeamData` with the larger exact period, where
$$
  (q-1)(qt+N)+(R-2)g < (q-1)(K+(q+1)g)
  < (q-1)(qt-N)+Rg.
$$
Thus the test with coefficient $R-2$ cannot certify them even if given the additive margin N.

## The incidence bound from group growth

For each $\delta>0$ there is $\eta>0$ such that for every sufficiently large prime q we may take $h=\lceil q^\delta\rceil$ and $n=\lfloor q^{1-\eta}\rfloor$. We give details because a constant spectral gap alone would not prove the required bound.

Normalize the quadratic graph to $C=\{(x,x^2)\}$ by an affine map. As in [Symmetry](orbit-ray-symmetry.md), each point $(u,f)\in H$ gives a distinct projective involution represented by
$$
 \begin{pmatrix} u&-f\\1&-u\end{pmatrix}.
$$
The no-three-collinear condition says no three of these matrices are linearly dependent, even over an extension field. Keep a subset S of at least half the matrices whose determinant has the same square class. Use the uniform probability measure $\mu$ on their projective involutions. It is symmetric and $\mu*\mu$ is supported on $G={\rm PSL}_2(\mathbb F_q)$.

**Coset bound.** Every coset in ${\rm PGL}_2$ of a proper subgroup of G has $\mu$-mass at most $60/|S|$. By [Faber, Theorem D](https://arxiv.org/pdf/1112.1999#page=4), a proper subgroup of G over a prime field either fixes a point over the algebraic closure, preserves an unordered pair there, or has order at most 60. A coset of a point stabilizer sends a specified point to a specified point. This is a nontrivial linear condition in the trace-zero matrices, so accounts for at most two of our points. It is nontrivial since trace-zero matrices applied to any given nonzero vector span the whole two-dimensional space. A coset of a pair stabilizer is contained in the union of two such conditions. The bound also holds for every convolution power by conditioning on the preceding factors.

**Flattening.** For some integer $m=m(\delta)$, an even power $\mu^{*m}$ has counting-measure $\ell^2$ norm at most $q^{-5/4}$. Start at $\nu=\mu^{*2}$ and repeatedly square by convolution. While the norm exceeds $q^{-5/4}$, use the [weighted Balog–Szemerédi–Gowers lemma in Tao's Notes 4, Lemma 1](https://terrytao.wordpress.com/2012/01/13/254b-notes-4-the-bourgain-gamburd-expansion-machine/) with $K=q^\kappa$ for a sufficiently small fixed $\kappa>0$. Either squaring decreases the norm by a factor at least K, or there is a symmetric approximate subgroup A containing the identity with
$$
 \nu(xA)\ge c K^{-C},\qquad |A|\le C K^C q^{5/2},\qquad
 |A^3|\le C K^C |A|
$$
for absolute positive c,C. The last inequality follows by applying the approximate subgroup covering twice.

In the latter case the coset bound forces A to generate G and the point-mass bound gives $|A|\ge q^{\delta/2}$, on choosing $C\kappa<\delta/3$ and q large. Lift A by taking its full preimage in ${\rm SL}_2(\mathbb F_q)$, a generating set whose size doubles and whose tripling ratio is unchanged. For $C\kappa<1/8$ its size is below $q^{11/4}$. By [Helfgott's Key Proposition (a), §1.2](https://arxiv.org/pdf/math/0509024#page=2) with parameter $1/4$, its tripling ratio is at least $c'|A|^\alpha$ for absolute $c',\alpha>0$. Taking also $C\kappa<\alpha\delta/3$ makes that impossible. The norm therefore reaches the bound after a number of squarings depending only on $\delta$. It cannot subsequently increase.

**Action on the conic.** On the projective line $\Omega$, with counting inner product, let T average the permutations in S. It is self-adjoint. For any mean-zero function f of norm one, double transitivity of G gives
$$
 \frac1{|G|}\sum_{g\in G} |\langle gf,f\rangle|^2=\frac1q .
$$
Indeed the diagonal terms average to $1/(q+1)$, and the off-diagonal terms to $1/(q(q+1))$. Double transitivity follows from translations in the stabilizer of infinity. Hence by Cauchy–Schwarz,
$$
 |\langle T^m f,f\rangle|\le q^{-5/4}\sqrt{|G|/q}\le q^{-1/4}.
$$
The operator norm of T on mean-zero functions is at most $q^{-1/(4m)}$. If no secant of V meets H, then each permutation in S can carry a point of V back into V only at a fixed point. There are at most two of those. For $b=|V|$ this yields
$$
  2\ \ge\ \langle T1_V,1_V\rangle
  \ \ge\ \frac{b^2}{q+1}-q^{-1/(4m)}b .
$$
In particular $b\le q^{1-1/(8m)}$ once q is large. This proves the incidence estimate.

Finally for $0<\epsilon<1$ take $\delta=\epsilon/2,\ s=\lceil\log_2 q\rceil$. The required finite inequalities hold for $R=\lfloor q^{1-\epsilon}\rfloor$ and all sufficiently large q. Larger $\epsilon$ give weaker consequences by monotonicity.
