# Majority counts and the number of lines through one point

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> For the later criterion without a decomposition assumption, see [Choosing the last digit](ternary-extension.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

A [later test](variable-repair.md) chooses the required precision separately for each group and can correct multiple collisions.

## The result at width 729

Consider a [feasible graph](two-digit-threshold.md) $(x,3z(x))$ on $3^6$ by $3^{14}$. For each $0\le x<243$, look at
$$
z(x),\qquad z(x+243),\qquad z(x+486).
$$
Suppose at least two of these three values agree modulo $3^{11}$. Let $w(x)$ be one of the repeated values, chosen independently in every group. Check
$$
w(x)\not\equiv w(y)\pmod {3^{7+v_3(y-x)}}\qquad(0\le x<y<243).
$$
The choice within the agreeing pair cannot affect this test, since $v_3(y-x)\le4$.

If both conditions hold, **$L(729)=3^{14}=4\,782\,969$** and $h_{5t+k}\le12t+h_k$ for all $k\ge1,t\ge0$. This is [the eleven-digit theorem](../../proofs/Geometry/TorusFiveArborRay729.lean). It allows every group to have a third member outside the agreement. The choice of repeated value used in Lean is explicit. It compares the last two values first.

No such graph has yet been obtained. Existence of a graph passing this test is equivalent to existence of a reusable block at width 243 and exponent 12. Failure of every such test would leave graphs without the decomposition to consider.

## The rule at any prime and any number of digits

Let the width be $p^{a+k}$ with $a,k>0$, and choose an output $w(x)$ in each group $x\bmod p^a$. For different $x,y<p^a$ write
$$
g_{xy}=v_p(w(y)-w(x))-v_p(y-x).
$$
Use $+\infty$ when outputs coincide. Fix $D>0$ and require $g_{xy}<D$ everywhere. For $0\le h<D$ let
$$
m_x(h)=\#\{0\le t<p^k:z(x+p^a t)\equiv w(x)\pmod {p^{a+h}}\}.
$$

Mark a pair if
$$
m_x(g_{xy})+m_y(g_{xy})\le p^k.
$$

**Theorem.** If the marked pairs cross first-digit classes and form no triangle, the selected graph is feasible at width $p^a$ and height $p^{a+D}$. Its periodic extension is a reusable block. The test only needs the original graph to be feasible at its own height. In particular there is no restriction on the number of groups with small internal gains.

[The formal test](../../proofs/Geometry/TorusFiveArborRayLocal.lean) asks whether some $h$ with $g_{xy}\le h<D$ makes the sum strictly larger than $p^k$. Because the counts decrease weakly with $h$, the smallest such candidate $g_{xy}$ gives the largest sum. See [the projection and block proofs](../../proofs/Geometry/TorusFiveArborRayApply.lean).

A convenient sufficient condition is $2m_x(D-1)>p^k$ for every $x$. This gives the eleven-digit test with $p=3,a=5,k=1,D=7$. The full rule also permits a smaller count at one end when the other end compensates, or when agreement holds at the level of this particular pair.

## Counting lines

Suppose a projected triple is collinear. Choose the vertex $A$ so that the other two vertices $B,C$ first depart from its height at the same digit. There is always such a choice. On that projected line an upper bound on the gain of $B,C$ gives the same upper bound for $A,B$ by [cancellation](../../proofs/Geometry/TorusFiveArborMajorityLevel.lean). Put $d=g_{BC}+1$.

Keep an actual representative of $A$ fixed. The $m_B(d-1)$ matching members of group $B$ have the same column modulo $p^a$ and the same **actual** height $pz$ modulo $p^{a+d}$ as $B$. The same holds for $C$. All these members lie on one projected line with $A$ after reducing height to $p^{a+d}$.

For each member $P$ of either list we can choose a parameter $u$ prime to $p$ giving its height difference from $A$ as $u(Y_B-Y_A)$ to full height precision. Equal orders of the height differences allow this division. The [coordinate lemma](../../proofs/Geometry/TorusFiveArborPivotCoordinate.lean) and [$p$-adic cancellation](../../proofs/Geometry/TorusFiveArborMajorityLine.lean) give the horizontal equation to precision $p^a$. Since $u$ is a unit we can correct it in the horizontal direction. The resulting line through $A$ has direction
$$
\big(X_B-X_A+p^a t,\ Y_B-Y_A\big),\qquad t\bmod p^k.
$$
See [the direction construction](../../proofs/Geometry/TorusFiveArborRayLine.lean). There are at most $p^k$ choices of $t$. If two partners use the same $t$, those partners and $A$ form a forbidden triple in the original graph. Thus [their combined count is at most $p^k$](../../proofs/Geometry/TorusFiveArborRayBound.lean). The edge $B,C$ has to be marked.

If all marked pairs join different first digits, $B,C$ have different first digits. Thus they also differ early in height by [the line equation](../../proofs/Geometry/TorusFiveArborPivotWide.lean). All three vertices can now be used as $A$. This forces a marked triangle.

The [general capacity bound](../../proofs/Geometry/TorusFiveArborRayCount.lean) works for any list of partners satisfying the projected line and equal-order conditions. It applies to other prime factors too, provided the partners and the anchor are collinear in the complementary projection. This is automatic for two groups of partners when each group's complementary projection is fixed and the three projected representatives are collinear there.

## A weaker agreement hypothesis than before

The [earlier counting proof](../../proofs/Geometry/TorusFiveArborMajorityPair.lean) used members retaining the same actual height through $a+k+d$ digits. It intersects two sets of horizontal lifts by a bijection. The direction count above works through $a+d$ digits, saving **$k$ digits**. The first proof still has a use when the complementary projection can change within a group.

For a concrete strict example at width nine and exponent six, the nine outputs $z(0),\ldots,z(8)$ are
$$
(0,9,3,\ 54,63,57,\ 12,3,6).
$$
Every group $x,x+3,x+6$ contains a pair agreeing modulo $3^3$, with repeated residues $0,9,3$ for the three groups. No group has a pair agreeing modulo $3^4$. The selected values pass the separation test for $D=3$. The [earlier conflict test](conflict-pairs.md) fails for every selection. All three groups have internal minimum gain zero, so every pair conflicts. [Lean checks feasibility](../../proofs/Geometry/TorusFiveArborRayNine.lean) by a divisibility condition on determinants and [proves the separation between the tests](../../proofs/Geometry/TorusFiveArborRayStrict.lean).

## Obstructions and mixed widths

The [dispersion theorem](../../proofs/Geometry/TorusFiveArborRayThin.lean) applies at **every original height**. At odd primes with $D\le a$, every selection satisfying $g_{xy}<D$ everywhere has a marked pair within one first-digit class or a marked triangle. The same holds at three for $a\ge3$ and $D\le a+1$. Otherwise the test constructs a block below its [proved minimum cost](../../proofs/Geometry/TorusFiveArborDividePrice.lean). At width 729 and $D=7$ the conclusion is conditional on the absence of a repeatable width-243 block.

Different pairs may use different arguments. With [other prime factors present](mixed-decomposition.md), one can combine internal gain, the intersection of sets of horizontal lifts, and the new direction count. Each can protect a pair at its own level. See the [combined criterion](../../proofs/Geometry/TorusFiveArborRayCriterion.lean) and [the resulting period bounds](../../proofs/Geometry/TorusFiveArborRayPeriod.lean).

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
