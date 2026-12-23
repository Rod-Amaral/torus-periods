# Decomposition with conflicting pairs

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> For the later criterion without a decomposition assumption, see [Choosing the last digit](ternary-extension.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

## A test on a graph of conflicts

Use the [prime-power setup](independent-groups.md). In a compatible graph at width $p^{a+k}$ and height $p^n$, choose any representative $u_x$ of each residue class $x$ modulo $p^a$. Put $w(x)=z(u_x)$ and extend $w$ periodically. Inputs agreeing to $j$ digits give representatives agreeing to at least $j$ digits when $j\le a$. For $j>a$ the representatives agree exactly. Thus $w$ preserves congruences.

Choose $D\ge1$. For a pair of different classes put
$$
g_{xy}=v_p(w(y)-w(x))-v_p(y-x).
$$
We require $g_{xy}<D$ for every pair. Let $c_x$ be the smaller of $D$ and the minimum gain of any two different inputs in group $x$, calculated with $z$. A smaller nonnegative guaranteed gain also works. Draw an edge when
$$
g_{xy}\ge\max(c_x,c_y).
$$

**Theorem.** Suppose every edge joins two different residues modulo $p$, and the graph contains no triangle. Then $(x,pw(x))$ is a cap on $p^a$ by $p^{a+D}$. It can be repeated as a block. This holds for every prime, including two.

There is no bound on the number of exceptions in the hypotheses. For example, edges between two of the first-digit classes are harmless if they are the only edges. The test only needs comparisons of pairs and a graph check. There is still a choice of representatives. The [Lean proof](../../proofs/Geometry/TorusFiveArborPivotApply.lean) works for arbitrary selection functions satisfying the conditions in [Selection](../../proofs/Geometry/TorusFiveArborPivotSelect.lean). [The strongest available thresholds](../../proofs/Geometry/TorusFiveArborPivotBest.lean) can always be used. The same file shows that every successful independent choice from the previous theorem gives a successful selection here.

### Why fixing two points helps

Suppose three projected representatives are collinear. Call the representatives $A,B,C$, using their actual coordinates including the factor $p$ in height. Say $A,B$ differ early if $v_p(Y_B-Y_A)\le v_p(Y_C-Y_A)$. At least two of the three pairs differ early by the triangle inequality for the $p$-adic distance.

1. For an early pair, the [coordinate lemma](../../proofs/Geometry/TorusFiveArborPivotCoordinate.lean) expresses the third point as $A+t(B-A)$ modulo the projected dimensions. The parameters for an arbitrary line are initially unknown. First solve the height equation for $t$ by the early difference. The bound on the pair gain allows [cancellation](../../proofs/Geometry/TorusFiveArborPivotCancel.lean) to recover the full horizontal precision as well.
2. If even one of the three pairs has gain less than $c_C$, keep $A,B$ fixed. The line in direction $B-A$ can be corrected to meet an actual member of group $C$. Each digit of horizontal correction produces one extra digit of agreement in height within that group. [The lifting lemma](../../proofs/Geometry/TorusFiveArborPivotOne.lean) then contradicts the original cap.
3. Suppose no such move exists. For each of the two early pairs, its opposite vertex must have threshold no larger than every pair gain. The two opposite vertices are therefore joined by a conflict edge. They differ in the first input digit. [The line equation](../../proofs/Geometry/TorusFiveArborPivotWide.lean) makes such an edge early as well. This forces the third vertex to have low threshold too. All three are connected, contrary to [the triangle hypothesis](../../proofs/Geometry/TorusFiveArborPivotGraph.lean).

## A strict improvement at every odd prime

Write $s(t)$ for the least nonnegative residue of $t^2$ modulo $p$. At width $p^2$, exponent six, set
$$
z(i+pt)=s(i)+p^2s(t)+p^3i,\qquad 0\le i,t<p .
$$

This is [feasible](../../proofs/Geometry/TorusFiveArborPivotCurveValid.lean). For triples in different groups, reduction gives the parabola $s(i)$. For triples inside one group, division gives the parabola $s(t)$. In a triple from two groups, collinearity would force equal gains for the internal and external pairs. The [internal gain](../../proofs/Geometry/TorusFiveArborPivotCurveOrder.lean) is either one or infinite. The external gain is zero, two or three.

Take $a=1$, $D=3$. Every group has $c_i=1$. The groups $1,p-1$ have equal leading square digits, so every pair between them has gain at least two. The earlier independent test fails for **every** cutoff.

Choose $t=0$ when $2i\le p$ and $t=1$ otherwise. Opposite nonzero residues get different second choices. [All pair gains are below three](../../proofs/Geometry/TorusFiveArborPivotCurvePick.lean). The conflicts are exactly $i+j=p$ with $i\ne j$. Thus the graph is a matching of $(p-1)/2$ edges. At $p=7$ these are $(1,6),(2,5),(3,4)$. [The family theorem](../../proofs/Geometry/TorusFiveArborPivotMatch.lean) establishes both success and failure of the respective tests. This example separates the methods. The period of a prime square was already known.

## Consequence at width 729

Group the inputs into 243 triples $x,x+243,x+486$. At exponent 14 try $D=7$. If a selection works, [the period is $3^{14}$](../../proofs/Geometry/TorusFiveArborPivot729.lean) and $h_{5t+k}\le12t+h_k$ for all $t\ge0,k\ge1$. Existence of a graph admitting such a selection is equivalent to existence of a repeatable width-243 block at exponent 12.

If no such block exists, every selection whose gains are below seven has either a conflict within one first-digit class or a triangle of conflicts. A triangle without a same-class edge must occupy all three first-digit classes. This obstruction leaves open whether a feasible graph exists at 729 and exponent 14. Even a proof excluding every selection would still need to handle graphs with no successful decomposition.

See also the [mixed-width version](mixed-decomposition.md), which permits a wider class of edges.

The [majority theorem](majority-lines.md) also counts possible lifts through one fixed point. This allows some triangles of conflicts to be resolved.

The Lean proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
