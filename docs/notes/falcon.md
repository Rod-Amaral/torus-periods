# Counting private directions along an entire digit path

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Results

Let $p\ge7$ be prime. A feasible graph at width $p^{m+1}$ and height $p^n$ has points $(x,pz(x))$ for $0\le x<p^{m+1}$. Assume $z$ is constant modulo $p^m$ throughout. The next output digit colors the $p$ final inputs over each input class modulo $p^m$. Let $s$ be the number of these groups using only one color. Let $G$ count groups where two different inputs have outputs $z$ agreeing modulo $p^{2m+1}$. Write $u$ for the total number of colors.

The [weighted estimate](../../proofs/Depth/TorusFiveArborFalconDensity.lean) gives, for every $b\ge0$ with $u\le b+2$,
$$
  p^m \le p^b (G+p s).
$$
In particular we can take $b=p-2$. The coefficient $p$ on the single-color term is essential to this proof. The two counts may overlap. The earlier [plan](falcon-plan.md) aimed at an unweighted count, which remains a stronger target.

Here are two [height consequences](../../proofs/Depth/TorusFiveArborFalconBlock.lean) at $n=2(m+1)+c$.

* If every group has at least two colors, then $p+(m+1)(p-1)<4p^{p+c+1}$.
* For $m\ge1$, if no input class modulo $p^{m-1}$ has a single color on all $p^2$ of its inputs, then $p+(m+1)(p-1)<4(p+1)p^{p+c+1}$. At $c=1$ this condition on the classes of size $p^2$ follows from [Narrow.no_constant](../../proofs/Depth/TorusFiveArborNarrowLift.lean).

For instance, for a fixed $p\ge7$ and fixed excess $c=1$, sufficiently large width exponents rule out a graph with $m$ common output digits. This leaves earlier changes of output digits open. There is no general period formula here.

## Proof

Build a tree by revealing the $m$ low input digits in order. At a node write $S_i$ for the colors in child $i$. A nonhorizontal line in the plane over $\mathbb F_p$ given by $A=ri+b$ is private to a child when it passes through an occupied cell of that child and no other occupied cell. Charge each such line once. The [first moment](../../proofs/Depth/TorusFiveArborFalconLines.lean), [second moment](../../proofs/Depth/TorusFiveArborFalconAxes.lean) and [private count](../../proofs/Depth/TorusFiveArborFalconRays.lean) identities lead to [a variance bound](../../proofs/Depth/TorusFiveArborFalconSum.lean). The details of the scalar inequalities are in the [plan](falcon-plan.md). A [finite one-sided variance bound](../../proofs/Depth/TorusFiveArborFalconCantelli.lean) uses Cauchy–Schwarz on the lines left after removing those with just one occupied cell.

As long as every child has at least two colors, the [selection lemma](../../proofs/Depth/TorusFiveArborFalconSelect.lean) applies whenever any child has fewer than the parent. There is a child whose color set shrinks and whose charge is strictly smaller than the increase in the following weight
$$
  B(2)=p-2,\qquad B(s)=\frac p{s-1}-\frac p{p-1}\quad(3\le s\le p).
$$
If all children use the full parent palette, all charges vanish. Retain every child in that case, and retain just the selected child on a strict decrease. This costs a factor of $p$ at most $b$ times. If a single-color child occurs, every group under it contributes $p$ to the weighted count, paying for the entire parent subtree. The [induction](../../proofs/Depth/TorusFiveArborFalconTree.lean) keeps track of accumulated charges and uses $0\le B(s)\le p-s$.

At a remaining leaf, choose one representative for each of its $s'$ colors. If the leaf fails the agreement condition, the [assignment lemma](../../proofs/Depth/TorusFiveArborFalconAssign.lean) matches each of the $p-s'$ nonrepresentatives to an available direction through the representative of the same color. Its level comes from the first digit where the outputs differ. Direction capacity rules out a third input through that representative at this level and slope. This both forces privacy at the corresponding ancestor and prevents reuse of the same direction by distinct nonrepresentatives. The [pair count](../../proofs/Depth/TorusFiveArborFalconPairs.lean) therefore requires at least $p-s'$ charges. The selected paths have strictly fewer. With no color loss along the path, the odd-prime [repetition lemma](../../proofs/Lifts/TorusFiveArborLastRepeat.lean) supplies the strict inequality instead. This proves the estimate. The height statements follow from [the earlier density inequality](../../proofs/Lifts/TorusFiveArborLastBlocks.lean) and the [monochromatic block argument](../../proofs/Depth/TorusFiveArborClusterSpread.lean).

## Verification

Targeted Lean checks passed for the 21 modules from Weights through Block. The [axiom report](../../checks/targeted/falcon-axioms.txt) covers all 56 named theorems using [this check file](../../checks/targeted/TorusFiveArborFalconCheck.lean.txt). It lists only standard Lean axioms. These targeted checks used compiled dependencies.
