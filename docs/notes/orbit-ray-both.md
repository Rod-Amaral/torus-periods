# Defects in both slots give only a bounded saving

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

> **Scope.** Informal upper estimate with an external group-theoretic input.

This is a structural consequence of the [two-slot theorem](orbit-ray-rail.md), the incidence bounds of [Flare](orbit-ray-flare.md) and [Elementary](orbit-ray-elementary.md), and the source-based group diameter argument of [Symmetry](orbit-ray-symmetry.md). The group step remains outside the Lean verification.

## Statement

Take a moving singleton in the sense of [Rail](orbit-ray-rail.md), with prime $q$ sufficiently large and with fewer than $3q$ assigned binary heights on x. In each of its two slots i write $d_i$ for the number of columns where the singleton's x point differs from the opposite y occupant in the last field digit. Write $V_i$ for the matched columns in that slot. Then
$$
 d_1d_2\ne0 \qquad\Longrightarrow\qquad \max(d_1,d_2)\le4.
$$
Thus an unbounded total saving per moving singleton requires every defect in a single slot. The conclusion permits either the stationary slot or the moved slot to be that slot.

## Proof

In each slot the full y arc is a graph parabola by the odd-prime graph-arc theorem. After an affine normalization, put it in the form $C=\{(v,v^2)\}$. The x points at the defective columns are centers off C and form a graph arc. A secant of C through two matched columns cannot pass through any of the centers, since that would give three collinear x points of the same label. Consequently every defect involution R in this slot satisfies
$$
 |R V_i\cap V_i|\le2,
$$
as the only allowed overlap is at its at most two fixed points. In particular $|V_i|\le(q+3)/2$ if $d_i>0$. Put $D=d_1+d_2$. Since $|V_1|+|V_2|=q-D$, when both slots have defects each has at least $(q-3)/2-D$ matched columns. On the projective line $\Omega$ of size $q+1$, every defect involution therefore reverses the two-coloring $1_{V_i}$ except at at most
$$
 q+1-2|V_i|+2|R V_i\cap V_i|\le 2D+8
$$
inputs. The bound also follows by applying $|V_i|\le(q+3)/2$ to the opposite slot, without any condition on the joining lines of two centers. These estimates include the point at infinity.

By Flare and Elementary, $D=O(q^{1-1/600000}\log q)$. Hence the number of errors per generator is $o(q/(\log q)^A)$ for every fixed A. Fix a slot and choose five of its defect involutions if possible. They have no three linearly dependent trace-zero matrix representatives, by the arc property. Apply the argument of [Symmetry](orbit-ray-symmetry.md) using the diameter estimate of [Helfgott](https://arxiv.org/pdf/math/0509024#page=2). If the generated group contains $\mathrm{PSL}_2(q)$, every element of that subgroup is an even word of length bounded by a fixed power of $\log q$ times an absolute constant in the five generators. Each such element changes at most $o(q)$ colors. Transitivity gives average change $2|V_i|(q+1-|V_i|)/(q+1)\sim q/2$, impossible.

Use [Faber, Theorem D](https://arxiv.org/pdf/1112.1999#page=4) for the remaining subgroups over a prime field. A common fixed point forces all five centers onto its tangent line by the fixed-point equation. Infinity cannot be fixed by a center. A cyclic group has at most one involution. In a dihedral group at most two chosen involutions can be reflections, as their matrices lie in a two-dimensional space after diagonalizing the rotation generator. There is at most one additional involution. The group with four elements causes no exception.

Finally consider $A_4,S_4,A_5$, all of order at most 60. The union of the error sets of the five generators has size $o(q)$. The union of its images under the whole group still has size $o(q)$. On an orbit outside this union every selected involution reverses colors exactly. Parity of word length therefore defines a nontrivial homomorphism to a group of order two. This excludes $A_4,A_5$ and forces the sign character in $S_4$. The selected involutions would be five transpositions. The corresponding five edges on four letters contain a triangle. In such a triangle one transposition is the conjugate of another by the third, and the trace-zero calculation of Symmetry makes the three centers collinear. This contradiction proves the assertion.

## Cost consequence

The combined price in [Cairn](orbit-ray-cairn.md) for such a singleton is at least $q-4+2(|V_1|+|V_2|)=3q-4-2D$, so at least $3q-20$. Thus at the coefficient $R=2q-21$ in the weighted necessary-condition argument the required price $q+1+R$ is met by every such singleton. The case where the x cost alone reaches $3q$ is immediate. Other node types, including exchanged pairs, already meet this coefficient. Hence for a board reaching
$$
 X>(q-1)g+\frac{19g}{q-1}
$$
there must be a cheap moving singleton with defects in exactly one slot. Here the no-defect case also has adequate price by the same matched-column argument. This is a necessary structural condition on a board. It gives no complete criterion for existence of one-slot-defect singletons.
