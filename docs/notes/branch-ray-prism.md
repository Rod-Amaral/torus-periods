# A midpoint obstruction for the three-label case

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Unconditional propagation at the last available trit

Assume a feasible graph $z$ for width $729=3^6$ and height exponent 14, with outputs constant modulo 243. Call the next output trit $f$. If the 81 inputs in **any one** class modulo 9 have a common $f$-value A, then the 243 inputs in their parent class modulo 3 also have value A.

The theorem [Prism.solid729](../../proofs/Branch/TorusFiveArborBranchRayPrismConclusion.lean) allows all three labels, any distribution elsewhere, and even other solid 243-point rows. For a graph using two labels the previous [81-point theorem](branch-ray-rim.md) supplies the initial class. For an arbitrary graph the new result is an implication. It does not supply the initial class or rule out a solid 243.

## Why one exterior direction suffices

Suppose a different label occurs elsewhere in this 243. A single corresponding exterior anchor gives the hypotheses of [Zebra.Side](../../proofs/Branch/TorusFiveArborBranchRayZebraSide.lean) in the solid 81. Use the prefix budget and direction estimates from [the two-label analysis](branch-ray-zebra.md) up to the forced $12,12,3$ profiles. The proof of these local estimates does not require a two-label assumption. The new argument excludes the profiles directly and dispenses with the final exterior estimates on the siblings of the 81.

In one 27-point row, write $g$ for the next local trit after $f$. It has two labels A and B appearing 12 times apiece and C appearing three times. Here A, B and C refer to $g$, independently of the earlier labels of $f$. The following output trit is constant on A and constant on B. In each nine, the counts of $g$ are $4,4,1$, and every final trio splits two to one. Thus, after a possible interchange of A and B, the three trios are AAB, AAB, BBC in some order. Call the one containing C exceptional. These conclusions are used in [PrismCounts](../../proofs/Branch/TorusFiveArborBranchRayPrismCounts.lean).

### The orientation cannot vary

After removing the common input and output digits, use coordinates $x$ modulo 27 and ordinates with a common prefix of three ternary digits. Divide the ordinate differences by 27 and reduce them modulo 9. The resulting ordinates for A and B are fixed, say $U$ and $V$, and $U-V$ is a unit modulo 3.

Fix an input of label C in one of the three nines. The other nines are different residues modulo 3, so the slopes from this input to A in one and B in the other agree modulo 3. For any fixed nonzero slope modulo 9, at most three points can have that projected slope. A pair within one trio contributes two points at once since both coordinates in the projection agree modulo 9. Consequently an A pair and a B pair cannot use the same slope. The projection between the two nines matches their trio positions bijectively, by lifting one digit of the input. If one nine had two A pairs and the other had two B pairs, two sets of size two would have to be disjoint within three positions. [PrismOrientation](../../proofs/Branch/TorusFiveArborBranchRayPrismOrientation.lean) proves that all nines have the same orientation.

### Three incompatible midpoints

Write $p_i$ for the position modulo 9 of the exceptional trio in nine $i$, with $p_i\equiv i\pmod3$. Take distinct $i,j,k$. In nine $i$, let $W_i$ be the reduced ordinate of its C point. The B pair at $p_j$ must project to the only position in nine $k$ without an A pair, namely $p_k$. Reversing $j,k$ gives a second congruence. For units $q,q'$ modulo 9,
$$
\begin{aligned}
U-W_i &\equiv q(p_k-p_i)\equiv q'(p_j-p_i),\\
V-W_i &\equiv q(p_j-p_i)\equiv q'(p_k-p_i).
\end{aligned}
$$
Subtract the two equalities between the right-hand sides. Since $p_j-p_k$ is a unit, $q+q'\equiv0\pmod9$. Substituting back gives
$$
2p_i\equiv p_j+p_k\pmod9.
$$
Using this for $i=0$ and $i=1$ forces $3(p_1-p_0)\equiv0\pmod9$, contrary to their distinct residues modulo 3. The [Lean proof](../../proofs/Branch/TorusFiveArborBranchRayPrismMidpoint.lean) works with integer congruences throughout.

## Verification

The ten new modules passed targeted incremental Lean checks. The [axiom log](../../checks/targeted/branch-ray-prism-axioms.txt) covers all 40 named theorems with only the standard Lean axioms. The checks used cached dependencies.
