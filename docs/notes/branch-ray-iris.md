# An abstract counting lemma for three projected rows

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

> **Scope.** Lean checks the abstract counting step. Its intended application to the geometric problem remains open.

## Exact scope

The theorem `Iris.combine` proves an induction step for integer tables on the affine plane over $\mathbf F_3$. A proposed application to the geometry of the torus remains unfinished. No geometric consequence of this step is used in the [width-729 conclusions](branch-ray-isle.md).

## Statement

For a nonnegative depth $t$, an integer $e\ge0$, and three integer counts $N_i$, define the conditions $L(t,e,N)$ as follows.

* $e\le3^{t+1}$.
* For every $a\ge0$ with $e>3^a$, all three $N_i$ agree modulo $3^a$.
* For every $a\ge0$ with $e>2\cdot3^a$, all three $N_i$ are divisible by $3^a$.

Take any integer table $M(i,u)$ indexed by $i,u\in\mathbf F_3$, with nonnegative integers $E_s$ indexed by slopes $s\in\mathbf F_3$. For each slope $s$ and offset $u$, suppose that
$$L\bigl(t,E_s,(M(i,u+si))_{i\in\mathbf F_3}\bigr)$$
holds. Where $E_s>0$, also suppose that every line of slope $s$ has sum $3^t$. Then the three row totals satisfy
$$L\left(t+1,\sum_s E_s,\left(\sum_u M(i,u)\right)_{i\in\mathbf F_3}\right).$$

## Proof idea

Order the slopes $r,s,o$ so that $E_r\ge E_s\ge E_o$. A single occupied slope suffices by adding the corresponding line congruences. If all three are occupied, each row sum is three times the cell lying on any chosen line in that row. The largest $E_r$ then supplies the induction hypotheses at one lower power of three.

When exactly two slopes are occupied, write $R_i$ for the row totals and $m_i=M(i,oi)$ for one line of the missing slope. The incidence count through each of its cells yields
$$R_i-R_j=3(m_i-m_j).$$
If the total exceeds $3^{a+1}$ then either $E_r>2\cdot3^a$ or both $E_r$ and $E_s$ exceed $3^a$. In the first case each cell is divisible by $3^a$. In the second, any two cells can be joined using two intersecting lines of the occupied slopes, giving agreement modulo $3^a$. Both yield the required row congruence.

If the total exceeds $2\cdot3^a$ then $E_r>3^a$. Compare each cell of a line of slope $s$ to its counterpart in one fixed row along a line of slope $r$. The counterparts cover the row exactly once. Its sum therefore agrees with $3^t$ modulo $3^a$, and the size bound on $E_r$ implies $a\le t$.

## Verification

The three `TorusFiveArborBranchRayIris` proof modules passed targeted Lean checks with warnings treated as errors. [All 16 named theorems](../../checks/targeted/branch-ray-iris-axioms.txt) report subsets of Lean's standard axioms.
