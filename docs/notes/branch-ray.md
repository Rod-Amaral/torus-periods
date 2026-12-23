# Arbitrary majorities in the last ternary input trios

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Result

At width 729 and height $3^{14}$ let $(x,3z(x))$ be a feasible graph. Suppose $z$ is constant modulo $3^5$. If its sixth digit uses just two values, **some input trio $u,u+243,u+486$ must be constant in this digit**. The majorities can vary arbitrarily from one trio to the next. The [Lean theorem mixed729](../../proofs/Branch/TorusFiveArborBranchRayMixed.lean) rules out this entire case. It does not decide the least period at 729.

Earlier results treated [balanced splits](halves.md) and a fixed majority in every trio. The proof here uses an extra digit of slope information and a maximum over groups of 27 inputs. It also gives [a sufficient condition for arbitrary ternary widths](../../proofs/Branch/TorusFiveArborBranchRayResult.lean) in terms of majorities across nested groups. The argument below focuses on 729.

## Two digits of incoming slopes

Use input residues at successive powers of three, with the units digit first. At a node of size $3^s$, fix the first input digit to pass to one of three children, dividing out the corresponding output digit. The initial color is now digit $s-1$ of this local output. We say a color shares six digits in a node if its local output values agree modulo $3^6$. This statement concerns that one node. Requiring it in every descendant as well is stronger.

Consider a node in which the chosen color $A$ has density above $1/3$. Assume both colors occur in every last trio. In an ancestor, a first-digit sibling with the opposite color supplies an exterior point from which the $A$ points are seen at a specified nonzero slope digit. From such a point a fixed slope to $j+s$ places permits at most $3^{m-j-s}$ partners, where the ancestor has $3^m$ inputs. Indeed, the first input differences are units and each full slope admits at most one partner. The [bound](../../proofs/Branch/TorusFiveArborBranchRayBound.lean) passes through an arbitrary number of restrictions.

We need **two** choices of slope at the next digit. Suppose all possible exterior points of the opposite color had the same slope to two places. After dividing off their first input digit, the [internal load](../../proofs/Branch/TorusFiveArborBranchRaySpread.lean) in that direction at one such exterior point is at least $2/3$ of capacity, by counting the opposite color in the two other second-digit classes. The original $A$ row contributes strictly more than $1/3$ from outside. This is impossible. The [two distinct choices](../../proofs/Branch/TorusFiveArborBranchRayRich.lean) persist at the appropriate direction levels on restriction.

Suppose two child rows split at a digit before the sixth, and their $A$ points otherwise share six local digits within each row. Fix a grandchild in the first row and consider two nonempty grandchildren in the second. There are two ways to vary the slope at the next digit and two ways to vary the second input digit. The two nonzero increments together cover every residue modulo three. Thus one of the two slopes fits one of the two pairs. The [sum of their populations](../../proofs/Branch/TorusFiveArborBranchRayOverflow.lean) can be at most one grandchild's capacity. If both pairs would exceed capacity then no such split is possible. The [version for a group of nine](../../proofs/Branch/TorusFiveArborBranchRayNine.lean) shows that the $A$ points share six digits whenever at least four of the nine have that color. In that case the same is true in every descendant.

## A local limit inside each group of 81

Each group of 81 inputs is a class modulo nine. Suppose $a$ inputs of one color share six digits there and one of them uses at least 108 units at the last direction levels, in local units. Each of the two other first-digit rows has at least 81 of that color. Write their counts as $u,v$. The two other groups of 81 in the selected row have at least 54 such inputs in total.

At the selected point the internal contribution scales by nine. There are $5\cdot243=1215$ units available at the last levels. A mismatch in direction $r$ in the selected row is possible only if the corresponding exterior row has at least $3a$ of that color. This follows by [reversing the direction count](../../proofs/Branch/TorusFiveArborBranchRayFanCost.lean) at a mismatching point. The [exterior bound](../../proofs/Branch/TorusFiveArborBranchRayFan.lean) allows at most $81-a$ mismatches in that direction.

If $a\ge41$, then $u+v\le243$, so at most one of $u,v$ can be at least $123$. With no mismatches the cost is at least $972+162+3\cdot54=1296$. With a mismatch it is at least $972+123+81+3(54-40)=1218$. Either contradicts the capacity. Thus [at most 40](../../proofs/Branch/TorusFiveArborBranchRayLight.lean) points can meet these conditions. The [subset form](../../proofs/Branch/TorusFiveArborBranchRayIsland.lean) permits arbitrary deletions when the retained set shares six digits in every descendant too.

## A maximum over both colors

Choose the largest count $q$ of either color in any group of 27. Then $14\le q\le18$. Call the maximizing color $A$. Let $M$ be the count of $A$ in the enclosing group of 81.

1. The $q$ points [share six digits](../../proofs/Branch/TorusFiveArborBranchRayBranch.lean) in their group of 27. If each child group of nine has at least four $A$ points, this follows from the two-slope test. Otherwise some group of nine has six $A$ points and $q<18$. Its density $2/3$ then strictly exceeds the density of $A$ in any of the larger exterior groups. A disagreement with this group would cost all six partners at one point in a direction that has fewer than six spaces. The [direction argument](../../proofs/Branch/TorusFiveArborBranchRayDominate.lean) works even if the other children are internally irregular.
2. If the enclosing group of 81 also shares six digits on $A$, choose a group of nine with $r\ge5$ of that color inside the maximizing group of 27. We may take $r=6$ when $q\ge16$. The three successive local costs at a selected input are at least $r+1$, $q+2r+3$, and $M+2q+6r+9$. See [active_price](../../proofs/Branch/TorusFiveArborBranchRayPrice.lean). If $M\ge41$, this last cost reaches 108, which the local limit excludes.
3. No group of 81 can have $3q$ points of either color. Otherwise all three children attain $q$ and therefore share six digits in each child separately. The [two-slope test across children](../../proofs/Branch/TorusFiveArborBranchRayFull.lean) gives agreement in their parent, contradicting the preceding step. Every exterior group of 81 or 243 therefore has density strictly below $q/27$. The same direction argument as in step 1 now forces [agreement in the enclosing group of 81](../../proofs/Branch/TorusFiveArborBranchRayLight.lean) for *every* maximizing child, so $M\le40$.
4. The opposite color has at least 41 points in this group of 81. It cannot attain $q$ in any of its three children. Thus $M\ge q+2(28-q)=56-q$, forcing $q\ge16$. Take $r=6$. Each of the two exterior rows has at least $243-9q$ points of color $A$. The final cost is at least
$$9(M+2q+45)+2(243-9q)\ge1395-9q>1215.$$
This is the [contradiction](../../proofs/Branch/TorusFiveArborBranchRayPeak.lean). The Lean proof lowers the common ceiling on the two colors from 18 to 13, impossible in 27 inputs.

## Verification

The 34 proof modules passed targeted Lean 4.37.0 checks with warnings treated as errors. The [declaration list](../../checks/targeted/TorusFiveArborBranchRayCheck.lean.txt) and [axiom output](../../checks/targeted/branch-ray-axioms.txt) cover 121 named theorems with only the standard axioms.
