# A necessary monochrome class of 27 at width 729

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## Result

Suppose `Feasible 3 6 14 z`, `Tint 3 6 5 z f`, `Binary 6 f A B`, and `A ≠ B`. Then for some input class modulo 27, **all 27 outputs agree modulo 729**.

The statements are `Torus.Pencil.Arbor.Depth.BranchRay.Pure.twentyseven729` and `frozen_twentyseven` in [PureClass](../../proofs/Branch/TorusFiveArborBranchRayPureClass.lean). They extend the [nine-point result](branch-ray-groups.md). This is one branch of the problem at exponent 14. The hypotheses fix the first five output trits and allow only two colors in the next trit. No conclusion about general widths or a full lower bound at 729 follows from this step alone.

## Local obstruction

A block of size $3^j$ fixes the first $6-j$ input trits, starting at the least significant trit. Assume every block of 27 is mixed. The previous result supplies a solid block $P$ of nine inside such a block of 27. Work in that 27 and remove three common input and output trits. Now $x=i+3j+9k$, with $i,j,k\in\{0,1,2\}$. The graph satisfies `Feasible 3 3 11 z` locally. Its first two output trits are constant, its trit at position 2 is the color $f$, and the next two trits are $g,w$.

[PureReject](../../proofs/Branch/TorusFiveArborBranchRayPureReject.lean) proves the local contradiction with the following hypotheses.

- `Groups.Node 2 z f A B` gives local feasibility, the two-color assumption, an internal slope load strictly below 9 at levels 3, 4 and 5 for A points, and the one-trit projection bounds at those levels.
- A fixed $i$ defines the nine points of $P$, all color A. Some point outside $P$ in the 27 is B.
- `Pure.Out z f A` asserts that for each A point and nonzero sign, there is an extension $q$ of that sign with the two-trit projection bound at level 3. This follows from B points in the other blocks of 27 inside the containing block of 81. [PureParent](../../proofs/Branch/TorusFiveArborBranchRayPureParent.lean) handles these exterior hypotheses.

## Why the solid nine cannot occur

1. **The next trit.** Every B point $y$ outside $P$ sees the nine points of $P$ at the same nonzero slope sign $r$ at level 2. Each has a unique slope lift $q\bmod 27$ satisfying $z(x)-z(y)\equiv 9q(x-y)\pmod{243}$. The nine lifts are distinct, so they give the entire residue class $r\bmod 3$. Projecting one digit further bounds every projected line of sign $r$ by three points. Together with the ordinary load bound in the opposite sign, this forces every trio in $P$ to have the same counts of the next trit $g$. The checked small table in [PureBag](../../proofs/Branch/TorusFiveArborBranchRayPureBag.lean) uses that no trio has three distinct values of $g$. A single value throughout $P$ violates the height budget by [PureConstant](../../proofs/Branch/TorusFiveArborBranchRayPureConstant.lean). Thus each trio has a pair of value U and a singleton of value V.
2. **The six repeated points.** Within each pair, the ordinary load at level 2 would overflow if their next trits $w$ differed. Two pairs would violate the level-3 projection bound if they differed. Hence all six U outputs have a common value $a\pmod{243}$. See [PureDuo](../../proofs/Branch/TorusFiveArborBranchRayPureDuo.lean).
3. **A permutation of the holes.** Write $x_j$ for the V singleton in trio $j$. Fix a B anchor $y$ and let $q_j$ be the lift from $y$ to $x_j$. The unique virtual input $x'\pmod{27}$ solving $a-z(x_j)\equiv9q_j(x'-x_j)\pmod{243}$ belongs to trio $j+\delta$, where $\delta=(U-V)/r\ne0$. It cannot be an actual U point by uniqueness of the slope at $y$. Hence it must be $x_{j+\delta}$. [PureShadow](../../proofs/Branch/TorusFiveArborBranchRayPureShadow.lean) and [PureMotion](../../proofs/Branch/TorusFiveArborBranchRayPureMotion.lean) prove the identity.
4. **Consequences of the permutation.** For two B anchors in one sibling, the virtual identity forces their slopes to the same singleton to agree modulo 9. If the two anchors differed in their second input trit, the internal load between them would add to the already full nine-point load. Thus [PureCluster](../../proofs/Branch/TorusFiveArborBranchRayPureCluster.lean) confines all B points of any sibling to one trio. For a fixed anchor, eliminating $q_j$ and summing the three virtual identities around the cycle gives
   $$
     (a-z(x_0))\sum_j (x_j-y)
       \equiv (i-y)\sum_j (z(x_j)-z(x_0)) \pmod{243}.
   $$
   The first factor on the left has 3-adic order 3. The second has order 1 because the three trios are represented exactly once. Hence the right side is nonzero modulo 243. This rules out a missing sign among the singleton contacts at level 3. Indeed, a missing sign $s$ would make $w(x_j)-sj$ a permutation, forcing the sum on the right to vanish. See [PureOrbit](../../proofs/Branch/TorusFiveArborBranchRayPureOrbit.lean) and [PureStrike](../../proofs/Branch/TorusFiveArborBranchRayPureStrike.lean).
5. **The siblings.** Six A points with $g=U$ in either sibling would give load at least six plus a singleton contact of weight three somewhere in $P$, violating strict margin. A second solid A nine is impossible, since its own six repeated points must also have $g=U$ by the level-3 projection bound. Thus both siblings contain B, and each has two solid A trios by step 4. The open slope levels force agreement in each such trio through $w$. If its $g$ differed from U, its two-trit exterior projection would include that full trio plus a U point from $P$, exceeding the bound of three. Both solid A trios therefore have $g=U$, the forbidden six points. See [PureBunch](../../proofs/Branch/TorusFiveArborBranchRayPureBunch.lean), [PureIsolate](../../proofs/Branch/TorusFiveArborBranchRayPureIsolate.lean) and [PurePierce](../../proofs/Branch/TorusFiveArborBranchRayPurePierce.lean).

## Verification scope

Each of the 19 new Lean modules passed a targeted incremental check with warnings treated as errors. The [axiom log](../../checks/targeted/branch-ray-pure-axioms.txt) covers all 76 named theorems. Each uses only a subset of the standard three Lean axioms. The dependency files were cached.
