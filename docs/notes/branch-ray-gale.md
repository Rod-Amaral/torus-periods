# Two values are impossible in a full group with mixed trios

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

Assume a feasible graph on 729 inputs at exponent 14 whose first four output trits are common. Write $f$ for trit five and suppose $f=A$ in one group of 243. Call trit six in that group $g$. If $g$ varies in every final trio there, [Gale.no_binary and Gale.over675](../../proofs/Branch/TorusFiveArborBranchRayGaleConclusion.lean) show that

* $g$ takes all three values in this group,
* at least 675 of the 729 inputs have $f=A$.

A group of size $3^j$ fixes the input modulo $3^{6-j}$. The case of four common trits remains open.

## A lower bound for the exterior

Assume $g$ has only two values. An exterior point of a different $f$ color exists by [Frostline](branch-ray-frostline.md). Projection from it forces each $g$ value to occur [equally often](../../proofs/Branch/TorusFiveArborBranchRayGaleMaximum.lean) in all three groups of 81. Let the larger count per group be $k\ge41$. In one group of 81 choose a group of 27 with largest count $q$ of this same value. Thus $q\ge14$ and $3q\ge k$.

The [digit agreement argument](../../proofs/Branch/TorusFiveArborBranchRayGaleLevel.lean) adapts the earlier binary argument to five relative digits. As every trio contains the larger value, any nine with at least four of it gains all five digits. If each nine within the chosen 27 has at least four, the two-label lifting theorem gives agreement throughout the 27. Otherwise one nine has six, the total $q$ is less than 18 and all three groups of 27 have counts below 18. The internal capacity then permits fewer than six matching contacts per direction at the relevant levels. This forces the other points to agree with the six.

The same argument on 81 works when $k<3q$. At equality all three groups of 27 have the same count $q$, and the [weighted projection argument](../../proofs/Branch/TorusFiveArborBranchRayGaleShares.lean) joins them.

In the 27 there is a nine with five or six of the majority value. Its pressure from level five is at least seven by [Frost](branch-ray-frost.md). Passing through the 27, the 81 and the 243 gives successive [lower bounds](../../proofs/Branch/TorusFiveArborBranchRayGaleCost.lean)
$$
 q+15,\qquad k+2q+45,\qquad 5k+6q+135.
$$
Write $N_A$ for the global number with $f=A$. At the root, the last cost is multiplied by three, the other $N_A-243$ matching points contribute, and the budget is $7\cdot243$. Thus
$$
 N_A+15k+18q\le1539.
$$
This [exterior bound](../../proofs/Branch/TorusFiveArborBranchRayGaleExterior.lean) forces at least 57 points with $f\ne A$.

## Divisibility closes the case

The exterior is partitioned into four cells by two neighboring groups and two possible non-A colors. Some cell has more than nine points. Since $g$ has just two values, each projection diagonal uses at most two input labels. The [divisibility theorem](branch-ray-wake.md) now implies [nine divides $k$](../../proofs/Branch/TorusFiveArborBranchRayGaleMass.lean). Hence $k\ge45$ and $q\ge15$, forcing at least 135 exterior points. One cell must then have more than 27 and so 27 divides $k$. Now $k\ge54$ and $q\ge18$, forcing at least 324 exterior points, contrary to [Grotto](branch-ray-grotto.md).

This eliminates the two-value alternative in [Passage](passage.md) under the mixed-trio hypothesis. Its remaining alternative gives the bound of 675.

## Verification

The Gale modules passed targeted Lean checks. All 24 declarations in the [axiom report](../../checks/targeted/branch-ray-gale-axioms.txt) depend only on standard Lean axioms.
