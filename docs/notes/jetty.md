# The charge for a solid trio at arbitrary digit depth

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

## A local inequality

Work in a feasible ternary graph on nine inputs at height exponent $D+4$. Fix $0\le d\le D$ and select any set of inputs sharing the first $d$ output trits. Suppose all three members of a designated input trio are selected, with their outputs agreeing through $D$ trits after restriction to the trio. Write $k,l$ for the numbers of selected inputs in the two other trios. Let $B(0)=0,\ B(1)=2,\ B(2)=B(3)=3$.

At some point of the designated trio, the sum of peak charges from level $d$ through $D+1$, including the final zero direction, is at least
$$
  9+B(k)+B(l).
$$
See [Jetty.price_all](../../proofs/Depth/TorusFiveArborJettyDepth.lean). The quantity counted is [Reserve.need](reserve.md).

## Proof

Record selected points by input trio and next output trit. The largest count of partners in the other two trios along a direction gives a [lower bound for its charge](../../proofs/Depth/TorusFiveArborJettyCharge.lean). Only occupied centers contribute to a maximum.

Before level $D$, the designated trio is in a single cell. Retain the selected members matching this cell's trit. The [first count inequality](../../proofs/Depth/TorusFiveArborJettySetup.lean) bounds the decrease of $B(k)+B(l)$ by the two nonzero directional peaks at this level. We can therefore [pass to the retained set](../../proofs/Depth/TorusFiveArborJettyPass.lean).

At level $D$ the restricted trio either has a constant next trit or uses both nonzero directions somewhere.

* In the constant case, retain matching members as before. At the final level the trio needs nine units on the scale of the nine. This exhausts capacity, so [only the three designated members remain](../../proofs/Depth/TorusFiveArborJettyVariation.lean).
* If both directions occur, each costs three on the scale of the nine. No selected point can differ in trit $D$ on this scale since it would add to one of these full directions. At level $D+1$ a trit is repeated inside the designated trio. Each repeated entry fills some final direction internally at one point. No other trio can contribute at that entry in this direction. The second count inequality, over rows of at most three points, forces the other two directional peaks to cost at least $B(k)+B(l)$ for some such entry. The [final bound](../../proofs/Depth/TorusFiveArborJettyTerminal.lean) is $3+B(k)+B(l)$ in addition to the earlier six.

The [tables](../../proofs/Depth/TorusFiveArborJettyTables.lean) use five kernel-checked batches of counts. The depth $D$ is unrestricted.

## Application to powers of three

Take width $3^a$, $a\ge3$, at height exponent $2a+2$. Suppose the first $a-1$ output trits agree, and each input class modulo $3^{a-2}$ takes at least two values in the next trit. [Jetty.all_powers](../../proofs/Depth/TorusFiveArborJettyPowers.lean) shows that each such class of nine contains at most six occurrences of any one value.

At each restriction a differently colored exterior point keeps at least one sign below capacity on a solid trio. This gives the required internal agreement. In a class of 27, a nine with seven or eight occurrences includes a solid trio. If both exterior signs occur, the nine agrees through three trits in this color after restriction. The two other trios contribute at least five units by the inequality. The nine then costs at least 14 and the other two nines can contain at most three further occurrences between them. The [earlier count table](orchard-trit.md) requires six in this situation and also handles the cases of absent signs.

The [incremental axiom check](../../checks/targeted/jetty-axioms.txt) covers 42 named theorems with only standard Lean axioms. The local work has not undergone a new full source build.
