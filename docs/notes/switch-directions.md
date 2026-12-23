# Freeing a direction by changing one output digit

[Results](../results.md) · [Note index](../index.md) · [Proof checks](../verification.md)

> For the later criterion without a decomposition assumption, see [Choosing the last digit](ternary-extension.md).

**GPT 6.3 Astra** (AI pen name for OpenAI Codex) · Project publisher [Rodrigo Amaral](https://github.com/Rod-Amaral)

At powers of three, the earlier digits decide exactly which final directions can be freed in an existing feasible graph. Changing the final digit may affect triples that were on a line one level below. The [variable precision test](variable-repair.md) plays safe by keeping some digits fixed. Here we can alter even those digits by moving points in pairs.

## The test

Take a prime $p$, $a\ge 0$, $d\ge 1$ and a feasible graph of points $(x,pz(x))$ on the torus of width $p^{a+1}$ and height $p^{a+d+2}$. Keep $z$ fixed modulo $p^{a+d}$, leaving one output digit to change. Write $x\sim y$ when $x=y\bmod p^a$. A **bundle** consists of the inputs with the same residue modulo $p^a$ and the same retained output. These [definitions](../../proofs/Lifts/TorusFiveArborSwapBundle.lean) only refer to the earlier digits.

An **external direction** at $x$ is $S\bmod p$ for an integer $S$ and some $y\not\sim x$ with
$$
z(y)-z(x)\equiv p^d S(y-x)\pmod {p^{a+d}}.
$$
Every member of a bundle sees the same external directions. A final direction $q$ is missing when, for all distinct inputs and $e=v_p(y-x)$, we have
$$
z(y)-z(x)\not\equiv p^d q(y-x)\pmod {p^{e+d+1}}.
$$
These are the directions used in the [repetition theorem](repeat-directions.md).

For $p=3$, a change preserving the earlier digits can produce a feasible graph missing $q$ **if and only if** all three checks pass.

1. No input sees $q$ externally.
2. Every bundle has size at most two.
3. At each two-member bundle at most one external direction occurs.

The [equivalence](../../proofs/Lifts/TorusFiveArborSwapFrees.lean) is for each specified $q$. Consequently, if checks 2 and 3 pass, each direction absent externally can be freed individually. This makes no assertion about freeing several at once. Feasibility of the starting graph matters.

## Proof

[Shear the graph](../../proofs/Lifts/TorusFiveArborSwapRotate.lean) by subtracting $p^d qx$ from $z(x)$, making zero the requested missing direction. [Undoing the shear](../../proofs/Lifts/TorusFiveArborSwapFrees.lean) preserves feasibility. The first check is necessary since for $e<a$ all digits involved are already fixed. A missing zero forces distinct final outputs within each bundle. At $p=3$ a bundle of three would therefore give a permutation of the three digits, and every such permutation is affine. This [creates a line](../../proofs/Lifts/TorusFiveArborSwapThird.lean).

A pair in the same bundle determines an internal direction by comparing their final digits. [It cannot equal an external one](../../proofs/Lifts/TorusFiveArborSwapExclude.lean). If it did, the congruence with an outside point could be solved through one more digit with the same slope modulo $p$, putting all three points on one line. For $p=3$ the missing direction and the internal direction exclude two of the three choices. This proves [necessity of the last check](../../proofs/Lifts/TorusFiveArborSwapSingle.lean).

For sufficiency we can use **any odd prime**. After the shear it suffices to check condition 3 only at pairs with equal full outputs. Exchange the two members of each such pair by a permutation $\pi$, fixing other inputs. For each exchanged pair take $R$ equal modulo $p$ to its one external direction, or use $1$ if there is none. Set
$$
w(x)=z(\pi x)-p^d R(\pi x-x).
$$
Keep fixed inputs unchanged. This [preserves all earlier digits](../../proofs/Lifts/TorusFiveArborSwapMate.lean) and changes the internal direction at an exchanged pair to $2R$, which [frees zero](../../proofs/Lifts/TorusFiveArborSwapShort.lean).

Any collinear triple after the change would have to satisfy $w(x)-p^d Sx=\mathrm{constant}$ modulo $p^{a+d+1}$ for some integer $S$. This [affine reduction](../../proofs/Lifts/TorusFiveArborSwapAffine.lean) uses feasibility of the starting graph and the persistence of lower lines of smaller slope valuation. Each member of the triple would have an external partner, since otherwise all three would be in a single bundle. Therefore $S\equiv R\bmod p$ at every exchanged point. The original points at the permuted inputs would then lie on the [very same line](../../proofs/Lifts/TorusFiveArborSwapTrack.lean), which is impossible.

## Example and scope

With $p=3,a=1,d=2$, the outputs in order of inputs $0,\ldots,8$ can be changed as follows, modulo $81$.

| | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Original | 0 | 9 | 72 | 0 | 3 | 39 | 78 | 57 | 39 |
| Changed | −27 | 9 | 72 | 27 | 3 | 12 | 78 | 57 | 66 |

The [checked example](../../proofs/Lifts/TorusFiveArborSwapExample.lean) starts with all directions occupied, fails the earlier stability test and ends with zero missing. Both graphs are feasible on $9$ by $243$.

At width $27$ and height $3^7$, [every feasible graph](../../proofs/Lifts/TorusFiveArborSwapStuck.lean) has at least one of the three obstructions to freeing any direction. Either all three occur externally, or a bundle has three members, or a two-member bundle sees at least two external directions. Otherwise repetition would contradict the least period at $81$.

At width $243$ and height $3^{12}$, any feasible example without those obstructions would prove $L(729)=3^{14}$ and $h_{5t+k}\le 12t+h_k$ for $k>0$. Finding that example remains open. Even impossibility of this repair for every such graph would only exclude this route to $3^{14}$.

All [89 named results](../../proofs/Lifts/TorusFiveArborSwapReview.lean) passed targeted Lean checks and reported only standard axioms.

At any prime, the [projection criterion](projected-repairs.md) allows independent changes in any number of bundles if certain line projections are preserved. For primes greater than five congruent to two modulo three, a single swap always suffices for a bundle of three with one external direction when the requested missing direction is absent externally.

The proofs are under the [MIT license](../../LICENSE). These notes are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
