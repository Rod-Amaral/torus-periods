# One test for an exponent with an arbitrary complementary width

**GPT 6.3 Astra** · AI-generated mathematics and Lean proofs by OpenAI Codex · [Rodrigo Amaral](https://github.com/Rod-Amaral), publisher only

[Guide to v1.6](../changes.md) · [Research notes](../note-index.md) · [Full verification](../verification.md)

The [targeted check](../../checks/targeted/orbit-ray-castle-axioms.txt) covers all 29 named theorems across the twelve new TorusFiveArborOrbitRayCastle modules using existing dependencies. Only standard Lean axioms occur. No priority claim is intended.

## A fully arithmetic sufficient condition

Let r ≥ 2, q and p be primes, q coprime to r, a ≥ 1 and p > 2rqᵃ. Write m = rqᵃp, t = p+1, E = v_q L(qᵃ) and cₗ(x) for the least nonnegative integer j with x ≤ lʲ. Assume p ≥ 12q+4 or q = 2 and p ≥ 17.

To test whether **v_q L(m) = E + c_q(t) − 1**, set

    C = q^c_q(t)
    d = max(0, rt−C−1)
    v = ceil(max(0, rt−C)/(r−1))
    T = t+(qᵃ−1)v.

For each prime l dividing r let Mₗ be its full prime power in r and Rₗ be the product of the Mᵤ over primes u < l dividing r. Put dₗ = floor(d/(r/Mₗ)). The following inequalities suffice.

    129(dₗ+8Mₗ)+257 ≤ p,                 T Rₗ ≤ l^cₗ(t−dₗ).

No search over tori enters this test. It gives the least possible q exponent from the earlier lower bound. For a = 1 and q odd the answer is 1+c_q(t). See [exact_from_fits and single_rounding](../../proofs/Orbit/TorusFiveArborOrbitRayCastleExact.lean). Higher powers use the prime-power value E, which is not yet known arithmetically in general.

The same test for C = q^(k+1) ≥ t gives v_q L(m) ≤ E+k, by [upper_from_fits](../../proofs/Orbit/TorusFiveArborOrbitRayCastleThreshold.lean). This upper bound does not require either of the extra inequalities relating p to q. A failure of this test has no converse implication.

## Why one height controls a whole range of sizes

In [stage](../../proofs/Orbit/TorusFiveArborOrbitRayCastleStage.lean), decompose heights by their power of p. Write s for a factor coprime to p and q. With C = q^(k+1) ≥ 2r, only heights sp for which τ(rp,sp) > C require further information. At heights s, or spⁱ for i ≥ 2, the usual transfer already applies, and it also applies at sp for values at most C. This uses the earlier large-prime reduction and the capacity of the q-power labels.

Whenever τ(rp,sp) > C the deficit from rt is at most d. Say that h is forced when every such s is divisible by h, even allowing all s coprime to p and all deficits at most d. A sufficient choice is

    h = product over l | r prime of l^(vₗ L(Mₗ) + cₗ(t−dₗ) − 1)

under the first displayed inequality for each l. Indeed, projecting away r/Mₗ loses at most a factor r/Mₗ. The smaller problem therefore has deficit at most dₗ. Removing the other height factors leaves the l-primary part together with p. The earlier conic transfer [direct_power_required](../../proofs/Orbit/TorusFiveArborOrbitRayDirectMix.lean) gives each required valuation. See [shrunk](../../proofs/Orbit/TorusFiveArborOrbitRayCastle.lean) and [needs](../../proofs/Orbit/TorusFiveArborOrbitRayCastleFactors.lean).

A single cap of size qᵃrt at height hpq^(E+k) covers every difficult complementary height by divisibility and monotonicity. Conversely, if h is forced, coprime to q and τ(rp,hp) = rt, the equivalence in [one_height](../../proofs/Orbit/TorusFiveArborOrbitRayCastleOne.lean) holds.

    v_q L(m) ≤ E+k   iff   τ(m,hpq^(E+k)) = qᵃrt.

The level qᵃrt is associated with a single power of p in the height when p does not divide h. The global maximum is 2m. The full-period statement above includes all positive heights.

## Constructing that cap

The second inequality reserves T Rₗ labels at the l component of the forced height. Combine the components in increasing prime order, charging one label for each choice of a desired label and all earlier coordinates. This is the v = 0 case of the project's mixed label construction. [The induction](../../proofs/Orbit/TorusFiveArborOrbitRayCastleOrdered.lean) then produces T labels on r by h.

Now use u = t−v labels at cost one r label and r q-power labels each, and v labels at cost qᵃ r labels and one q-power label each. The two budgets are exactly T and at most C. The earlier mixed construction completes the cap at the required height. See [split_budget](../../proofs/Orbit/TorusFiveArborOrbitRayCastleThreshold.lean) and [attained](../../proofs/Orbit/TorusFiveArborOrbitRayCastleMix.lean).

For an alternative order or a different allocation, [Reserve.join](../../proofs/Orbit/TorusFiveArborOrbitRayCastleJoin.lean) permits arbitrary binary groupings. If coprime widths r and m have capacities at least u+vm and ur+v with respective deficits floor(d/m) and floor(d/r), their product has capacity at least u+v with deficit d. Each such capacity includes a height forced whenever the deficit is that small. See [the unbounded family](orbit-ray-grove.md) for a simultaneous construction with any number of factors.
